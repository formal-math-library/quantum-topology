/-
The images of the fundamental classes of the cusp tori on the discs of the spine.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.CuspVectors
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SimplexChains
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineBlocks
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TorusDegree

/-!
# The fundamental classes of the tori in the spine

A flag at a point of a torus sends the vector of the torus to the nilpotent vector at an end of
the edge whose disc it bounds.  So the signed triangles of a torus, tensored with the vector, go
to weights on the ends at that cusp.  If they form a cycle then so does the image, and the only
weights without flux are constant on every cusp; the degree on the torus says that the constant
is a sign.

* `TuraevViro.GluedTetrahedra.Decoration.blockVec_flagDisc`: the disc of one flag.
* `TuraevViro.GluedTetrahedra.Decoration.eq_of_boundaryFlux_eq_zero`: weights without flux.
* `TuraevViro.GluedTetrahedra.Decoration.exists_pick_discClass`: **the class of a torus**.
-/

noncomputable section

open Function Equiv Matrix Torsion Finsupp TupleComplex SingularSubdivision Hyperbolic
  Hyperbolic.Spinor
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)

/-- The blocks of a product are the product of the blocks. -/
theorem comp_map_mul_blocks {Λ : Type*} [Ring Λ] {ι κ μ : Type*} [Fintype κ]
    (Φ : Λ →+* Matrix (Fin 3) (Fin 3) ℂ) (A : Matrix ι κ Λ) (B : Matrix κ μ Λ) :
    Matrix.comp _ _ _ _ ℂ ((A * B).map Φ) =
      Matrix.comp _ _ _ _ ℂ (A.map Φ) * Matrix.comp _ _ _ _ ℂ (B.map Φ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- The sign of an end of an edge: whether the chosen wedge of the edge starts there. -/
def endSign (v : T.CuspVertex) : ℤ :=
  if v = T.vertexAt (Wedge.corner T (repWedge (CuspVertex.edge T v))) then 1 else -1

/-- The sign of an end is a sign. -/
theorem endSign_eq_or (v : T.CuspVertex) : endSign v = 1 ∨ endSign v = -1 := by
  rw [endSign]
  split_ifs <;> simp

namespace Decoration

variable (D : T.Decoration)

/-- The chain on the discs of weights on their ends. -/
def endDisc : (T.CuspVertex → ℂ) →ₗ[ℂ] (T.Edge × Fin 3 → ℂ) where
  toFun u := D.discChain (Sum.elim u 0)
  map_add' u w := funext fun p => by
    simp [discChain, edgeSection, cornerWeight]
    ring
  map_smul' a u := funext fun p => by
    simp [discChain, edgeSection, cornerWeight]
    ring

variable {R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ}
  (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b))

include hA in
/-- **The disc of a flag carries the vector of a torus to an end of its edge.** -/
theorem blockVec_flagDisc (z : T.LiftedFlag x₀) {W : Fin 3 → ℂ}
    (hW : R z.2.2 *ᵥ W = sqVec (D.v z.1 (z.2.1 0))) :
    blockVec (representationBlocks R) (flagDisc γ h z) W =
      D.endDisc fun v => ((endSign v * endCoeff h v z : ℤ) : ℂ) := by
  obtain ⟨hs1, hs0, hs01⟩ := flagWedge_spec (T := T) z.1 z.2.1
  set s := flagWedge z.1 z.2.1 with hs
  set vz := T.vertexAt (flagCorner z) with hvz
  have hcorner : T.vertexAt (Wedge.corner T s) = vz :=
    congrArg T.vertexAt (Subtype.ext (by simp [Wedge.corner, flagCorner, hs1, hs0, hs01]))
  have hedge : CuspVertex.edge T vz = Wedge.edgeClass T s := by
    rw [Wedge.edgeClass_eq, hcorner]
  have hrevc : ∀ u : T.Wedge, T.vertexAt ⟨(u.1, u.2.1 1, u.2.1 0),
      u.2.1.injective.ne (by decide)⟩ = T.vertexAt (Wedge.corner T (Wedge.reverse T u)) :=
    fun u => congrArg T.vertexAt (Subtype.ext
      (by simp [Wedge.corner, Wedge.reverse, Perm.mul_apply, swap_apply_def]))
  -- the parallel section with weight one at the end
  let Y := D.edgeSection (Pi.single vz 1) 0
  have hY : T.IsParallelSection h D.adTrans Y := D.isParallelSection_edgeSection h _ _
  have hval : ∀ u : T.Wedge, Y u =
      (if T.vertexAt (Wedge.corner T u) = vz then sqVec (D.v u.1 (u.2.1 0)) else 0) -
        if T.vertexAt (Wedge.corner T (Wedge.reverse T u)) = vz
        then sqVec (D.v u.1 (u.2.1 1)) else 0 := fun u => by
    have h01 : u.2.1 0 ≠ u.2.1 1 := u.2.1.injective.ne (by decide)
    show T.cornerWeight (Pi.single vz 1) u.1 _ _ • _ - T.cornerWeight (Pi.single vz 1) u.1 _ _ • _ +
      (0 : T.Edge → ℂ) _ • _ = _
    rw [cornerWeight, cornerWeight, dif_pos h01, dif_pos h01.symm, hrevc,
      Pi.zero_apply, zero_smul, add_zero, Pi.single_apply, Pi.single_apply, ite_smul, ite_smul,
      one_smul, one_smul, zero_smul, zero_smul]
    rfl
  have hYs : Y s = sqVec (D.v z.1 (z.2.1 0)) := by
    rw [hval, if_pos hcorner, if_neg (hcorner ▸ vertexAt_reverse_ne h s), sub_zero, hs1, hs0]
  -- its value at the chosen wedge
  have hiter : ∀ i, T.vertexAt (Wedge.corner T
      ((nextWedge h)^[i] (repWedge (Wedge.edgeClass T s)))) =
        T.vertexAt (Wedge.corner T (repWedge (Wedge.edgeClass T s))) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', vertexAt_nextWedge h, ih]
  have hrep : Y (repWedge (Wedge.edgeClass T s)) =
      (endSign vz : ℂ) • (R (wedgeLabel γ h s)⁻¹ *ᵥ sqVec (D.v z.1 (z.2.1 0))) := by
    have hpar := D.parallel_eq_label γ h hA hY (Wedge.edgeClass T s) (place h s)
    have hfw := hiter (place h s)
    change Y (forwardWedge h s) = R (wedgeLabel γ h (forwardWedge h s)) *ᵥ _ at hpar
    change T.vertexAt (Wedge.corner T (forwardWedge h s)) = _ at hfw
    rw [endSign, hedge]
    rcases forwardWedge_eq_or h s with e | e <;> rw [e] at hpar hfw
    · rw [if_pos (hcorner.symm.trans hfw), Int.cast_one, one_smul, ← hYs, hpar, mulVec_mulVec,
        ← map_mul, inv_mul_cancel, map_one, one_mulVec]
    · rw [if_neg fun c => vertexAt_reverse_ne h s (hfw.trans (c.symm.trans hcorner.symm)),
        Int.cast_neg, Int.cast_one, neg_one_smul, ← mulVec_neg, ← hYs, ← hY.reverse, hpar,
        mulVec_mulVec, ← map_mul, wedgeLabel_reverse, inv_mul_cancel, map_one, one_mulVec]
  have hweights : (fun v => ((endSign v * endCoeff h v z : ℤ) : ℂ)) =
      (((endSign vz * flagCoeff h z : ℤ) : ℂ)) • (Pi.single vz 1 : T.CuspVertex → ℂ) := by
    funext v
    by_cases hv : v = vz
    · subst hv
      simp [endCoeff, ← hvz]
    · simp [endCoeff, ← hvz, Pi.single_eq_of_ne hv, if_neg (Ne.symm hv)]
  rw [hweights, map_smul]
  funext ⟨e, l⟩
  show blockVec (representationBlocks R) (flagDisc γ h z) W (e, l) =
    ((endSign vz * flagCoeff h z : ℤ) : ℂ) • Y (repWedge e) l
  rw [flagDisc, blockVec_single, ← hs]
  by_cases he : e = Wedge.edgeClass T s
  · subst he
    rw [if_pos rfl, representationBlocks_single_mulVec, hrep, edgeLift, ← hs, map_mul,
      ← mulVec_mulVec, hW]
    rcases endSign_eq_or vz with es | es <;> simp [es]
  · rw [if_neg he, hval, if_neg, if_neg]
    · simp
    · exact fun c => he (by rw [← hedge, ← c, ← Wedge.edgeClass_eq, Wedge.edgeClass_reverse,
        edgeClass_repWedge])
    · exact fun c => he (by rw [← hedge, ← c, ← Wedge.edgeClass_eq, edgeClass_repWedge])

/-- **Weights without flux are constant on every cusp.** -/
theorem eq_of_boundaryFlux_eq_zero {u : T.CuspVertex → ℂ} (hu : T.boundaryFlux u = 0)
    {v w : T.CuspVertex} (hvw : CuspVertex.cusp T v = CuspVertex.cusp T w) : u v = u w := by
  have hstar : ∀ t {a x y : Fin 4}, x ≠ a → y ≠ a →
      T.cornerWeight u t a x = T.cornerWeight u t a y := by
    intro t a x y hx hy
    by_cases hxy : x = y
    · rw [hxy]
    obtain ⟨π, hπ, rfl, hor⟩ := (by decide +kernel : ∀ a x y : Fin 4, x ≠ a → y ≠ a → x ≠ y →
      ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧
        (π 2 = x ∧ π 3 = y ∨ π 2 = y ∧ π 3 = x)) a x y hx hy hxy
    have h1 := boundaryFlux_of_even u t hπ
    rw [hu, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, eq_comm, sub_eq_zero] at h1
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1, h1.symm]
  let g : T.Tet × Fin 4 → ℂ := fun x => T.cornerWeight u x.1 x.2 (x.2 + 1)
  have hstep : ∀ x y, T.VertexStep x y → g x = g y := by
    rintro ⟨t, a⟩ y ⟨f, rfl, hab, rfl⟩
    obtain ⟨x, hxa, hxb⟩ := (by decide : ∀ a b : Fin 4, ∃ x, x ≠ a ∧ x ≠ b) a (T.side (f, false)).2
    have hglue := cornerWeight_glue u (T.side (f, false)).1 hab hxb
    rw [T.gluingPerm_side_false, T.neighbourSide_side_false] at hglue
    show T.cornerWeight u _ a (a + 1) = T.cornerWeight u _ (T.perm f a) (T.perm f a + 1)
    rw [hstar _ (y := T.perm f x) ((by decide : ∀ i : Fin 4, i + 1 ≠ i) _)
        ((T.perm f).injective.ne hxa), hglue,
      hstar _ ((by decide : ∀ i : Fin 4, i + 1 ≠ i) a) hxa]
  obtain ⟨⟨⟨t, a, x⟩, hax⟩, rfl⟩ := Quot.mk_surjective v
  obtain ⟨⟨⟨t', a', x'⟩, hax'⟩, rfl⟩ := Quot.mk_surjective w
  have hcl : ∀ x y, Relation.EqvGen T.VertexStep x y → g x = g y := fun x y hxy => by
    induction hxy with
    | rel _ _ e => exact hstep _ _ e
    | refl _ => rfl
    | symm _ _ _ e => exact e.symm
    | trans _ _ _ _ _ e e' => exact e.trans e'
  have key : g (t, a) = g (t', a') := hcl _ _ (Quot.eq.1 hvw)
  have hread : ∀ t (a x : Fin 4) (hax : a ≠ x), u (T.vertexAt ⟨(t, a, x), hax⟩) = g (t, a) :=
    fun t a x hax => by
      show _ = T.cornerWeight u t a (a + 1)
      rw [← hstar t (Ne.symm hax) ((by decide : ∀ i : Fin 4, i + 1 ≠ i) a), cornerWeight,
        dif_pos hax]
  exact (hread t a x hax).trans (key.trans (hread t' a' x' hax').symm)

include hA in
/-- Weights on the ends that give a cycle have no flux. -/
theorem boundaryFlux_eq_zero_of_mulVec (u : T.CuspVertex → ℂ)
    (hu : spineBlocks γ h R 1 *ᵥ D.endDisc u = 0) : T.boundaryFlux u = 0 := by
  have hcyc := isCuspCycle_boundaryFlux h u
  have hfalse : ∀ f a, T.boundaryFlux u (T.side (f, false)).1 a (T.side (f, false)).2 = 0 := by
    intro f a
    set t := (T.side (f, false)).1 with ht
    set b := (T.side (f, false)).2 with hb
    have hzero : ∑ i, T.boundaryFlux u t (b.succAbove i) b • sqVec (D.v t (b.succAbove i)) = 0 := by
      have h0 : D.faceVec (D.edgeFlux (0 : T.Edge → ℂ) - T.boundaryFlux u) f = 0 := by
        funext l
        have h1 := congrFun ((D.spineBlocks_one_mulVec_discChain γ h hA _).symm.trans hu) (f, l)
        simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_apply] using h1
      have he : D.edgeFlux (0 : T.Edge → ℂ) = 0 := by
        funext t a b
        simp [edgeFlux]
      rw [he, zero_sub, faceVec, Fin.sum_univ_succAbove _ b, ← ht, ← hb] at h0
      simpa [boundaryFlux_self, neg_smul] using h0
    by_cases hab : a = b
    · rw [hab, boundaryFlux_self]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hab
    refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero (D.sideDet_ne_zero t b)
      (v := fun i => T.boundaryFlux u t (b.succAbove i) b) ?_) i
    rw [← hzero]
    funext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  funext t a b
  by_cases hab : a = b
  · rw [hab, boundaryFlux_self]
    rfl
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · exact hfalse f a
  · have h1 := hcyc.glue (T.side (f, true)).1 a _ hab
    rw [T.neighbourSide_side_true, hfalse, eq_comm, neg_eq_zero] at h1
    exact h1

variable (hloc : T.HasLocalCharts γ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} (hC : Convex ℝ C) (f : C(C, M)) (c₀ : C) (hf : f c₀ = x₀) (pick : M → Fin 3)

omit [NormedSpace ℝ E] in
/-- The vector does not see a change of name of the point. -/
theorem cuspVec_cast {y y' : M} (e : y' = y) (cl : Path.Homotopic.Quotient x₀ y) :
    D.cuspVec γ R (cl.cast rfl e) = D.cuspVec γ R cl := by
  subst e
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

include hA in
/-- The flag at a point of a torus is at the cusp and carries the vector to its nilpotent one. -/
theorem flagAt_mulVec_cuspVec {y : M} {c : T.Cusp} (hy : y ∈ T.cuspTorus c)
    (cl : Path.Homotopic.Quotient x₀ y) :
    T.cuspAt (flagAt γ cl).1 ((flagAt γ cl).2.1 0) = c ∧
      R (flagAt γ cl).2.2 *ᵥ D.cuspVec γ R cl =
        sqVec (D.v (flagAt γ cl).1 ((flagAt γ cl).2.1 0)) := by
  have hp := (T.exists_tetMap y).choose_spec.choose_spec
  obtain ⟨a, ha, hca⟩ := exists_eq_two_thirds γ (T.exists_tetMap y).choose_spec.choose
    (show T.tetMap _ _ ∈ T.cuspTorus c from hp.symm ▸ hy)
  have h0 : (flagAt γ cl).2.1 0 = a :=
    IsSorted.apply_zero_eq (exists_isSorted _).choose_spec ha
  refine ⟨by rw [h0]; exact hca, ?_⟩
  rw [h0]
  exact D.apply_chartLabel_mulVec_cuspVec γ hA cl _ hp ha

variable (K : TriangulationB M) (γK : ∀ x, Path.Homotopic.Quotient x₀ x)
  (L : ∀ n, K.Simplex n → C(Splx n, C)) (hL : ∀ n s t, f (L n s t) = s.toSingular t)
  (hclass : ∀ (s : K.Simplex 2) t,
    (TriangulationB.segmentClass f hC c₀ hf (L 2 s t)).cast rfl (hL 2 s t).symm =
      ((γK (K.vertex (s.vertex 0))).cast rfl (s.toSingular_apply_vertex 0)).trans
        (Path.Homotopic.Quotient.mk ((TriangulationB.segmentPath (convex_stdSimplex ℝ _)
          (stdSimplex.vertex 0) t).map s.toSingular.continuous)))

include hA hloc hclass in
/-- The chain of a chain in a triangle of a torus lies on the ends at its cusp. -/
theorem blockVec_flagChain {c : T.Cusp} (s : K.Simplex 2) (hs : K.carrier s.1 ⊆ T.cuspTorus c)
    (ch : Chain (Splx 2) 3) :
    blockVec (representationBlocks R)
        (flagChain T γ f pick hC c₀ hf h 2 (TupleComplex.map (L 2 s) 3 ch))
        (D.cuspVec γ R (γK (K.vertex (s.vertex 0)))) =
      D.endDisc (fun v => ((endSign v * linearCombination ℤ (fun w : Fin 3 → C =>
        tripleSign (pick ∘ f ∘ w) * endCoeff h v (pointFlag T γ f hC c₀ hf (w 0)))
          (TupleComplex.map (L 2 s) 3 ch) : ℤ) : ℂ)) ∧
    ∀ v, CuspVertex.cusp T v ≠ c → linearCombination ℤ (fun w : Fin 3 → C =>
      tripleSign (pick ∘ f ∘ w) * endCoeff h v (pointFlag T γ f hC c₀ hf (w 0)))
        (TupleComplex.map (L 2 s) 3 ch) = 0 := by
  set W := D.cuspVec γ R (γK (K.vertex (s.vertex 0))) with hW
  have hflag : ∀ x, T.cuspAt (pointFlag T γ f hC c₀ hf (L 2 s x)).1
      ((pointFlag T γ f hC c₀ hf (L 2 s x)).2.1 0) = c ∧
      R (pointFlag T γ f hC c₀ hf (L 2 s x)).2.2 *ᵥ W =
        sqVec (D.v (pointFlag T γ f hC c₀ hf (L 2 s x)).1
          ((pointFlag T γ f hC c₀ hf (L 2 s x)).2.1 0)) := by
    intro x
    have hy : ∀ u, s.toSingular u ∈ T.cuspTorus c := fun u =>
      hs (TriangulationB.Simplex.toSingular_mem_carrier K s u)
    have hval : D.cuspVec γ R (TriangulationB.segmentClass f hC c₀ hf (L 2 s x)) = W := by
      rw [← D.cuspVec_cast γ (hL 2 s x).symm, hclass s x,
        D.cuspVec_trans_mk γ hA hloc _ _ fun u => ⟨c, hy _⟩, D.cuspVec_cast γ]
    rw [← hval]
    exact D.flagAt_mulVec_cuspVec γ hA ((hL 2 s x).symm ▸ hy x) _
  induction ch using Finsupp.induction_linear with
  | zero =>
    refine ⟨?_, fun v _ => by simp⟩
    simp only [map_zero, mul_zero, Int.cast_zero, blockVec_zero]
    exact (D.endDisc.map_zero).symm
  | add a b ha hb =>
    refine ⟨?_, fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
    rw [map_add, map_add, blockVec_add, ha.1, hb.1, ← D.endDisc.map_add]
    congr 1
    funext v
    simp only [map_add, mul_add, Int.cast_add, Pi.add_apply]
  | single w a =>
    have hsmul : ∀ (x : T.SpineCell 2 → LoopRing x₀) (n : ℤ),
        blockVec (representationBlocks R) (n • x) W =
          (n : ℂ) • blockVec (representationBlocks R) x W := fun x n => by
      funext q
      show (representationBlocks R (n • x q.1) *ᵥ W) q.2 = _
      rw [map_zsmul, smul_mulVec, Pi.smul_apply, zsmul_eq_mul]
      rfl
    obtain ⟨hc, hR⟩ := hflag (w 0)
    refine ⟨?_, fun v hv => ?_⟩
    · rw [← smul_single_one w a, map_smul, map_smul, TupleComplex.map_single, flagChain_single,
        hsmul]
      show _ • blockVec (representationBlocks R) (tripleSign _ • flagDisc γ h _) W = _
      rw [hsmul, Function.comp_apply,
        D.blockVec_flagDisc γ h hA (pointFlag T γ f hC c₀ hf (L 2 s (w 0))) hR,
        ← map_smul, ← map_smul]
      congr 1
      funext v
      simp [Function.comp_def]
      ring
    · rw [← smul_single_one w a, map_smul, TupleComplex.map_single, map_smul,
        linearCombination_single, one_smul,
        show endCoeff h v (pointFlag T γ f hC c₀ hf ((⇑(L 2 s) ∘ w) 0)) = 0 from
          if_neg fun e => hv (by rw [← e]; exact hc), mul_zero, smul_zero]

include hA hloc hclass in
/-- **The class of a torus in the spine**, given the degree at one end in it. -/
theorem comp_flagMatrix_mulVec_signing {c : T.Cusp} {ε : K.Simplex 2 → ℤ}
    (hε : K.IsTriangleSigning (T.cuspTorus c) ε) {v₀ : T.CuspVertex}
    (hv₀ : CuspVertex.cusp T v₀ = c) {N : ℕ} {k : ℤ}
    (hk : ∑ s, ε s * linearCombination ℤ (fun w : Fin 3 → C =>
      tripleSign (pick ∘ f ∘ w) * endCoeff h v₀ (pointFlag T γ f hC c₀ hf (w 0)))
        (TupleComplex.map (L 2 s) 3 (TriangulationB.vertexSubdiv N 2)) = k)
    (hchain : spineMatrix γ h 1 * flagMatrix γ h hC f c₀ hf pick K L N 2 =
      flagMatrix γ h hC f c₀ hf pick K L N 1 * K.universalBoundary γK 1)
    (hcycle : Matrix.comp _ _ _ _ ℂ ((K.universalBoundary γK 1).map (representationBlocks R)) *ᵥ
      (fun q : K.Simplex 2 × Fin 3 =>
        (ε q.1 : ℂ) * D.cuspVec γ R (γK (K.vertex (q.1.vertex 0))) q.2) = 0) :
    Matrix.comp _ _ _ _ ℂ
        ((flagMatrix γ h hC f c₀ hf pick K L N 2).map (representationBlocks R)) *ᵥ
      (fun q : K.Simplex 2 × Fin 3 =>
        (ε q.1 : ℂ) * D.cuspVec γ R (γK (K.vertex (q.1.vertex 0))) q.2) =
      ((endSign v₀ * k : ℤ) : ℂ) •
        D.discChain (Sum.elim (fun v => if CuspVertex.cusp T v = c then 1 else 0) 0) := by
  set Φ := representationBlocks R
  set F := flagMatrix γ h hC f c₀ hf pick K L N 2
  set Z := fun q : K.Simplex 2 × Fin 3 =>
    (ε q.1 : ℂ) * D.cuspVec γ R (γK (K.vertex (q.1.vertex 0))) q.2
  let coef : K.Simplex 2 → T.CuspVertex → ℤ := fun s v => linearCombination ℤ (fun w : Fin 3 → C =>
    tripleSign (pick ∘ f ∘ w) * endCoeff h v (pointFlag T γ f hC c₀ hf (w 0)))
      (TupleComplex.map (L 2 s) 3 (TriangulationB.vertexSubdiv N 2))
  let U : T.CuspVertex → ℂ := fun v => ((endSign v * ∑ s, ε s * coef s v : ℤ) : ℂ)
  have himage : Matrix.comp _ _ _ _ ℂ (F.map Φ) *ᵥ Z = D.endDisc U := by
    have hU : U = ∑ s, (ε s : ℂ) • fun v => ((endSign v * coef s v : ℤ) : ℂ) := by
      funext v
      simp only [U, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hU, map_sum, eq_sum_blockVec Φ Z, mulVec_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [comp_map_mulVec_blockVec, show (fun a => Z (s, a)) =
      (ε s : ℂ) • D.cuspVec γ R (γK (K.vertex (s.vertex 0))) from rfl, blockVec_smul, map_smul,
      Matrix.mulVec_single_one]
    by_cases hs : K.carrier s.1 ⊆ T.cuspTorus c
    · exact congrArg _ (D.blockVec_flagChain γ h hA hloc hC f c₀ hf pick K γK L hL hclass s hs
        (TriangulationB.vertexSubdiv N 2)).1
    · rw [(hε s).2 hs, Int.cast_zero, zero_smul, zero_smul]
  have hflux : T.boundaryFlux U = 0 := by
    refine D.boundaryFlux_eq_zero_of_mulVec γ h hA U ?_
    rw [← himage, spineBlocks, mulVec_mulVec, ← comp_map_mul_blocks, hchain, comp_map_mul_blocks,
      ← mulVec_mulVec, hcycle, mulVec_zero]
  have hoff : ∀ v, CuspVertex.cusp T v ≠ c → U v = 0 := fun v hv => by
    have : ∑ s, ε s * coef s v = 0 := Finset.sum_eq_zero fun s _ => by
      by_cases hs : K.carrier s.1 ⊆ T.cuspTorus c
      · rw [show coef s v = 0 from (D.blockVec_flagChain γ h hA hloc hC f c₀ hf pick K γK L hL
          hclass s hs (TriangulationB.vertexSubdiv N 2)).2 v hv, mul_zero]
      · rw [(hε s).2 hs, zero_mul]
    show ((endSign v * ∑ s, ε s * coef s v : ℤ) : ℂ) = 0
    rw [this, mul_zero, Int.cast_zero]
  have hU : U = ((endSign v₀ * k : ℤ) : ℂ) • fun v => if CuspVertex.cusp T v = c then 1 else 0 := by
    funext v
    by_cases hv : CuspVertex.cusp T v = c
    · rw [eq_of_boundaryFlux_eq_zero hflux (hv.trans hv₀.symm)]
      show ((endSign v₀ * ∑ s, ε s * coef s v₀ : ℤ) : ℂ) = _
      rw [show ∑ s, ε s * coef s v₀ = k from hk]
      simp [hv]
    · simp [hoff v hv, hv]
  rw [himage, hU, map_smul]
  rfl

include hA hloc in
/-- **The classes of the cusp tori in the spine are those of the cusps, up to sign**, for a choice
of the dimensions and fine subdivisions commuting with the boundaries. -/
theorem exists_pick_discClass [T2Space M]
    (hK : ∀ c, ∀ y ∈ T.cuspTorus c, ∃ s ∈ K.faces, K.carrier s ⊆ T.cuspTorus c ∧ y ∈ K.carrier s) :
    ∃ pick : M → Fin 3, ∃ δ₀ > 0, (∀ y, δ₀ ≤ T.cellWeight y (pick y)) ∧
      ∀ (c : T.Cusp) (ε : K.Simplex 2 → ℤ), K.IsTriangleSigning (T.cuspTorus c) ε →
        ∀ (L : ∀ n, K.Simplex n → C(Splx n, C)) (hL : ∀ n s t, f (L n s t) = s.toSingular t),
          (∀ (s : K.Simplex 2) t,
            (TriangulationB.segmentClass f hC c₀ hf (L 2 s t)).cast rfl (hL 2 s t).symm =
              ((γK (K.vertex (s.vertex 0))).cast rfl (s.toSingular_apply_vertex 0)).trans
                (Path.Homotopic.Quotient.mk ((TriangulationB.segmentPath (convex_stdSimplex ℝ _)
                  (stdSimplex.vertex 0) t).map s.toSingular.continuous))) →
            ∃ N₀, ∃ k : ℂ, (k = 1 ∨ k = -1) ∧ ∀ N ≥ N₀,
              spineMatrix γ h 1 * flagMatrix γ h hC f c₀ hf pick K L N 2 =
                flagMatrix γ h hC f c₀ hf pick K L N 1 * K.universalBoundary γK 1 →
              Matrix.comp _ _ _ _ ℂ
                  ((K.universalBoundary γK 1).map (representationBlocks R)) *ᵥ
                (fun q : K.Simplex 2 × Fin 3 =>
                  (ε q.1 : ℂ) * D.cuspVec γ R (γK (K.vertex (q.1.vertex 0))) q.2) = 0 →
              Matrix.comp _ _ _ _ ℂ
                  ((flagMatrix γ h hC f c₀ hf pick K L N 2).map (representationBlocks R)) *ᵥ
                (fun q : K.Simplex 2 × Fin 3 =>
                  (ε q.1 : ℂ) * D.cuspVec γ R (γK (K.vertex (q.1.vertex 0))) q.2) =
                k • D.discChain
                  (Sum.elim (fun v => if CuspVertex.cusp T v = c then 1 else 0) 0) := by
  obtain ⟨pick, δ₀, hδ₀, hlow, hdeg⟩ := exists_pick_degree γ h f hC c₀ hf K hK
  refine ⟨pick, δ₀, hδ₀, hlow, fun c ε hε L hL hclass => ?_⟩
  obtain ⟨v₀, hv₀, N₀, k, hk, hsum⟩ := hdeg c ε hε (L 2) (hL 2)
  refine ⟨N₀, ((endSign v₀ * k : ℤ) : ℂ), ?_, fun N hN hchain hcycle =>
    D.comp_flagMatrix_mulVec_signing γ h hA hloc hC f c₀ hf pick K γK L hL hclass hε hv₀
      (hsum N hN) hchain hcycle⟩
  rcases endSign_eq_or v₀ with e | e <;> rcases hk with e' | e' <;> simp [e, e']

end Decoration

end TuraevViro.GluedTetrahedra

end
