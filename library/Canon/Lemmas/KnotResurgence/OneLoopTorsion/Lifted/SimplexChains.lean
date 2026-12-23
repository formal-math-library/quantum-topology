/-
The chains in the spine of the simplices of a triangulation of a glued space.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagLabels
import Canon.Lemmas.Triangulation.UniversalChains.LiftedSubdivision

/-!
# From a triangulation to the spine

A triangulation of a glued space has lifted simplices in a convex covering set.  The lift over an
element `g` of the fundamental group has the classes of the lift over the unit with `g` put
before, so its flags and its chains in the spine are translates.  Hence fine subdivisions of the
lifts over the unit give a chain map from the chains of the universal covering to the spine over
the group ring.

* `TuraevViro.GluedTetrahedra.cellChain_mul_right`: the chains of flags are equivariant.
* `TuraevViro.GluedTetrahedra.flagMatrix`: the chains of the subdivided lifts, as matrices.
* `TuraevViro.GluedTetrahedra.exists_simplexFlagLifts`: lifts for which they form a chain map.
-/

noncomputable section

open Set Finsupp TupleComplex SingularSubdivision
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)

/-- The flag on the first side of the face moves with the lift. -/
theorem falseFlag_mul_right (t : T.Tet) (π : Equiv.Perm (Fin 4)) (a g : FundamentalGroup M x₀) :
    falseFlag γ (t, π, a * g) =
      ((falseFlag γ (t, π, a)).1, (falseFlag γ (t, π, a)).2.1,
        (falseFlag γ (t, π, a)).2.2 * g) := by
  unfold falseFlag flagFace
  split_ifs <;> simp [mul_assoc]

/-- The vertices of a flag move with the lift. -/
theorem flagPoint_mul_right (t : T.Tet) (π : Equiv.Perm (Fin 4)) (a g : FundamentalGroup M x₀)
    (k : Fin 3) :
    flagPoint γ h (t, π, a * g) k = translate (flagPoint γ h (t, π, a) k) g := by
  have hz : edgeLift γ h (t, π, a * g) = edgeLift γ h (t, π, a) * g := (mul_assoc _ _ _).symm
  fin_cases k
  · show spinePoint _ (edgeLift γ h (t, π, a * g)) = translate (spinePoint _ _) g
    rw [hz, translate_spinePoint]
  · show spinePoint _ _ = translate (spinePoint _ _) g
    rw [falseFlag_mul_right, translate_spinePoint]
  · exact (translate_spinePoint _ _ _).symm

/-- The path from the edge to the tetrahedron of a flag moves with the lift. -/
theorem edgeToTet_mul_right (t : T.Tet) (π : Equiv.Perm (Fin 4)) (a g : FundamentalGroup M x₀) :
    edgeToTet γ h (t, π, a * g) = translate (edgeToTet γ h (t, π, a)) g := by
  simp [edgeToTet, edgeLift, translate_translate, mul_assoc]

/-- **The chains of the flags are equivariant.** -/
theorem cellChain_mul_right (n : ℕ) (t : T.Tet) (π : Equiv.Perm (Fin 4))
    (a g : FundamentalGroup M x₀) (k : Fin (n + 1) → Fin 3) :
    cellChain γ h n (t, π, a * g) k = translate (cellChain γ h n (t, π, a) k) g := by
  have hneg : ∀ {ι : Type} (y : ι → LoopRing x₀), translate (-y) g = -translate y g := fun y => by
    funext p
    simp [translate, neg_mul]
  have hface : faceToTet γ (t, π, a * g) = translate (faceToTet γ (t, π, a)) g := by
    have hff : flagFace (t, π, a * g) = flagFace (t, π, a) := rfl
    simp only [faceToTet, hff]
    by_cases hb : (flagFace (t, π, a)).2
    · rw [if_pos hb, if_pos hb, translate_spineEdge, mul_assoc]
    · rw [if_neg hb, if_neg hb, translate_zero]
  match n, k with
  | 0, k => exact flagPoint_mul_right γ h t π a g (k 0)
  | 1, k =>
    show flagEdge γ h _ (k 0) (k 1) = translate (flagEdge γ h _ (k 0) (k 1)) g
    generalize k 0 = i
    generalize k 1 = j
    fin_cases i <;> fin_cases j <;>
      simp [flagEdge, edgeToTet_mul_right, falseFlag_mul_right, hface, hneg, translate_zero]
  | 2, k =>
    funext p
    simp only [cellChain, translate, Pi.smul_apply, smul_mul_assoc]
    congr 1
    show flagDisc γ h _ p = translate (flagDisc γ h (t, π, a)) g p
    rw [flagDisc, flagDisc, edgeLift, edgeLift, translate_single, mul_assoc]
    rfl
  | _ + 3, k => simp [cellChain, translate_zero]

/-- The flag at a class moves with a loop put before it. -/
theorem flagAt_trans {y y' : M} (e : y' = y) (g : FundamentalGroup M x₀)
    {c : Path.Homotopic.Quotient x₀ y} {c' : Path.Homotopic.Quotient x₀ y'}
    (hc : c'.cast rfl e.symm = (FundamentalGroup.toPath g).trans c) :
    flagAt γ c' = ((flagAt γ c).1, (flagAt γ c).2.1, (flagAt γ c).2.2 * g) := by
  subst e
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  subst hc
  simp only [flagAt, chartLabel_trans]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
  (f : C(C, M)) (c₀ : C) (hf : f c₀ = x₀)

/-- The class of a point continues along paths. -/
theorem segmentClass_trans_map {a b : C} (σ : Path a b) :
    TriangulationB.segmentClass f hC c₀ hf b = (TriangulationB.segmentClass f hC c₀ hf a).trans
      (Path.Homotopic.Quotient.mk (σ.map f.continuous)) := by
  rw [TriangulationB.segmentClass_eq f hC c₀ hf
    ((TriangulationB.segmentPath hC c₀ a).trans σ)]
  subst hf
  simp [TriangulationB.segmentClass, Path.map_trans]

variable (pick : M → Fin 3)

/-- Two maps of a simplex whose classes differ by a loop have translated chains in the spine. -/
theorem flagChain_map_translate {m n : ℕ} (φ ψ : Splx m → C) (g : FundamentalGroup M x₀)
    (he : ∀ t, f (ψ t) = f (φ t))
    (hclass : ∀ t, (TriangulationB.segmentClass f hC c₀ hf (ψ t)).cast rfl (he t).symm =
      (FundamentalGroup.toPath g).trans (TriangulationB.segmentClass f hC c₀ hf (φ t)))
    (c : Chain (Splx m) (n + 1)) :
    flagChain T γ f pick hC c₀ hf h n (TupleComplex.map ψ (n + 1) c) =
      translate (flagChain T γ f pick hC c₀ hf h n (TupleComplex.map φ (n + 1) c)) g := by
  induction c using Finsupp.induction_linear with
  | zero => simp [translate_zero]
  | add a b ha hb => simp only [map_add, ha, hb, translate_add]
  | single w a =>
    rw [show (single w a : Chain (Splx m) (n + 1)) = a • single w 1 by simp]
    simp only [map_smul, map_single]
    rw [flagChain_single, flagChain_single,
      show translate (a • cellChain γ h n (pointFlag T γ f hC c₀ hf ((φ ∘ w) 0))
          fun i => pick (f ((φ ∘ w) i))) g =
        a • translate (cellChain γ h n (pointFlag T γ f hC c₀ hf ((φ ∘ w) 0))
          fun i => pick (f ((φ ∘ w) i))) g by funext p; simp [translate, mul_assoc]]
    congr 1
    simp only [Function.comp_apply, he]
    rw [← cellChain_mul_right γ h, pointFlag, flagAt_trans γ (he _) g (hclass (w 0))]
    rfl

/-- **The chains in the spine of the subdivided lifted simplices.** -/
def flagMatrix (K : TriangulationB M) (L : ∀ n, K.Simplex n → C(Splx n, C)) (N n : ℕ) :
    Matrix (T.SpineCell n) (K.Simplex n) (LoopRing x₀) :=
  Matrix.of fun q s => flagChain T γ f pick hC c₀ hf h n
    (TupleComplex.map (L n s) (n + 1) (TriangulationB.vertexSubdiv N n)) q

variable {Y : Type*} [TopologicalSpace Y] {p : C(C, Y)} (hp : IsCoveringMap p) (i : C(M, Y))
  (r : C(Y, M)) (hri : ∀ x, r (i x) = x) (hc₀ : p c₀ = i x₀) (hf : (r.comp p) c₀ = x₀)
  (K : TriangulationB M) (γK : ∀ x, Path.Homotopic.Quotient x₀ x)

include hp hri hc₀ in
/-- **The chain map from a triangulation to the spine.**  The lifts do not depend on the choice
of the dimensions; their classes are the chosen classes of the least vertices continued in the
simplices; at fine stages the chains commute with the boundaries and keep the augmentation. -/
theorem exists_simplexFlagLifts (hloc : T.HasLocalCharts γ) :
    ∃ L : ∀ n, K.Simplex n → C(Splx n, C), ∃ hL : ∀ n s t, (r.comp p) (L n s t) = s.toSingular t,
      (∀ n (s : K.Simplex n) t,
        (TriangulationB.segmentClass (r.comp p) hC c₀ hf (L n s t)).cast rfl (hL n s t).symm =
          ((γK (K.vertex (s.vertex 0))).cast rfl (s.toSingular_apply_vertex 0)).trans
            (Path.Homotopic.Quotient.mk ((TriangulationB.segmentPath (convex_stdSimplex ℝ _)
              (stdSimplex.vertex 0) t).map s.toSingular.continuous))) ∧
      ∀ (pick : M → Fin 3) {δ₀ : ℝ}, 0 < δ₀ → (∀ y, δ₀ ≤ T.cellWeight y (pick y)) →
        ∃ N₀, ∀ N ≥ N₀,
          (∀ n, spineMatrix γ h n * flagMatrix γ h hC (r.comp p) c₀ hf pick K L N (n + 1) =
            flagMatrix γ h hC (r.comp p) c₀ hf pick K L N n * K.universalBoundary γK n) ∧
          (∀ q, ∑ x, TriangulationB.augmentation x₀
            (flagMatrix γ h hC (r.comp p) c₀ hf pick K L N 0 x q) = 1) ∧
          ∀ n (s : K.Simplex n), ∀ v ∈ (TriangulationB.vertexSubdiv N n).support,
            T.IsFlagFine (r.comp p) pick (L n s ∘ v) := by
  obtain ⟨L, hL, hLface, hLlabel⟩ := TriangulationB.exists_simplexLifts K hC hp i r hri c₀ hc₀ γK hf
  -- the class over the least vertex
  have hbase : ∀ n (s : K.Simplex n) g,
      ∃ e : (r.comp p) (L n s g (stdSimplex.vertex 0)) = K.vertex (s.vertex 0),
        (TriangulationB.segmentClass (r.comp p) hC c₀ hf (L n s g (stdSimplex.vertex 0))).cast
          rfl e.symm = (FundamentalGroup.toPath g).trans (γK (K.vertex (s.vertex 0))) := by
    intro n
    induction n with
    | zero =>
      intro s g
      have e : (r.comp p) (L 0 s g (stdSimplex.vertex 0)) = K.vertex (s.vertex 0) :=
        (hL 0 s g _).trans (s.toSingular_apply_vertex 0)
      refine ⟨e, ?_⟩
      set a := (TriangulationB.segmentClass (r.comp p) hC c₀ hf
        (L 0 s g (stdSimplex.vertex 0))).cast rfl e.symm
      have ha : K.pathLabel γK a = (s.vertex 0, g) := by
        refine Eq.trans ?_ (hLlabel s g)
        have hcast : ∀ {x x' : M} (hx : x' = x) (b : Path.Homotopic.Quotient x₀ x),
            K.pathLabel γK (b.cast rfl hx) = K.pathLabel γK b := by
          rintro x x' rfl b
          simp
        exact hcast _ _
      have ha' : a = (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (a.trans (γK (K.vertex (s.vertex 0))).symm))).trans (γK (K.vertex (s.vertex 0))) := by
        simp [FundamentalGroup.toPath, FundamentalGroup.fromPath,
          Path.Homotopic.Quotient.trans_assoc]
      rw [ha', TriangulationB.pathLabel_vertex] at ha
      rw [ha', (Prod.mk.inj ha).2]
    | succ n ih =>
      intro s g
      have hv : (s.face (Fin.last (n + 1))).vertex 0 = s.vertex 0 := by
        rw [s.face_vertex]
        simp
      have hpt : L (n + 1) s g (stdSimplex.vertex 0) =
          L n (s.face (Fin.last (n + 1))) g (stdSimplex.vertex 0) := by
        have := DFunLike.congr_fun (hLface n s g (Fin.last (n + 1)))
          (stdSimplex.vertex 0 : Splx n)
        rw [hv, K.edgeLoop_self, one_mul] at this
        refine Eq.trans (congrArg (L (n + 1) s g) ?_) this
        show _ = stdSimplex.map (Fin.last (n + 1)).succAbove (stdSimplex.vertex 0)
        rw [stdSimplex.map_vertex]
        simp
      rw [hpt, ← hv]
      exact ih _ g
  -- the class at every point
  have hclass : ∀ n (s : K.Simplex n) g t,
      (TriangulationB.segmentClass (r.comp p) hC c₀ hf (L n s g t)).cast rfl (hL n s g t).symm =
        (FundamentalGroup.toPath g).trans
          (((γK (K.vertex (s.vertex 0))).cast rfl (s.toSingular_apply_vertex 0)).trans
            (Path.Homotopic.Quotient.mk ((TriangulationB.segmentPath (convex_stdSimplex ℝ _)
              (stdSimplex.vertex 0) t).map s.toSingular.continuous))) := by
    intro n s g t
    obtain ⟨e, he⟩ := hbase n s g
    have key : ∀ {y y' z z' : M} (e₁ : y' = y) (e₂ : z' = z) (G : Path.Homotopic.Quotient x₀ y)
        (q : Path y z) (q' : Path y' z'), (∀ u, q u = q' u) →
        (G.trans (Path.Homotopic.Quotient.mk q)).cast rfl e₂ =
          (G.cast rfl e₁).trans (Path.Homotopic.Quotient.mk q') := by
      intro y y' z z' e₁ e₂ G q q' hq
      subst e₁ e₂
      simp [show q = q' from Path.ext (funext hq)]
    rw [segmentClass_trans_map hC (r.comp p) c₀ hf
      ((TriangulationB.segmentPath (convex_stdSimplex ℝ _) (stdSimplex.vertex 0) t).map
        (L n s g).continuous),
      key (hL n s g _).symm (hL n s g t).symm _ _
        ((TriangulationB.segmentPath (convex_stdSimplex ℝ _) (stdSimplex.vertex 0) t).map
          s.toSingular.continuous) fun u => hL n s g _,
      ← Path.Homotopic.Quotient.trans_assoc]
    congr 1
    have hcast : ∀ {y z w : M} (e₁ : y = z) (e₂ : w = z) (e₃ : w = y)
        (A : Path.Homotopic.Quotient x₀ y) (G : Path.Homotopic.Quotient x₀ x₀)
        (B : Path.Homotopic.Quotient x₀ z), A.cast rfl e₁.symm = G.trans B →
        A.cast rfl e₃ = G.trans (B.cast rfl e₂) := by
      intro y z w e₁ e₂ e₃ A G B hA
      subst e₁ e₂
      simpa using hA
    exact hcast e _ _ _ _ _ he
  have hone : ∀ n (s : K.Simplex n) t,
      (TriangulationB.segmentClass (r.comp p) hC c₀ hf (L n s 1 t)).cast rfl (hL n s 1 t).symm =
        ((γK (K.vertex (s.vertex 0))).cast rfl (s.toSingular_apply_vertex 0)).trans
          (Path.Homotopic.Quotient.mk ((TriangulationB.segmentPath (convex_stdSimplex ℝ _)
            (stdSimplex.vertex 0) t).map s.toSingular.continuous)) := fun n s t => by
    rw [hclass n s 1 t]
    exact Path.Homotopic.Quotient.refl_trans _
  refine ⟨fun n s => L n s 1, fun n s t => hL n s 1 t, hone, fun pick δ₀ hδ₀ hpick => ?_⟩
  choose m hm using fun n (s : K.Simplex n) =>
    T.exists_forall_isFlagFine_vertexSubdiv (r.comp p) pick hδ₀ hpick (L n s 1)
  refine ⟨(Finset.range K.numVertices).sup fun n => Finset.univ.sup (m n), fun N hN => ?_⟩
  have hfine : ∀ n (s : K.Simplex n), ∀ v ∈ (TriangulationB.vertexSubdiv N n).support,
      T.IsFlagFine (r.comp p) pick (L n s 1 ∘ v) := by
    intro n s v hv
    refine hm n s N ?_ v hv
    have hn : n < K.numVertices := lt_of_not_ge fun hle =>
      (K.isEmpty_simplex_of_numVertices_le hle).false s
    exact le_trans (le_trans (Finset.le_sup (Finset.mem_univ s))
      (Finset.le_sup (f := fun n => Finset.univ.sup (m n)) (Finset.mem_range.2 hn))) hN
  -- the chains of translated lifts
  have htrans : ∀ n (s : K.Simplex n) g (c : Chain (Splx n) (n + 1)),
      flagChain T γ (r.comp p) pick hC c₀ hf h n (TupleComplex.map (L n s g) (n + 1) c) =
        translate (flagChain T γ (r.comp p) pick hC c₀ hf h n
          (TupleComplex.map (L n s 1) (n + 1) c)) g := by
    intro n s g c
    refine flagChain_map_translate γ h hC (r.comp p) c₀ hf pick (L n s 1) (L n s g) g
      (fun t => (hL n s g t).trans (hL n s 1 t).symm) (fun t => ?_) c
    have key : ∀ {y y' z : M} (e₁ : y = z) (e₂ : y' = z) (e₃ : y' = y)
        (A : Path.Homotopic.Quotient x₀ y) (B : Path.Homotopic.Quotient x₀ y')
        (G : Path.Homotopic.Quotient x₀ x₀) (X : Path.Homotopic.Quotient x₀ z),
        A.cast rfl e₁.symm = G.trans X → B.cast rfl e₂.symm = X →
          A.cast rfl e₃ = G.trans B := by
      intro y y' z e₁ e₂ e₃ A B G X hA hB
      subst e₁ e₂
      simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hA hB ⊢
      rw [hA, hB]
    exact key (hL n s g t) (hL n s 1 t) _ _ _ _ _ (hclass n s g t) (hone n s t)
  refine ⟨fun n => Matrix.ext fun x q => ?_, fun q => ?_, hfine⟩
  · have hsupp : ∀ w ∈ (TupleComplex.map (L (n + 1) q 1) (n + 2)
        (TriangulationB.vertexSubdiv N (n + 1))).support, T.IsFlagFine (r.comp p) pick w := by
      intro w hw
      rw [TupleComplex.map, Finsupp.lmapDomain_apply] at hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
      exact hfine (n + 1) q v hv
    show (spineMatrix γ h n).mulVec (flagChain T γ (r.comp p) pick hC c₀ hf h (n + 1)
      (TupleComplex.map (L (n + 1) q 1) (n + 2) (TriangulationB.vertexSubdiv N (n + 1)))) x = _
    rw [spineMatrix_mulVec_flagChain T γ (r.comp p) pick hC c₀ hf h hloc _ hsupp, ← map_bdry,
      TriangulationB.bdry_vertexSubdiv, map_sum, map_sum, Finset.sum_apply, Matrix.mul_apply]
    simp only [TriangulationB.universalBoundary, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_smul, map_smul, Pi.smul_apply]
    have hmap : TupleComplex.map (L (n + 1) q 1) (n + 1)
        (TupleComplex.map (face n k) (n + 1) (TriangulationB.vertexSubdiv N n)) =
          TupleComplex.map (L n (q.face k) (K.edgeLoop γK (q.vertex 0) ((q.face k).vertex 0)))
            (n + 1) (TriangulationB.vertexSubdiv N n) := by
      have hk := hLface n q 1 k
      rw [mul_one] at hk
      rw [← hk, TupleComplex.map, TupleComplex.map, TupleComplex.map, Finsupp.lmapDomain_apply,
        Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
      rfl
    rw [hmap, htrans, translate, flagMatrix, Matrix.of_apply, ← mul_smul_comm,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · show ∑ x, TriangulationB.augmentation x₀ (flagChain T γ (r.comp p) pick hC c₀ hf h 0 _ x) = 1
    rw [sum_augmentation_flagChain, TriangulationB.vertexSubdiv_zero_right, map_single, bdry_single]
    simp [Subsingleton.elim _ (Fin.elim0 : Fin 0 → C)]

end TuraevViro.GluedTetrahedra

end
