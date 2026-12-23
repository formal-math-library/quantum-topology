/-
The lifted cells of the spine as chains of tuples of a convex covering set.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagSubdivisions

/-!
# The spine in a convex covering set

A lifted vertex of the spine is the lifted centre of its tetrahedron, a lifted edge runs through
the centre of its face and a lifted disc is cut into the triangles of the flags at its edge.  This
gives for every stage of subdivision a chain map to tuples of points, and at fine stages the
chains in the spine of the images of the cells are the cells.

* `TuraevViro.GluedTetrahedra.spineSubdiv`: the chain map.
* `TuraevViro.GluedTetrahedra.bdry_spineSubdiv`: it commutes with the boundaries.
* `TuraevViro.GluedTetrahedra.exists_forall_flagChain_spineSubdiv`: the chains give the cells back.
-/

noncomputable section

open Set Finsupp TupleComplex SingularSubdivision Equiv
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {E : Type*} [NormedAddCommGroup E]
  {C : Set E} (L : ∀ t, FundamentalGroup M x₀ → C(truncatedTetrahedron (T.ideal t), C))

/-- The flag across the face of a flag. -/
def crossFlag (z : T.LiftedFlag x₀) : T.LiftedFlag x₀ :=
  ((T.neighbourSide z.1 (z.2.1 3)).1, T.gluingPerm z.1 (z.2.1 3) * z.2.1,
    T.sideLoop γ z.1 (z.2.1 3) * z.2.2)

/-- Crossing twice leads back. -/
theorem crossFlag_crossFlag (z : T.LiftedFlag x₀) : crossFlag γ (crossFlag γ z) = z := by
  obtain ⟨t, π, g⟩ := z
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (t, π 3)
  have h1 : (T.side (f, b)).1 = t := by rw [hf]
  have h2 : (T.side (f, b)).2 = π 3 := by rw [hf]
  cases b
  · have h3 : T.perm f (π 3) = (T.side (f, true)).2 := by rw [← T.perm_apex f, h2]
    have hn : T.neighbourSide t (π 3) = T.side (f, true) := by
      rw [← h1, ← h2, T.neighbourSide_side_false]
    have hg : T.gluingPerm t (π 3) = T.perm f := by rw [← h1, ← h2, T.gluingPerm_side_false]
    have hl : T.sideLoop γ t (π 3) = T.crossingLoop γ f := by
      rw [← h1, ← h2, T.sideLoop_side_false]
    simp only [crossFlag, hn, hg, hl, Perm.mul_apply, h3, T.neighbourSide_side_true,
      T.gluingPerm_side_true, T.sideLoop_side_true, ← Perm.inv_def, inv_mul_cancel_left, h1]
  · have h3 : (T.perm f).symm (π 3) = (T.side (f, false)).2 := by
      rw [Equiv.symm_apply_eq, T.perm_apex f, h2]
    have hn : T.neighbourSide t (π 3) = T.side (f, false) := by
      rw [← h1, ← h2, T.neighbourSide_side_true]
    have hg : T.gluingPerm t (π 3) = (T.perm f).symm := by
      rw [← h1, ← h2, T.gluingPerm_side_true]
    have hl : T.sideLoop γ t (π 3) = (T.crossingLoop γ f)⁻¹ := by
      rw [← h1, ← h2, T.sideLoop_side_true]
    simp only [crossFlag, hn, hg, hl, Perm.mul_apply, h3, T.neighbourSide_side_false,
      T.gluingPerm_side_false, T.sideLoop_side_false, mul_inv_cancel_left, h1]
    simp [← Perm.inv_def]

variable (hglue : ∀ (f : T.Face) (g : FundamentalGroup M x₀)
  (a : truncatedTetrahedron (T.ideal (T.side (f, false)).1))
  (b : truncatedTetrahedron (T.ideal (T.side (f, true)).1)),
  (a : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
  (b : Fin 4 → ℝ) = (a : Fin 4 → ℝ) ∘ (T.perm f).symm →
    L _ (T.crossingLoop γ f * g) b = L _ g a)

include hglue in
/-- The lifts agree across every side. -/
theorem tetLift_neighbourSide (t : T.Tet) (a : Fin 4) (g : FundamentalGroup M x₀)
    (p : truncatedTetrahedron (T.ideal t))
    (q : truncatedTetrahedron (T.ideal (T.neighbourSide t a).1)) (hp : (p : Fin 4 → ℝ) a = 0)
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t a).symm) :
    L _ (T.sideLoop γ t a * g) q = L t g p := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = a := by simp [hf]
  cases i
  · revert q hq
    rw [T.gluingPerm_side_false, T.neighbourSide_side_false, T.sideLoop_side_false]
    intro q hq
    exact hglue f g p q hp hq
  · revert q hq
    rw [T.gluingPerm_side_true, T.neighbourSide_side_true, T.sideLoop_side_true]
    intro q hq
    have := hglue f ((T.crossingLoop γ f)⁻¹ * g) q p
      (by rw [hq]; simpa [T.perm_apex] using hp) (by funext b; simp [hq])
    rw [mul_inv_cancel_left] at this
    exact this.symm

variable [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
include hglue in
/-- Simplices in a face are the same on both sides. -/
theorem flagSubdiv_crossFlag (j n : ℕ) (z : T.LiftedFlag x₀) (k : Fin (n + 1) → Fin 3)
    (hk : ∀ i, k i ≠ 2) :
    T.flagSubdiv L j n (crossFlag γ z) k = T.flagSubdiv L j n z k := by
  simp only [flagSubdiv, TupleComplex.map, lmapDomain_apply]
  refine congrArg (mapDomain · _) (funext fun v => funext fun l => ?_)
  simp only [Function.comp_apply, ContinuousMap.comp_apply]
  refine tetLift_neighbourSide γ L hglue z.1 (z.2.1 3) z.2.2 _ _ ?_ (funext fun a => ?_)
  · rw [flagSimplex_apply]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    have := hk i
    revert this
    generalize k i = c
    intro hc
    fin_cases c <;> simp [nodeCoord] at hc ⊢
  · obtain ⟨b, rfl⟩ := (T.gluingPerm z.1 (z.2.1 3) * z.2.1).surjective a
    refine (flagSimplex_apply _ _ k _ b).trans ?_
    simp only [Function.comp_apply, Perm.mul_apply, Equiv.symm_apply_apply]
    exact (flagSimplex_apply _ _ k _ b).symm

/-- The two halves of the lifted edge through the face of a flag. -/
def faceChain (j : ℕ) (z : T.LiftedFlag x₀) : Chain C 2 :=
  T.flagSubdiv L j 1 z ![2, 1] - T.flagSubdiv L j 1 (crossFlag γ z) ![2, 1]

/-- The centre of a tetrahedron does not depend on the ordering. -/
theorem nodePoint_two (J : Fin 4 → Prop) (π π' : Perm (Fin 4)) :
    nodePoint J π' 2 = nodePoint J π 2 :=
  nodePoint_congr J fun b => by
    generalize π'.symm (π b) = c
    fin_cases b <;> fin_cases c <;> simp [nodeCoord]

/-- The centre of a face depends only on the opposite vertex. -/
theorem nodePoint_one (J : Fin 4 → Prop) {π π' : Perm (Fin 4)} (hπ : π' 3 = π 3) :
    nodePoint J π' 1 = nodePoint J π 1 :=
  nodePoint_congr J fun b => by
    have h : b = 3 ↔ π'.symm (π b) = 3 := by
      rw [Equiv.symm_apply_eq, hπ, π.injective.eq_iff]
    revert h
    generalize π'.symm (π b) = c
    intro h
    fin_cases b <;> fin_cases c <;> simp [nodeCoord] at h ⊢

omit [NormedSpace ℝ E] in
/-- The edge through a face sees only the side and the lift. -/
theorem faceChain_congr (j : ℕ) {t : T.Tet} {π π' : Perm (Fin 4)} (g : FundamentalGroup M x₀)
    (hπ : π' 3 = π 3) : faceChain γ L j (t, π', g) = faceChain γ L j (t, π, g) := by
  have hgen : ∀ (t : T.Tet) (g : FundamentalGroup M x₀) (π π' : Perm (Fin 4)), π' 3 = π 3 →
      T.flagSubdiv L j 1 (t, π', g) ![2, 1] = T.flagSubdiv L j 1 (t, π, g) ![2, 1] :=
    fun t g π π' e => T.flagSubdiv_congr L j 1 g fun i => by
      fin_cases i
      exacts [nodePoint_two _ π π', nodePoint_one _ e]
  simp only [faceChain, crossFlag, hπ, hgen t g π π' hπ]
  rw [hgen _ _ (T.gluingPerm t (π 3) * π) (T.gluingPerm t (π 3) * π')
    (by simp [Perm.mul_apply, hπ])]

/-- The flag at the side through which the cycle leaves a wedge, lifted along the labels. -/
def exitFlag (h : T.IsOrientedIdeal) (s : T.Wedge) (g : FundamentalGroup M x₀) :
    T.LiftedFlag x₀ :=
  (s.1, s.2.1 * swap 2 3, wedgeLabel γ h s * g)

/-- The flag at the side through which the cycle enters a wedge. -/
def enterFlag (h : T.IsOrientedIdeal) (s : T.Wedge) (g : FundamentalGroup M x₀) :
    T.LiftedFlag x₀ :=
  (s.1, s.2.1, wedgeLabel γ h s * g)

/-- Leaving a wedge is entering the next. -/
theorem crossFlag_exitFlag (h : T.IsOrientedIdeal) (s : T.Wedge) (g : FundamentalGroup M x₀) :
    crossFlag γ (exitFlag γ h s g) = enterFlag γ h (nextWedge h s) g := by
  simp only [crossFlag, exitFlag, enterFlag, wedgeLabel_nextWedge, mul_assoc,
    Perm.mul_apply, swap_apply_right]
  rfl

variable (h : T.IsOrientedIdeal)

/-- The chain of a lifted cell of the spine. -/
def cellSubdiv (j : ℕ) : ∀ n, T.SpineCell n → FundamentalGroup M x₀ → Chain C (n + 1)
  | 0, t, g => T.flagSubdiv L j 0 (t, 1, g) ![2]
  | 1, f, g => faceChain γ L j ((T.side (f, false)).1, swap 3 (T.side (f, false)).2, g)
  | 2, e, g => ∑ i ∈ Finset.range (edgeLength h e),
      (T.flagSubdiv L j 2 (exitFlag γ h ((nextWedge h)^[i] (repWedge e)) g) ![0, 2, 1] -
        T.flagSubdiv L j 2 (enterFlag γ h ((nextWedge h)^[i] (repWedge e)) g) ![0, 2, 1])
  | _ + 3, c, _ => c.elim

/-- **The chains of tuples of the chains of the spine.** -/
def spineSubdiv (j n : ℕ) : (T.SpineCell n → LoopRing x₀) →ₗ[ℤ] Chain C (n + 1) :=
  ∑ c, (Finsupp.linearCombination ℤ fun g => cellSubdiv γ L h j n c g) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap ∘ₗ LinearMap.proj c

omit [NormedSpace ℝ E] in
/-- The chain of a multiple of a lifted cell. -/
theorem spineSubdiv_single (j n : ℕ) (c : T.SpineCell n) (g : FundamentalGroup M x₀) (a : ℤ) :
    spineSubdiv γ L h j n (Pi.single c (MonoidAlgebra.single g a)) =
      a • cellSubdiv γ L h j n c g := by
  simp only [spineSubdiv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single c (fun q _ hq => by rw [Pi.single_eq_of_ne hq]; simp)
    (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]
  exact linearCombination_single ℤ a g

omit [NormedSpace ℝ E] in
/-- The chain of a step along a translated cycle. -/
theorem spineSubdiv_stepChain (j : ℕ) (s : T.Wedge) (g : FundamentalGroup M x₀) :
    spineSubdiv γ L h j 1 (translate (stepChain γ h s) g) =
      faceChain γ L j (exitFlag γ h s g) := by
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (s.1, s.2.1 2)
  have hsymm : T.side.symm (s.1, s.2.1 2) = (f, b) := by rw [← hf, Equiv.symm_apply_apply]
  have h1 : (T.side (f, b)).1 = s.1 := by rw [hf]
  have h2 : (T.side (f, b)).2 = s.2.1 2 := by rw [hf]
  have h3 : ((s.2.1 : Perm (Fin 4)) * swap (2 : Fin 4) 3) 3 = s.2.1 2 := by simp
  cases b
  · rw [stepChain, hsymm, if_neg Bool.false_ne_true, translate_spineEdge, spineEdge,
      spineSubdiv_single, one_smul]
    show faceChain γ L j ((T.side (f, false)).1, swap 3 (T.side (f, false)).2, _) = _
    rw [h1, h2]
    exact faceChain_congr γ L j _ (by rw [h3]; simp)
  · rw [stepChain, hsymm, if_pos rfl, translate_spineEdge, spineEdge, spineSubdiv_single]
    have hcc := crossFlag_exitFlag γ h s g
    have hn : (nextWedge h s).1 = (T.side (f, false)).1 := by
      show (T.neighbourSide s.1 (s.2.1 2)).1 = _
      rw [← h1, ← h2, T.neighbourSide_side_true]
    have h4 : (nextWedge h s).2.1 3 = (T.side (f, false)).2 := by
      have := nextWedge_three h s
      rw [← h1, ← h2, T.neighbourSide_side_true] at this
      exact congrArg Prod.snd this
    show (-1 : ℤ) • faceChain γ L j ((T.side (f, false)).1, swap 3 (T.side (f, false)).2, _) = _
    rw [← hn, faceChain_congr γ L j (π := (nextWedge h s).2.1) _ (by rw [h4]; simp),
      show ((nextWedge h s).1, (nextWedge h s).2.1, wedgeLabel γ h (nextWedge h s) * g) =
        crossFlag γ (exitFlag γ h s g) from hcc.symm, faceChain, faceChain, crossFlag_crossFlag]
    simp

omit [NormedSpace ℝ E] in
include hglue in
/-- **The chains commute with the boundaries.** -/
theorem bdry_spineSubdiv (j : ℕ) : ∀ (n : ℕ) (x : T.SpineCell (n + 1) → LoopRing x₀),
    bdry C (n + 1) (spineSubdiv γ L h j (n + 1) x) =
      spineSubdiv γ L h j n ((spineMatrix γ h n).mulVec x) := by
  intro n x
  suffices hcell : ∀ c (g : FundamentalGroup M x₀), bdry C (n + 1) (cellSubdiv γ L h j (n +
      1) c g) =
      spineSubdiv γ L h j n ((spineMatrix γ h n).mulVec
        (Pi.single c (MonoidAlgebra.single g 1))) by
    have hsum : x = ∑ c, ∑ g ∈ (x c).coeff.support, (x c).coeff g •
        (Pi.single c (MonoidAlgebra.single g 1) : T.SpineCell (n + 1) → LoopRing x₀) := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single q (fun c _ hc => Finset.sum_eq_zero fun g _ => by
          rw [Pi.single_eq_of_ne (Ne.symm hc), smul_zero])
        (fun h => absurd (Finset.mem_univ q) h)]
      simp only [Pi.single_eq_same, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact (MonoidAlgebra.sum_coeff_single (x q)).symm
    rw [hsum]
    simp only [map_sum, map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, spineSubdiv_single,
      one_smul, hcell]
  match n with
  | 0 =>
    intro f g
    have hedge := spineMatrix_mulVec_spineEdge γ h f g 1
    rw [one_smul] at hedge
    rw [show (Pi.single f (MonoidAlgebra.single g 1) : T.SpineCell 1 → LoopRing x₀) =
      spineEdge f g 1 from rfl, hedge, map_sub, spinePoint, spinePoint, spineSubdiv_single,
      spineSubdiv_single, one_smul, one_smul]
    show bdry C 1 (faceChain γ L j ((T.side (f, false)).1, swap 3 (T.side (f, false)).2, g)) =
      T.flagSubdiv L j 0 ((T.side (f, true)).1, 1, T.crossingLoop γ f * g) ![2] -
        T.flagSubdiv L j 0 ((T.side (f, false)).1, 1, g) ![2]
    set z : T.LiftedFlag x₀ := ((T.side (f, false)).1, swap 3 (T.side (f, false)).2, g)
    have hone : T.flagSubdiv L j 0 (crossFlag γ z) ![1] = T.flagSubdiv L j 0 z ![1] :=
      flagSubdiv_crossFlag γ L hglue j 0 z ![1] fun i => by fin_cases i; decide
    have hcentre : ∀ (t : T.Tet) (π : Perm (Fin 4)) (a : FundamentalGroup M x₀),
        T.flagSubdiv L j 0 (t, π, a) ![2] = T.flagSubdiv L j 0 (t, 1, a) ![2] := fun t π a =>
      T.flagSubdiv_congr L j 0 a fun i => by fin_cases i; exact nodePoint_two _ 1 π
    have e0 : (![2, 1] : Fin 2 → Fin 3) ∘ (0 : Fin 2).succAbove = ![1] := by decide
    have e1 : (![2, 1] : Fin 2 → Fin 3) ∘ (1 : Fin 2).succAbove = ![2] := by decide
    have hz : crossFlag γ z = ((T.side (f, true)).1, T.perm f * z.2.1, T.crossingLoop γ f * g) := by
      simp [z, crossFlag, T.neighbourSide_side_false, T.gluingPerm_side_false,
        T.sideLoop_side_false]
    rw [faceChain, map_sub, bdry_flagSubdiv, bdry_flagSubdiv, Fin.sum_univ_two, Fin.sum_univ_two,
      e0, e1, hone, hz, hcentre _ z.2.1, hcentre _ (T.perm f * z.2.1)]
    simp
    abel
  | 1 =>
    intro e g
    rw [spineMatrix_mulVec_single_disc, one_smul, arcChain, translate_sum, map_sum,
      Finset.sum_congr rfl fun i _ => spineSubdiv_stepChain γ L h j _ g]
    show bdry C 2 (∑ i ∈ Finset.range (edgeLength h e), _) = _
    rw [map_sum]
    set u : ℕ → T.Wedge := fun i => (nextWedge h)^[i] (repWedge e)
    have e0 : (![0, 2, 1] : Fin 3 → Fin 3) ∘ (0 : Fin 3).succAbove = ![2, 1] := by decide
    have e1 : (![0, 2, 1] : Fin 3 → Fin 3) ∘ (1 : Fin 3).succAbove = ![0, 1] := by decide
    have e2 : (![0, 2, 1] : Fin 3 → Fin 3) ∘ (2 : Fin 3).succAbove = ![0, 2] := by decide
    have hside : ∀ s, T.flagSubdiv L j 1 (exitFlag γ h s g) ![0, 2] =
        T.flagSubdiv L j 1 (enterFlag γ h s g) ![0, 2] := fun s => by
      refine T.flagSubdiv_congr L j 1 _ fun i => ?_
      fin_cases i
      · refine nodePoint_congr _ fun b => ?_
        rw [show ((s.2.1 : Perm (Fin 4)) * swap (2 : Fin 4) 3 : Perm (Fin 4)).symm (s.2.1 b) =
            swap (2 : Fin 4) 3 b by
          rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self]]
        fin_cases b <;> simp [nodeCoord, swap_apply_def]
      · exact nodePoint_two _ _ _
    have hnext : ∀ s, T.flagSubdiv L j 1 (enterFlag γ h (nextWedge h s) g) ![0, 1] =
        T.flagSubdiv L j 1 (exitFlag γ h s g) ![0, 1] := fun s => by
      rw [← crossFlag_exitFlag]
      exact flagSubdiv_crossFlag γ L hglue j 1 _ _ fun i => by fin_cases i <;> decide
    set A : ℕ → Chain C 2 := fun i => T.flagSubdiv L j 1 (enterFlag γ h (u i) g) ![2, 1]
    set B : ℕ → Chain C 2 := fun i => T.flagSubdiv L j 1 (enterFlag γ h (u i) g) ![0, 1]
    have hu : ∀ i, u (i + 1) = nextWedge h (u i) := fun i =>
      Function.iterate_succ_apply' (nextWedge h) i _
    have hterm : ∀ i, bdry C 2 (T.flagSubdiv L j 2 (exitFlag γ h (u i) g) ![0, 2, 1] -
        T.flagSubdiv L j 2 (enterFlag γ h (u i) g) ![0, 2, 1]) =
        faceChain γ L j (exitFlag γ h (u i) g) +
          ((A (i + 1) - B (i + 1)) - (A i - B i)) := fun i => by
      rw [map_sub, bdry_flagSubdiv, bdry_flagSubdiv, Fin.sum_univ_three, Fin.sum_univ_three,
        e0, e1, e2, hside, faceChain, crossFlag_exitFlag, ← hnext (u i)]
      simp only [A, B, hu i, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        neg_one_sq, one_smul, neg_one_smul]
      abel
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_range_sub fun i => A i - B i, add_eq_left, sub_eq_zero]
    have hloop : u (edgeLength h e) = u 0 := iterate_edgeLength h e
    simp only [A, B, hloop]
  | n + 2 => exact fun c => c.elim

/-- The chains of a lifted disc in the spine add up to it. -/
theorem sum_cellChain_disc (e : T.Edge) (g : FundamentalGroup M x₀) :
    ∑ i ∈ Finset.range (edgeLength h e),
      (cellChain γ h 2 (exitFlag γ h ((nextWedge h)^[i] (repWedge e)) g) ![0, 2, 1] -
        cellChain γ h 2 (enterFlag γ h ((nextWedge h)^[i] (repWedge e)) g) ![0, 2, 1]) =
      Pi.single (M := fun _ : T.SpineCell 2 => LoopRing x₀) e (MonoidAlgebra.single g 1) := by
  set u : ℕ → T.Wedge := fun i => (nextWedge h)^[i] (repWedge e) with hudef
  set m := edgeLength h e with hm
  -- the two flags of a wedge in the cycle
  have hkey : ∀ i < m, ∀ π : Perm (Fin 4), (π 0 = (u i).2.1 0 ∧ π 1 = (u i).2.1 1) →
      flagDisc γ h ((u i).1, π, wedgeLabel γ h (u i) * g) =
        Pi.single (M := fun _ : T.SpineCell 2 => LoopRing x₀) e (MonoidAlgebra.single g
          (if (T.side.symm ((u i).1, π 3)).2 then
            if (u i).2.1 2 = π 3 then (if i + 1 = m then -1 else 0)
            else (if i = 0 then 1 else 0)
          else 0)) := by
    intro i hi π hπ
    obtain ⟨a, b, c⟩ := flagWedge_spec (T := T) (u i).1 π
    have hor : u i = flagWedge (u i).1 π ∨ u i = Wedge.reverse T (flagWedge (u i).1 π) :=
      Wedge.eq_or_reverse a.symm (Or.inl ⟨(b.trans hπ.1).symm, (c.trans hπ.2).symm⟩)
    obtain ⟨he, hp, hw⟩ := place_eq h hi hor
    have hl : wedgeLabel γ h (flagWedge (u i).1 π) = wedgeLabel γ h (u i) := by
      rcases hor with e' | e'
      · rw [← e']
      · conv_rhs => rw [e', wedgeLabel_reverse]
    simp only [flagDisc, he, edgeLift, hl, inv_mul_cancel_left]
    congr 2
    simp only [flagCoeff, flagFace, he, hp, hw]
    rfl
  have hcell : ∀ z : T.LiftedFlag x₀, cellChain γ h 2 z ![0, 2, 1] = -flagDisc γ h z := fun z => by
    show tripleSign ![0, 2, 1] • flagDisc γ h z = _
    rw [show tripleSign ![0, 2, 1] = -1 by decide +kernel, neg_one_smul]
  set bx : ℕ → Bool := fun i => (T.side.symm ((u i).1, (u i).2.1 2)).2
  set bn : ℕ → Bool := fun i => (T.side.symm ((u i).1, (u i).2.1 3)).2
  have hterm : ∀ i ∈ Finset.range m,
      cellChain γ h 2 (exitFlag γ h (u i) g) ![0, 2, 1] -
        cellChain γ h 2 (enterFlag γ h (u i) g) ![0, 2, 1] =
      (Pi.single (M := fun _ : T.SpineCell 2 => LoopRing x₀) e (MonoidAlgebra.single g
        ((if i + 1 = m then (if bx i then 1 else 0) else 0) +
          (if i = 0 then (if bn i then 1 else 0) else 0)))) := by
    intro i hi
    rw [hcell, hcell, exitFlag, enterFlag,
      hkey i (Finset.mem_range.1 hi) _ ⟨by simp [Perm.mul_apply, swap_apply_def],
        by simp [Perm.mul_apply, swap_apply_def]⟩,
      hkey i (Finset.mem_range.1 hi) _ ⟨rfl, rfl⟩,
      show (((u i).2.1 : Perm (Fin 4)) * swap (2 : Fin 4) 3) 3 = (u i).2.1 2 by simp,
      if_pos (rfl : (u i).2.1 2 = (u i).2.1 2),
      if_neg ((u i).2.1.injective.ne (show (2 : Fin 4) ≠ 3 by decide)), sub_neg_eq_add,
      neg_add_eq_sub, ← Pi.single_sub, ← MonoidAlgebra.single_sub]
    congr 2
    simp only [bx, bn]
    split_ifs <;> simp
  obtain ⟨l, hl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := edgeLength_pos h e; omega⟩
  have hwrap : bn 0 = !bx l := by
    have hu : u 0 = nextWedge h (u l) := by
      rw [← Function.iterate_succ_apply' (nextWedge h) l, Nat.succ_eq_add_one, ← hl, hm,
        iterate_edgeLength]
      rfl
    obtain ⟨f, b, hf⟩ := T.exists_side_eq ((u l).1, (u l).2.1 2)
    have h3 := nextWedge_three h (u l)
    rw [← hu, show (u l).1 = (T.side (f, b)).1 by rw [hf],
      show (u l).2.1 2 = (T.side (f, b)).2 by rw [hf]] at h3
    have h1 : bx l = b := by simp only [bx, ← hf, Equiv.symm_apply_apply]
    cases b
    · rw [T.neighbourSide_side_false] at h3
      simp only [bn, h3, Equiv.symm_apply_apply, h1, Bool.not_false]
    · rw [T.neighbourSide_side_true] at h3
      simp only [bn, h3, Equiv.symm_apply_apply, h1, Bool.not_true]
  rw [Finset.sum_congr rfl hterm]
  refine (map_sum (AddMonoidHom.single (fun _ : T.SpineCell 2 => LoopRing x₀) e) _ _).symm.trans
    (congrArg (Pi.single e) ?_)
  refine (map_sum (MonoidAlgebra.singleAddHom g) _ _).symm.trans (congrArg (MonoidAlgebra.single g)
      ?_)
  rw [Finset.sum_add_distrib, Finset.sum_eq_single l, if_pos hl.symm, Finset.sum_eq_single 0,
    if_pos rfl, hwrap]
  · cases bx l <;> simp
  · exact fun i _ hi => if_neg hi
  · simp [hl]
  · exact fun i _ hi => if_neg (by omega)
  · simp [hl]

variable {f : C(C, M)} {pick : M → Fin 3} (hC : Convex ℝ C) (c₀ : C) (hf : f c₀ = x₀)
  (hL : ∀ t g x, T.tetMap t x = f (L t g x))
  (hlabel : ∀ t g x, T.chartLabel γ
    (TriangulationB.segmentClass f hC c₀ hf (L t g x)) t x (hL t g x) = g)

include hlabel in
/-- **At fine stages the chains give the cells back.** -/
theorem exists_forall_flagChain_spineSubdiv {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpick : ∀ y, δ₀ ≤ T.cellWeight y (pick y)) (n : ℕ) (c : T.SpineCell n)
    (g : FundamentalGroup M x₀) :
    ∃ j₀, ∀ j ≥ j₀, (∀ w ∈ (cellSubdiv γ L h j n c g).support, T.IsFlagFine f pick w) ∧
      flagChain T γ f pick hC c₀ hf h n (cellSubdiv γ L h j n c g) =
        Pi.single c (MonoidAlgebra.single g 1) := by
  choose j₀ hj₀ using fun (n : ℕ) (z : T.LiftedFlag x₀) (k : Fin (n + 1) → Fin 3) =>
    exists_forall_flagChain_flagSubdiv γ L hC c₀ hf h hL hlabel hδ₀ hpick n z k
  match n with
  | 0 =>
    refine ⟨j₀ 0 (c, 1, g) ![2], fun j hj => ⟨(hj₀ 0 _ _ j hj).1, ?_⟩⟩
    exact (hj₀ 0 _ _ j hj).2
  | 1 =>
    set z : T.LiftedFlag x₀ := ((T.side (c, false)).1, swap 3 (T.side (c, false)).2, g) with hz
    refine ⟨max (j₀ 1 z ![2, 1]) (j₀ 1 (crossFlag γ z) ![2, 1]), fun j hj => ?_⟩
    obtain ⟨hf1, he1⟩ := hj₀ 1 z ![2, 1] j ((le_max_left _ _).trans hj)
    obtain ⟨hf2, he2⟩ := hj₀ 1 (crossFlag γ z) ![2, 1] j ((le_max_right _ _).trans hj)
    refine ⟨fun w hw => (Finset.mem_union.1 (support_sub hw)).elim (hf1 w) (hf2 w), ?_⟩
    show flagChain T γ f pick hC c₀ hf h 1 (faceChain γ L j z) = _
    rw [faceChain, map_sub, he1, he2]
    show -faceToTet γ z - -faceToTet γ (crossFlag γ z) = _
    simp [hz, faceToTet, flagFace, crossFlag, T.neighbourSide_side_false,
      T.gluingPerm_side_false, T.sideLoop_side_false, Perm.mul_apply, T.perm_apex, spineEdge]
  | 2 =>
    set u : ℕ → T.Wedge := fun i => (nextWedge h)^[i] (repWedge c)
    refine ⟨(Finset.range (edgeLength h c)).sup fun i =>
      max (j₀ 2 (exitFlag γ h (u i) g) ![0, 2, 1]) (j₀ 2 (enterFlag γ h (u i) g) ![0, 2, 1]),
      fun j hj => ?_⟩
    have hi : ∀ i ∈ Finset.range (edgeLength h c), _ := fun i hi =>
      max_le_iff.1 ((Finset.le_sup (f := fun i => max (j₀ 2 (exitFlag γ h (u i) g) ![0, 2, 1])
        (j₀ 2 (enterFlag γ h (u i) g) ![0, 2, 1])) hi).trans hj)
    refine ⟨fun w hw => ?_, ?_⟩
    · obtain ⟨i, hir, hwi⟩ := Finset.mem_biUnion.1 (support_finsetSum hw)
      exact (Finset.mem_union.1 (support_sub hwi)).elim ((hj₀ 2 _ _ j (hi i hir).1).1 w)
        ((hj₀ 2 _ _ j (hi i hir).2).1 w)
    · show flagChain T γ f pick hC c₀ hf h 2 (∑ i ∈ _, _) = _
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i hir => ?_).trans (sum_cellChain_disc γ h c g)
      rw [map_sub, (hj₀ 2 _ _ j (hi i hir).1).2, (hj₀ 2 _ _ j (hi i hir).2).2]
  | n + 3 => exact c.elim

end TuraevViro.GluedTetrahedra

end
