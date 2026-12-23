/-
Subdivided lifted simplices of the spine.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagLabels
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TetLifts
import Canon.Lemmas.Triangulation.UniversalChains.SubdividedLabels

/-!
# The simplices of flags

A tuple of dimensions in a flag gives a simplex in the tetrahedron with vertices at the centres of
the cells, and with a lift of the tetrahedron a chain of tuples of a convex covering set for every
stage of subdivision.  The chain in the spine of a fine stage is the chain of the flag.

* `TuraevViro.GluedTetrahedra.flagSubdiv`: the subdivided simplex of a flag.
* `TuraevViro.GluedTetrahedra.exists_forall_flagChain_flagSubdiv`: its chain in the spine.
* `TuraevViro.GluedTetrahedra.exists_pick`: a dimension of substantial weight at every point.
-/

noncomputable section

open Set Finsupp TupleComplex SingularSubdivision Equiv
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

/-- The centres of the cells of the standard flag. -/
def nodeCoord : Fin 3 → Fin 4 → ℝ :=
  ![![1 / 2, 1 / 2, 0, 0], ![1 / 3, 1 / 3, 1 / 3, 0], ![1 / 4, 1 / 4, 1 / 4, 1 / 4]]

/-- The centre of a cell of a flag in a tetrahedron. -/
def nodePoint (J : Fin 4 → Prop) (π : Perm (Fin 4)) (k : Fin 3) : truncatedTetrahedron J :=
  ⟨fun a => nodeCoord k (π.symm a), ⟨fun a => by
      show 0 ≤ nodeCoord k (π.symm a)
      generalize π.symm a = b
      fin_cases k <;> fin_cases b <;> simp [nodeCoord],
    (Equiv.sum_comp π.symm (nodeCoord k)).trans (by
      fin_cases k <;> simp [nodeCoord, Fin.sum_univ_four] <;> norm_num)⟩,
    fun a _ => by
      show nodeCoord k (π.symm a) ≤ 2 / 3
      generalize π.symm a = b
      fin_cases k <;> fin_cases b <;> simp [nodeCoord] <;> norm_num⟩

/-- Orderings with the same sets at the cuts of a dimension have the same centre there. -/
theorem nodePoint_congr (J : Fin 4 → Prop) {π π' : Perm (Fin 4)} {k : Fin 3}
    (h : ∀ b, nodeCoord k b = nodeCoord k (π'.symm (π b))) :
    nodePoint J π' k = nodePoint J π k :=
  Subtype.ext (funext fun a => by
    show nodeCoord k (π'.symm a) = nodeCoord k (π.symm a)
    rw [h (π.symm a), π.apply_symm_apply])

/-- The simplex spanned by centres of cells of a flag. -/
def flagSimplex (J : Fin 4 → Prop) (π : Perm (Fin 4)) {n : ℕ} (k : Fin (n + 1) → Fin 3) :
    C(Splx n, truncatedTetrahedron J) :=
  (convex_truncatedTetrahedron J).affineTuple fun i => nodePoint J π (k i)

/-- The coordinates of a point of the simplex of a flag. -/
theorem flagSimplex_apply (J : Fin 4 → Prop) (π : Perm (Fin 4)) {n : ℕ} (k : Fin (n + 1) → Fin 3)
    (x : Splx n) (a : Fin 4) :
    (flagSimplex J π k x : Fin 4 → ℝ) (π a) = ∑ i, x i * nodeCoord (k i) a := by
  simp [flagSimplex, Convex.affineTuple, nodePoint]

/-- The simplex of a flag is sorted by the flag. -/
theorem isSorted_flagSimplex (J : Fin 4 → Prop) (π : Perm (Fin 4)) {n : ℕ}
    (k : Fin (n + 1) → Fin 3) (x : Splx n) : IsSorted π (flagSimplex J π k x).1 := by
  intro l
  rw [flagSimplex_apply, flagSimplex_apply]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (x.2.1 i)
  generalize k i = c
  fin_cases c <;> fin_cases l <;> simp [nodeCoord]

/-- Only the cells of the vertices of the simplex have weight at its points. -/
theorem exists_of_sortedWeight_flagSimplex (J : Fin 4 → Prop) (π : Perm (Fin 4)) {n : ℕ}
    (k : Fin (n + 1) → Fin 3) (x : Splx n) {j : Fin 3}
    (hj : sortedWeight π (flagSimplex J π k x).1 j ≠ 0) : ∃ i, k i = j ∧ x i ≠ 0 := by
  by_contra hne
  push Not at hne
  refine hj ?_
  have h : ∀ a b : Fin 4, (∀ c, c ≠ j → nodeCoord c a = nodeCoord c b) →
      (flagSimplex J π k x : Fin 4 → ℝ) (π a) = (flagSimplex J π k x : Fin 4 → ℝ) (π b) := by
    intro a b hab
    rw [flagSimplex_apply, flagSimplex_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : k i = j
    · rw [hne i hi, zero_mul, zero_mul]
    · rw [hab _ hi]
  fin_cases j
  · exact sub_eq_zero.2 (h 1 2 fun c hc => by fin_cases c <;> simp [nodeCoord] at hc ⊢)
  · exact sub_eq_zero.2 (h 2 3 fun c hc => by fin_cases c <;> simp [nodeCoord] at hc ⊢)
  · show (flagSimplex J π k x : Fin 4 → ℝ) (π 3) = 0
    rw [flagSimplex_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : k i = 2
    · rw [hne i hi, zero_mul]
    · revert hi
      generalize k i = c
      intro hi
      fin_cases c <;> simp [nodeCoord] at hi ⊢

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {x₀ : M}

/-- At every point some cell has weight at least one in twenty seven. -/
theorem exists_pick (hI : ∀ t a, T.ideal t a) :
    ∃ pick : M → Fin 3, ∀ y, (1 / 27 : ℝ) ≤ T.cellWeight y (pick y) := by
  choose pick hpick using fun y => Finset.exists_max_image Finset.univ (T.cellWeight y)
    Finset.univ_nonempty
  refine ⟨pick, fun y => ?_⟩
  obtain ⟨t, p, rfl⟩ := T.exists_tetMap y
  obtain ⟨π, hπ⟩ := exists_isSorted p.1
  have hle : ∀ j, sortedWeight π p.1 j ≤
      T.cellWeight (T.tetMap t p) (pick (T.tetMap t p)) := fun j => by
    rw [← cellWeight_tetMap t p hπ]
    exact (hpick _).2 j (Finset.mem_univ j)
  have hsum : p.1 (π 0) + p.1 (π 1) + p.1 (π 2) + p.1 (π 3) = 1 :=
    (Fin.sum_univ_four fun a => p.1 (π a)).symm.trans ((Equiv.sum_comp π p.1).trans p.2.1.2)
  have h0 := p.2.2 (π 0) (hI t _)
  have h1 := hle 0
  have h2 := hle 1
  have h3 := hle 2
  have h4 : p.1 (π 2) ≤ p.1 (π 1) := hπ 1
  have h5 : p.1 (π 3) ≤ p.1 (π 2) := hπ 2
  simp [sortedWeight] at h1 h2 h3
  linarith

variable (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {C : Set E}
  (L : ∀ t, FundamentalGroup M x₀ → C(truncatedTetrahedron (T.ideal t), C))

/-- **The subdivided lifted simplex of a tuple of dimensions in a flag.** -/
def flagSubdiv (j n : ℕ) (z : T.LiftedFlag x₀) (k : Fin (n + 1) → Fin 3) : Chain C (n + 1) :=
  TupleComplex.map ((L z.1 z.2.2).comp (flagSimplex (T.ideal z.1) z.2.1 k)) (n + 1)
    (TriangulationB.vertexSubdiv j n)

omit [NormedSpace ℝ E] in
/-- Only the lifted centres matter. -/
theorem flagSubdiv_congr (j n : ℕ) {t : T.Tet} {π π' : Perm (Fin 4)} (g : FundamentalGroup M x₀)
    {k : Fin (n + 1) → Fin 3}
    (h : ∀ i, nodePoint (T.ideal t) π' (k i) = nodePoint (T.ideal t) π (k i)) :
    T.flagSubdiv L j n (t, π', g) k = T.flagSubdiv L j n (t, π, g) k := by
  simp only [flagSubdiv, flagSimplex, h]

omit [NormedSpace ℝ E] in
/-- The boundary of a subdivided simplex of a flag. -/
theorem bdry_flagSubdiv (j n : ℕ) (z : T.LiftedFlag x₀) (k : Fin (n + 2) → Fin 3) :
    bdry C (n + 1) (T.flagSubdiv L j (n + 1) z k) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • T.flagSubdiv L j n z (k ∘ i.succAbove) := by
  rw [flagSubdiv, ← map_bdry, TriangulationB.bdry_vertexSubdiv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, flagSubdiv]
  congr 1
  simp only [TupleComplex.map, lmapDomain_apply]
  rw [← mapDomain_comp]
  refine congrArg (mapDomain · _) (funext fun v => funext fun l => ?_)
  simp only [Function.comp_apply, ContinuousMap.comp_apply]
  refine congrArg (L z.1 z.2.2) (Subtype.ext (funext fun a => ?_))
  obtain ⟨a, rfl⟩ := z.2.1.surjective a
  rw [flagSimplex_apply, flagSimplex_apply, Fin.sum_univ_succAbove _ i]
  have hz : ∀ (x : Splx n), (face n i x : Fin (n + 2) → ℝ) i = 0 ∧
      ∀ m, (face n i x : Fin (n + 2) → ℝ) (i.succAbove m) = x m := fun x => by
    change (stdSimplex.map i.succAbove x : Fin (n + 2) → ℝ) i = 0 ∧
      ∀ m, (stdSimplex.map i.succAbove x : Fin (n + 2) → ℝ) (i.succAbove m) = x m
    rw [stdSimplex.map_coe]
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne, Finset.filter_eq']
  rw [(hz _).1, zero_mul, zero_add]
  simp only [(hz _).2, Function.comp_apply]

variable {T} {f : C(C, M)} {pick : M → Fin 3} (hC : Convex ℝ C) (c₀ : C) (hf : f c₀ = x₀)
  (h : T.IsOrientedIdeal)
  (hL : ∀ t g x, T.tetMap t x = f (L t g x))
  (hlabel : ∀ t g x, T.chartLabel γ
    (TriangulationB.segmentClass f hC c₀ hf (L t g x)) t x (hL t g x) = g)

/-- A labelling that respects the faces gives on a subdivided simplex the chain of the flag. -/
theorem linearCombination_cellChain_vertexSubdiv :
    ∀ (n : ℕ) (z : T.LiftedFlag x₀) {k : Fin (n + 1) → Fin 3} {K : Splx n → Fin 3},
      RespectsFaces k K → ∀ j,
        linearCombination ℤ (fun v => cellChain γ h n z (K ∘ v))
          (TriangulationB.vertexSubdiv j n) = cellChain γ h n z k
  | 0, z, k, K, hK, j => by
    rw [TriangulationB.vertexSubdiv_zero_right, linearCombination_single, one_smul]
    exact congrArg (cellChain γ h 0 z) (funext fun i => hK.apply_vertex i)
  | 1, z, k, K, hK, j => by
    refine linearCombination_vertexSubdiv_one (flagEdge γ h z) (fun a => ?_)
      (fun a b => ?_) hK j
    · fin_cases a <;> simp [flagEdge]
    · fin_cases a <;> fin_cases b <;> simp [flagEdge]
  | 2, z, k, K, hK, j => by
    let u : Fin 3 → Fin 3 → ℤ := fun a b =>
      if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
    let U : Fin 3 → Fin 3 → T.SpineCell 2 → LoopRing x₀ := fun a b =>
      u a b • flagDisc γ h z
    refine linearCombination_vertexSubdiv_two U (fun a => ?_) (fun a b => ?_)
      (fun a => tripleSign a • flagDisc γ h z) (fun a => ?_) hK j
    · simp only [U, show u a a = 0 by revert a; decide, zero_smul]
    · simp only [U, show u b a = -u a b by revert a b; decide, neg_smul]
    · simp only [U, ← sub_smul, ← add_smul]
      rw [show tripleSign a = u (a 1) (a 2) - u (a 0) (a 2) + u (a 0) (a 1) by
        revert a
        decide +kernel]
  | n + 3, z, k, K, hK, j => by
    simp [cellChain, linearCombination_apply]

include hlabel in
/-- **The chain in the spine of a fine stage is the chain of the flag.** -/
theorem exists_forall_flagChain_flagSubdiv {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpick : ∀ y, δ₀ ≤ T.cellWeight y (pick y)) (n : ℕ) (z : T.LiftedFlag x₀)
    (k : Fin (n + 1) → Fin 3) :
    ∃ j₀, ∀ j ≥ j₀, (∀ w ∈ (T.flagSubdiv L j n z k).support, T.IsFlagFine f pick w) ∧
      flagChain T γ f pick hC c₀ hf h n (T.flagSubdiv L j n z k) = cellChain γ h n z k := by
  obtain ⟨t, π, g⟩ := z
  set φ := (L t g).comp (flagSimplex (T.ideal t) π k)
  obtain ⟨j₀, hj₀⟩ := T.exists_forall_isFlagFine_vertexSubdiv f pick hδ₀ hpick φ
  refine ⟨j₀, fun j hj => ⟨fun w hw => ?_, ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    exact hj₀ j hj v hv
  have hj₀' := hj₀ j hj
  set K : Splx n → Fin 3 := fun x => pick (f (φ x))
  have hw : ∀ x, T.cellWeight (f (φ x)) = sortedWeight π (flagSimplex (T.ideal t) π k x).1 :=
    fun x => by
      rw [show f (φ x) = T.tetMap t (flagSimplex (T.ideal t) π k x) from (hL t g _).symm,
        cellWeight_tetMap t _ (isSorted_flagSimplex _ π k x)]
  have hK : RespectsFaces k K := fun x => by
    obtain ⟨i, hi, hne⟩ := exists_of_sortedWeight_flagSimplex (T.ideal t) π k x (j := K x)
      (hw x ▸ ne_of_gt (lt_of_lt_of_le hδ₀ (hpick _)))
    exact ⟨i, hi.symm, hne⟩
  have hsum : flagChain T γ f pick hC c₀ hf h n (T.flagSubdiv L j n (t, π, g) k) =
      linearCombination (M := T.SpineCell n → LoopRing x₀) ℤ (fun v =>
          cellChain γ h n (t, π, g) (K ∘ v))
        (TriangulationB.vertexSubdiv j n) := by
    rw [flagSubdiv, TupleComplex.map, lmapDomain_apply, flagChain, linearCombination_mapDomain]
    simp only [linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v hv => congrArg _ ?_
    have hfine : T.IsFlagFine f pick (⇑φ ∘ v) := hj₀' v hv
    refine (cellChain_eq_of_sameCells γ h
      (J := Finset.univ.image fun i => K (v i)) ?_ n _ fun i =>
        Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩).symm
    have hJ : ∀ m ∈ Finset.univ.image (fun i => K (v i)), T.cellWeight (f (φ (v 0))) m ≠ 0 := by
      intro m hm
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      exact (hfine (φ (v i)) (φ (v 0)) (subset_convexHull ℝ _ ⟨i, rfl⟩)
        (subset_convexHull ℝ _ ⟨0, rfl⟩)).ne'
    have := sameCells_flagAt γ (TriangulationB.segmentClass f hC c₀ hf (φ (v 0))) _ hJ t
      (flagSimplex (T.ideal t) π k (v 0)) (isSorted_flagSimplex _ π k _) (hL t g _)
    rw [show T.chartLabel γ (TriangulationB.segmentClass f hC c₀ hf (φ (v 0))) t _ (hL t g _) = g
      from hlabel t g _] at this
    exact this
  rw [hsum]
  exact linearCombination_cellChain_vertexSubdiv γ h n (t, π, g) hK j

end TuraevViro.GluedTetrahedra

end
