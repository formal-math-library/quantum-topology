/-
The lifted flags at a point of the universal covering.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagCells
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.LocallyFinite

/-!
# Flags at a point

An ordering of the vertices of a tetrahedron sorts a point if the coordinates decrease along it.
The differences of consecutive coordinates are the weights of the cells of dimensions one, two and
three; they are continuous functions on the glued space.  The sorting flags over a point of the
universal covering have in common the cells of all dimensions of non-zero weight.

* `TuraevViro.GluedTetrahedra.cellWeight`: the weights as functions on the space.
* `TuraevViro.GluedTetrahedra.sameCells_flagAt`: the flags at a point have common cells.
-/

noncomputable section

open Equiv Set
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

/-- The coordinates decrease along the ordering. -/
def IsSorted (π : Perm (Fin 4)) (p : Fin 4 → ℝ) : Prop :=
  ∀ k : Fin 3, p (π k.succ) ≤ p (π k.castSucc)

/-- The coordinates decrease along a sorting ordering. -/
theorem IsSorted.antitone {π : Perm (Fin 4)} {p : Fin 4 → ℝ} (hπ : IsSorted π p) :
    Antitone fun i => p (π i) :=
  Fin.antitone_iff_succ_le.2 hπ

/-- An ordering that sorts exists. -/
theorem exists_isSorted (p : Fin 4 → ℝ) : ∃ π, IsSorted π p :=
  ⟨Tuple.sort fun i => -p i, fun k => neg_le_neg_iff.1
    (Tuple.monotone_sort (fun i => -p i) (Fin.castSucc_lt_succ (i := k)).le)⟩

/-- The weights of the cells of a sorted point. -/
def sortedWeight (π : Perm (Fin 4)) (p : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![p (π 1) - p (π 2), p (π 2) - p (π 3), p (π 3)]

/-- The number of inversions of an ordering. -/
def inversions (σ : Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter fun ij : Fin 4 × Fin 4 => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1).card

/-- An ordering other than the identity has a descent, and exchanging there has fewer
inversions. -/
theorem eq_one_or_exists_descent : ∀ σ : Perm (Fin 4), σ = 1 ∨ ∃ a : Fin 3,
    σ a.succ < σ a.castSucc ∧ inversions (σ * swap a.castSucc a.succ) < inversions σ := by
  decide +kernel

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))

/-- **Sorting orderings of one point have equal values and common cells.** -/
theorem sameCells_of_isSorted (t : T.Tet) (g : FundamentalGroup M x₀) {p : Fin 4 → ℝ}
    (J : Finset (Fin 3)) {π : Perm (Fin 4)} (hπ : IsSorted π p)
    (hJ : ∀ j ∈ J, sortedWeight π p j ≠ 0) :
    ∀ (n : ℕ) (σ : Perm (Fin 4)), inversions σ = n → IsSorted (π * σ) p →
      (∀ i, p ((π * σ) i) = p (π i)) ∧ SameCells γ J (t, π, g) (t, π * σ, g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hn hs
    rcases eq_one_or_exists_descent σ with rfl | ⟨a, hlt, hinv⟩
    · rw [mul_one]
      exact ⟨fun _ => rfl, Relation.EqvGen.refl _⟩
    set τ := swap a.castSucc a.succ with hτ
    have heq : p ((π * σ) a.castSucc) = p ((π * σ) a.succ) := by
      refine le_antisymm ?_ (hs a)
      exact hπ.antitone hlt.le
    have hval : ∀ i, p ((π * (σ * τ)) i) = p ((π * σ) i) := by
      intro i
      rw [← mul_assoc, Perm.mul_apply, hτ, swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, ← heq]
      · rw [h2, heq]
      · rfl
    have hs' : IsSorted (π * (σ * τ)) p := fun k => by
      simpa only [hval] using hs k
    obtain ⟨hv, hc⟩ := ih _ (hn ▸ hinv) (σ * τ) rfl hs'
    have hv' : ∀ i, p ((π * σ) i) = p (π i) := fun i => by rw [← hval i, hv i]
    refine ⟨hv', hc.trans _ _ _ (Relation.EqvGen.rel _ _ ?_)⟩
    have hback : π * σ = π * (σ * τ) * τ := by
      rw [hτ, mul_assoc, mul_assoc σ, swap_mul_self, mul_one]
    have hz : ∀ j : Fin 3, j ∈ J → sortedWeight π p j ≠ 0 := hJ
    rw [hv' a.castSucc, hv' a.succ] at heq
    fin_cases a
    · exact Or.inl (by rw [hback]; rfl)
    · refine Or.inr (Or.inl ⟨fun hj => hz 0 hj ?_, by rw [hback]; rfl⟩)
      simpa [sortedWeight, sub_eq_zero] using heq
    · refine Or.inr (Or.inr (Or.inl ⟨fun hj => hz 1 hj ?_, by rw [hback]; rfl⟩))
      simpa [sortedWeight, sub_eq_zero] using heq

/-- Sorting orderings of one point give equal weights. -/
theorem sortedWeight_eq {π π' : Perm (Fin 4)} {p : Fin 4 → ℝ} (hπ : IsSorted π p)
    (hπ' : IsSorted π' p) : sortedWeight π' p = sortedWeight π p := by
  have h : ∀ (n : ℕ) (σ : Perm (Fin 4)), inversions σ = n → IsSorted (π * σ) p →
      ∀ i, p ((π * σ) i) = p (π i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hs i
      rcases eq_one_or_exists_descent σ with rfl | ⟨a, hlt, hinv⟩
      · rw [mul_one]
      have heq : p ((π * σ) a.castSucc) = p ((π * σ) a.succ) :=
        le_antisymm (hπ.antitone hlt.le) (hs a)
      have hval : ∀ k, p ((π * (σ * swap a.castSucc a.succ)) k) = p ((π * σ) k) := by
        intro k
        rw [← mul_assoc, Perm.mul_apply, swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, ← heq]
        · rw [h2, heq]
        · rfl
      rw [← hval i]
      exact ih _ (hn ▸ hinv) _ rfl (fun k => by simpa only [hval] using hs k) i
  have key := h _ (π⁻¹ * π') rfl (by rwa [mul_inv_cancel_left])
  simp only [mul_inv_cancel_left] at key
  simp [sortedWeight, key]

/-- A point of a side is sorted by an ordering with the opposite vertex last. -/
theorem exists_isSorted_last {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) {a : Fin 4} (ha : p a = 0) :
    ∃ π, IsSorted π p ∧ π 3 = a := by
  obtain ⟨π, hπ⟩ := exists_isSorted p
  refine ⟨π * swap (π.symm a) 3, fun k => ?_, by simp⟩
  have h3 : p (π 3) = 0 :=
    le_antisymm ((hπ.antitone (Fin.le_last (π.symm a))).trans (by simp [ha])) (hp _)
  have hv : ∀ i, p ((π * swap (π.symm a) 3) i) = p (π i) := by
    intro i
    rw [Perm.mul_apply, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h3, π.apply_symm_apply, ha]
    · rw [h2, h3, π.apply_symm_apply, ha]
    · rfl
  simpa only [hv] using hπ k

/-- The weight functions on the glued space before the homeomorphism. -/
theorem sortedWeight_glueStep {a b : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (hab : GlueStep T.side T.perm T.ideal a b) {π π' : Perm (Fin 4)}
    (hπ : IsSorted π a.2.1) (hπ' : IsSorted π' b.2.1) :
    sortedWeight π' b.2.1 = sortedWeight π a.2.1 := by
  obtain ⟨f, h1, h2, h3, h4⟩ := hab
  obtain ⟨τ, hτ, -⟩ := exists_isSorted_last a.2.2.1.1 h2
  have hb : IsSorted (T.perm f * τ) b.2.1 := fun k => by
    simpa [h4, Perm.mul_apply] using hτ k
  rw [sortedWeight_eq hb hπ', sortedWeight_eq hπ hτ |>.symm]
  simp [sortedWeight, h4, Perm.mul_apply]

/-- **The weights of the cells** as functions on the space. -/
def cellWeight (T : GluedTetrahedra M) (y : M) : Fin 3 → ℝ :=
  Quot.lift (fun a : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
      sortedWeight (exists_isSorted a.2.1).choose a.2.1)
    (fun a b hab => (sortedWeight_glueStep hab (exists_isSorted a.2.1).choose_spec
      (exists_isSorted b.2.1).choose_spec).symm) (T.homeo.symm y)

/-- The weights at a sorted point. -/
theorem cellWeight_tetMap (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) {π : Perm (Fin 4)}
    (hπ : IsSorted π p.1) : T.cellWeight (T.tetMap t p) = sortedWeight π p.1 := by
  have h : T.homeo.symm (T.tetMap t p) = Quot.mk _ ⟨t, p⟩ := T.homeo.symm_apply_apply _
  rw [cellWeight, h]
  exact sortedWeight_eq hπ (exists_isSorted p.1).choose_spec

/-- The weights are not negative. -/
theorem cellWeight_nonneg (y : M) (j : Fin 3) : 0 ≤ T.cellWeight y j := by
  obtain ⟨t, p, rfl⟩ := T.exists_tetMap y
  obtain ⟨π, hπ⟩ := exists_isSorted p.1
  rw [cellWeight_tetMap t p hπ]
  have h1 := hπ 1
  have h2 := hπ 2
  fin_cases j <;> simp [sortedWeight] at h1 h2 ⊢
  exacts [h1, h2, p.2.1.1 _]

/-- The weights are continuous. -/
theorem continuous_cellWeight : Continuous T.cellWeight := by
  refine (continuous_quot_lift _ (continuous_sigma fun t => ?_)).comp T.homeo.symm.continuous
  let F : Perm (Fin 4) → Set (truncatedTetrahedron (T.ideal t)) := fun π => {p | IsSorted π p.1}
  refine (locallyFinite_of_finite F).continuous ?_ (fun π => ?_) fun π => ?_
  · exact eq_univ_of_forall fun p => mem_iUnion.2 (exists_isSorted p.1)
  · simp only [F, IsSorted, ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le ((continuous_apply _).comp continuous_subtype_val)
      ((continuous_apply _).comp continuous_subtype_val)
  · refine ContinuousOn.congr (f := fun p => sortedWeight π p.1) ?_ fun p hp =>
      sortedWeight_eq hp (exists_isSorted p.1).choose_spec
    refine (continuous_pi fun j => ?_).continuousOn
    have hc : ∀ i, Continuous fun p : truncatedTetrahedron (T.ideal t) => p.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    fin_cases j
    exacts [(hc _).sub (hc _), (hc _).sub (hc _), hc _]

/-- A lifted flag over a class of paths to a point. -/
def flagAt {y : M} (c : Path.Homotopic.Quotient x₀ y) : T.LiftedFlag x₀ :=
  let hy := T.exists_tetMap y
  (hy.choose, (exists_isSorted hy.choose_spec.choose.1).choose,
    T.chartLabel γ c hy.choose hy.choose_spec.choose hy.choose_spec.choose_spec)

/-- **The flags at a point of the universal covering have common cells**: any sorting flag in any
chart has the cells of non-zero weight of the chosen one. -/
theorem sameCells_flagAt {y : M} (c : Path.Homotopic.Quotient x₀ y) (J : Finset (Fin 3))
    (hJ : ∀ j ∈ J, T.cellWeight y j ≠ 0) (t : T.Tet) (p : truncatedTetrahedron (T.ideal t))
    {π : Perm (Fin 4)} (hπ : IsSorted π p.1) (hp : T.tetMap t p = y) :
    SameCells γ J (flagAt γ c) (t, π, T.chartLabel γ c t p hp) := by
  let F : ∀ t : T.Tet, truncatedTetrahedron (T.ideal t) → FundamentalGroup M x₀ →
      Set (T.LiftedFlag x₀) := fun t p g =>
    {z | ∀ π, IsSorted π p.1 → (∀ j ∈ J, sortedWeight π p.1 j ≠ 0) → SameCells γ J (t, π, g) z}
  have hstep : ∀ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (g : FundamentalGroup M x₀)
      (π π' : Perm (Fin 4)), IsSorted π p.1 → IsSorted π' p.1 →
      (∀ j ∈ J, sortedWeight π p.1 j ≠ 0) → SameCells γ J (t, π, g) (t, π', g) := by
    intro t p g π π' h1 h2 h3
    have := (sameCells_of_isSorted γ t g J h1 h3 _ (π⁻¹ * π') rfl
      (by rwa [mul_inv_cancel_left])).2
    rwa [mul_inv_cancel_left] at this
  have hF : ∀ (f : T.Face) (p : truncatedTetrahedron (T.ideal (T.side (f, false)).1))
      (q : truncatedTetrahedron (T.ideal (T.side (f, true)).1)),
      (p : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
      (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.perm f).symm →
      ∀ g, F _ q (T.crossingLoop γ f * g) = F _ p g := by
    intro f p q hp0 hq g
    obtain ⟨τ, hτ, hτ3⟩ := exists_isSorted_last p.2.1.1 hp0
    have hqτ : IsSorted (T.perm f * τ) q.1 := fun k => by
      simpa [hq, Perm.mul_apply] using hτ k
    have hw : sortedWeight (T.perm f * τ) q.1 = sortedWeight τ p.1 := by
      simp [sortedWeight, hq, Perm.mul_apply]
    have hcross : (∀ j ∈ J, sortedWeight τ p.1 j ≠ 0) →
        SameCells γ J ((T.side (f, false)).1, τ, g)
          ((T.side (f, true)).1, T.perm f * τ, T.crossingLoop γ f * g) := fun hτJ => by
      refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr ⟨fun h2 => hτJ 2 h2 ?_, f, ?_, rfl⟩)))
      · simp [sortedWeight, hτ3, hp0]
      · simp [hτ3]
    ext z
    constructor
    · intro hz π hπ hπJ
      have hτJ : ∀ j ∈ J, sortedWeight τ p.1 j ≠ 0 := by rwa [sortedWeight_eq hπ hτ]
      exact ((hstep _ p g π τ hπ hτ hπJ).trans _ _ _ (hcross hτJ)).trans _ _ _
        (hz _ hqτ (by rwa [hw]))
    · intro hz π hπ hπJ
      have hτJ : ∀ j ∈ J, sortedWeight τ p.1 j ≠ 0 := by
        rwa [← hw, sortedWeight_eq hπ hqτ]
      exact ((hstep _ q _ π _ hπ hqτ hπJ).trans _ _ _ (hcross hτJ).symm).trans _ _ _
        (hz τ hτ hτJ)
  have hy := T.exists_tetMap y
  have heq := T.eq_of_tetMap_eq γ F hF c (T.exists_tetMap y).choose_spec.choose p
    (T.exists_tetMap y).choose_spec.choose_spec hp
  have hJ' : ∀ {t' : T.Tet} (q : truncatedTetrahedron (T.ideal t')) (τ : Perm (Fin 4)),
      IsSorted τ q.1 → T.tetMap t' q = y → ∀ j ∈ J, sortedWeight τ q.1 j ≠ 0 := by
    intro t' q τ hτ hq j hj
    rw [← cellWeight_tetMap t' q hτ, hq]
    exact hJ j hj
  have hmem : ((t, π, T.chartLabel γ c t p hp) : T.LiftedFlag x₀) ∈
      F t p (T.chartLabel γ c t p hp) :=
    fun π' hπ' hπ'J => hstep t p _ π' π hπ' hπ hπ'J
  rw [← heq] at hmem
  exact hmem _ (exists_isSorted _).choose_spec (hJ' _ _ (exists_isSorted _).choose_spec
    (T.exists_tetMap y).choose_spec.choose_spec)

end TuraevViro.GluedTetrahedra

end
