/-
Basic properties of cubes of resolutions.
-/
import Canon.Knot.CubeOfResolutions
import Canon.Lemmas.Knot.CubeOfResolutions.Family
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic

/-!
# Basic properties of cubes of resolutions

## Main results

* `Knot.IsCubeOfResolutions.isUnorientedSkeinTriple`: the three links on an edge of a cube of
  resolutions form an unoriented skein triple.
* `Knot.isCubeOfResolutions_one_iff`: a cube of resolutions with one ball is an unoriented skein
  triple.
* `Knot.IsCubeOfResolutions.carrier_ne`: the links at two different vertices of a cube of
  resolutions are different sets.
* `Knot.IsCubeOfResolutions.face`: fixing an index of a cube of resolutions leaves a cube of
  resolutions with one ball less.
* `Knot.isCubeOfResolutions_zero`: with no ball, every link is a cube of resolutions.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-! ### The three pairs of arcs of a ball -/

/-- Three pairs of arcs isotopic to the three pairs of opposite edges are three different
sets. -/
theorem eq_of_isBallIsotopic_of_eq {T : ZMod 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (h₂ : IsBallIsotopic tetraEdgePair (T 2))
    (h₁ : IsBallIsotopic (thirdTurn '' tetraEdgePair) (T 1))
    (h₀ : IsBallIsotopic (thirdTurn '' (thirdTurn '' tetraEdgePair)) (T 0)) {a b : ZMod 3}
    (hab : T a = T b) : a = b := by
  have h01 : T 0 ≠ T 1 := fun e => h₁.false_of_thirdTurn_thirdTurn (e ▸ h₀)
  have h12 : T 1 ≠ T 2 := fun e => h₂.false_of_thirdTurn (e ▸ h₁)
  have h20 : T 2 ≠ T 0 := fun e => h₀.false_of_thirdTurn_thirdTurn_thirdTurn (e ▸ h₂)
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h01
  · exact absurd hab.symm h20
  · exact absurd hab.symm h01
  · rfl
  · exact absurd hab h12
  · exact absurd hab h20
  · exact absurd hab.symm h12
  · rfl

/-- Pairs of arcs isotopic to pairs of opposite edges lie in the standard cube. -/
theorem subset_standardBall_of_isBallIsotopic {T : ZMod 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (h₂ : IsBallIsotopic tetraEdgePair (T 2))
    (h₁ : IsBallIsotopic (thirdTurn '' tetraEdgePair) (T 1))
    (h₀ : IsBallIsotopic (thirdTurn '' (thirdTurn '' tetraEdgePair)) (T 0)) (a : ZMod 3) :
    T a ⊆ Skein.standardBall := by
  have hsub : ∀ {S T : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ closedBall 0 1 → IsBallIsotopic S T →
      T ⊆ Skein.standardBall :=
    fun hS hi => (hi.subset_closedBall hS).trans closedBall_subset_standardBall
  fin_cases a
  · exact hsub image_thirdTurn_image_thirdTurn_subset_closedBall h₀
  · exact hsub image_thirdTurn_subset_closedBall h₁
  · exact hsub tetraEdgePair_subset_closedBall h₂

/-! ### Cubes of resolutions -/

variable {N : ℕ} {n : (Fin N → ZMod 3) → ℕ} {K : ∀ v, Link I M (n v)}

/-- Cubes of resolutions with at least one ball exist only in a manifold of dimension three. -/
theorem IsCubeOfResolutions.finrank_eq (h : IsCubeOfResolutions o K) (i : Fin N) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, -, hφ, -⟩ := h
  exact Skein.IsOrientedBall.finrank_eq (hφ i)

/-- **The edges of a cube of resolutions are unoriented skein triples.**  The three links whose
indices are `2`, `1`, `0` at the place `i` and agree with `v` at the other places form an
unoriented skein triple, in the ball with the index `i`. -/
theorem IsCubeOfResolutions.isUnorientedSkeinTriple (h : IsCubeOfResolutions o K)
    (v : Fin N → ZMod 3) (i : Fin N) :
    IsUnorientedSkeinTriple o (K (Function.update v i 2)) (K (Function.update v i 1))
      (K (Function.update v i 0)) := by
  obtain ⟨φ, T, hφ, -, hT, he, ho⟩ := h
  have sub : ∀ a b : ZMod 3, (K (Function.update v i a)).carrier \ φ i '' closedBall 0 1 ⊆
      (K (Function.update v i b)).carrier \ φ i '' closedBall 0 1 := by
    rintro a b x ⟨hx, hxi⟩
    refine ⟨?_, hxi⟩
    by_cases hU : x ∈ ⋃ j, φ j '' closedBall 0 1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hU
      have hji : j ≠ i := by
        rintro rfl
        exact hxi hj
      have h1 : x ∈ (K (Function.update v i a)).carrier ∩ φ j '' closedBall 0 1 := ⟨hx, hj⟩
      have h2 : (K (Function.update v i a)).carrier ∩ φ j '' closedBall 0 1 =
          (K (Function.update v i b)).carrier ∩ φ j '' closedBall 0 1 := by
        rw [he, he, Function.update_of_ne hji, Function.update_of_ne hji]
      rw [h2] at h1
      exact h1.1
    · have h1 : x ∈ (K (Function.update v i a)).carrier \ ⋃ j, φ j '' closedBall 0 1 := ⟨hx, hU⟩
      rw [ho _ (Function.update v i b)] at h1
      exact h1.1
  have key : ∀ a b : ZMod 3, (K (Function.update v i a)).carrier \ φ i '' closedBall 0 1 =
      (K (Function.update v i b)).carrier \ φ i '' closedBall 0 1 :=
    fun a b => Subset.antisymm (sub a b) (sub b a)
  refine ⟨φ i, T i 2, T i 1, T i 0, hφ i, hT i 2, hT i 1, hT i 0, ?_, ?_, ?_, key 1 2, key 0 2⟩
  · rw [he, Function.update_self]
  · rw [he, Function.update_self]
  · rw [he, Function.update_self]

/-- **The links of a cube of resolutions are different sets.**  Links at two different vertices
differ inside a ball at whose place the two vertices differ. -/
theorem IsCubeOfResolutions.carrier_ne (h : IsCubeOfResolutions o K) {v w : Fin N → ZMod 3}
    (hvw : v ≠ w) : (K v).carrier ≠ (K w).carrier := by
  obtain ⟨φ, T, hφ, -, hT, he, -⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvw
  intro heq
  have hsub := subset_standardBall_of_isBallIsotopic (hT i 2) (hT i 1) (hT i 0)
  have hTT : T i (v i) = T i (w i) := by
    rw [← (hφ i).2.2.image_eq_image_iff (hsub _) (hsub _), ← he, ← he, heq]
  exact hi (eq_of_isBallIsotopic_of_eq (hT i 2) (hT i 1) (hT i 0) hTT)

/-- **Faces of a cube of resolutions.**  Fixing the index `j` at the first place of a cube of
resolutions with `N + 1` balls leaves a cube of resolutions with `N` balls: the first ball is
left out, in which all the links of the face are the same pair of arcs. -/
theorem IsCubeOfResolutions.face {n : (Fin (N + 1) → ZMod 3) → ℕ} {K : ∀ v, Link I M (n v)}
    (h : IsCubeOfResolutions o K) (j : ZMod 3) :
    IsCubeOfResolutions o fun v : Fin N → ZMod 3 => K (Fin.cons j v) := by
  obtain ⟨φ, T, hφ, hd, hT, he, ho⟩ := h
  have sub : ∀ v w : Fin N → ZMod 3,
      (K (Fin.cons j v)).carrier \ ⋃ i : Fin N, φ i.succ '' closedBall 0 1 ⊆
        (K (Fin.cons j w)).carrier \ ⋃ i : Fin N, φ i.succ '' closedBall 0 1 := by
    rintro v w x ⟨hx, hxU⟩
    refine ⟨?_, hxU⟩
    by_cases h0 : x ∈ φ 0 '' closedBall 0 1
    · have h1 : x ∈ (K (Fin.cons j v)).carrier ∩ φ 0 '' closedBall 0 1 := ⟨hx, h0⟩
      have h2 : (K (Fin.cons j v)).carrier ∩ φ 0 '' closedBall 0 1 =
          (K (Fin.cons j w)).carrier ∩ φ 0 '' closedBall 0 1 := by
        rw [he, he, Fin.cons_zero, Fin.cons_zero]
      rw [h2] at h1
      exact h1.1
    · have hU : x ∉ ⋃ i, φ i '' closedBall 0 1 := by
        intro hmem
        obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
        induction i using Fin.cases with
        | zero => exact h0 hi
        | succ k => exact hxU (mem_iUnion.2 ⟨k, hi⟩)
      have h1 : x ∈ (K (Fin.cons j v)).carrier \ ⋃ i, φ i '' closedBall 0 1 := ⟨hx, hU⟩
      rw [ho _ (Fin.cons j w)] at h1
      exact h1.1
  refine ⟨fun i => φ i.succ, fun i => T i.succ, fun i => hφ i.succ,
    fun i k hik => hd ((Fin.succ_injective N).ne hik), fun i => hT i.succ, fun v i => ?_,
    fun v w => Subset.antisymm (sub v w) (sub w v)⟩
  rw [he, Fin.cons_succ]

/-- With no ball, every link is a cube of resolutions. -/
theorem isCubeOfResolutions_zero {n : (Fin 0 → ZMod 3) → ℕ} (K : ∀ v, Link I M (n v)) :
    IsCubeOfResolutions o K := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun _ i => i.elim0, fun v w => ?_⟩
  rw [Subsingleton.elim v w]

/-- **A cube of resolutions with one ball is an unoriented skein triple.** -/
theorem isCubeOfResolutions_one_iff {n : (Fin 1 → ZMod 3) → ℕ} {K : ∀ v, Link I M (n v)} :
    IsCubeOfResolutions o K ↔
      IsUnorientedSkeinTriple o (K fun _ => 2) (K fun _ => 1) (K fun _ => 0) := by
  constructor
  · rintro ⟨φ, T, hφ, -, hT, he, ho⟩
    have hU : ⋃ i, φ i '' closedBall 0 1 = φ 0 '' closedBall 0 1 :=
      iSup_unique fun i => φ i '' closedBall 0 1
    rw [hU] at ho
    exact ⟨φ 0, T 0 2, T 0 1, T 0 0, hφ 0, hT 0 2, hT 0 1, hT 0 0, he _ 0, he _ 0, he _ 0,
      ho _ _, ho _ _⟩
  · rintro ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, d₁, d₀⟩
    have hv : ∀ v : Fin 1 → ZMod 3, ∃ j, v = fun _ => j := fun v =>
      ⟨v 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    have hd : ∀ v, (K v).carrier \ φ '' closedBall 0 1 =
        (K fun _ => 2).carrier \ φ '' closedBall 0 1 := by
      intro v
      obtain ⟨j, rfl⟩ := hv v
      fin_cases j
      · exact d₀
      · exact d₁
      · rfl
    refine ⟨fun _ => φ, fun _ => ![T₀, T₁, T₂], fun _ => hφ, Subsingleton.pairwise,
      fun _ j => ?_, fun v i => ?_, fun v w => ?_⟩
    · fin_cases j
      · exact i₀
      · exact i₁
      · exact i₂
    · obtain ⟨j, rfl⟩ := hv v
      fin_cases j
      · exact e₀
      · exact e₁
      · exact e₂
    · rw [iUnion_const]
      exact (hd v).trans (hd w).symm

end Knot
