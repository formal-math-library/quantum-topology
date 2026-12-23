/-
Parallel discs of a bidisc have the same value.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.BoxMap
import Canon.Lemmas.FurtherNotions.TransverseCount.Triangle

/-!
# Parallel discs

A cocycle that vanishes near the outer part of the second disc of a bidisc has the same value on the
middle disc `0 × D²` as on the disc at a corner of the box.

## Main definition and result

* `TransverseCount.midMap`: the square in the middle disc.
* `TransverseCount.apply_backMap_eq`: the two discs have the same value.
-/

open AlgebraicTopology FloerTheory.NegativeDefinite.TraceSquare Metric Set
open SingularSimplex (affineSimplex)

noncomputable section

namespace TransverseCount

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A relative cocycle has the same value on the two ends of a homotopy that keeps the boundary of
the chain in the subspace. -/
theorem linearCombination_push_homotopySlice (H : C(unitInterval × X, Y)) {S : Set X} {T : Set Y}
    (hS : ∀ x ∈ S, ∀ t, H (t, x) ∈ T) {n : ℕ} {φ : singularCochain Y ℤ n}
    (hφ : φ ∈ relativeCocycles ℤ Y ℤ T n) {c : singularChain X n}
    (hc : singularChainBoundary X n c ∈ singularChainsIn X S (n - 1)) :
    Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 1) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 0) c) := by
  obtain ⟨r, hr, -, hrT⟩ := exists_singularChainBoundary_prismOperator H n c
  have h1 : Finsupp.linearCombination ℤ φ
      (singularChainBoundary Y (n + 1) (prismOperator H n c)) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles.1 hφ.2]
    simp
  have h2 := (mem_relativeCochains_iff_isVanishingOn.1 hφ.1).linearCombination_eq_zero
    (hrT S T hS hc)
  rwa [hr, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1

variable {r : ℝ}

/-- The square in the middle disc. -/
def midMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(Plane, ↥fullHandle) :=
  ⟨fun w => ⟨(0, clip r (backSquare w)), mem_closedBall_self zero_le_one,
      mem_closedBall_zero_iff.2 ((norm_clip_le (by linarith [hr.1]) _).trans hr.2.le)⟩,
    Continuous.subtype_mk (continuous_const.prodMk
      ((continuous_clip (by linarith [hr.1])).comp continuous_backSquare)) _⟩

/-- **Parallel discs.** -/
theorem apply_backMap_eq (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (e : C(↥fullHandle, Y)) {K : Set Y}
    (heK : ∀ q : ↥fullHandle, r ≤ ‖(q : Plane × Plane).2‖ → e q ∉ K) {α : singularCochain Y ℤ 2}
    (hα : α ∈ relativeCocycles ℤ Y ℤ Kᶜ 2) :
    α (affineSimplex (e.comp (backMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
      α (affineSimplex (e.comp (backMap hr)) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) =
        Finsupp.linearCombination ℤ α (singularChainPush 2 (e.comp (midMap hr)) squareChain) := by
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  let u₀ : Plane := clip (1 / 2) (frontTriangle !₂[1, 1])
  have hu₀ : ‖u₀‖ ≤ 1 / 2 := norm_clip_le (by norm_num) _
  have hmem : ∀ p : unitInterval × Plane, ((p.1 : ℝ) • u₀, clip r (backSquare p.2)) ∈ fullHandle :=
    fun p => ⟨mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
        exact mul_le_one₀ p.1.2.2 (norm_nonneg _) (hu₀.trans (by norm_num))),
      mem_closedBall_zero_iff.2 ((norm_clip_le hr0 _).trans hr.2.le)⟩
  have hcont : Continuous fun p : unitInterval × Plane =>
      ((p.1 : ℝ) • u₀, clip r (backSquare p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
      ((continuous_clip hr0).comp (continuous_backSquare.comp continuous_snd))
  let H : C(unitInterval × Plane, Y) := e.comp ⟨fun p => ⟨_, hmem p⟩, hcont.subtype_mk hmem⟩
  have h := linearCombination_push_homotopySlice H (S := {w | ∃ j, w j = 0 ∨ w j = 1}) (T := Kᶜ)
    (fun w hw t => heK _ (norm_clip_of_ge hr0 (hr.2.le.trans (norm_backSquare_of_side ?_))).ge) hα
    singularChainBoundary_squareChain_mem
  · have h0 : homotopySlice H 0 = e.comp (midMap hr) := ContinuousMap.ext fun w =>
      congrArg e (Subtype.ext (Prod.ext (zero_smul ℝ u₀) rfl))
    have h1 : homotopySlice H 1 = e.comp (backMap hr) := ContinuousMap.ext fun w =>
      congrArg e (Subtype.ext (Prod.ext (one_smul ℝ u₀) rfl))
    rw [h0, h1] at h
    rw [← h, squareChain, lowerTriangle, map_sub, map_sub, singularChainPush_single,
      singularChainPush_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul]
    rfl
  · obtain ⟨j, hj⟩ := hw
    fin_cases j
    · exact hj.elim Or.inl fun h => Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hj)

end TransverseCount
