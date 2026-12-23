/-
The word of the crossings of a curve with disjoint flat discs.
-/
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.RingCocycle

/-!
# The word of a curve

A curve that runs through the flat discs of sites one after the other has a word: a letter for each
passage.  The functions that read off crossings have on the curve the value of its word.

## Main definitions

* `FurtherProofs.HaydenSundberg.HasCrossings`: the crossings of a curve, in order.

## Main results

* `FurtherProofs.HaydenSundberg.IsCrossingCocycle.segOn_eq`: the value on the curve.
-/

noncomputable section

open Set Metric Topology Function

namespace FurtherProofs.HaydenSundberg

variable {M ι H : Type*} {κ : ι → ℂ × ℝ → M} [Group H]

/-- The crossings of a curve with the discs of the sites between two times, in order: `(i, true)`
stands for a passage through the `i`-th disc from below and `(i, false)` for one from above. -/
inductive HasCrossings (κ : ι → ℂ × ℝ → M) (c : ℝ → M) : ℝ → ℝ → List (ι × Bool) → Prop
  /-- No crossing. -/
  | off {a b : ℝ} (h : ∀ t ∈ Icc a b, c t ∉ ⋃ i, siteDisc κ i) : HasCrossings κ c a b []
  /-- A passage from below. -/
  | up {a b : ℝ} (i : ι) (h : ∀ t ∈ Icc a b, c t ∈ crossingRegion κ i)
      (ha : c a ∈ κ i '' {p | p.2 ≤ 0}) (hb : c b ∈ κ i '' {p | 0 < p.2}) :
      HasCrossings κ c a b [(i, true)]
  /-- A passage from above. -/
  | down {a b : ℝ} (i : ι) (h : ∀ t ∈ Icc a b, c t ∈ crossingRegion κ i)
      (ha : c a ∈ κ i '' {p | 0 < p.2}) (hb : c b ∈ κ i '' {p | p.2 ≤ 0}) :
      HasCrossings κ c a b [(i, false)]
  /-- Crossings one after the other. -/
  | append {a b d : ℝ} {v w : List (ι × Bool)} (hab : a ≤ b) (hbd : b ≤ d)
      (hv : HasCrossings κ c a b v) (hw : HasCrossings κ c b d w) : HasCrossings κ c a d (v ++ w)

variable [TopologicalSpace M] {x : ι → H} {Ψ : ∀ a b : M, Path a b → H}

/-- **The value on a curve** is the value of the word of its crossings. -/
theorem IsCrossingCocycle.segOn_eq (hκ : IsDiscSites κ) (hΨ : IsCrossingCocycle κ x Ψ) {c : ℝ → M}
    (hc : Continuous c) (hc' : ∀ t, c t ∉ twistCircles κ) {a b : ℝ} {w : List (ι × Bool)}
    (h : HasCrossings κ c a b w) (hab : a ≤ b) :
    VanKampen.segOn Ψ c a b = FreeGroup.lift x (FreeGroup.mk w) := by
  have hlow : ∀ {i y}, y ∈ κ i '' {p : ℂ × ℝ | p.2 ≤ 0} → sideLabel κ x i y = 1 := by
    rintro i _ ⟨p, hp, rfl⟩
    rw [hκ.sideLabel_apply, if_neg (not_lt.2 hp)]
  have hhigh : ∀ {i y}, y ∈ κ i '' {p : ℂ × ℝ | 0 < p.2} → sideLabel κ x i y = x i := by
    rintro i _ ⟨p, hp, rfl⟩
    exact (hκ.sideLabel_apply x i p).trans (if_pos hp)
  have hthrough : ∀ i {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, c t ∈ crossingRegion κ i) →
      VanKampen.segOn Ψ c a b = (sideLabel κ x i (c a))⁻¹ * sideLabel κ x i (c b) :=
    fun i a b hab h => VanKampen.segOn_eq_increment (hΨ.eq_sideLabel i) hc.continuousOn
      (by rwa [uIcc_of_le hab])
  induction h with
  | @off a b h =>
    rw [FreeGroup.lift_mk, List.map_nil, List.prod_nil, VanKampen.segOn_eq Ψ hc.continuousOn]
    exact hΨ.eq_one _ fun t => h _ (uIcc_of_le hab ▸ FundamentalGroup.add_mul_sub_mem_uIcc a b t)
  | up i h ha hb => rw [hthrough i hab h, hlow ha, hhigh hb]; simp
  | down i h ha hb => rw [hthrough i hab h, hhigh ha, hlow hb]; simp
  | append h1 h2 _ _ ihv ihw =>
    rw [← FreeGroup.mul_mk, map_mul, ← ihv h1, ← ihw h2]
    exact (hΨ.isCocycleOn.segOn_mul_segOn ordConnected_univ hc.continuousOn (fun t _ => hc' t)
      trivial trivial trivial).symm

end FurtherProofs.HaydenSundberg

end
