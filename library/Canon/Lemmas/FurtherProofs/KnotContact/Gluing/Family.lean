/-
Families of holomorphic maps near a given map of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.Regularity
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.SmoothSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.WeakFamily
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ContinuousEvaluation

/-!
# Families of curves near a map

A map of the half plane that is nearly holomorphic, and whose linearised equation with finitely many
added equations is invertible, has exactly one holomorphic map near it for small values of the added
equations.

## Main results

* `KnotContact.Gluing.exists_family`
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone IsCurve)
open ScaledHalfPlane (area sections jet)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- **The curves near a map.**  If the linearised equation with its border is invertible and the
defect small, there is exactly one pair for small values of the added equations; it depends
differentiably on these values.  The sizes depend on the bounds alone. -/
theorem exists_family {U Q : Type} [Fintype U] [DecidableEq U] [Fintype Q] (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (C M : ℝ) :
    ∃ ρ > 0, ∃ s > 0, ∃ M' : ℝ, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (Z : Finset ℝ) (w : ℂ → ℝ)
      (u : ℂ → Phase) (m : Motion U) (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (linearised N T.acs X w u m f).IsAdmissible n C →
      (linearised N T.acs X w u m f).IsInvertible M →
      IsBoundedMap L X C u → (∀ z ∈ upperHalf \ X, κ ≤ w z) →
      m.IsMotion Z → (∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) → (∀ z, ‖m.part z‖ ≤ C) →
      (∀ j, eLpNorm (fun z => m.part z (Pi.single j 1)) 4 (area X w) ≤ ENNReal.ofReal C) →
      eLpNorm (defect N T.acs X u) 4 (area X w) ≤ ENNReal.ofReal s →
      ∃ (v : (Q → ℝ) → ℂ → Vec) (q : (Q → ℝ) → U → ℝ),
        (∀ y, ‖y‖ ≤ s → IsNearby N T.acs X w u m ρ (v y) (q y) ∧
          (∀ i, ((f i).sum fun z ℓ => ℓ (v y z)) = y i) ∧
          (∀ v' q', IsNearby N T.acs X w u m ρ v' q' →
            (∀ i, ((f i).sum fun z ℓ => ℓ (v' z)) = y i) →
              EqOn v' (v y) (upperHalf \ X) ∧ q' = q y) ∧
          ∀ ε, ‖y‖ ≤ ε → eLpNorm (defect N T.acs X u) 4 (area X w) ≤ ENNReal.ofReal ε →
            (∀ z ∈ upperHalf \ X, ‖v y z‖ ≤ M' * ε) ∧ ∀ z, ‖m.part z (q y)‖ ≤ M' * ε) ∧
        ContDiffOn ℝ 1 q (ball 0 s) ∧
        ContDiffOn ℝ 1 (fun a : (Q → ℝ) × ℂ => v a.1 a.2) (ball 0 s ×ˢ {z | 0 < z.im}) := by
  obtain ⟨CE, hCE, hE⟩ := ScaledHalfPlane.exists_continuous_evaluation 3 n C
  obtain ⟨ρ₁, hρ₁, hsmooth⟩ := exists_isNearby_of_pairEquation (U := U) h𝒯 hL hN C
  obtain ⟨ρ₂, hρ₂, Cc, -, hchart⟩ := hN.exists_chart h𝒯 hL C
  have hA : 0 ≤ max (CE / κ) C := le_max_of_le_left (by positivity)
  set A := max (CE / κ) C
  obtain ⟨ρ, hρ, hρr, s, hs, K, hK, hKs, hweak⟩ := exists_weak_family (U := U) (Q := Q) h𝒯 hL hN n
    hκ C M A (r₀ := min (1 / 4) (min ρ₁ ρ₂)) (by positivity)
  refine ⟨ρ, hρ, s, hs, A * K, fun T hT X Z w u m f hadm hinv hu hκw hm _ hmC hmL hdef => ?_⟩
  have hX := hadm.isMarking
  have hw := hadm.isWeight
  obtain ⟨η, hη, hηy⟩ := hweak T hT X w u m f hadm hinv hu hκw hm.continuous_part hmC hmL hdef
  obtain ⟨ψ, hψ⟩ := hm.exists_inverse
  obtain ⟨E, hEc, hEn, hEv⟩ := hE X w hX hadm.card_le hw fun s => boundarySpace N T.acs (u s)
  -- the sizes
  have hsize (x : (sections X w fun s => boundarySpace N T.acs (u s)) × (U → ℝ)) {ε : ℝ}
      (hx : ‖x‖ ≤ K * ε) :
      (∀ z ∈ upperHalf \ X, ‖E z x.1‖ ≤ A * K * ε) ∧ ∀ z, ‖m.part z x.2‖ ≤ A * K * ε := by
    constructor
    · intro z hz
      have h1 : ‖E z‖ ≤ CE / κ := by
        rw [le_div_iff₀ hκ, mul_comm]
        exact (mul_le_mul_of_nonneg_right (hκw z hz) (E z).opNorm_nonneg).trans (hEn z hz)
      refine ((E z).le_of_opNorm_le (h1.trans (le_max_left _ C)) x.1).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le x).trans hx) hA
    · intro z
      refine ((m.part z).le_of_opNorm_le ((hmC z).trans (le_max_right (CE / κ) C)) x.2).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le x).trans hx) hA
  -- the solutions
  have hsol (y : Q → ℝ) : ∃ v : ℂ → Vec, ‖y‖ ≤ s → ContDiffOn ℝ ∞ v (upperHalf \ X) ∧
      (fun z => ((η y).1.1 z).1) =ᵐ[area X w] v ∧ IsNearby N T.acs X w u m ρ v (η y).2 ∧
      IsCurve T.acs L upperHalf {z | 0 < z.im}
        fun z => nearby N T.acs (u (ψ (η y).2 z)) (v (ψ (η y).2 z)) := by
    by_cases hy : ‖y‖ ≤ s
    swap
    · exact ⟨0, fun h => absurd h hy⟩
    obtain ⟨h1, h2⟩ := hsize (η y) ((hηy y hy).2.2.2 s hy hdef)
    have hAρ : A * K * s ≤ ρ := (mul_assoc _ _ _).trans_le hKs
    have h3 : m.IsSmall (η y).2 := fun z =>
      (h2 z).trans (hAρ.trans (hρr.trans (min_le_left _ _)))
    obtain ⟨v, h4, h5, h6, h7⟩ := hsmooth T hT X w u m Z ψ hX hw hu hm hψ (η y) h3 (by
      filter_upwards [(hEv (η y).1).1, ScaledHalfPlane.ae_mem_area X w] with z hz hzX
      rw [hz]
      exact (h1 z hzX).trans (hAρ.trans (hρr.trans ((min_le_right _ _).trans (min_le_left _ _)))))
      (hηy y hy).1
    have h8 : (fun z => ((η y).1.1 z).1) =ᵐ[area X w] v := h5.fun_comp Prod.fst
    refine ⟨v, fun _ => ⟨h4, h8, h6 ρ (fun z hz => ?_) fun z => (h2 z).trans hAρ, h7⟩⟩
    rw [← (hEv (η y).1).2 v h4.continuousOn h8 z hz]
    exact (h1 z hz).trans hAρ
  choose v hv using hsol
  have hJ := h𝒯.contDiffOn_acs T hT
  have hch (v' : ℂ → Vec) (hv' : ∀ z ∈ upperHalf \ X, ‖v' z‖ ≤ ρ) (z : ℂ) (hz : z ∈ upperHalf \ X) :
      (u z + complexFrame T.acs (u z) (v' z)).2 ≠ 0 ∧
        (fderiv ℝ (nearby N T.acs (u z)) (v' z)).IsInvertible := by
    have h := (hchart T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1 (v' z)
      ((hv' z hz).trans (hρr.trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨h.1, h.2.2⟩
  have hvE (y : Q → ℝ) (hy : ‖y‖ ≤ s) (z : ℂ) (hz : z ∈ upperHalf \ X) : E z (η y).1 = v y z :=
    (hEv (η y).1).2 (v y) (hv y hy).1.continuousOn (hv y hy).2.1 z hz
  have hρ4 : ρ ≤ 1 / 4 := hρr.trans (min_le_left _ _)
  refine ⟨v, fun y => (η y).2, fun y hy => ⟨(hv y hy).2.2.1, (hηy y hy).2.1 (v y)
    (hv y hy).1.continuousOn (hv y hy).2.1, fun v' q' h' hsum => ?_, fun ε hyε hε => ?_⟩,
    contDiff_snd.comp_contDiffOn hη, ?_⟩
  · obtain ⟨ξ, hξ, hξe⟩ := h'.exists_section hX hN.contDiffOn hJ hu.contDiffOn hu.fibre_ne_zero
      (hch v' h'.norm_le) (hm.slope_eq q' fun z => (h'.norm_part_le z).trans hρ4)
    have h1 : (fun z => (ξ.1 z).1) =ᵐ[area X w] v' := hξ.fun_comp Prod.fst
    have h2 : (ξ, q') = η y := (hηy y hy).2.2.1 (ξ, q') v' h'.contDiffOn.continuousOn h1 h'.norm_le
      h'.norm_part_le hξe hsum
    refine ⟨fun z hz => ?_, congrArg Prod.snd h2⟩
    rw [← (hEv ξ).2 v' h'.contDiffOn.continuousOn h1 z hz, ← hvE y hy z hz, ← h2]
  · obtain ⟨h1, h2⟩ := hsize (η y) ((hηy y hy).2.2.2 ε hyε hε)
    exact ⟨fun z hz => hvE y hy z hz ▸ h1 z hz, h2⟩
  · have hin : {z : ℂ | 0 < z.im} ⊆ upperHalf \ X :=
      ScaledHalfPlane.subset_diff_of_pos hX subset_rfl
    have hb : ∀ y ∈ ball (0 : Q → ℝ) s, ‖y‖ ≤ s := fun y hy => (mem_ball_zero_iff.1 hy).le
    exact contDiffOn_family h𝒯 hL hN.contDiffOn hT (hu.contDiffOn.mono hin)
      (fun z hz => hu.fibre_ne_zero z (hin hz)) hm hψ isOpen_ball (contDiff_fst.comp_contDiffOn hη)
      (contDiff_snd.comp_contDiffOn hη).continuousOn
      (fun y hy z => ((hv y (hb y hy)).2.2.1.norm_part_le z).trans hρ4) (hEc.mono hin)
      (fun y hy z hz => (hvE y (hb y hy) z (hin hz)).symm) (fun y hy => (hv y (hb y hy)).1.mono hin)
      (fun y hy z hz => hch (v y) (hv y (hb y hy)).2.2.1.norm_le z (hin hz))
      fun y hy => (hv y (hb y hy)).2.2.2

end KnotContact.Gluing

end
