/-
Weak solutions near a map of the half plane are smooth.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Curves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.WeakSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionInverse

/-!
# Smooth and weak solutions

The pairs of a section along a map and of a motion which give holomorphic maps are the same as the
solutions of class `W^{1,4}` of the equation.

## Main results

* `KnotContact.Gluing.IsNearby.exists_section`: smooth solutions are weak solutions.
* `KnotContact.Gluing.exists_isNearby_of_pairEquation`: small weak solutions are smooth solutions.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone IsCurve)
open ScaledHalfPlane (IsMarking IsWeight area scale sections jet)

variable {U : Type*} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ}
  {w : ℂ → ℝ} {u : ℂ → Phase} {m : Motion U}

/-- **Smooth solutions are weak solutions.** -/
theorem IsNearby.exists_section {ρ : ℝ} {v : ℂ → Vec} {q : U → ℝ}
    (h : IsNearby N J X w u m ρ v q) (hX : IsMarking X) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
    (hu0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (hv : ∀ z ∈ upperHalf \ X, (u z + complexFrame J (u z) (v z)).2 ≠ 0 ∧
      (fderiv ℝ (nearby N J (u z)) (v z)).IsInvertible)
    (hm : ∀ z ∈ upperHalf, slope (m.map q) z = slopeOf (m.part z q)) :
    ∃ ξ : sections X w fun s => boundarySpace N J (u s), (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v ∧
      pairEquation N J X w u m (ξ, q) =ᵐ[area X w] 0 := by
  obtain ⟨ξ, hξ⟩ := ScaledHalfPlane.exists_section (F := fun s => boundarySpace N J (u s)) hX
    h.contDiffOn h.boundary h.memLp
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hξ, ScaledHalfPlane.ae_mem_area X w] with z hz hzX
  have h1 := equation_nearby hN hJ hzX.1
    ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hu hzX).differentiableWithinAt (by simp))
    ((ScaledHalfPlane.contDiffWithinAt_of_sdiff h.contDiffOn hzX).differentiableWithinAt (by simp))
    (hu0 z hzX) (hv z hzX).1 (hv z hzX).2 (slope (m.map q) z)
  rw [h.equation z hzX] at h1
  have h2 := (hv z hzX).2.inverse_apply_self (fderivWithin ℝ v upperHalf z 1 +
    leadTerm N J (u z) (slope (m.map q) z) (v z) (fderivWithin ℝ v upperHalf z Complex.I) +
    lowTerm N J (u z) (fderivWithin ℝ u upperHalf z 1) (fderivWithin ℝ u upperHalf z Complex.I)
      (slope (m.map q) z) (v z))
  rw [← h1, map_zero] at h2
  simp only [pairEquation, hz, jet, map_smul, lowTerm_smul, ← hm z hzX.1, ← smul_add, ← h2,
    smul_zero, Pi.zero_apply]

/-- **Small weak solutions are smooth solutions.** -/
theorem exists_isNearby_of_pairEquation {𝒯 : Set Target} {L : Set Phase} (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (w : ℂ → ℝ) (u : ℂ → Phase) (m : Motion U) (Z : Finset ℝ)
      (ψ : (U → ℝ) → ℂ → ℂ), IsMarking X → IsWeight X C w → IsBoundedMap L X C u → m.IsMotion Z →
      (∀ q, m.IsSmall q → ContDiffOn ℝ ∞ (ψ q) upperHalf ∧
        MapsTo (ψ q) upperHalf upperHalf ∧ (∀ z ∈ upperHalf, ψ q (m.map q z) = z) ∧
        (∀ z ∈ upperHalf, m.map q (ψ q z) = z) ∧ ∀ s : ℝ, (ψ q s).im = 0) →
      ∀ x : (sections X w fun s => boundarySpace N T.acs (u s)) × (U → ℝ), m.IsSmall x.2 →
        (∀ᵐ z ∂area X w, ‖(x.1.1 z).1‖ ≤ ρ) → pairEquation N T.acs X w u m x =ᵐ[area X w] 0 →
        ∃ v : ℂ → Vec, ContDiffOn ℝ ∞ v (upperHalf \ X) ∧ (x.1.1 : ℂ → _) =ᵐ[area X w] jet X v ∧
          (∀ ρ', (∀ z ∈ upperHalf \ X, ‖v z‖ ≤ ρ') → (∀ z, ‖m.part z x.2‖ ≤ ρ') →
            IsNearby N T.acs X w u m ρ' v x.2) ∧
          IsCurve T.acs L upperHalf {z | 0 < z.im}
            fun z => nearby N T.acs (u (ψ x.2 z)) (v (ψ x.2 z)) := by
  classical
  obtain ⟨ρ, hρ, h⟩ := hN.exists_isCurve h𝒯 hL C
  refine ⟨ρ, hρ, fun T hT X w u m Z ψ hX hw hu hm hψ x hx hxρ heq => ?_⟩
  obtain ⟨hψs, hψm, hψφ, hφψ, hψr⟩ := hψ x.2 hx
  have hφs := hm.contDiffOn x.2 hx
  have hφm := (hm.bijOn x.2 hx).mapsTo
  set φ := m.map x.2
  set ψ' := ψ x.2
  set X' : Finset ℂ := (X.filter (· ∈ upperHalf)).image φ with hX'
  have hφI : ∀ z ∈ upperHalf, fderivWithin ℝ φ upperHalf z Complex.I ≠ 0 := fun z hz h0 =>
    Complex.I_ne_zero (hm.injective_fderivWithin x.2 hx z hz (h0.trans (map_zero _).symm))
  have hφX : MapsTo φ (upperHalf \ X) (upperHalf \ X') := fun z hz => ⟨hφm hz.1, fun h => by
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.1 h
    rw [Finset.mem_filter] at ha
    have := (hψφ a ha.2).symm.trans ((congrArg ψ' haz).trans (hψφ z hz.1))
    exact hz.2 (this ▸ ha.1)⟩
  have hψX : MapsTo ψ' (upperHalf \ X') (upperHalf \ X) := fun z hz => ⟨hψm hz.1, fun h =>
    hz.2 (Finset.mem_image.2 ⟨ψ' z, Finset.mem_filter.2 ⟨h, hψm hz.1⟩, hφψ z hz.1⟩)⟩
  have hd := hφs.fderivWithin ScaledHalfPlane.uniqueDiffOn_upperHalf (m := ∞) (by simp)
  have hτs : ContDiffOn ℝ ∞ (slope φ) upperHalf :=
    ((hd.clm_apply contDiffOn_const).mul ((hd.clm_apply contDiffOn_const).inv hφI)).neg
  have hτ (z) (hz : z ∈ upperHalf) : fderivWithin ℝ φ upperHalf z 1 +
      slope φ z * fderivWithin ℝ φ upperHalf z Complex.I = 0 := by
    rw [slope, neg_mul, div_mul_cancel₀ _ (hφI z hz), add_neg_cancel]
  obtain ⟨v, h1, -, h3, h4, h5⟩ := h T hT X X' w u φ ψ' (slope φ) hX hw hu hφs hψs
    (hτs.mono sdiff_subset) hφX hψX hψr (fun z hz => hψφ z hz.1) (fun z hz => hφψ z hz.1)
    (fun z hz => hτ z hz.1) x.1 hxρ (by
      filter_upwards [heq, ScaledHalfPlane.ae_mem_area X w] with z hz hzX
      rwa [hm.slope_eq x.2 hx z hzX.1])
  refine ⟨v, h1, h4, fun ρ' h6 h7 => ⟨h1, h3, (Lp.memLp x.1.1).ae_eq h4, h6, h7, fun z hz => ?_⟩,
    h5.mono (isOpen_lt continuous_const Complex.continuous_im) fun z hz h6 => ?_⟩
  · have hφz : φ z ∈ (X' : Set ℂ)ᶜ ∩ upperHalf := ⟨(hφX hz).2, (hφX hz).1⟩
    have h8 := h5.holomorphic (φ z) hφz
    have h9 := h5.mapsTo hφz
    simp only [hψφ z hz.1] at h8 h9
    have hφd := (hφs.differentiableOn (by simp)) z hz.1
    refine (holomorphic_comp_iff (w := fun y => nearby N T.acs (u y) (v y)) hz.1 hφd
      ((hψs.differentiableOn (by simp)) _ hφz.2)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨hφm hy, hψφ y hy⟩)
      (eventually_mem_nhdsWithin.mono fun y hy => hψm hy) ?_ (h𝒯.apply_apply T hT _ h9)
      (hτ z hz.1)).2 h8
    have h10 : ∀ y ∈ upperHalf, nearby N T.acs (u y) (v y) =
        ((fun z => nearby N T.acs (u (ψ' z)) (v (ψ' z))) ∘ φ) y := fun y hy => by
      simp only [Function.comp_apply, hψφ y hy]
    exact ((h5.differentiableWithinAt hφz).comp z hφd hφm).congr h10 (h10 z hz.1)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h6
    rw [Finset.mem_filter] at ha
    have h7 : a = (a.re : ℂ) := Complex.ext rfl (le_antisymm (hX.2 a ha.1) ha.2)
    exact absurd (hm.im_eq_zero x.2 hx a.re) (h7 ▸ (ne_of_gt hz))

end KnotContact.Gluing

end
