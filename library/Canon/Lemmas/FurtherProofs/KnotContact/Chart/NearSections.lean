/-
Curves near a given map of the half plane are small sections.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformChart
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Curves near a map are small sections

A holomorphic curve near a bounded map `u` of the half plane, moved by a diffeomorphism of the
domain, is a small section in the bent charts along `u`.  The section is smooth by the implicit
function theorem, and it solves the equation near `u`.

## Main results

* `KnotContact.contDiffWithinAt_of_nearby_eq`: the vectors of the bent charts depend smoothly on the
  point and on the value.
* `KnotContact.IsRetraction.exists_nearby_eq`: the section of a map near `u`.
* `KnotContact.IsRetraction.exists_section`: the section of a curve near `u`.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone IsCurve relDist)
open ScaledHalfPlane (IsMarking)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}

/-- **The vectors of the bent charts depend smoothly on the point and on the value.** -/
theorem contDiffWithinAt_of_nearby_eq (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {S : Set ℂ} {z : ℂ} {u y : ℂ → Phase} {v : ℂ → Vec}
    {ρ : ℝ} (hz : z ∈ S) (hu : ContDiffWithinAt ℝ ∞ u S z) (hy : ContDiffWithinAt ℝ ∞ y S z)
    (hx : (u z).2 ≠ 0) (hv : (u z + complexFrame J (u z) (v z)).2 ≠ 0)
    (hi : (fderiv ℝ (nearby N J (u z)) (v z)).IsInvertible) (h0 : nearby N J (u z) (v z) = y z)
    (hρ : ‖v z‖ < ρ)
    (h : ∀ᶠ w in 𝓝[S] z, ∀ a : Vec, ‖a‖ < ρ → nearby N J (u w) a = y w → v w = a) :
    ContDiffWithinAt ℝ ∞ v S z := by
  let f : (Phase × Phase) × Vec → Phase := fun a => nearby N J a.1.1 a.2 - a.1.2
  have hf : ContDiffAt ℝ ∞ f ((u z, y z), v z) :=
    (ContDiffAt.comp (g := fun a : Phase × Vec => nearby N J a.1 a.2)
      (f := fun a : (Phase × Phase) × Vec => (a.1.1, a.2)) _ (contDiffAt_nearby hN hJ hx hv)
        (by fun_prop)).sub (by fun_prop)
  have hfd : (fderiv ℝ f ((u z, y z), v z)).comp (ContinuousLinearMap.inr ℝ (Phase × Phase) Vec) =
      fderiv ℝ (nearby N J (u z)) (v z) := by
    have h1 : HasFDerivAt (fun a => f ((u z, y z), a)) _ (v z) :=
      (hf.differentiableAt (by simp)).hasFDerivAt.comp (v z)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (u z, y z) (v z))
    rw [← h1.fderiv]
    exact fderiv_sub_const (y z)
  have hinv : ((fderiv ℝ f ((u z, y z), v z)).comp
      (ContinuousLinearMap.inr ℝ (Phase × Phase) Vec)).IsInvertible := hfd ▸ hi
  have hψ := hf.contDiffAt_implicitFunction (by simp) hinv
  set ψ := hf.implicitFunction (by simp) hinv
  have hψ0 : ψ (u z, y z) = v z := hf.implicitFunction_apply_self (by simp) hinv
  have hψe := hf.eventually_apply_implicitFunction (by simp) hinv
  have huy : ContDiffWithinAt ℝ ∞ (fun w => (u w, y w)) S z := hu.prodMk hy
  have hψρ : ∀ᶠ a in 𝓝 (u z, y z), ‖ψ a‖ < ρ :=
    hψ.continuousAt.norm.eventually_lt continuousAt_const (hψ0.symm ▸ hρ)
  refine (hψ.comp_contDiffWithinAt z huy).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [h, huy.continuousWithinAt.eventually hψe, huy.continuousWithinAt.eventually hψρ]
    with w hw h1 h2
  refine hw _ h2 (sub_eq_zero.1 (h1.trans ?_))
  exact sub_eq_zero.2 h0

/-- **Near maps are small sections.** -/
theorem IsRetraction.exists_nearby_eq (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∃ M ≥ 0, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (u y : ℂ → Phase), IsBoundedMap L X C u →
      ContDiffOn ℝ ∞ y (upperHalf \ X) → (∀ s : ℝ, (s : ℂ) ∉ X → y s ∈ L) →
      (∀ z ∈ upperHalf \ X, relDist (y z) (u z) ≤ ρ) →
      ∃ v : ℂ → Vec, ContDiffOn ℝ ∞ v (upperHalf \ X) ∧
        (∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ boundarySpace N T.acs (u s)) ∧
        ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ M * relDist (y z) (u z) ∧
          nearby N T.acs (u z) (v z) = y z := by
  obtain ⟨r, hr, K, hK, h⟩ := hN.exists_chart h𝒯 hL C
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K⁻¹ * r / 2, by positivity, K, hK0.le, fun T hT X u y hu hy hyL hd => ?_⟩
  have hex : ∀ z, ∃ a : Vec, z ∈ upperHalf \ X → ‖a‖ ≤ r ∧ nearby N T.acs (u z) a = y z :=
    fun z => by
      by_cases hz : z ∈ upperHalf \ X
      · obtain ⟨a, ha⟩ := (h T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).2.2.1 (y z)
          ((hd z hz).trans (half_le_self (by positivity)))
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hz⟩
  choose v hv using hex
  have hvn : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ K * relDist (y z) (u z) := fun z hz => by
    have h2 := ((h T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).2.1 (v z) 0 (hv z hz).1
      (by simpa using hr.le)).1
    rwa [sub_zero, (hv z hz).2, nearby_zero] at h2
  have hvr : ∀ z ∈ upperHalf \ X, ‖v z‖ < r := fun z hz => by
    refine (hvn z hz).trans_lt ((mul_le_mul_of_nonneg_left (hd z hz) hK0.le).trans_lt ?_)
    rw [← mul_div_assoc, mul_inv_cancel_left₀ hK0.ne']
    exact half_lt_self hr
  refine ⟨v, fun z hz => ?_, fun s hs => ?_, fun z hz => ⟨hvn z hz, (hv z hz).2⟩⟩
  · obtain ⟨h1, h2, -⟩ := h T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)
    obtain ⟨h3, -, h4⟩ := h1 (v z) (hv z hz).1
    refine contDiffWithinAt_of_nearby_eq hN.contDiffOn (h𝒯.contDiffOn_acs T hT) hz
      (hu.contDiffOn z hz) (hy z hz) (hu.fibre_ne_zero z hz) h3 h4 (hv z hz).2 (hvr z hz) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw a ha hae
    have h5 := ((h T hT (u w) (hu.fibre_ne_zero w hw) (hu.norm_le w hw)).2.1 (v w) a (hv w hw).1
      ha.le).1
    rw [hae, (hv w hw).2] at h5
    simpa [relDist, sub_eq_zero] using h5
  · have hz : (s : ℂ) ∈ upperHalf \ X := ⟨(Complex.ofReal_im s).ge, hs⟩
    refine ((h T hT (u s) (hu.fibre_ne_zero s hz) (hu.norm_le s hz)).2.2.2 (hu.boundary s hs) (v s)
      (hv s hz).1).1 ?_
    rw [(hv s hz).2]
    exact hyL s hs

/-- **Near curves are small sections.** -/
theorem IsRetraction.exists_section (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ T ∈ 𝒯, ∀ (X X' : Finset ℂ) (u u' : ℂ → Phase) (φ ψ τ : ℂ → ℂ),
      IsMarking X → IsBoundedMap L X C u →
      ContDiffOn ℝ ∞ φ upperHalf → ContDiffOn ℝ ∞ ψ upperHalf →
      MapsTo φ (upperHalf \ X) (upperHalf \ X') → MapsTo ψ (upperHalf \ X') (upperHalf \ X) →
      (∀ s : ℝ, (φ s).im = 0) →
      (∀ z ∈ upperHalf \ X, ψ (φ z) = z) → (∀ z ∈ upperHalf \ X', φ (ψ z) = z) →
      (∀ z ∈ upperHalf \ X,
        fderivWithin ℝ φ upperHalf z 1 + τ z * fderivWithin ℝ φ upperHalf z Complex.I = 0) →
      IsCurve T.acs L upperHalf (X' : Set ℂ)ᶜ u' →
      (∀ z ∈ upperHalf \ X, relDist (u' (φ z)) (u z) ≤ ρ) →
      ∃ v : ℂ → Vec, ContDiffOn ℝ ∞ v (upperHalf \ X) ∧
        (∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ boundarySpace N T.acs (u s)) ∧
        ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ M * relDist (u' (φ z)) (u z) ∧
          nearby N T.acs (u z) (v z) = u' (φ z) ∧
          fderivWithin ℝ v upperHalf z 1 +
            leadTerm N T.acs (u z) (τ z) (v z) (fderivWithin ℝ v upperHalf z Complex.I) +
            lowTerm N T.acs (u z) (fderivWithin ℝ u upperHalf z 1)
              (fderivWithin ℝ u upperHalf z Complex.I) (τ z) (v z) = 0 := by
  obtain ⟨r, hr, K, -, h⟩ := hN.exists_chart h𝒯 hL C
  obtain ⟨ρ, hρ, M, hM, hs⟩ := hN.exists_nearby_eq h𝒯 hL C
  refine ⟨min ρ (r / (M + 1)), by positivity, M, fun T hT X X' u u' φ ψ τ hX hu hφ hψ hφm hψm hφs
    hψφ hφψ hτ hu' hd => ?_⟩
  obtain ⟨v, hvs, hvb, hv⟩ := hs T hT X u (fun z => u' (φ z)) hu
    (hu'.contDiffOn.comp (hφ.mono sdiff_subset) fun z hz => ⟨(hφm hz).2, (hφm hz).1⟩)
    (fun s hs => hu'.boundary ⟨(hφm ⟨(Complex.ofReal_im s).ge, hs⟩).2, by
      rw [upperHalf, Complex.frontier_setOfPred_le_im]
      exact hφs s⟩) fun z hz => (hd z hz).trans (min_le_left _ _)
  have hvr : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ r := fun z hz => by
    refine (hv z hz).1.trans ((mul_le_mul_of_nonneg_left ((hd z hz).trans (min_le_right _ _))
      hM).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    linarith
  refine ⟨v, hvs, hvb, fun z hz => ⟨(hv z hz).1, (hv z hz).2, ?_⟩⟩
  obtain ⟨h1, -⟩ := h T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)
  obtain ⟨h3, -, h4⟩ := h1 (v z) (hvr z hz)
  have hnear : ∀ {Y : Finset ℂ} {y : ℂ}, y ∈ upperHalf \ Y → upperHalf \ (Y : Set ℂ) ∈
      𝓝[upperHalf] y := fun hy => ScaledHalfPlane.nhdsWithin_sdiff hy.2 ▸ self_mem_nhdsWithin
  have hud := (ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz).differentiableWithinAt
    (by simp)
  have hvd := (ScaledHalfPlane.contDiffWithinAt_of_sdiff hvs hz).differentiableWithinAt
    (by simp)
  have hwd : DifferentiableWithinAt ℝ (fun y => nearby N T.acs (u y) (v y)) upperHalf z :=
    DifferentiableAt.comp_differentiableWithinAt (f := fun y => (u y, v y))
      (g := fun a : Phase × Vec => nearby N T.acs a.1 a.2) z
      ((contDiffAt_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT)
        (hu.fibre_ne_zero z hz) h3).differentiableAt (by simp)) (hud.prodMk hvd)
  have heq := equation_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT) hz.1 hud hvd
    (hu.fibre_ne_zero z hz) h3 h4 (τ z)
  have hz' := hφm hz
  have hpu : (u' (φ z)) ∈ Compactness.punctured := hu'.mapsTo ⟨hz'.2, hz'.1⟩
  have hhol := (holomorphic_comp_iff (J := T.acs) (w := fun y => nearby N T.acs (u y) (v y)) hz.1
    (hφ.differentiableOn (by simp) z hz.1) (hψ.differentiableOn (by simp) _ hz'.1)
    (eventually_of_mem (hnear hz) fun y hy => ⟨(hφm hy).1, hψφ y hy⟩)
    (eventually_of_mem (hnear hz') fun y hy => (hψm hy).1) hwd
    (by simpa only [(hv z hz).2] using h𝒯.apply_apply T hT _ hpu) (hτ z hz)).2 ?_
  · rw [heq] at hhol
    have h5 := congrArg (fderiv ℝ (nearby N T.acs (u z)) (v z)).inverse hhol
    rwa [h4.inverse_apply_self, map_zero] at h5
  · have hψe : (fun y => nearby N T.acs (u (ψ y)) (v (ψ y))) =ᶠ[𝓝[upperHalf] φ z] u' :=
      eventually_of_mem (hnear hz') fun y hy => (hv _ (hψm hy)).2.trans (by rw [hφψ y hy])
    rw [hψe.fderivWithin_eq (hψe.self_of_nhdsWithin hz'.1), (hv z hz).2]
    exact hu'.holomorphic (φ z) ⟨hz'.2, hz'.1⟩

end KnotContact
