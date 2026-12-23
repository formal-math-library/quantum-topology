/-
Lines in a flat bundle on a quotient of the upper half-plane.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ChartPoints
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Lines in flat bundles

Let a group act on the upper half-plane through a quotient `Γ`, and let `ρ` be a special unitary
representation of it.  Vectors that span a line at every point, which varies holomorphically and
changes by `ρ`, are a line in the flat bundle, up to a twist.  A matrix function of rank one that
changes by conjugation with `ρ` gives such a line, also at the points where it vanishes.

## Main definitions

* `TwistedModuli.IsFlatLine`: lines in a flat bundle.

## Main results

* `TwistedModuli.exists_isFlatLine`: the line of a function of rank one.
-/

noncomputable section

open Filter Topology UpperHalfPlane Matrix UnitaryBundles LaszloTheta LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

namespace TwistedModuli

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ}

/-- The vectors `y z` span a line in the bundle of `ρ` that varies holomorphically. -/
structure IsFlatLine (j : Γ →* SL(2, ℝ)) (π : Γ' →* Γ) (ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ)
    (y : ℂ → Fin n → ℂ) : Prop where
  ne_zero : ∀ z : ℍ, y z ≠ 0
  meromorphicAt : ∀ a (z : ℍ), MeromorphicAt (fun w => y w a) z
  exists_tendsto : ∀ z : ℍ, ∃ s : ℂ → ℂ, (∀ᶠ w in 𝓝[≠] (z : ℂ), s w ≠ 0) ∧
    Tendsto (fun w => s w • y w) (𝓝[≠] (z : ℂ)) (𝓝 (y z))
  apply_smul : ∀ γ (z : ℍ), ∃ r : ℂ, y ↑(j (π γ) • z) = r • (ρ γ).1 *ᵥ y z

variable {j : Γ →* SL(2, ℝ)} {π : Γ' →* Γ} {ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ} {D : Set ℍ}
  {A : Type} [CommRing A] [Algebra ℂ A] {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ}

/-- The vectors at two points of an orbit differ by a non-zero number. -/
theorem IsFlatLine.factor_ne_zero {y : ℂ → Fin n → ℂ} (h : IsFlatLine j π ρ y) {γ : Γ'} {z : ℍ}
    {r : ℂ} (hr : y ↑(j (π γ) • z) = r • (ρ γ).1 *ᵥ y z) : r ≠ 0 := by
  rintro rfl
  exact h.ne_zero (j (π γ) • z) (by rw [hr, zero_smul])

/-- **The line of a matrix function of rank one.** -/
theorem exists_isFlatLine (hj : IsProperCocompact j) (hv : IsChart j D v) {k : ℕ}
    {x : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ} (hx : ∀ a b, HasPoles k fun z => x z a b)
    (hρ : ∀ γ (z z' : {z // z ∉ D}), j (π γ) • z.1 = z' → x z' * (ρ γ).1 = (ρ γ).1 * x z)
    (h0 : ∃ z, x z ≠ 0) (h1 : ∀ z, (x z).rank ≤ 1) : ∃ y, IsFlatLine j π ρ y := by
  choose f hf ha hm using hx
  obtain ⟨z₁, hz₁⟩ := h0
  obtain ⟨a₁, b, hab⟩ : ∃ a b, x z₁ a b ≠ 0 := by
    by_contra! h
    exact hz₁ (Matrix.ext h)
  let F (w : ℂ) (a : Fin n) : ℂ := f a b w
  have hFx (z : {z // z ∉ D}) : F z.1 = x z *ᵥ Pi.single b 1 := by
    rw [mulVec_single_one]
    exact funext fun a => (hf a b z).symm
  have hFa (z : ℍ) (hz : z ∉ D) : AnalyticAt ℂ F z := analyticAt_pi_iff.2 fun a => ha a b z hz
  have hFM (z : ℍ) : MeromorphicAt F z := by
    have e : F = fun w => ∑ a, f a b w • (Pi.single a 1 : Fin n → ℂ) := by
      ext w a
      simp [F, Pi.single_apply]
    rw [e]
    refine MeromorphicAt.fun_sum fun a _ => MeromorphicAt.fun_smul ?_ (.const _ _)
    by_cases hz : z ∈ D
    exacts [(hm a b z hz).1, (ha a b z hz).meromorphicAt]
  have hFo (z : ℍ) : meromorphicOrderAt F z ≠ ⊤ := by
    have hP : MeromorphicOn F upperHalfPlaneSet := fun z hz => by
      lift z to ℍ using hz
      exact hFM z
    refine hP.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      z₁.1.im_pos z.im_pos ?_
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hFM _)]
    exact ((hFa _ z₁.2).continuousAt.eventually_ne fun h =>
      hab ((hf a₁ b z₁).trans (congrFun h a₁))).filter_mono nhdsWithin_le_nhds
  let y (w : ℂ) : Fin n → ℂ := meromorphicTrailingCoeffAt F w
  have hy (z : ℍ) : F =ᶠ[𝓝[≠] (z : ℂ)] y := by
    filter_upwards [hv.eventually hj hFa z,
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hFM z)).1 (hFo z)] with w h1 h2
    exact (h1.meromorphicTrailingCoeffAt_of_ne_zero h2).symm
  have hy0 (z : ℍ) : y z ≠ 0 := (hFM z).meromorphicTrailingCoeffAt_ne_zero (hFo z)
  have hlim (z : ℍ) : ∃ s : ℂ → ℂ, (∀ᶠ w in 𝓝[≠] (z : ℂ), s w ≠ 0) ∧
      Tendsto (fun w => s w • F w) (𝓝[≠] (z : ℂ)) (𝓝 (y z)) :=
    ⟨_, eventually_mem_nhdsWithin.mono fun w hw => zpow_ne_zero _ (sub_ne_zero.2 hw),
      (hFM z).tendsto_nhds_meromorphicTrailingCoeffAt⟩
  refine ⟨y, hy0, fun a z => ?_, fun z => ?_, fun γ z => ?_⟩
  · exact (meromorphicAt_clm (ContinuousLinearMap.proj a : (Fin n → ℂ) →L[ℂ] ℂ) (hFM z)).congr
      ((hy z).mono fun w hw => congrFun hw a)
  · obtain ⟨s, hs, h2⟩ := hlim z
    exact ⟨s, hs, h2.congr' ((hy z).mono fun w hw => congrArg (s w • ·) hw)⟩
  -- the vectors of the line at the two points lie in a space of dimension one
  have h2 (w : ℍ) (hw : w ∉ D) (a c : Fin n) : F ↑(j (π γ) • w) a * ((ρ γ).1 *ᵥ F w) c =
      F ↑(j (π γ) • w) c * ((ρ γ).1 *ᵥ F w) a := by
    have hw' : j (π γ) • w ∉ D := fun h => hw ((hv.smul_mem_iff _ _).1 h)
    obtain ⟨u, hu⟩ := finrank_le_one_iff.1 (h1 ⟨_, hw'⟩)
    obtain ⟨c₁, h3⟩ := hu ⟨F ↑(j (π γ) • w), _, (hFx ⟨_, hw'⟩).symm⟩
    obtain ⟨c₂, h4⟩ := hu ⟨(ρ γ).1 *ᵥ F w, (ρ γ).1 *ᵥ Pi.single b 1, by
      rw [mulVecLin_apply, mulVec_mulVec, hρ γ ⟨w, hw⟩ ⟨_, hw'⟩ rfl, ← mulVec_mulVec,
        ← hFx ⟨w, hw⟩]⟩
    replace h3 : c₁ • u.1 = F ↑(j (π γ) • w) := congrArg Subtype.val h3
    replace h4 : c₂ • u.1 = (ρ γ).1 *ᵥ F w := congrArg Subtype.val h4
    rw [← h3, ← h4]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨s, -, hs⟩ := hlim z
  obtain ⟨s', -, hs'⟩ := hlim (j (π γ) • z)
  have h3 := (hasDerivAt_moebius (j (π γ)) z.im_pos).tendsto_nhdsNE
    (inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero _ z.im_pos)))
  rw [moebius_coe] at h3
  replace hs := ((ρ γ).1.mulVecLin.toContinuousLinearMap.continuous.tendsto _).comp hs
  replace hs' := hs'.comp h3
  have h4 (a c : Fin n) : y ↑(j (π γ) • z) a * ((ρ γ).1 *ᵥ y z) c =
      y ↑(j (π γ) • z) c * ((ρ γ).1 *ᵥ y z) a := by
    refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_pi_nhds.1 hs' a).mul
      (tendsto_pi_nhds.1 hs c)) ((tendsto_pi_nhds.1 hs' c).mul (tendsto_pi_nhds.1 hs a)) ?_
    refine hv.eventually hj (fun w hw => ?_) z
    simp only [Function.comp_apply, moebius_coe, Pi.smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', map_smul, mulVecLin_apply]
    linear_combination s' ↑(j (π γ) • w) * s w * h2 w hw a c
  obtain ⟨c, hc⟩ : ∃ c, ((ρ γ).1 *ᵥ y z) c ≠ 0 := by
    by_contra! h
    refine hy0 z ?_
    have h5 := congrArg ((star (ρ γ).1) *ᵥ ·) (funext h : (ρ γ).1 *ᵥ y z = 0)
    simpa [mulVec_mulVec, mem_unitaryGroup_iff'.1 (ρ γ).2.1] using h5
  exact ⟨y ↑(j (π γ) • z) c / ((ρ γ).1 *ᵥ y z) c, funext fun a => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, h4]⟩

end TwistedModuli
