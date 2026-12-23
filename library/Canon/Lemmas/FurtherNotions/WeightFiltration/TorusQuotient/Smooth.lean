import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Cone
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Transverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The cone of a torus quotient is smooth

A holomorphic retraction onto a submanifold on which a torus acts freely gives a holomorphic
retraction onto the cone of the quotient.  The cone maps back to the submanifold near each of its
points, and the coordinates that are transverse on the submanifold are transverse on the cone.

## Main statements

* `FurtherNotions.WeightFiltration.isSubmanifoldAt_quotCone`: the cone is a submanifold at its points.
* `FurtherNotions.WeightFiltration.exists_section_quotCone`: the maps from the cone to the submanifold.
-/

open Topology

namespace FurtherNotions.WeightFiltration

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {ψ : ι → J → ℤ}

/-- The monomials are holomorphic. -/
theorem contDiff_quotMap [Fintype (QuotIndex ψ)] (N : ℕ) : ContDiff ℂ 1 (quotMap ψ N) := by
  refine contDiff_pi.2 fun ⟨a, o⟩ => ?_
  cases o <;> simp only [quotMap] <;> fun_prop

/-- **The cone of a torus quotient is a submanifold** at each of its points when the set is one. -/
theorem isSubmanifoldAt_quotCone [Fintype (QuotIndex ψ)] {N : ℕ} (hN : ∀ i j, ψ i j ≤ N)
    (hN0 : N ≠ 0) {Y : Set (ι → ℂ)} (hT : ∀ t, ∀ y ∈ Y, torusAct ψ t y ∈ Y)
    (h0 : ∀ y ∈ Y, ∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) (hY : ∀ y ∈ Y, IsSubmanifoldAt Y y)
    {w : QuotIndex ψ → ℂ} (hw : w ∈ quotCone ψ N Y) : IsSubmanifoldAt (quotCone ψ N Y) w := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_mem_quotCone h0 hw
  set z : (QuotIndex ψ → ℂ) → ι → ℂ := fun w i => w (a, some i) / w (a, none) with hz
  have hzw : z w ∈ Y := ((mem_quotCone_iff hN hN0 hT a ha).1 hw).1
  have hz1 : ∀ w, w (a, none) ≠ 0 → w ∈ quotCone ψ N Y → quotMap ψ N (z w) (a, none) = 1 :=
    fun w ha hw => Finset.prod_eq_one fun j _ => by
      rw [hz]
      simp only [((mem_quotCone_iff hN hN0 hT a ha).1 hw).2.1 j, div_self ha, one_pow]
  have hzc : ContDiffAt ℂ 1 z w := contDiffAt_pi.2 fun i =>
    (contDiff_apply ℂ ℂ _).contDiffAt.div (contDiff_apply ℂ ℂ _).contDiffAt ha
  obtain ⟨r, hr, hrY, hYr⟩ := (hY _ hzw).exists_retract hzw
  have hrz : r (z w) = z w := hYr.self_of_nhds hzw
  have hq : ContDiffAt ℂ 1 (fun v => quotMap ψ N (r (z v))) w :=
    (contDiff_quotMap N).contDiffAt.comp w (hr.comp w hzc)
  have hqa : ContDiffAt ℂ 1 (fun v => quotMap ψ N (r (z v)) (a, none)) w := contDiffAt_pi.1 hq _
  have hq0 : quotMap ψ N (r (z w)) (a, none) ≠ 0 := by
    rw [hrz, hz1 w ha hw]
    exact one_ne_zero
  have hne : ∀ᶠ v : QuotIndex ψ → ℂ in 𝓝 w, v (a, none) ≠ 0 :=
    (continuous_apply _).continuousAt.eventually_ne ha
  refine isSubmanifoldAt_of_retract hw (r := fun v =>
    (v (a, none) / quotMap ψ N (r (z v)) (a, none)) • quotMap ψ N (r (z v)))
    (((contDiff_apply ℂ ℂ _).contDiffAt.div hqa hq0).smul hq) ?_ ?_
  · filter_upwards [hzc.continuousAt.eventually hrY, hne,
      hqa.continuousAt.eventually_ne hq0] with v h1 h2 h3
    exact ⟨Units.mk0 _ (div_ne_zero h2 h3), _, h1, rfl⟩
  · filter_upwards [hzc.continuousAt.eventually hYr, hne] with v h1 h2 h3
    obtain ⟨h4, -, h5⟩ := (mem_quotCone_iff hN hN0 hT a h2).1 h3
    rw [h1 h4, hz1 v h2 h3, div_one]
    exact h5.symm

/-- **Sections of a torus quotient.**  Near each of its points the cone of the quotient maps to the
given set, so that every point near it lies on the line of the image.  Coordinates that are
transverse on the set, composed with this map, are transverse on the cone. -/
theorem exists_section_quotCone [Fintype (QuotIndex ψ)] {N : ℕ} (hN : ∀ i j, ψ i j ≤ N)
    (hN0 : N ≠ 0) {Y : Set (ι → ℂ)} (hT : ∀ t, ∀ y ∈ Y, torusAct ψ t y ∈ Y)
    (h0 : ∀ y ∈ Y, ∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) (hY : ∀ y ∈ Y, IsSubmanifoldAt Y y)
    {w : QuotIndex ψ → ℂ} (hw : w ∈ quotCone ψ N Y) :
    ∃ z : (QuotIndex ψ → ℂ) → ι → ℂ, ContDiffAt ℂ 1 z w ∧
      (∀ᶠ v in 𝓝 w, v ∈ quotCone ψ N Y →
        z v ∈ Y ∧ ∃ c : ℂˣ, v = (c : ℂ) • quotMap ψ N (z v)) ∧
      ∀ {κ : Type} (p : κ → ι), IsTransverseAt Y (fun k y => y (p k)) (z w) →
        IsTransverseAt (quotCone ψ N Y) (fun k v => z v (p k)) w := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_mem_quotCone h0 hw
  obtain ⟨hzw, hwa, hwz⟩ := (mem_quotCone_iff hN hN0 hT a ha).1 hw
  set z : (QuotIndex ψ → ℂ) → ι → ℂ := fun w i => w (a, some i) / w (a, none) with hz
  have hzc : ContDiffAt ℂ 1 z w := contDiffAt_pi.2 fun i =>
    (contDiff_apply ℂ ℂ _).contDiffAt.div (contDiff_apply ℂ ℂ _).contDiffAt ha
  refine ⟨z, hzc, ?_, fun p hp => (isSubmanifoldAt_quotCone hN hN0 hT h0 hY hw).isTransverseAt
    fun b => ?_⟩
  · filter_upwards [(continuous_apply _).continuousAt.eventually_ne ha] with v hv hvC
    obtain ⟨h1, -, h2⟩ := (mem_quotCone_iff hN hN0 hT a hv).1 hvC
    exact ⟨h1, Units.mk0 _ hv, h2⟩
  obtain ⟨γ, u, hγ0, hγ, hγY, hu⟩ := hp.exists_curve hzw b
  have hΓ0 : w (a, none) • quotMap ψ N (γ 0) = w := by rw [hγ0]; exact hwz.symm
  have hΓ : HasDerivAt (fun s => w (a, none) • quotMap ψ N (γ s))
      (w (a, none) • fderiv ℂ (quotMap ψ N) (γ 0) u) 0 :=
    (((contDiff_quotMap (ψ := ψ) N).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
      hγ).const_smul (w (a, none))
  refine ⟨_, _, hΓ0, hΓ, hγY.mono fun s hs => ⟨Units.mk0 _ ha, _, hs, rfl⟩, fun k hk => ?_⟩
  -- the derivative along the curve in the cone is the one along the curve in the given set
  have h1 : HasDerivAt (fun s => z (w (a, none) • quotMap ψ N (γ s)) (p k))
      (fderiv ℂ (fun v => z v (p k)) w (w (a, none) • fderiv ℂ (quotMap ψ N) (γ 0) u)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := fun v => z v (p k)) 0 ?_ hΓ
    rw [hΓ0]
    exact ((contDiffAt_pi.1 hzc (p k)).differentiableAt one_ne_zero).hasFDerivAt
  have hza : ∀ j, γ 0 (a j) = 1 := fun j => by rw [hγ0, hz]; simp only [hwa j, div_self ha]
  have hγi : ∀ i, HasDerivAt (fun s => γ s i) (u i) 0 := hasDerivAt_pi.1 hγ
  let R : ℂ → ℂ := fun s => (∏ j, γ s (a j) ^ ((N : ℤ) - ψ (p k) j).toNat) / ∏ j, γ s (a j) ^ N
  have hR : DifferentiableAt ℂ R 0 := by
    have h2 : ∀ i, DifferentiableAt ℂ (fun s => γ s i) 0 := fun i => (hγi i).differentiableAt
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) ?_
    simp [hza]
  have h2 : HasDerivAt (fun s => z (w (a, none) • quotMap ψ N (γ s)) (p k)) (u (p k)) 0 := by
    convert! (hγi (p k)).mul hR.hasDerivAt using 1
    · funext s
      simp only [hz, R, Pi.smul_apply, smul_eq_mul, quotMap, mul_div_mul_left _ _ ha, mul_div_assoc]
      rfl
    · simp [R, hza, hγ0, show z w (p k) = 0 from hk]
  rw [h1.unique h2, ← hu k hk, (hasFDerivAt_apply _ _).fderiv]
  rfl

end FurtherNotions.WeightFiltration
