/-
Maps into the surface given by coordinates of the boundary torus.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.FractionalLoop

/-!
# Maps given by coordinates of the torus

Where a band reads in the torus through coordinates with invertible derivative, a map into the
surface that reads there through other coordinates factors through the band smoothly.  So a map
that reads everywhere through coordinates with invertible derivative, periodic and injective up
to the period, is a band, as soon as bands like that cover the points it takes.

## Main definitions

* `KnotFloer.SurgeryFormula.IsCoordinatesAt`: a band reads through coordinates at a point.

## Main results

* `KnotFloer.SurgeryFormula.exists_factor_coordinates`: the factorisation.
* `KnotFloer.SurgeryFormula.isBand_of_coordinates`: the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y}

/-- *The band `B` reads at `q₀` through the coordinates `R`*, with invertible derivative, and
these are there the point `c` up to periods. -/
structure IsCoordinatesAt (T : Knot.Tube K) (ι : S → Y) (B : ℝ × ℝ → S) (R : ℝ × ℝ → ℝ × ℝ)
    (q₀ c : ℝ × ℝ) : Prop where
  isBand : IsBand B
  mem : |q₀.2| < 1
  contDiff : ContDiff ℝ ∞ R
  injective : Injective (fderiv ℝ R q₀)
  read : ∀ z : ℝ × ℝ, |z.2| < 1 → ι (B z) = torusPoint T (R z).1 (R z).2
  period : ∃ k l : ℤ, c = R q₀ + ((k : ℝ) * (2 * π), (l : ℝ) * (2 * π))

variable {G B : ℝ × ℝ → S} {H R : ℝ × ℝ → ℝ × ℝ} {p q₀ : ℝ × ℝ}

/-- **The factorisation through a band.** -/
theorem exists_factor_coordinates (hι : Injective ι) (hH : ContDiff ℝ ∞ H)
    (hG : ∀ z, ι (G z) = torusPoint T (H z).1 (H z).2)
    (h : IsCoordinatesAt T ι B R q₀ (H p)) :
    ∃ r : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ r p ∧ r p = q₀ ∧ G =ᶠ[𝓝 p] B ∘ r ∧
      (fderiv ℝ R q₀).comp (fderiv ℝ r p) = fderiv ℝ H p := by
  obtain ⟨k, l, hkl⟩ := h.period
  set v : ℝ × ℝ := ((k : ℝ) * (2 * π), (l : ℝ) * (2 * π))
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ R q₀).toLinearMap h.injective).toContinuousLinearEquiv
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hR := h.contDiff.contDiffAt (x := q₀)
  have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ R q₀ := by ext <;> rfl
  have hRd : HasFDerivAt R (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) q₀ := by
    rw [he]
    exact (hR.differentiableAt hn).hasFDerivAt
  set g := hR.localInverse hRd hn with hg
  set r : ℝ × ℝ → ℝ × ℝ := fun z => g (H z - v) with hr
  have hp : H p - v = R q₀ := by rw [hkl, add_sub_cancel_right]
  have hrs : ContDiffAt ℝ ∞ r p := by
    refine ContDiffAt.comp p ?_ ((hH.sub contDiff_const).contDiffAt)
    rw [hp]
    exact hR.to_localInverse hRd hn
  have hrp : r p = q₀ := by rw [hr]; simp only [hp, hg, hR.localInverse_apply_image hRd hn]
  have hev : ∀ᶠ z in 𝓝 p, R (r z) = H z - v := by
    have h1 := (hR.hasStrictFDerivAt' hRd hn).eventually_right_inverse
    have h2 : Tendsto (fun z => H z - v) (𝓝 p) (𝓝 (R q₀)) :=
      hp ▸ (hH.sub contDiff_const).continuous.tendsto p
    exact h2.eventually h1
  refine ⟨r, hrs, hrp, ?_, ?_⟩
  · filter_upwards [hev, hrs.continuousAt.preimage_mem_nhds ((isOpen_lt (by fun_prop :
      Continuous fun z : ℝ × ℝ => |z.2|) continuous_const).mem_nhds
        (show |(r p).2| < 1 by rw [hrp]; exact h.mem))] with z hz hz1
    refine hι ((hG z).trans ?_)
    rw [comp_apply, h.read _ hz1, hz]
    exact torusPoint_eq_iff.2 ⟨⟨k, by simp [v]⟩, l, by simp [v]⟩
  · have h1 : HasFDerivAt (fun z => R (r z))
        ((fderiv ℝ R q₀).comp (fderiv ℝ r p)) p := by
      refine HasFDerivAt.comp (g := R) p ?_ (hrs.differentiableAt hn).hasFDerivAt
      rw [hrp]
      exact (hR.differentiableAt hn).hasFDerivAt
    exact h1.unique ((((hH.differentiable hn p).hasFDerivAt).sub_const v).congr_of_eventuallyEq hev)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **The band of coordinates.** -/
theorem isBand_of_coordinates (hι : Injective ι) (hH : ContDiff ℝ ∞ H)
    (hG : ∀ z, ι (G z) = torusPoint T (H z).1 (H z).2)
    (hper : ∀ s t, ∃ k l : ℤ, H (s + 2 * π, t) = H (s, t) + ((k : ℝ) * (2 * π), (l : ℝ) * (2 * π)))
    (hsep : ∀ z z' : ℝ × ℝ, |z.2| < 1 → |z'.2| < 1 → ∀ k l : ℤ,
      H z = H z' + ((k : ℝ) * (2 * π), (l : ℝ) * (2 * π)) →
      z.2 = z'.2 ∧ ∃ i : ℤ, z.1 - z'.1 = i * (2 * π))
    (hinj : ∀ z : ℝ × ℝ, |z.2| < 1 → Injective (fderiv ℝ H z))
    (hcover : ∀ z, ∃ B R q₀, IsCoordinatesAt T ι B R q₀ (H z)) : IsBand G := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := fun z => by
    obtain ⟨B, R, q₀, h⟩ := hcover z
    obtain ⟨r, hr, -, he, -⟩ := exists_factor_coordinates hι hH hG h
    exact ((h.isBand.contMDiff _).comp z hr.contMDiffAt).congr_of_eventuallyEq he
  refine ⟨hsm, fun s t => hι ?_, fun z hz => ?_, fun z z' hz hz' e => ?_⟩
  · obtain ⟨k, l, e⟩ := hper s t
    rw [hG, hG, e]
    exact torusPoint_eq_iff.2 ⟨⟨k, rfl⟩, l, rfl⟩
  · obtain ⟨B, R, q₀, h⟩ := hcover z
    obtain ⟨r, hr, hrz, he, hd⟩ := exists_factor_coordinates hι hH hG h
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hsm y) ?_
    set D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G z
    have hD : D = (bandDeriv B (r z)).comp (fderiv ℝ r z) := by
      simp only [D, he.mfderiv_eq, mfderiv_comp z (h.isBand.contMDiff.mdifferentiableAt (by simp))
        (hr.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      rfl
    have hi : Injective D := fun a b e => by
      refine hinj z hz ?_
      rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at e
      rw [← hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        h.isBand.bandDeriv_injective (hrz ▸ h.mem) e]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩
  · have e' := congrArg ι e
    rw [hG, hG] at e'
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e'
    exact hsep z z' hz hz' k l (Prod.ext hk hl)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
