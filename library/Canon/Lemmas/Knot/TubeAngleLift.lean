/-
The solid angle of a knot against the angle of a tube whose parallel does not link the knot.
-/
import Canon.Lemmas.Knot.LinkingPotential
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The solid angle in a tube with unlinked parallel

Let `T` be a tube around a knot `K` of `ℝ³ = EuclideanSpace ℝ (Fin 3)` whose parallel
`t ↦ T 0 (t, 1)` has Gauss linking integral `0` with the knot.  Off the core of the tube the solid
angle of the knot, a map to the circle `ℝ / 4π`, winds once around each meridian and not at all
along the parallels.  So does twice the angle of the disc coordinate, up to the sign of the tube;
the difference of the two therefore has a continuous real lift on the tube minus its core.

## Main results

* `Knot.sub_eq_linkingIntegral_of_coe_eq_solidAngleAt`: a continuous real lift of the solid angle
  of a closed curve `C` along a curve `γ` missing `C` increases over `[0, 2π]` by the Gauss
  linking integral of `C` and `γ`.
* `Knot.Tube.exists_continuousOn_solidAngleAt_eq_arg_add`: in a tube whose parallel does not
  link the knot, the solid angle of the knot is, off the core, the class of `2σ arg w + u` for a
  sign `σ` and a real function `u` that is continuous on the tube minus its core.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

/-- A continuous real lift of the solid angle of the closed curve `C` along a curve `γ` that
misses `C` increases over the interval `[0, 2π]` by the Gauss linking integral of `C` and `γ`. -/
theorem sub_eq_linkingIntegral_of_coe_eq_solidAngleAt {C γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C) (hp : Function.Periodic C (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    (hne : ∀ u t, C u ≠ γ t)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ v, (φ v : AddCircle (4 * Real.pi)) = solidAngleAt C (γ v)) :
    φ (2 * Real.pi) - φ 0 = linkingIntegral C γ := by
  obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt hC hp hγ hne
  have key := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
    (f := φ) (g := F) hφ.continuousOn hF.continuousOn (c := solidAngleAt C (γ 0))
    (fun x _ => by rw [h, hFΩ]; abel) (mem_univ (2 * Real.pi)) (mem_univ 0)
  rw [← hF2]
  linarith

namespace Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- In a tube whose parallel does not link the knot, the solid angle of the knot is, off the
core, twice the angle of the disc coordinate, up to the sign `σ` of the tube, plus a continuous
real function. -/
theorem exists_continuousOn_solidAngleAt_eq_arg_add (T : Tube K)
    (hT : linkingIntegral (K 0) (fun t => T 0 (t, 1)) = 0) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn u (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → solidAngleAt (K 0) (T 0 (t, w)) =
        ((2 * σ * Complex.arg w + u (T 0 (t, w)) : ℝ) : AddCircle (4 * Real.pi)) := by
  have hC : ContDiff ℝ 1 (K 0) :=
    (contMDiff_iff_contDiff.1 (K.contMDiff 0)).of_le (by simp)
  have hTsm : ContDiff ℝ 1 (T 0) := (T.contDiff_apply 0).of_le (by simp)
  -- the tube minus its core, parametrized by the plane through the exponential
  set b : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => T 0 (p.1, Complex.exp p.2) with hb
  have hbc : Continuous b :=
    (T.continuous 0).comp (continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd))
  have hbK : ∀ p, b p ∈ (range (K 0))ᶜ := fun p =>
    T.apply_mem_compl_range 0 p.1 (Complex.exp_ne_zero _)
  have hbo : IsOpenMap b := (T.isOpenMap 0).comp (IsOpenMap.id.prodMap Complex.isOpenMap_exp)
  have hΩ : ContinuousOn (solidAngleAt (K 0)) (range (K 0))ᶜ :=
    continuousOn_solidAngleAt hC (K.periodic 0)
  -- a continuous real lift of the solid angle on the plane
  let g : C(ℝ × ℂ, AddCircle (4 * Real.pi)) :=
    ⟨fun p => solidAngleAt (K 0) (b p), hΩ.comp_continuous hbc hbK⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (4 * Real.pi)).existsUnique_continuousMap_lifts g (0, 0) e₀ he₀
  have hGΩ : ∀ p, (G p : AddCircle (4 * Real.pi)) = solidAngleAt (K 0) (b p) := fun p =>
    congrFun hG p
  -- the lift is periodic in the direction of the knot
  have hper1 : ∀ (t : ℝ) (ζ : ℂ), G (t + 2 * Real.pi, ζ) = G (t, ζ) := by
    intro t ζ
    have h1 := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun p : ℝ × ℂ => G (p.1 + 2 * Real.pi, p.2)) (g := G)
      (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun p _ => by
        rw [hGΩ, hGΩ]
        simp only [hb]
        rw [T.periodic 0, sub_self])
      (mem_univ (t, ζ)) (mem_univ (0, 0))
    have h2 := sub_eq_linkingIntegral_of_coe_eq_solidAngleAt hC (K.periodic 0)
      (γ := fun t => T 0 (t, 1)) (hTsm.comp (contDiff_id.prodMk contDiff_const))
      (fun u t h => T.apply_mem_compl_range 0 t one_ne_zero ⟨u, h⟩)
      (φ := fun v => G (v, 0)) (by fun_prop)
      (fun v => by rw [hGΩ]; simp only [hb, Complex.exp_zero])
    simp only [zero_add] at h1 h2
    linarith
  -- along the meridians it increases by `4π` or `-4π`
  set s : ℝ := Real.sign (T.coreFrameDet 0) with hs
  have hper2 : ∀ (t : ℝ) (ζ : ℂ),
      G (t, ζ + 2 * Real.pi * Complex.I) = G (t, ζ) + 4 * Real.pi * s := by
    intro t ζ
    have h1 := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun p : ℝ × ℂ => G (p.1, p.2 + 2 * Real.pi * Complex.I)) (g := G)
      (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun p _ => by
        rw [hGΩ, hGΩ]
        simp only [hb]
        rw [Complex.exp_periodic, sub_self])
      (mem_univ (t, ζ)) (mem_univ (0, 0))
    have h2 := sub_eq_linkingIntegral_of_coe_eq_solidAngleAt hC (K.periodic 0)
      (γ := T.meridian 0 0) (contMDiff_iff_contDiff.1 ((T.meridian 0).contMDiff 0) |>.of_le
        (by simp))
      (fun u t h => T.apply_mem_compl_range 0 0 (Complex.exp_ne_zero _) ⟨u, h⟩)
      (φ := fun v => G (0, v * Complex.I)) (by fun_prop)
      (fun v => by rw [hGΩ]; rfl)
    rw [T.linkingIntegral_meridian 0] at h2
    simp only [zero_add, Complex.ofReal_zero, zero_mul] at h1 h2
    have h3 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h3] at h2
    linarith
  -- the sign of the tube
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (σ : ℝ) = s := by
    rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero 0) with h | h
    · exact ⟨-1, Or.inr rfl, by rw [hs, h]; simp⟩
    · exact ⟨1, Or.inl rfl, by rw [hs, h]; simp⟩
  -- the difference with twice the angle, on the plane
  set H : ℝ × ℂ → ℝ := fun p => G p - 2 * σ * p.2.im with hH
  have hHc : Continuous H := by fun_prop
  have hH1 : ∀ ζ : ℂ, Function.Periodic (fun t : ℝ => H (t, ζ)) (2 * Real.pi) := by
    intro ζ t
    simp only [hH]
    rw [hper1]
  have hH2 : ∀ t : ℝ, Function.Periodic (fun ζ : ℂ => H (t, ζ)) (2 * Real.pi * Complex.I) :=
    fun t ζ => by
      have him : (ζ + 2 * Real.pi * Complex.I).im = ζ.im + 2 * Real.pi := by simp
      simp only [hH]
      rw [hper2, hσs, him]
      ring
  have hfac : ∀ p q, b p = b q → H p = H q := by
    rintro ⟨t, ζ⟩ ⟨t', ζ'⟩ h
    obtain ⟨-, hexp, k, hk⟩ := T.apply_eq_iff.1 h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have e1 : H (t' + k * (2 * Real.pi), ζ) = H (t', ζ) := (hH1 ζ).int_mul k t'
    have e2 : H (t', ζ' + m * (2 * Real.pi * Complex.I)) = H (t', ζ') := (hH2 t').int_mul m ζ'
    have hm' : ζ = ζ' + m * (2 * Real.pi * Complex.I) := hm
    have hk' : t = t' + k * (2 * Real.pi) := by
      have : t - t' = k * (2 * Real.pi) := hk
      linarith
    rw [hk', e1, hm', e2]
  -- the function on the tube
  set u : EuclideanSpace ℝ (Fin 3) → ℝ := Function.extend b H 0 with hu
  have hub : ∀ p, u (b p) = H p := fun p =>
    Function.FactorsThrough.extend_apply (fun p q h => hfac p q h) 0 p
  refine ⟨σ, hσ, u, ?_, fun t w hw => ?_⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hx : T 0 (t, w) = b (t, Complex.log w) := by
      simp only [hb]
      rw [Complex.exp_log hw]
    rw [hx]
    refine ContinuousAt.continuousWithinAt ?_
    refine Tendsto.mono_left ?_ (hbo.nhds_le (t, Complex.log w))
    rw [tendsto_map'_iff, hub]
    exact (hHc.tendsto _).congr fun p => (hub p).symm
  · have hx : T 0 (t, w) = b (t, Complex.log w) := by
      simp only [hb]
      rw [Complex.exp_log hw]
    rw [hx, hub, ← hGΩ]
    simp only [hH, Complex.log_im]
    congr 1
    ring

end Tube

end Knot
