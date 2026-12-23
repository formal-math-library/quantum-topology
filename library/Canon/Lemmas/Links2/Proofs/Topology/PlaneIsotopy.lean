/-
Isotopy of subsets of the plane with compact support.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Published2.AmbientIsotopy.Supported
import Canon.Published2.LevelIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Isotopic subsets of the plane

In the proofs two subsets of the plane are isotopic in a set `E`, `Jordan.IsotopicIn`, if a
continuous family of homeomorphisms, from the identity on, moves points of a compact subset of `E`
alone and carries the one subset onto the other at its end. In official terms the end is isotopic
to the identity relative to the complement of a compact subset of `E`, for every `E`.

The official relation `Published2.AmbientIsotopy.SetIsotopicIn` asks for smooth isotopies. It is
stronger: a line and a line with a corner are isotopic, but not smoothly.

## Main results

* `Published2.Links.Topology.isotopicIn_iff`
* `Published2.Links.Topology.isotopicIn_of_setIsotopicIn`
* `Published2.Links.Topology.exists_isotopicIn_not_setIsotopicIn`
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.Topology

/-- A jointly continuous family of homeomorphisms of the plane that fixes the points off a compact
set is an isotopy. -/
theorem isLevelIsotopy_of_compact {K : unitInterval → ℂ ≃ₜ ℂ}
    (hK : Continuous fun p : unitInterval × ℂ => K p.1 p.2) {A : Set ℂ} (hA : IsCompact A)
    (hfix : ∀ t, ∀ z ∉ A, K t z = z) : IsLevelIsotopy fun t => K t := by
  have hc : Continuous fun p : unitInterval × ℂ => (p.1, K p.1 p.2) := continuous_fst.prodMk hK
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc, ?_, ?_, ?_⟩
  · refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩).isClosedMap
    refine (isCompact_univ.prod (hA.union (hC.image continuous_snd))).of_isClosed_subset
      (hC.isClosed.preimage hc) fun p hp => ⟨trivial, ?_⟩
    by_cases hpA : p.2 ∈ A
    · exact .inl hpA
    · exact .inr ⟨_, hp, hfix _ _ hpA⟩
  · rintro ⟨s, z⟩ ⟨t, w⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact Prod.ext rfl ((K s).injective h)
  · rintro ⟨t, w⟩
    exact ⟨(t, (K t).symm w), Prod.ext rfl ((K t).apply_symm_apply w)⟩

/-- Subsets of the plane are isotopic in `E` in the sense of the proofs exactly when a homeomorphism
that is isotopic to the identity relative to the complement of a compact subset of `E` carries the
first onto the second. -/
theorem isotopicIn_iff (E S T : Set ℂ) : Jordan.IsotopicIn E S T ↔ ∃ A ⊆ E, IsCompact A ∧
    ∃ f : ℂ ≃ₜ ℂ, LevelIsotopicRel Aᶜ (Homeomorph.refl ℂ) f ∧ f '' S = T := by
  constructor
  · rintro ⟨K, hK, h0, h1, A, hA, hAE, hfix⟩
    exact ⟨A, hAE, hA, K 1, ⟨fun t => K t, isLevelIsotopy_of_compact hK hA hfix,
      congrArg DFunLike.coe h0, rfl, hfix⟩, h1⟩
  · rintro ⟨A, hAE, hA, f, ⟨h, hh, h0, h1, hfix⟩, hf⟩
    have hK : ∀ t w, (hh.homeomorph.symm (t, w)).1 = t := fun t w =>
      congrArg Prod.fst (hh.homeomorph.apply_symm_apply (t, w))
    let K : unitInterval → ℂ ≃ₜ ℂ := fun t =>
      { toFun := h t
        invFun := fun w => (hh.homeomorph.symm (t, w)).2
        left_inv := fun z => congrArg Prod.snd (hh.homeomorph.symm_apply_apply (t, z))
        right_inv := fun w => by
          have := congrArg Prod.snd (hh.homeomorph.apply_symm_apply (t, w))
          rwa [← Prod.mk.eta (p := hh.homeomorph.symm (t, w)), hK] at this
        continuous_toFun := (hh.continuous.comp (Continuous.prodMk_right t)).snd
        continuous_invFun :=
          (hh.homeomorph.symm.continuous.comp (Continuous.prodMk_right t)).snd }
    refine ⟨K, hh.continuous.snd, Homeomorph.ext (congrFun h0), ?_, A, hA, hAE, hfix⟩
    rw [← hf]
    exact congrArg (· '' S) h1

/-- A smooth isotopy of the plane with compact support is a topological one. -/
theorem isotopicIn_of_setIsotopicIn {E S T : Set ℂ}
    (h : AmbientIsotopy.SetIsotopicIn 𝓘(ℝ, ℂ) E S T) : Jordan.IsotopicIn E S T := by
  obtain ⟨F, ⟨A, hAE, hA, hfix⟩, hF⟩ := h
  refine ⟨fun t => (F.stage t).toHomeomorph, ?_, Homeomorph.ext fun z => ?_, hF, A, hA, hAE,
    fun t => hfix t⟩
  · exact (F.track.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).snd
  · exact congrArg Prod.snd (F.track_zero z)

/-- A push of the plane upwards near the origin. -/
noncomputable def push (z : ℂ) : ℂ := ((max 0 (1 - ‖z‖) / 2 : ℝ) : ℂ) * Complex.I

/-- The push moves near points by nearly the same vector. -/
theorem norm_push_sub_le (z w : ℂ) : ‖push z - push w‖ ≤ 1 / 2 * ‖z - w‖ := by
  rw [push, push, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div, abs_two]
  have h1 := abs_max_sub_max_le_abs (1 - ‖z‖) (1 - ‖w‖) 0
  have h2 := abs_norm_sub_norm_le z w
  rw [max_comm 0, max_comm 0]
  rw [show 1 - ‖z‖ - (1 - ‖w‖) = -(‖z‖ - ‖w‖) by ring, abs_neg] at h1
  linarith

/-- The stages of the push. -/
noncomputable def pushStage (t : unitInterval) : ℂ ≃ₜ ℂ :=
  ApproximatesLinearOn.toHomeomorph (fun z : ℂ => z + (t : ℝ) • push z)
    (f' := ContinuousLinearEquiv.refl ℝ ℂ) (c := 1 / 2)
    (fun z _ w _ => by
      have h : z + (t : ℝ) • push z - (w + (t : ℝ) • push w) - (z - w) =
          (t : ℝ) • (push z - push w) := by
        rw [smul_sub]
        abel
      change ‖z + (t : ℝ) • push z - (w + (t : ℝ) • push w) - (z - w)‖ ≤ _
      rw [h, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (norm_push_sub_le z w))
    (.inr (by
      rw [show ((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ) = .id ℝ ℂ from rfl,
        ContinuousLinearMap.nnnorm_id, inv_one]
      exact NNReal.half_lt_self one_ne_zero))

/-- The stage at time `t` adds `t` times the push. -/
theorem pushStage_apply (t : unitInterval) (z : ℂ) : pushStage t z = z + (t : ℝ) • push z := rfl

/-- A differentiable curve that runs on a line with a corner stops at the corner. -/
theorem eq_zero_of_hasDerivAt {u : ℝ → ℂ} {D : ℂ} {x : ℝ} (hu : HasDerivAt u D x)
    (h : ∀ s, (u s).im = max 0 (1 - |(u s).re|) / 2) (h0 : (u x).re = 0) : D = 0 := by
  have him : HasDerivAt (fun s => (u s).im) D.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu
  have hre : HasDerivAt (fun s => (u s).re) D.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu
  have h1 : D.im = 0 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s => by
    simp only [h, h0, abs_zero, sub_zero, zero_le_one, sup_of_le_right]
    exact div_le_div_of_nonneg_right (max_le zero_le_one (by linarith [abs_nonneg (u s).re]))
      zero_le_two) him
  have h2 : HasDerivAt (fun s => |(u s).re|) 0 x := by
    refine (((him.const_mul 2).const_sub 1).congr_deriv (by simp [h1])).congr_of_eventuallyEq ?_
    have hlt : ∀ᶠ s in 𝓝 x, |(u s).re| < 1 :=
      hre.continuousAt.abs.eventually_lt continuousAt_const (by simp [h0])
    filter_upwards [hlt] with s hs
    rw [h, max_eq_right (by linarith)]
    ring
  have h3 : HasDerivAt (fun s => (u s).re) 0 x := by
    rw [hasDerivAt_iff_isLittleO] at h2 ⊢
    simpa [h0] using h2
  exact Complex.ext (hre.unique h3) h1

/-- The line is pushed onto a line with a corner by a topological isotopy, but by no smooth one. -/
theorem exists_isotopicIn_not_setIsotopicIn : ∃ S T : Set ℂ, Jordan.IsotopicIn univ S T ∧
    ¬ AmbientIsotopy.SetIsotopicIn 𝓘(ℝ, ℂ) univ S T := by
  refine ⟨{z | z.im = 0}, pushStage 1 '' {z | z.im = 0}, ⟨pushStage, ?_, ?_, rfl,
    Metric.closedBall 0 1, isCompact_closedBall 0 1, subset_univ _, fun t z hz => ?_⟩, ?_⟩
  · have : Continuous push := by
      unfold push
      fun_prop
    simp only [pushStage_apply]
    fun_prop
  · ext z
    simp [pushStage_apply]
  · have : 1 < ‖z‖ := by simpa using hz
    simp [pushStage_apply, push, max_eq_left (sub_nonpos.2 this.le)]
  · rintro ⟨F, -, hF⟩
    set g := F.stage 1
    have hg : Differentiable ℝ g := (contMDiff_iff_contDiff.1 g.contMDiff).differentiable (by simp)
    have hg' : Differentiable ℝ g.symm :=
      (contMDiff_iff_contDiff.1 g.symm.contMDiff).differentiable (by simp)
    have hcorner : ∀ s : ℝ, (g s).im = max 0 (1 - |(g s).re|) / 2 := fun s => by
      obtain ⟨z, hz, hzs⟩ := hF.subset (mem_image_of_mem g (Complex.ofReal_im s))
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
      rw [← hzs, pushStage_apply, hz', push]
      simp
    obtain ⟨w, hw, hw0⟩ := hF.symm.subset (mem_image_of_mem (pushStage 1) Complex.zero_im)
    have hw' : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw)
    have hd : HasDerivAt (fun s : ℝ => g s) (fderiv ℝ g w.re 1) w.re :=
      (hg _).hasFDerivAt.comp_hasDerivAt _ Complex.ofRealCLM.hasDerivAt
    have h0 := eq_zero_of_hasDerivAt hd hcorner (by
      rw [← hw', hw0, pushStage_apply, push]
      simp)
    have h1 := (hg' _).hasFDerivAt.comp_hasDerivAt _ hd
    rw [h0, map_zero] at h1
    have h2 := h1.unique ((Complex.ofRealCLM.hasDerivAt (x := w.re)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => g.symm_apply_apply s))
    simp at h2

end Published2.Links.Topology
