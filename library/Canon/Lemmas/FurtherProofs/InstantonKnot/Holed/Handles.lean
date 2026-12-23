/-
The circles on the handles of a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TwistedSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusSection

/-!
# Circles on handles

A map of a surface to the circle turns along some handles and is constant off them.  Then the points
with the value `1 / 2` are one circle on each handle.

## Main result

* `FurtherProofs.InstantonKnot.exists_isCircleSystem`: these circles.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

/-- The map turns on the middle circle of a handle. -/
theorem surjective_mfderiv_of_handle {p : ℂ → B} (hp : IsHoledTorus I p) {θ : B → FlatTorus 1}
    (hθ : ContMDiff I (𝓡 1) ∞ θ) {t : ℝ} (h : ∀ᶠ s in 𝓝 (1 / 2 : ℝ),
      θ (p ⟨t, s⟩) = FlatTorus.proj (.single 0 (staircase s))) :
    Surjective (mfderiv I (𝓡 1) θ (p ⟨t, 1 / 2⟩)) := by
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv I (𝓡 1) θ (p ⟨t, 1 / 2⟩)
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun s : ℝ => (⟨t, s⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have h2 := ((hp.isLocalDiffeomorphAt _ (mk_half_mem_holedPlane t).2).contMDiffAt.comp (1 / 2 : ℝ)
    (h1 _)).mdifferentiableAt (by simp)
  let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I (p ∘ fun s : ℝ => (⟨t, s⟩ : ℂ)) (1 / 2)
  have h3 : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun s : ℝ => θ (p ⟨t, s⟩)) (1 / 2) (A.comp D) :=
    (hθ.mdifferentiableAt (by simp)).hasMFDerivAt.comp _ h2.hasMFDerivAt
  let v : EuclideanSpace ℝ (Fin 1) := .single 0 1
  have h4 : HasFDerivAt (fun s => staircase s • v) (.toSpanSingleton ℝ ((6 : ℝ) • v)) (1 / 2) :=
    (hasDerivAt_staircase_half.smul_const v).hasFDerivAt
  have h5 : HasMFDerivAt (𝓡 1) (𝓡 1) FlatTorus.proj (staircase (1 / 2) • v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
    FlatTorus.mfderiv_proj _ ▸
      ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp)).hasMFDerivAt
  have h6 := hasMFDerivAt_unique h3 ((HasMFDerivAt.comp (1 / 2 : ℝ) (f := fun s => staircase s • v)
    h5 h4.hasMFDerivAt).congr_of_eventuallyEq (h.mono fun s hs => hs.trans ?_))
  · have h7 : A (D 1) = (6 : ℝ) • v :=
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h6).trans (one_smul ℝ _)
    refine fun w : EuclideanSpace ℝ (Fin 1) => ⟨((w 0 / 6) • D 1 : E), (map_smul A _ _).trans ?_⟩
    rw [h7, smul_smul, div_mul_cancel₀ _ (by norm_num)]
    ext i
    simp [v, Subsingleton.elim i 0]
  · refine congrArg FlatTorus.proj ?_
    ext i
    simp [v, Subsingleton.elim i 0]

/-- **The circles** on the handles with the coordinates `p k`. -/
theorem exists_isCircleSystem [T2Space B] {ι : Type*} {p : ι → ℂ → B}
    (hp : ∀ k, IsHoledTorus I (p k)) {θ : B → FlatTorus 1} (hθ : ContMDiff I (𝓡 1) ∞ θ)
    (h1 : ∀ x, θ x = FlatTorus.proj (.single 0 (1 / 2)) ↔ ∃ k, ∃ t : ℝ, p k ⟨t, 1 / 2⟩ = x)
    (h2 : ∀ k, ∀ t : ℝ, ∀ᶠ s in 𝓝 (1 / 2 : ℝ),
      θ (p k ⟨t, s⟩) = FlatTorus.proj (.single 0 (staircase s)))
    (h3 : ∀ k l, k ≠ l → ∀ t : ℝ, p l ⟨t, 1 / 2⟩ ∉ p k '' holedPlane) :
    ∃ β φ, IsCircleSystem I θ β φ ∧ ∀ k x, (x ∈ p k '' holedPlane → ∃ s : ℝ, |s| ≤ 3 / 8 ∧
      (⟨s, 0⟩ : ℂ) ∈ holedPlane ∧ p k ⟨s, 0⟩ = x) → φ k x = 1 := by
  choose f c hf hc hfc _ hcon hreg hcp hfp hf' using fun k => exists_map_with_section (hp k).swap
  have h4 (k : ι) (ζ : Circle) : ∃ t : ℝ, p k ⟨t, 1 / 2⟩ = c k ζ := by
    obtain ⟨t, rfl⟩ := exp_two_pi_mul_surjective ζ
    exact ⟨_, (hcp k t).symm⟩
  have h5 (k : ι) (t : ℝ) : c k (Circle.exp (2 * Real.pi * (t + 1 / 2))) = p k ⟨t, 1 / 2⟩ :=
    (hcp k _).trans (by rw [add_sub_cancel_right])
  have h6 (k : ι) (x : B) (hx : x ∉ p k '' holedPlane) : f k x = -1 :=
    hf' k x fun ⟨z, hz, e⟩ => hx ⟨⟨z.im, z.re⟩, fun m n => (hz n m).symm, e⟩
  have hn (ζ : Circle) : -1 * (-1 * ζ) = ζ := by rw [neg_one_mul, neg_one_mul, neg_neg]
  refine ⟨fun k ζ => c k (-1 * ζ), fun k x => -1 * f k x, ⟨hθ, fun k => ?_, fun k => ?_,
    fun k ζ => ?_, fun {k l} hkl ζ => ?_, fun k l hkl => ?_, fun x => ?_, fun k ζ => ?_,
    fun k => ?_, fun {k x} hx h0 => ?_⟩, fun k x hx => ?_⟩
  · exact (hc k).comp (contMDiff_const.mul contMDiff_id)
  · exact contMDiff_const.mul (hf k)
  · rw [hfc k, hn]
  · obtain ⟨t, ht⟩ := h4 l (-1 * ζ)
    rw [← ht, h6 k _ (h3 k l hkl t), neg_one_mul, neg_neg]
  · refine disjoint_left.2 ?_
    rintro _ ⟨ζ, rfl⟩ ⟨ξ, h⟩
    obtain ⟨t, ht⟩ := h4 k (-1 * ζ)
    obtain ⟨s, hs⟩ := h4 l (-1 * ξ)
    exact h3 k l hkl s ⟨⟨t, 1 / 2⟩, (mk_half_mem_holedPlane t).2, ht.trans (h.symm.trans hs.symm)⟩
  · refine (h1 x).trans (exists_congr fun k => ⟨?_, ?_⟩)
    · rintro ⟨t, rfl⟩
      exact ⟨-1 * Circle.exp (2 * Real.pi * (t + 1 / 2)), (congrArg (c k) (hn _)).trans (h5 k t)⟩
    · rintro ⟨ζ, rfl⟩
      exact h4 k _
  · obtain ⟨t, ht⟩ := h4 k (-1 * ζ)
    rw [← ht]
    exact surjective_mfderiv_of_handle (hp k) hθ (h2 k t)
  · simpa using hcon k
  · refine hreg k x (by rw [← hn (f k x), hx, neg_one_mul, neg_neg]) ?_
    have h7 := (Manifold.contMDiff_circle_coe.comp
      (contMDiff_const.mul (hf k) : ContMDiff I (𝓡 1) ∞ fun x => -1 * f k x)).mdifferentiableAt
        (x := x) (by simp)
    have h8 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun x => ((-1 * f k x : Circle) : ℂ)) x 0 :=
      h0 ▸ h7.hasMFDerivAt
    exact (h8.neg.congr_of_eventuallyEq (.of_forall fun y => by simp)).mfderiv.trans neg_zero
  · suffices h : f k x = -1 by
      show -1 * f k x = 1
      rw [h, neg_one_mul, neg_neg]
    by_cases hx' : x ∈ p k '' holedPlane
    · obtain ⟨s, hs, hs', rfl⟩ := hx hx'
      have h7 := hfp k ⟨0, s⟩ fun m n => (hs' n m).symm
      rwa [sectionAngle_eq_of_abs_le (m := 0) (n := 0) (by norm_num) (by simpa using hs),
        Int.cast_zero, zero_add, exp_two_pi_mul_half] at h7
    · exact h6 k x hx'

end FurtherProofs.InstantonKnot
