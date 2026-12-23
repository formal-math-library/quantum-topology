/-
Maps to the circle with one regular fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegularSides
import Canon.Manifold.Period

/-!
# Maps to the circle with one regular fibre

Two maps of a manifold to the circle are regular over `1`, and have the same connected fibre there.
Then they differ by the exponential of a function, possibly after a reflection of the circle.

## Main results

* `InstantonKnot.sameClassOn_or_conj`
-/

open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  {θ η : Y → ℂ}

/-- Where a map to the circle is regular over `1`, its imaginary part is regular. -/
theorem mfderiv_im_ne_zero (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ θ) {y : Y} (h1 : θ y = 1)
    (hr : Manifold.angularForm (𝓡 n) θ y ≠ 0) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (θ y).im) y ≠ 0 := fun h0 => hr <| by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h2 : (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) θ y (v 0)).im = 0 := by
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) Complex.imCLM (θ y) :=
      Complex.imCLM.differentiableAt.mdifferentiableAt
    have h4 := mfderiv_comp_apply y h3 (hθ.mdifferentiableAt (by simp)) (v 0)
    rw [mfderiv_eq_fderiv, Complex.imCLM.fderiv] at h4
    exact h4.symm.trans (DFunLike.congr_fun h0 (v 0))
  show (2 * Real.pi)⁻¹ * (conj (θ y) * (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) θ y (v 0))).im = 0
  rw [h1, map_one, one_mul]
  exact mul_eq_zero_of_right _ h2

variable [IsManifold (𝓡 n) ∞ Y]

/-- **Maps to the circle with one regular fibre**, which is connected, have one class, possibly
after a reflection. -/
theorem sameClassOn_or_conj (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1)
    (hr : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 n) θ y ≠ 0) (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ η)
    (h1' : ∀ y, ‖η y‖ = 1) (hr' : ∀ y, η y = 1 → Manifold.angularForm (𝓡 n) η y ≠ 0)
    (h : ∀ y, θ y = 1 ↔ η y = 1) (hc : IsPreconnected {y | θ y = 1}) :
    SameClassOn univ θ η ∨ SameClassOn univ (fun y => conj (θ y)) η := by
  have hsides {ζ : Y → ℂ} (hζ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ ζ)
      (hr : ∀ y, ζ y = 1 → Manifold.angularForm (𝓡 n) ζ y ≠ 0) {y : Y} (hy : ζ y = 1) {W : Set Y}
      (hW : W ∈ 𝓝 y) : ∃ N ⊆ W, N ∈ 𝓝 y ∧ IsConnected (N ∩ {x | 0 < (ζ x).im}) ∧
        IsConnected (N ∩ {x | (ζ x).im < 0}) :=
    exists_isConnected_sides (Complex.imCLM.contDiff.contMDiff.comp hζ).contMDiffAt
      (show (ζ y).im = 0 by rw [hy, Complex.one_im]) (mfderiv_im_ne_zero hζ hy (hr y hy)) hW
  have hre {ζ : Y → ℂ} (hζ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ ζ) {y : Y} (hy : ζ y = 1) :
      ∀ᶠ x in 𝓝 y, 0 < (ζ x).re :=
    continuousAt_const.eventually_lt (Complex.continuous_re.comp hζ.continuous).continuousAt
      (by simp [hy])
  let P (y : Y) : Prop := ∀ᶠ x in 𝓝 y, SignType.sign (η x).im = SignType.sign (θ x).im
  let Q (y : Y) : Prop := ∀ᶠ x in 𝓝 y, SignType.sign (η x).im = -SignType.sign (θ x).im
  have hPQ : ∀ y, θ y = 1 → P y ∨ Q y := fun y hy => by
    refine eventually_sign_eq (Complex.continuous_im.comp hη.continuous) ?_ (fun W hW => ?_)
      fun W hW => ?_
    · filter_upwards [hre hθ hy, hre hη ((h y).1 hy)] with x hx hx'
      rw [← eq_one_iff_im_eq_zero (h1 x) hx, h]
      exact eq_one_iff_im_eq_zero (h1' x) hx'
    · obtain ⟨N, hN, hN', h2, h3⟩ := hsides hθ hr hy hW
      exact ⟨N, hN, hN', h2.isPreconnected, h3.isPreconnected⟩
    · obtain ⟨N, hN, -, ⟨⟨x, hx, hx'⟩, -⟩, ⟨z, hz, hz'⟩, -⟩ := hsides hη hr' ((h y).1 hy) hW
      exact ⟨⟨x, hN hx, hx'⟩, z, hN hz, hz'⟩
  have hne : ∀ y, θ y = 1 → P y → ¬Q y := fun y hy hp hq => by
    obtain ⟨N, hN, -, ⟨⟨x, hx, hx'⟩, -⟩, -⟩ := hsides hθ hr hy (hp.and hq)
    have := (hN hx).1.symm.trans (hN hx).2
    rw [sign_pos hx'] at this
    exact absurd this (by decide)
  have hall : (∀ y, θ y = 1 → P y) ∨ ∀ y, θ y = 1 → Q y := by
    by_contra! hcon
    obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := hcon
    obtain ⟨x, hx, hxP, hxQ⟩ := hc {y | P y} {y | Q y} isOpen_setOfPred_eventually_nhds
      isOpen_setOfPred_eventually_nhds hPQ ⟨z, hz, (hPQ z hz).resolve_right hz'⟩
      ⟨y, hy, (hPQ y hy).resolve_left hy'⟩
    exact hne x hx hxP hxQ
  refine hall.imp (fun hP => .of_sign hθ.continuous h1 hη.continuous h1' (fun y _ => h y)
    fun y _ hy => hP y hy) fun hQ => ?_
  have hθ1 (y : Y) : conj (θ y) = 1 ↔ θ y = 1 := map_eq_one_iff _ (starRingEnd ℂ).injective
  refine .of_sign (Complex.continuous_conj.comp hθ.continuous)
    (fun y => (RCLike.norm_conj _).trans (h1 y)) hη.continuous h1' (fun y _ => (hθ1 y).trans (h y))
    fun y _ hy => ?_
  filter_upwards [hQ y ((hθ1 y).1 hy)] with x hx
  rw [hx, Complex.conj_im, Left.sign_neg]

end FurtherProofs.InstantonKnot
