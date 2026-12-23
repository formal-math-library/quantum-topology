/-
The zeros of the combing of a presented framing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanStart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The zeros of the combing of a presented framing

When a framing is presented by a framed Heegaard diagram, the pair of zeros in the disc around the
singular point of the combing consists of the two points at which the model field is vertical: there
the fans of the handlebodies arrive along the normal of the surface. So the fans of the diagram are
fans up to homotopy.

## Main results

* `exists_isSidePinned`: a framing with a fan is pinned on its side.
* `hasLooseFan_upper`, `hasLooseFan_lower`: the fans of a presented framing are fans up to homotopy.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold AdditionalLemmas.Hennings
open IsPresentedFraming (IsFan IsPresentedIn fanInversion fanVelocity modelCombing)
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {h : M → ℝ} {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M}
  {χ Θ : EuclideanSpace ℝ (Fin 3) → M} {H S : Set M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

omit [IsManifold I ∞ M] in
/-- The velocity of a closed curve has the period `2π`. -/
theorem frameVelocity_add_two_pi {c : Circle → M} {τ : ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)) :
    frameVelocity F c (τ + 2 * π) = frameVelocity F c τ := by
  have h1 : (fun s : ℝ => c (Circle.exp s)) ∘ (fun s : ℝ => s + 2 * π) =
      fun s => c (Circle.exp s) := by
    funext s
    simp [Circle.exp_add]
  have h2 : ∀ {p p' : M}, p = p' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F p).symm w = (F p').symm w := by
    rintro p _ rfl w
    rfl
  have h3 : HasDerivAt (fun s : ℝ => s + 2 * π) 1 τ := (hasDerivAt_id τ).add_const _
  have h4 := (hc.mdifferentiableAt (x := τ + 2 * π) (by simp)).hasMFDerivAt.comp τ
    h3.hasFDerivAt.hasMFDerivAt
  rw [h1] at h4
  refine Eq.trans ?_ (h2 (show c (Circle.exp (τ + 2 * π)) = c (Circle.exp τ) from congrFun h1 τ) _)
  refine congrArg (F (c (Circle.exp (τ + 2 * π)))).symm ?_
  have h5 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h4.mfderiv
  refine Eq.trans ?_ h5.symm
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) (τ + 2 * π)) (one_smul ℝ 1).symm

/-- The sign of the first coordinate of a vector is that of the cosine of its angle. -/
theorem isAngle_fst {x y a : ℝ} (h : IsAngle x y a) :
    ∃ r : ℝ, 0 < r ∧ x = r * Real.cos (2 * π * a) := by
  refine ⟨_, h.2, ?_⟩
  linear_combination x * (-Real.sin_sq_add_cos_sq (2 * π * a)) + Real.sin (2 * π * a) * h.1

omit [IsManifold I ∞ M] in
/-- **The combing leaves the base point of a circle along the circle**, on both sides. -/
theorem exists_leaves {c : Circle → M} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hθ : ∃ m : ℤ, θ = m + 1 / 2) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, 0 < frameVelocity F c τ 0 ∧ frameVelocity F c (-τ) 0 < 0 := by
  obtain ⟨hsm, -, -, hang, h0, h1, -⟩ := hc
  obtain ⟨m, rfl⟩ := hθ
  have hcos : Continuous fun a : ℝ => Real.cos (2 * π * a) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < Real.cos (2 * π * ϑ τ) := by
    have h2 := (hcos.tendsto 0).comp h0
    simp only [mul_zero, Real.cos_zero] at h2
    exact h2.eventually (lt_mem_nhds one_pos)
  have hneg : ∀ᶠ τ in 𝓝[<] (2 * π), Real.cos (2 * π * ϑ τ) < 0 := by
    have h2 := (hcos.tendsto (m + 1 / 2)).comp h1
    have h3 : Real.cos (2 * π * (m + 1 / 2)) = -1 := by
      rw [show 2 * π * ((m : ℝ) + 1 / 2) = π + m * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_pi]
    rw [h3] at h2
    exact h2.eventually (gt_mem_nhds (by norm_num))
  have hneg' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Real.cos (2 * π * ϑ (-τ + 2 * π)) < 0 := by
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun τ : ℝ => -τ + 2 * π) (𝓝[>] 0)
      (𝓝[<] (2 * π))).eventually hneg
    · have h2 : Tendsto (fun τ : ℝ => -τ + 2 * π) (𝓝 0) (𝓝 (-0 + 2 * π)) :=
        (continuous_neg.add continuous_const).tendsto 0
      rw [neg_zero, zero_add] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      simpa using hτ
  obtain ⟨δ, hδ, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hpos.and hneg').and (Ioo_mem_nhdsGT Real.two_pi_pos))
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨⟨a, b⟩, hτ2⟩ := hall hτ
  have hsign : ∀ s ∈ Ioo 0 (2 * π), ∃ r : ℝ, 0 ≤ r ∧
      frameVelocity F c s 0 * r = Real.cos (2 * π * ϑ s) := fun s hs => by
    obtain ⟨r, hr, he⟩ := isAngle_fst (hang s hs).1
    exact ⟨_, div_nonneg (Real.sqrt_nonneg _) hr.le, by rw [← mul_div_assoc, he,
      mul_div_cancel_left₀ _ hr.ne']⟩
  constructor
  · obtain ⟨r, hr, he⟩ := hsign τ hτ2
    exact pos_of_mul_pos_left (he ▸ a) hr
  · rw [← frameVelocity_add_two_pi hsm]
    obtain ⟨r, hr, he⟩ := hsign (-τ + 2 * π) ⟨by linarith [hτ2.2], by linarith [hτ2.1]⟩
    exact neg_of_mul_neg_left (he ▸ b) hr

/-- A framing with a fan on the side `σ` whose combing has no other zeros than those of a framed
diagram is pinned on this side. -/
theorem exists_isSidePinned {γ' : Fin g → Circle → M} (hF : IsFraming o F) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0)
    (hrot : ∀ j, ∃ (θ : ℝ) (ϑ ψ : ℝ → ℝ) (ψ₀ : ℝ), IsCircleRotation F h (γ j) σ ϑ ψ θ ψ₀ ∧
      ∃ m : ℤ, θ = m + 1 / 2)
    (hother : ∀ i, σ * frameGradient F h (γ' i 1) 0 ≤ 0)
    (hzeros : ∃ χ' : EuclideanSpace ℝ (Fin 3) → M, IsOppositePair o F h χ' ∧
      ∀ p, h p = 0 → IsCombingZero F h p →
        (∃ i, p = γ' i 1) ∨ (∃ j, p = γ j 1) ∨ p ∈ χ' '' unitDisc)
    (hχ : ContMDiff (𝓡 3) I ∞ χ) (hpres : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hsgn : ∀ v, (h (χ v) ≤ 0 ↔ v 2 ≤ 0) ∧ (0 ≤ h (χ v) ↔ 0 ≤ v 2))
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ (i : Fin g) (z : Circle), χ v ≠ γ' i z ∧ χ v ≠ γ i z)
    (hmodel : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
      F (χ v) (EuclideanSpace.single 0 1) = c • mfderiv (𝓡 3) I χ v (modelCombing v))
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ) :
    ∃ δ > 0, IsSidePinned h σ γ χ δ F := by
  have hbij : ∀ v, Function.Bijective (mfderiv (𝓡 3) I χ v) := fun v => by
    obtain ⟨A, hA, -⟩ := hpres v
    rw [← funext hA]
    exact A.bijective
  have hq₀ : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    have h1 : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ = |σ / 2| := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
    rw [h1]
    rcases hσ with rfl | rfl <;> norm_num [abs_div]
  obtain ⟨hz, hpos⟩ := isCombingZero_of_isFan hF hσ hχ hbij hh hreg hsgn
    (fun p hp => ⟨by simp [hp], by simp [hp]⟩) (fun v hv j => (hoff v hv j 1).2) (hmodel _ hq₀) hΘ
  choose θ ϑ ψ ψ₀ hrot hθ using hrot
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ∀ τ ∈ Ioo 0 δ,
      0 < frameVelocity F (γ j) τ 0 ∧ frameVelocity F (γ j) (-τ) 0 < 0 := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨δ, hδ, hall⟩ := exists_leaves (hrot j) (hθ j)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' τ hτ using hall τ ⟨hτ.1, hτ.2.trans hδ'.2⟩
  obtain ⟨δ, hall, hδ⟩ := (hδ.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun j => ?_, hall, fun v hv => hmodel v (norm_le_one_of_mem_startBall hσ hv),
    fun v hv hv2 i hi => inner_frame_vertical_of_mem_startBall hF hσ hχ (fun v => (hbij v).1)
      (fun v hv => ?_) (fun v hv j => (hoff v hv j 1).2) hΘ hv hv2 hi, fun p hp hpz hppos => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3⟩ := hrot j
    exact ⟨⟨h1, h2⟩, h3⟩
  · have hv0 : h (χ v) = 0 := le_antisymm ((hsgn v).1.2 hv.le) ((hsgn v).2.2 hv.ge)
    simp [hv0]
  · obtain ⟨χ', ⟨χu, χl, -, -, hu, hl, hpair⟩, hall'⟩ := hzeros
    have key : ∀ q, h q = 0 → IsCombingZero F h q → 0 < σ * frameGradient F h q 0 →
        (∀ j, q ≠ γ j 1) → q = χu 0 ∨ q = χl 0 := fun q hq hqz hqpos hqγ => by
      rcases hall' q hq hqz with ⟨i, rfl⟩ | ⟨j, rfl⟩ | hq'
      · exact absurd hqpos (hother i).not_gt
      · exact absurd rfl (hqγ j)
      · exact hpair.subset ⟨hq', hqz⟩
    by_cases hpγ : ∃ j, γ j 1 = p
    · exact .inl hpγ
    · refine .inr ⟨!₂[0, σ / 2, 0], Metric.mem_closedBall_self (by norm_num), ?_⟩
      have h1 := key p hp hpz hppos fun j hj => hpγ ⟨j, hj.symm⟩
      have h2 := key _ (le_antisymm ((hsgn _).1.2 (by simp)) ((hsgn _).2.2 (by simp))) hz hpos
        fun j => (hoff _ hq₀ j 1).2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · exact h2
      · rw [h2] at hpos
        nlinarith [mul_pos hpos hppos, mul_pos hu (neg_pos.2 hl)]
      · rw [h2] at hpos
        nlinarith [mul_pos hpos hppos, mul_pos hu (neg_pos.2 hl)]
      · exact h2

variable [T2Space M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}

/-- **The fan of the upper handlebody of a presented framing is a fan up to homotopy.** -/
theorem hasLooseFan_upper (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hzeros : ∃ χ' : EuclideanSpace ℝ (Fin 3) → M, IsOppositePair o F h χ' ∧
      ∀ p, h p = 0 → IsCombingZero F h p →
        (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ' '' unitDisc)
    (hp : IsPresentedIn o F H₁ H₂ α β χ) : HasLooseFan o h 1 β χ F := by
  obtain ⟨hχ, -, hpres, hsgn, hoff, hmodel, ⟨Θ, hΘ⟩, -⟩ := hp
  have h1 : {p | 0 ≤ (1 : ℝ) * h p} = H₂ := by simp [hc.eq_upper]
  have h2 : {p | (1 : ℝ) * h p ≤ 0} = H₁ := by simp [hc.eq_lower]
  rw [← h1, ← h2] at hΘ
  obtain ⟨δ, hδ, hpin⟩ := exists_isSidePinned (γ' := α) hc.isFraming (.inl rfl) hc.contMDiff
    hc.regular (fun j => by
      obtain ⟨ψ₀, -, hr, hθ, -⟩ := hc.upper j
      exact ⟨_, _, _, ψ₀, hr, hθ⟩) (fun i => by
      obtain ⟨ψ₀, -, ⟨-, -, -, -, -, -, -, -, -, -, -, hi⟩, -⟩ := hc.lower i
      linarith) hzeros hχ hpres
      (fun v => ⟨by simpa [hc.eq_lower] using (hsgn v).1, by simpa [hc.eq_upper] using (hsgn v).2⟩)
      hoff hmodel hΘ
  exact hasLooseFan_of_isFan hc.isFraming hδ hpin hΘ

/-- **The fan of the lower handlebody of a presented framing is a fan up to homotopy.** -/
theorem hasLooseFan_lower (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hzeros : ∃ χ' : EuclideanSpace ℝ (Fin 3) → M, IsOppositePair o F h χ' ∧
      ∀ p, h p = 0 → IsCombingZero F h p →
        (∃ i, p = β i 1) ∨ (∃ j, p = α j 1) ∨ p ∈ χ' '' unitDisc)
    (hp : IsPresentedIn o F H₁ H₂ α β χ) : HasLooseFan o h (-1) α χ F := by
  obtain ⟨hχ, -, hpres, hsgn, hoff, hmodel, -, ⟨Θ, hΘ⟩⟩ := hp
  have h1 : {p | 0 ≤ (-1 : ℝ) * h p} = H₁ := by simp [hc.eq_lower]
  have h2 : {p | (-1 : ℝ) * h p ≤ 0} = H₂ := by simp [hc.eq_upper]
  rw [← h1, ← h2, ← neg_div] at hΘ
  obtain ⟨δ, hδ, hpin⟩ := exists_isSidePinned (γ' := β) hc.isFraming (.inr rfl) hc.contMDiff
    hc.regular (fun j => by
      obtain ⟨ψ₀, -, hr, hθ, -⟩ := hc.lower j
      exact ⟨_, _, _, ψ₀, hr, hθ⟩) (fun i => by
      obtain ⟨ψ₀, -, ⟨-, -, -, -, -, -, -, -, -, -, -, hi⟩, -⟩ := hc.upper i
      linarith) hzeros hχ hpres
      (fun v => ⟨by simpa [hc.eq_lower] using (hsgn v).1, by simpa [hc.eq_upper] using (hsgn v).2⟩)
      (fun v hv i z => (hoff v hv i z).symm) hmodel hΘ
  exact hasLooseFan_of_isFan hc.isFraming hδ hpin hΘ

end FurtherProofs.KuperbergFramed
