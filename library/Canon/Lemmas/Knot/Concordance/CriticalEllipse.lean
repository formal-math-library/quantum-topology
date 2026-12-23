/-
The level curve around a nondegenerate minimum or maximum of the height of a slab map.
-/
import Canon.Lemmas.Knot.Concordance.LevelLink
import Canon.Lemmas.Knot.Concordance.PlaneConic
import Canon.Lemmas.Knot.InsertComponent

/-!
# The level curve around a minimum or a maximum

Let `F` be a slab map, for example a concordance, which, near a point `c` of the parameter
plane, is affine in the space coordinate and quadratic in the height:
`F (c + w) = (x₀ + A w, σ + B w w / 2)` with a definite bilinear form `B`.  The levels of `F`
close to `σ`, on the side of the sign of `B`, contain a small ellipse around `c`.  This file
parametrizes the ellipse (`Knot.conic`) and shows that the level link of such a level is the
level link of a modified map, which has no point of this level near `c`, together with the
ellipse as one more component (`Knot.IsLevelLink.exists_insertNth_conic`).
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace Knot

/-- A continuous bilinear form on the plane is the combination of its values on the basis
vectors. -/
theorem bilin_apply_eq (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (v w : ℝ × ℝ) :
    B v w = v.1 * w.1 * B (1, 0) (1, 0) + v.1 * w.2 * B (1, 0) (0, 1) +
      v.2 * w.1 * B (0, 1) (1, 0) + v.2 * w.2 * B (0, 1) (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The discriminant `α γ - β ^ 2` of the quadratic form `w ↦ B w w` of a continuous bilinear
form on the plane, where `B w w = α t ^ 2 + 2 β t u + γ u ^ 2` for `w = (t, u)`. -/
def discr (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) : ℝ :=
  B (1, 0) (1, 0) * B (0, 1) (0, 1) - ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2) ^ 2

/-- The quadratic form of a continuous bilinear form on the plane, in coordinates. -/
theorem bilin_apply_self (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ) :
    B w w = B (1, 0) (1, 0) * w.1 ^ 2 +
      2 * ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2) * w.1 * w.2 + B (0, 1) (0, 1) * w.2 ^ 2 := by
  rw [bilin_apply_eq]
  ring

/-- A positive definite bilinear form on the plane has positive first coefficient and positive
discriminant. -/
theorem discr_pos_of_pos {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    0 < B (1, 0) (1, 0) ∧ 0 < discr B := by
  have h1 : 0 < B (1, 0) (1, 0) := hB (1, 0) (by simp)
  refine ⟨h1, ?_⟩
  have h2 := hB ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2, -B (1, 0) (1, 0)) (by
    intro h
    have := congrArg Prod.snd h
    simp at this
    exact h1.ne' this)
  rw [bilin_apply_self] at h2
  have h3 : B (1, 0) (1, 0) * ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2) ^ 2 +
      2 * ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2) * ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2) *
        -B (1, 0) (1, 0) + B (0, 1) (0, 1) * (-B (1, 0) (1, 0)) ^ 2 =
      B (1, 0) (1, 0) * discr B := by
    unfold discr
    ring
  rw [h3] at h2
  exact (mul_pos_iff_of_pos_left h1).1 h2

/-- The quadratic form of a bilinear form on the plane is bounded below by a multiple of the sum
of squares of the coordinates. -/
theorem discr_mul_le (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ) :
    discr B * (w.1 ^ 2 + w.2 ^ 2) ≤ (B (1, 0) (1, 0) + B (0, 1) (0, 1)) * B w w := by
  rw [bilin_apply_self B w, PlaneConic.add_mul_quad]
  unfold discr
  nlinarith [sq_nonneg (B (1, 0) (1, 0) * w.1 + (B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2 * w.2),
    sq_nonneg ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2 * w.1 + B (0, 1) (0, 1) * w.2)]

/-- The level curve `B w w = 2 η` of a definite bilinear form `B` on the plane, for `η` of the
sign of `B`: an ellipse about the origin, parametrized by the circle in the direction of the
Hamiltonian field of `w ↦ B w w / 2`. -/
def conic (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (η θ : ℝ) : ℝ × ℝ :=
  PlaneConic.point (B (1, 0) (1, 0)) ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2) (B (0, 1) (0, 1)) η θ

/-- The parametrization of the ellipse is smooth. -/
theorem contDiff_conic (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (η : ℝ) : ContDiff ℝ ∞ (conic B η) :=
  PlaneConic.contDiff_point _ _ _ _

/-- The parametrization of the ellipse has period `2 π`. -/
theorem periodic_conic (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (η : ℝ) :
    Function.Periodic (conic B η) (2 * Real.pi) :=
  PlaneConic.periodic_point _ _ _ _

variable {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {η : ℝ}

/-- The points of the ellipse lie on the level `2 η` of the quadratic form. -/
theorem apply_conic (hD : 0 < discr B) (hη : 0 < η / B (1, 0) (1, 0)) (θ : ℝ) :
    B (conic B η θ) (conic B η θ) = 2 * η := by
  rw [bilin_apply_self]
  exact PlaneConic.quad_point hD hη θ

/-- Every point of the level `2 η` of the quadratic form is a point of the ellipse. -/
theorem exists_conic_eq (hD : 0 < discr B) (hη : 0 < η / B (1, 0) (1, 0)) {w : ℝ × ℝ}
    (h : B w w = 2 * η) : ∃ θ, w = conic B η θ := by
  rw [bilin_apply_self] at h
  exact PlaneConic.exists_point_eq hD hη h

/-- The parametrization of the ellipse is injective on the circle. -/
theorem exists_int_of_conic_eq (hD : 0 < discr B) (hη : 0 < η / B (1, 0) (1, 0)) {θ θ' : ℝ}
    (h : conic B η θ = conic B η θ') : ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) :=
  PlaneConic.exists_int_of_point_eq hD hη h

/-- The derivative of the quadratic function `p ↦ σ + B (p - c) (p - c) / 2`. -/
theorem hasFDerivAt_const_add_quadratic (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (c : ℝ × ℝ) (σ : ℝ)
    (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => σ + B (q - c) (q - c) / 2)
      ((2 : ℝ)⁻¹ • (B (p - c) + B.flip (p - c))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).sub_const c
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => B (q - c))
      (B.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    B.hasFDerivAt.comp p h1
  have h3 := h2.clm_apply h1
  have h4 := (h3.const_smul (2 : ℝ)⁻¹).const_add σ
  refine h4.congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  · ext <;> simp [ContinuousLinearMap.flip_apply]
  · simp [div_eq_inv_mul]

/-- The Hamiltonian vector of a function which, near the point `p`, is the quadratic function
`q ↦ σ + B (q - c) (q - c) / 2`. -/
theorem hamiltonian_of_eventuallyEq_quadratic {g : ℝ × ℝ → ℝ} {c p : ℝ × ℝ} {σ : ℝ}
    (h : g =ᶠ[𝓝 p] fun q => σ + B (q - c) (q - c) / 2) :
    hamiltonian g p =
      ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2 * (p - c).1 + B (0, 1) (0, 1) * (p - c).2,
        -(B (1, 0) (1, 0) * (p - c).1 + (B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2 * (p - c).2)) := by
  have h1 : fderiv ℝ g p = (2 : ℝ)⁻¹ • (B (p - c) + B.flip (p - c)) := by
    rw [h.fderiv_eq]
    exact (hasFDerivAt_const_add_quadratic B c σ p).fderiv
  simp only [hamiltonian, h1, smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [bilin_apply_eq B (p - c) (0, 1), bilin_apply_eq B (0, 1) (p - c),
    bilin_apply_eq B (p - c) (1, 0), bilin_apply_eq B (1, 0) (p - c)]
  ext
  · simp only
    ring
  · simp only
    ring

/-- The velocity of the ellipse is a positive multiple of the Hamiltonian vector of a function
which, near the ellipse translated to `c`, is `q ↦ σ + B (q - c) (q - c) / 2`. -/
theorem hasDerivAt_conic {g : ℝ × ℝ → ℝ} {c : ℝ × ℝ} {σ : ℝ} (hD : 0 < discr B) (θ : ℝ)
    (h : g =ᶠ[𝓝 (c + conic B η θ)] fun q => σ + B (q - c) (q - c) / 2) :
    HasDerivAt (fun θ => c + conic B η θ)
      ((1 / √(discr B)) • hamiltonian g (c + conic B η θ)) θ := by
  rw [hamiltonian_of_eventuallyEq_quadratic h, add_sub_cancel_left]
  exact (PlaneConic.hasDerivAt_point hD θ).const_add c

/-- The velocity of the ellipse vanishes nowhere. -/
theorem deriv_conic_ne_zero (hD : 0 < discr B) (hη : 0 < η / B (1, 0) (1, 0)) (θ : ℝ) :
    deriv (conic B η) θ ≠ 0 := by
  have hη0 : η ≠ 0 := by
    rintro rfl
    simp at hη
  have h1 := PlaneConic.hasDerivAt_point (η := η) hD θ
  have hκ : 0 < √(discr B) := Real.sqrt_pos.2 hD
  have h2 := PlaneConic.quad_point hD hη θ
  intro h0
  have h3 : deriv (conic B η) θ = _ := h1.deriv
  rw [h3, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact (one_div_pos.2 hκ).ne' h0
  · have h4 := congrArg Prod.fst h0
    have h5 := congrArg Prod.snd h0
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h4 h5
    apply hη0
    linear_combination (-(1 : ℝ) / 2) * h2 +
      ((PlaneConic.point (B (1, 0) (1, 0)) ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2)
        (B (0, 1) (0, 1)) η θ).1 / 2) * h5 +
      ((PlaneConic.point (B (1, 0) (1, 0)) ((B (1, 0) (0, 1) + B (0, 1) (1, 0)) / 2)
        (B (0, 1) (0, 1)) η θ).2 / 2) * h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ × ℝ → E × ℝ}
  {S : Set ℝ}

/-- **A level through the normal form of a minimum or a maximum.**  Let the slab map `F` over `S`
be affine in space and quadratic in the height on the square of radius `ρ` about `c`, with
definite second order part `B`, and let `η` have the sign of `B`, with `σ + η ∈ S`.  Let `F'` be
a map invariant under the deck translations which agrees with `F` outside the squares of radius
`ρ' < ρ` about the deck translates of `c` and has no point of height `σ + η` in the square of
radius `ρ`.  Then a level link of `F'` at the height `σ + η`, together with the ellipse
`B w w = 2 η` about `c` as the component `j₀`, is a level link of `F` at this height. -/
theorem IsLevelLink.exists_insertNth_conic (hF : IsSlabMap F S)
    (hF' : ∀ (p : ℝ × ℝ) (k : ℤ), F' (p + deck k) = F' p) {c : ℝ × ℝ} {ρ ρ' : ℝ} (hρ' : ρ' < ρ)
    {x₀ : E} {A : ℝ × ℝ →L[ℝ] E} (hA : Function.Injective A) {σ : ℝ} (hσ : σ + η ∈ S)
    (hNF : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = (x₀ + A w, σ + B w w / 2))
    (hFF' : ∀ p, (∀ k : ℤ, ρ' < ‖p - (c + deck k)‖) → F' p = F p)
    (hempty : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → (F' (c + w)).2 ≠ σ + η)
    (hD : 0 < discr B) (hη : 0 < η / B (1, 0) (1, 0)) (hsmall : ∀ θ, ‖conic B η θ‖ < ρ)
    {n : ℕ} {L₁ : Link 𝓘(ℝ, E) E n} {γ₁ : Fin n → ℝ → ℝ × ℝ}
    (h₁ : IsLevelLink F' (σ + η) L₁ γ₁) (j₀ : Fin (n + 1)) :
    ∃ L₂ : Link 𝓘(ℝ, E) E (n + 1), (∀ i t, L₂ (j₀.succAbove i) t = L₁ i t) ∧
      (∀ t, L₂ j₀ t = x₀ + A (conic B η t)) ∧
      IsLevelLink F (σ + η) L₂
        (j₀.insertNth (α := fun _ => ℝ → ℝ × ℝ) (fun t => c + conic B η t) γ₁) := by
  -- the old lifts stay away from the squares
  have hout : ∀ i s (k : ℤ), ρ < ‖γ₁ i s - (c + deck k)‖ := by
    intro i s k
    by_contra hle
    rw [not_lt] at hle
    apply hempty _ hle
    have e : c + (γ₁ i s - (c + deck k)) = γ₁ i s + deck (-k) := by
      rw [deck_neg]
      abel
    rw [e, hF', h₁.apply]
  have hFγ : ∀ i s, F (γ₁ i s) = (L₁ i s, σ + η) := fun i s => by
    rw [← hFF' _ fun k => hρ'.trans (hout i s k), h₁.apply]
  have heq : ∀ i s, (fun p => (F' p).2) =ᶠ[𝓝 (γ₁ i s)] fun p => (F p).2 := by
    intro i s
    filter_upwards [Metric.ball_mem_nhds (γ₁ i s) (sub_pos.2 hρ')] with p hp
    have hp' : ‖p - γ₁ i s‖ < ρ - ρ' := by rwa [Metric.mem_ball, dist_eq_norm] at hp
    rw [hFF' p fun k => ?_]
    have h1 : ‖γ₁ i s - (c + deck k)‖ ≤ ‖p - (c + deck k)‖ + ‖p - γ₁ i s‖ := by
      have h2 : γ₁ i s - (c + deck k) = (p - (c + deck k)) - (p - γ₁ i s) := by abel
      rw [h2]
      exact norm_sub_le _ _
    linarith [hout i s k]
  -- the height is quadratic near the ellipse
  have hquad : ∀ θ, (fun p => (F p).2) =ᶠ[𝓝 (c + conic B η θ)]
      fun q => σ + B (q - c) (q - c) / 2 := by
    intro θ
    filter_upwards [Metric.ball_mem_nhds (c + conic B η θ) (sub_pos.2 (hsmall θ))] with p hp
    have hp' : ‖p - (c + conic B η θ)‖ < ρ - ‖conic B η θ‖ := by
      rwa [Metric.mem_ball, dist_eq_norm] at hp
    have h1 : ‖p - c‖ ≤ ρ := by
      have h2 : p - c = (p - (c + conic B η θ)) + conic B η θ := by abel
      rw [h2]
      exact (norm_add_le _ _).trans (by linarith)
    have h3 := hNF (p - c) h1
    rw [add_sub_cancel] at h3
    show (F p).2 = _
    rw [h3]
  have hFC : ∀ θ, F (c + conic B η θ) = (x₀ + A (conic B η θ), σ + η) := fun θ => by
    rw [hNF _ (hsmall θ).le, apply_conic hD hη]
    ring_nf
  -- the new component
  have hC : ContDiff ℝ ∞ fun θ => x₀ + A (conic B η θ) :=
    contDiff_const.add (A.contDiff.comp (contDiff_conic B η))
  have hper : Function.Periodic (fun θ => x₀ + A (conic B η θ)) (2 * Real.pi) := fun θ => by
    show x₀ + A (conic B η (θ + 2 * Real.pi)) = x₀ + A (conic B η θ)
    rw [periodic_conic B η θ]
  have hderiv : ∀ θ, deriv (fun θ => x₀ + A (conic B η θ)) θ ≠ 0 := by
    intro θ
    have h1 : HasDerivAt (fun θ => x₀ + A (conic B η θ)) (A (deriv (conic B η) θ)) θ :=
      (A.hasFDerivAt.comp_hasDerivAt θ
        ((contDiff_conic B η).differentiable (by simp) θ).hasDerivAt).const_add x₀
    rw [h1.deriv]
    intro h0
    exact deriv_conic_ne_zero hD hη θ (hA (by rw [h0, map_zero]))
  have hinj : ∀ s t, (fun θ => x₀ + A (conic B η θ)) s = (fun θ => x₀ + A (conic B η θ)) t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h =>
    exists_int_of_conic_eq hD hη (hA (add_left_cancel h))
  have hdisj : ∀ i s t, L₁ i s ≠ (fun θ => x₀ + A (conic B η θ)) t := by
    intro i s t h
    have h1 : F (γ₁ i s) = F (c + conic B η t) := by
      rw [hFγ, hFC, h]
    obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (by rw [hFγ]; exact hσ) h1
    have h2 := hout i s k
    rw [hk] at h2
    have e : c + conic B η t + deck k - (c + deck k) = conic B η t := by abel
    rw [e] at h2
    exact absurd (hsmall t) (not_lt.2 h2.le)
  refine ⟨L₁.insertNth j₀ _ hC hper hderiv hinj hdisj,
    fun i t => Link.insertNth_apply_succAbove _ _ _ _ _ _ _ _ i t,
    fun t => Link.insertNth_apply_same _ _ _ _ _ _ _ _ t,
    ⟨fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩⟩
  · refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
    · rw [Fin.insertNth_apply_same]
      exact contDiff_const.add (contDiff_conic B η)
    · rw [Fin.insertNth_apply_succAbove]
      exact h₁.contDiff i
  · refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
    · intro s
      rw [Fin.insertNth_apply_same, Link.insertNth_apply_same]
      exact hFC s
    · intro s
      rw [Fin.insertNth_apply_succAbove, Link.insertNth_apply_succAbove]
      exact hFγ i s
  · intro p hp
    by_cases hk : ∃ k : ℤ, ‖p - (c + deck k)‖ ≤ ρ
    · obtain ⟨k, hk⟩ := hk
      have e : p = c + (p - (c + deck k)) + deck k := by abel
      have h1 := hNF _ hk
      rw [← hF.apply_add_deck _ k, ← e] at h1
      rw [h1] at hp
      have h2 : B (p - (c + deck k)) (p - (c + deck k)) = 2 * η := by
        have h3 : σ + B (p - (c + deck k)) (p - (c + deck k)) / 2 = σ + η := hp
        linarith
      obtain ⟨θ, hθ⟩ := exists_conic_eq hD hη h2
      refine ⟨j₀, θ, k, ?_⟩
      rw [Fin.insertNth_apply_same, ← hθ]
      exact e
    · rw [not_exists] at hk
      have hk' : ∀ k : ℤ, ρ' < ‖p - (c + deck k)‖ := fun k =>
        hρ'.trans (not_le.1 (hk k))
      have h1 : (F' p).2 = σ + η := by rw [hFF' p hk', hp]
      obtain ⟨i, s, k, hpe⟩ := h₁.surj p h1
      refine ⟨j₀.succAbove i, s, k, ?_⟩
      rw [Fin.insertNth_apply_succAbove]
      exact hpe
  · refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
    · intro s
      rw [Fin.insertNth_apply_same]
      exact ⟨1 / √(discr B), one_div_pos.2 (Real.sqrt_pos.2 hD),
        (hasDerivAt_conic hD s (hquad s)).deriv⟩
    · intro s
      rw [Fin.insertNth_apply_succAbove]
      obtain ⟨r, hr, hd⟩ := h₁.direction i s
      refine ⟨r, hr, ?_⟩
      rw [hd]
      simp only [hamiltonian, (heq i s).fderiv_eq]

end Knot
