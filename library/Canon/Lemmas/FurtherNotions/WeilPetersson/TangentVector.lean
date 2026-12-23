/-
Tangent vectors of the Teichmüller space as functionals on the quadratic differentials.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Family
import Canon.Lemmas.FurtherNotions.WeilPetersson.GardinerFormula
import Canon.Lemmas.FurtherNotions.WeilPetersson.RealBoundary
import Canon.Lemmas.FurtherNotions.WeilPetersson.Unique

/-!
# Tangent vectors and quadratic differentials

Two infinitesimal deformations of a hyperbolic surface of finite area define the same tangent vector
of its Teichmüller space exactly when every quadratic differential has the same value on both.  As
the library tells tangent vectors apart by the derivatives of the lengths of closed geodesics, this
says that these derivatives and the values of the quadratic differentials determine each other.

## Main results

* `FurtherNotions.WeilPetersson.isVelocity_iff_pairing_eq`: a field has the velocity of a field `W₀` if
  and only if the quadratic differentials have the same values on both.
* `FurtherNotions.WeilPetersson.isVelocity_iff_integral_beltrami_sub`: the same for a family of metrics
  given by equivariant maps with the derivative `W₀`.
-/

open UpperHalfPlane MeasureTheory Teichmuller Teichmuller.Penner
open scoped MatrixGroups ModularForm

namespace FurtherNotions.WeilPetersson

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : V → FiniteAreaSpace S} {y v : V}
  {p : ℍ → S} {W W₀ : ℍ → ℂ}

/-- Every group of matrices has a system of representatives up to sign. -/
theorem exists_isMatrixSystem (Δ : Subgroup SL(2, ℝ)) :
    ∃ (G : Type) (_ : Group G) (N : G → SL(2, ℝ)), IsMatrixSystem N Δ := by
  let ρ : Δ →* Equiv.Perm ℍ := (MulAction.toPermHom SL(2, ℝ) ℍ).comp Δ.subtype
  have hρ (a : ρ.range) : ∃ γ ∈ Δ, ∀ z : ℍ, γ • z = a.1 z := by
    obtain ⟨_, γ, rfl⟩ := a
    exact ⟨γ, γ.2, fun _ => rfl⟩
  choose N hN h using hρ
  refine ⟨ρ.range, inferInstance, N, hN, fun γ hγ => ?_, fun a b => ?_, fun a ha => ?_⟩
  · exact ⟨⟨ρ ⟨γ, hγ⟩, _, rfl⟩, eq_or_eq_neg_of_forall_smul fun w =>
      (h ⟨ρ ⟨γ, hγ⟩, _, rfl⟩ w).symm⟩
  · refine eq_or_eq_neg_of_forall_smul fun w => ?_
    rw [mul_smul, h, h, h]
    rfl
  · refine Subtype.ext (Equiv.ext fun w => ?_)
    rw [← h]
    rcases ha with ha | ha <;> rw [ha]
    · exact one_smul _ _
    · exact (neg_smul_eq _ _).trans (one_smul _ _)

/-- The component of a difference of fields along a geodesic. -/
theorem alongGeodesic_sub (W W' : ℍ → ℂ) (g : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) :
    alongGeodesic (W - W') g r = alongGeodesic W g r - alongGeodesic W' g r := by
  rw [alongGeodesic, alongGeodesic, alongGeodesic, sub_eq_add_neg, SlashAction.add_slash,
    SlashAction.neg_slash, ← sub_eq_add_neg, Pi.sub_apply, Complex.sub_im, sub_div]

/-- **The tangent vectors of the Teichmüller space** are functionals on the quadratic differentials:
a field `W` has the velocity of a field `W₀` if and only if the quadratic differentials have the
same values on `W` and `W₀`. -/
theorem isVelocity_iff_pairing_eq (hι : Surface.IsPuncturedSurface ι g n)
    (h₀ : IsVelocity X y v p W₀) (hd : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im})
    (hb : ∃ C : ℝ, ∀ z : ℍ, ‖beltrami W z‖ ≤ C ∧ ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hi : ∀ γ ∈ deckGroup p, ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - W z = a * (z : ℂ) ^ 2 + b * z + c) :
    IsVelocity X y v p W ↔ ∀ φ : QuadraticDifferential p, pairing p W φ = pairing p W₀ φ := by
  obtain ⟨⟨hp, hX⟩, hW₀⟩ := h₀
  refine ⟨fun h φ => h.2.pairing_eq hp hι hW₀ φ,
    fun h => ⟨⟨hp, hX⟩, hd, hb, hi, fun c m L hL hc => ?_⟩⟩
  obtain ⟨hd₀, ⟨C₀, hC₀⟩, hi₀, hl₀⟩ := id hW₀
  obtain ⟨C, hC⟩ := hb
  refine (hl₀ c m L hL hc).congr_deriv ?_
  -- the closed geodesic as the axis of a deck transformation
  obtain ⟨G, _, N, hN⟩ := exists_isMatrixSystem (deckGroup p)
  obtain ⟨a, ha⟩ := hN.exists_eq _ (mul_dil_mul_inv_mem_deckGroup hp hL hc)
  have hm (w : ℍ) : N a • m • w = m • dil (L / 2) • w := by
    have e : N a • m • w = (m * dil (L / 2) * m⁻¹) • m • w := by
      rcases ha with ha | ha <;> rw [ha]
      exact (neg_smul_eq _ _).symm
    rw [e, mul_smul, mul_smul, inv_smul_smul]
  have htr : 2 < |N a 0 0 + N a 1 1| := by
    have h1 : (m * dil (L / 2) * m⁻¹) 0 0 + (m * dil (L / 2) * m⁻¹) 1 1 =
        2 * Real.cosh (L / 2) := by
      refine (conj_trace m.det_coe _).trans ?_
      rw [Real.cosh_eq]
      simp [dil_apply]
      ring
    have h2 : |N a 0 0 + N a 1 1| = |2 * Real.cosh (L / 2)| := by
      rw [← h1]
      rcases ha with ha | ha <;> rw [ha]
      rw [← abs_neg, neg_add]
      rfl
    rw [h2]
    exact lt_abs.2 (.inl (by linarith [Real.one_lt_cosh.2 (half_pos hL).ne']))
  have := discreteTopology_deckGroup hp.1.choose_spec.2.2.1
  obtain ⟨Θ, -, hΘ, -⟩ := exists_quadraticDifferential hN htr
  -- the difference of the two fields
  have hdD : ContDiffOn ℝ 1 ((W - W₀) ∘ ofComplex) {z | 0 < z.im} := hd.sub hd₀
  have hbel (z : ℍ) : beltrami (W - W₀) z = beltrami W z - beltrami W₀ z :=
    beltrami_sub ((hd.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt
      one_ne_zero) (hW₀.differentiableAt z)
  have hbD (z : ℍ) : ‖beltrami (W - W₀) z‖ ≤ C + C₀ ∧
      ‖(W - W₀) z‖ ≤ (C + C₀) * (1 + ‖(z : ℂ)‖ ^ 2) := by
    rw [hbel, add_mul]
    exact ⟨(norm_sub_le _ _).trans (add_le_add (hC z).1 (hC₀ z).1),
      (norm_sub_le _ _).trans (add_le_add (hC z).2 (hC₀ z).2)⟩
  have hiD (γ) (hγ : γ ∈ deckGroup p) : ∃ a b c : ℝ, ∀ z : ℍ,
      ((W - W₀) ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - (W - W₀) z = a * (z : ℂ) ^ 2 + b * z + c := by
    obtain ⟨a, b, c, h1⟩ := hi γ hγ
    obtain ⟨a', b', c', h2⟩ := hi₀ γ hγ
    refine ⟨a - a', b - b', c - c', fun z => ?_⟩
    rw [sub_eq_add_neg W, SlashAction.add_slash, SlashAction.neg_slash, ← sub_eq_add_neg,
      ← sub_eq_add_neg, Pi.sub_apply, Pi.sub_apply]
    push_cast
    linear_combination h1 z - h2 z
  have hG := re_setIntegral_beltrami_mul hp hN hΘ hdD hbD hiD hL hm fun ε hε =>
    exists_forall_abs_im_slash_lt hp hι hdD ⟨_, hbD⟩ hiD m _ hε
  have h0 : ∫ z in sheet p, beltrami (W - W₀) z * Θ z * z.im ^ 2 = 0 := by
    simp_rw [hbel, sub_mul]
    rw [integral_sub (integrableOn_beltrami_mul hp hι hd (fun z => (hC z).1) Θ)
      (integrableOn_beltrami_mul hp hι hd₀ (fun z => (hC₀ z).1) Θ), sub_eq_zero]
    have h1 := h Θ
    rw [pairing_eq, pairing_eq] at h1
    exact mul_left_cancel₀ (by simp) h1
  rw [h0, alongGeodesic_sub, alongGeodesic_sub, Complex.zero_re, zero_eq_mul] at hG
  linarith [hG.resolve_left (by positivity)]

omit [TopologicalSpace S] in
/-- The Beltrami differential of an infinitesimal deformation lives on the surface. -/
theorem beltrami_mul_smul_of_mem (hd : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im})
    (hi : ∀ γ ∈ deckGroup p, ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - W z = a * (z : ℂ) ^ 2 + b * z + c)
    (φ : QuadraticDifferential p) {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup p) (z : ℍ) :
    beltrami W (γ • z) * φ (γ • z) * (γ • z).im ^ 2 = beltrami W z * φ z * z.im ^ 2 := by
  obtain ⟨a, b, c, h⟩ := hi γ hγ
  rw [beltrami_mul_smul γ φ ((hd.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds (γ • z).im_pos)).differentiableAt one_ne_zero),
    beltrami_slash_eq hd h, SlashInvariantFormClass.slash_action_eq φ _
      (Subgroup.mem_map_of_mem _ hγ)]

/-- **Tangent vectors are Beltrami differentials**, up to those that pair to zero with all quadratic
differentials.  Let homeomorphisms `f t` of the half-plane carry the covering `q 0` to coverings
`q t` of the metrics `X (y + t v)`, with the derivative `W₀` at `t = 0`.  An infinitesimal
deformation `W` has the velocity of `X` if and only if `∂W/∂z̄ - ∂W₀/∂z̄` pairs to zero with every
quadratic differential.  The integrals are taken over a set `D` with one point over each point of
the surface. -/
theorem isVelocity_iff_integral_beltrami_sub (hι : Surface.IsPuncturedSurface ι g n)
    {q : ℝ → ℍ → S} (hq : ∀ t, IsFiniteAreaUniformization (q t))
    (hX : ∀ t : ℝ, X (y + t • v) = FiniteAreaSpace.mk (q t) (hq t)) {f : ℝ → ℍ ≃ₜ ℍ}
    (hf0 : ∀ z, f 0 z = z) (hqf : ∀ t z, q t (f t z) = q 0 z)
    (hf : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W₀ z) 0)
    (hC : ∀ U ∈ ({W₀, W} : Set (ℍ → ℂ)), ContDiffOn ℝ 1 (U ∘ ofComplex) {z | 0 < z.im} ∧
      ∃ C : ℝ, ∀ z : ℍ, ‖beltrami U z‖ ≤ C ∧ ‖U z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hi : ∀ γ ∈ deckGroup (q 0), ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - W z = a * (z : ℂ) ^ 2 + b * z + c)
    {D : Set ℍ} (hD : MeasurableSet D) (hqD : Set.BijOn (q 0) D Set.univ) :
    IsVelocity X y v (q 0) W ↔ ∀ φ : QuadraticDifferential (q 0),
      ∫ z in D, (beltrami W z - beltrami W₀ z) * φ z ∂planeArea = 0 := by
  have : T2Space S := hι.isOfType.t2Space
  obtain ⟨hd₀, C₀, hC₀⟩ := hC W₀ (by simp)
  obtain ⟨hd, C, hC⟩ := hC W (by simp)
  obtain ⟨-, -, -, hi₀, hl⟩ := isVelocity_of_family hq hf0 hqf
    (fun _ hγ => exists_deck_of_family hq hf0 hqf hf hγ) hf hd₀ ⟨C₀, hC₀⟩
  have h₀ : IsVelocity X y v (q 0) W₀ := by
    refine ⟨⟨hq 0, by simpa using (hX 0).symm⟩, hd₀, ⟨C₀, hC₀⟩, hi₀, ?_⟩
    simpa only [hX, zero_add, smul_eq_mul, mul_one] using hl
  rw [isVelocity_iff_pairing_eq hι h₀ hd ⟨C, hC⟩ hi]
  refine forall_congr' fun φ => ?_
  have h2 : -2 * Complex.I ≠ 0 := by simp
  rw [setIntegral_comap_coe, ← setIntegral_sheet (hq 0) hD hqD
    (f := fun z => (beltrami W z - beltrami W₀ z) * φ z * z.im ^ 2) fun γ hγ z => ?_,
    pairing_eq, pairing_eq, mul_right_inj' h2, ← sub_eq_zero,
    ← integral_sub (integrableOn_beltrami_mul (hq 0) hι hd (fun z => (hC z).1) φ)
      (integrableOn_beltrami_mul (hq 0) hι hd₀ (fun z => (hC₀ z).1) φ)]
  · simp_rw [sub_mul]
  · simp only [sub_mul]
    rw [beltrami_mul_smul_of_mem hd hi φ hγ, beltrami_mul_smul_of_mem hd₀ hi₀ φ hγ]

end FurtherNotions.WeilPetersson
