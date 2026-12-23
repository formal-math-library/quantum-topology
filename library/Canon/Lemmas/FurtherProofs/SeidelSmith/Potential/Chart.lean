import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Coordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Cluster

/-!
# Potentials that are given in coordinates near a degeneration

## Main definitions

* `SeidelSmith.IsHolomorphicFamily`: smooth families of holomorphic maps.
* `SeidelSmith.IsChartOn`: coordinates on sets that depend on parameters.
* `SeidelSmith.IsMultipleOn`: potentials that are multiples of given functions of the coordinates.

## Main results

* `SeidelSmith.exists_isPotentialFamily_of_coordinates`: near the limit a multiple of the potentials
  can be prescribed in holomorphic coordinates.
-/

open Filter Function Set Topology
open scoped ContDiff

namespace SeidelSmith

open Transport

variable {P B E W V Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A multiple of a potential. -/
theorem IsPotentialFamily.const_mul {G : B × E → W} {b : P → B} {S : Set P} {N : ℝ}
    {Φ : P → E → ℝ} (h : IsPotentialFamily G b S N Φ) {a : ℝ} (ha : 0 < a) :
    IsPotentialFamily G b S (a * N) fun p y => a * Φ p y := by
  obtain ⟨R, hR⟩ := h.flat
  refine ⟨contDiff_const.mul h.contDiff, fun p hp y hy v hv hv0 => ?_, mul_pos ha h.pos, R,
    fun p hp y hy hy' => ?_⟩
  · rw [levi_const_mul (u := Φ p)
      (contDiff_infty.1 (h.contDiff.comp (contDiff_prodMk_right p)) 2)]
    exact mul_pos ha (h.levi_pos p hp y hy v hv hv0)
  · rw [hR p hp y hy hy']
    ring

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A smooth family of holomorphic maps. -/
structure IsHolomorphicFamily (Ψ : P × Z → E) : Prop where
  contDiff : ContDiff ℝ ∞ Ψ
  differentiable : ∀ p, Differentiable ℂ fun z => Ψ (p, z)

/-- The maps `Ψ (p, ·)` are coordinates on the sets `T p`, for `p` in `S`. -/
structure IsChartOn (S : Set P) (T : P → Set Z) (Ψ : P × Z → E) : Prop where
  injOn : ∀ p ∈ S, InjOn (fun z => Ψ (p, z)) (T p)
  injective_fderiv : ∀ p ∈ S, ∀ z ∈ T p, Injective (fderiv ℂ (fun z => Ψ (p, z)) z)

/-- The potentials `Φ p` on the sets `F p` are, up to constants, the same positive multiple of the
functions `χ p` of the coordinates on the sets `T p`, for `p` in `S`. -/
def IsMultipleOn (S : Set P) (T : P → Set Z) (Ψ : P × Z → E) (F : P → Set E) (Φ : P → E → ℝ)
    (χ : P → Z → ℝ) : Prop :=
  ∃ N > 0, ∀ p ∈ S, ∀ z ∈ T p, Ψ (p, z) ∈ F p → ∀ w, potentialForm (Φ p) (Ψ (p, z))
    (fderiv ℂ (fun z => Ψ (p, z)) z w) = N * potentialForm (χ p) z w

section Mono

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {S : Set P} {T T' : P → Set Z} {Ψ : P × Z → E} (hT : ∀ p ∈ S, T' p ⊆ T p)
include hT

theorem IsChartOn.mono (h : IsChartOn S T Ψ) : IsChartOn S T' Ψ :=
  ⟨fun p hp => (h.injOn p hp).mono (hT p hp),
    fun p hp z hz => h.injective_fderiv p hp z (hT p hp hz)⟩

theorem IsMultipleOn.mono {F F' : P → Set E} {Φ : P → E → ℝ} {χ : P → Z → ℝ}
    (h : IsMultipleOn S T Ψ F Φ χ) (hF : ∀ p ∈ S, F' p ⊆ F p) : IsMultipleOn S T' Ψ F' Φ χ := by
  obtain ⟨N, hN0, hN⟩ := h
  exact ⟨N, hN0, fun p hp z hz hzF => hN p hp z (hT p hp hz) (hF p hp hzF)⟩

end Mono

variable [FiniteDimensional ℝ P] [NormedAddCommGroup B] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ Z]

/-- **Potentials in coordinates near a degeneration.**  Let `Ψ` be holomorphic coordinates about a
compact set `C` that gives all points of a ball in the limit at which the holomorphic map `f`
vanishes.  Near a compact part `K` of `C` the potentials on the members for small `η` can be made
multiples of a given function of the coordinates. -/
theorem exists_isPotentialFamily_of_coordinates {G : B × E → W} (hG : Continuous G)
    {b : P × ℝ → B} (hb : Continuous b) {S : Set P} (hS : IsCompact S) {f : P × E → V}
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ p, Differentiable ℂ fun y => f (p, y)) {A : ℝ}
    (hA : ∀ p ∈ S, ∀ y, ‖f (p, y)‖ ≤ A * (1 + ‖y‖)) {Ψ : P × Z → E} (h : IsHolomorphicFamily Ψ)
    {C : Set (P × Z)} (hC : IsCompact C) (hi : InjOn (fun x => (x.1, Ψ x)) C)
    (hbij : ∀ x ∈ C, Bijective (fderiv ℂ (fun z => Ψ (x.1, z)) x.2)) {χ : P × Z → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hpos : ∀ x ∈ C, ∀ w ≠ 0, 0 < levi (fun z => χ (x.1, z)) x.2 w)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hD : ∀ p ∈ S, ∀ y ∈ level G (b (p, 0)), f (p, y) = 0 → ‖y‖ ≤ R →
      ∃ z, (p, z) ∈ C ∧ Ψ (p, z) = y)
    {K : Set (P × Z)} (hKC : K ⊆ C) (hK : ∀ x ∈ K, f (x.1, Ψ x) = 0 ∧ ‖Ψ x‖ < r) :
    ∃ U : Set (P × Z), IsOpen U ∧ K ⊆ U ∧ IsChartOn S (fun p => {z | (p, z) ∈ U}) Ψ ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ Φ : P → E → ℝ, IsPotentialFamily G (fun p => b (p, η)) S 1 Φ ∧
        IsMultipleOn S (fun p => {z | (p, z) ∈ U}) Ψ (fun p => level G (b (p, η))) Φ
          fun p z => χ (p, z) := by
  obtain ⟨hΨ, hd⟩ := h
  obtain ⟨φ, hφ, hφp, hφχ⟩ := exists_localPotential hΨ hd hC hi hbij hχ hpos
  obtain ⟨W', hWo, hCW, -, hWi, -, -, -, hWb⟩ := StatementNotions.Tubes.exists_chart_nhdsSet hC
    (f := fun x => (x.1, Ψ x)) (Eventually.of_forall fun x => (contDiff_fst.prodMk hΨ).contDiffAt)
    (fun x hx => (bijective_fderiv_prodMk_iff (hΨ.differentiable (by simp) x) (hd x.1 x.2)).2
      (hbij x hx)) hi isOpen_univ (subset_univ C)
  obtain ⟨μ, hμ, η₀, hη₀, H⟩ := exists_isPotentialFamily hG hb hS
    (f := fun q : (P × ℝ) × E => f (q.1.1, q.2))
    (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) (fun q => hfd q.1)
    (fun p hp η _ y => hA p hp y) hr hrR isOpen_univ (φ := fun x => φ (x.1.1, x.2))
    (hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    fun p hp y hy hfy hyR => ⟨mem_univ _, by
      obtain ⟨z, hz, rfl⟩ := hD p hp y hy hfy hyR
      exact hφp (p, z) hz⟩
  obtain ⟨O, hO, hCO, hOφ⟩ := eventually_nhdsSet_iff_exists.1 hφχ
  have hψ : Continuous fun x : P × Z => ‖Ψ x‖ ^ 2 + μ * ‖f (x.1, Ψ x)‖ ^ 2 := by
    have h1 := hf.continuous
    have h2 := hΨ.continuous
    fun_prop
  refine ⟨O ∩ W' ∩ {x | ‖Ψ x‖ ^ 2 + μ * ‖f (x.1, Ψ x)‖ ^ 2 < r ^ 2}, (hO.inter hWo).inter
    (isOpen_lt hψ continuous_const), fun x hx => ⟨⟨hCO (hKC hx), hCW (hKC hx)⟩, ?_⟩,
    ⟨fun p _ z hz z' hz' h => congrArg Prod.snd (hWi hz.1.2 hz'.1.2 (Prod.ext rfl h)),
      fun p _ z hz => ((bijective_fderiv_prodMk_iff (hΨ.differentiable (by simp) (p, z))
        (hd p z)).1 (hWb (p, z) hz.1.2)).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hK x hx
    change ‖Ψ x‖ ^ 2 + μ * ‖f (x.1, Ψ x)‖ ^ 2 < r ^ 2
    rw [h1, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    gcongr
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
  obtain ⟨N, hN, H'⟩ := H η hη
  obtain ⟨Φ, h1, c, h2⟩ := H' N le_rfl
  refine ⟨fun p y => N⁻¹ * Φ p y, by simpa [hN.ne'] using h1.const_mul (inv_pos.2 hN), N⁻¹,
    inv_pos.2 hN, fun p hp z hz hzG w => ?_⟩
  have h3 : Φ p =ᶠ[𝓝 (Ψ (p, z))] fun y => φ (p, y) + c :=
    ((Continuous.prodMk_right p).tendsto (Ψ (p, z))).eventually (h2 p hp _ hzG hz.2.le)
  have h4 : fderiv ℝ (Φ p) (Ψ (p, z)) = fderiv ℝ (fun y => φ (p, y)) (Ψ (p, z)) := by
    rw [h3.fderiv_eq, fderiv_add_const]
  have h5 : DifferentiableAt ℝ (Φ p) (Ψ (p, z)) :=
    (h1.contDiff.comp (contDiff_prodMk_right p)).differentiable (by simp) _
  rw [← (hOφ (p, z) hz.1.1).2 w, potentialForm, potentialForm, fderiv_const_mul h5, h4]
  simp

end SeidelSmith
