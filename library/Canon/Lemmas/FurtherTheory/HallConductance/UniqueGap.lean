/-
A unique ground state with a bulk gap is a gapped ground state.
-/
import Canon.Lemmas.FurtherTheory.HallConductance.GroundRepresentation
import Canon.Lemmas.FurtherTheory.HallConductance.Inversion
import Canon.Lemmas.FurtherTheory.HallConductance.SpectralSupport

/-!
# A unique ground state with a bulk gap

Every fixed unit vector of the dynamics in the representation of a ground state is again a ground
state, and local operations on the first one come close to it.  If there is only one in its sector,
the fixed vectors are the multiples of the cyclic vector, and a bulk gap bounds the energy from
below by the variance.

* `FurtherTheory.mul_variance_le`: the gap of the only ground state of a sector.
* `FurtherTheory.isGappedGroundState_of_unique`: the gap of a unique ground state.
-/

open Filter Topology MeasureTheory Complex
open Quantum.Lattice LatticeDynamics
open scoped InnerProductSpace ComplexOrder

namespace FurtherTheory

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}

variable {G : SiteGeometry V} {R : ℕ} {M : ℝ} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}

/-- **The gap of the only ground state of a sector.** For bounded terms of finite range the bulk gap
of a ground state without another one in its sector bounds the energy above it by the variance. -/
theorem mul_variance_le (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) (x₀ : V)
    (hM : ∀ X, ‖Φ X‖ ≤ M) (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ)
    (hu : IsOnlyInSector ι Φ ψ) (X : Finset V) (a : VolumeOp d X) (b : A)
    (hb : Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 b)) :
    γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re := by
  have hg := hψ.isGroundState
  have hι := hg.isQuasiLocalAlgebra
  have hs := hg.isState
  have hsa : ∀ i : SmallSet G R, IsSelfAdjoint (smallTerm ι Φ i) := fun i =>
    (hτ.isSelfAdjoint _).map (ι i.1)
  have hlim := tendsto_heisenberg_ballHamiltonian hR hM hτ x₀
  have hnn : ∀ S, ∀ x ∈ localRange ι S, ∀ᶠ n in atTop, 0 ≤ ψ (star x *
      (ballHamiltonian G R ι Φ x₀ n * x - x * ballHamiltonian G R ι Φ x₀ n)) := by
    rintro S _ ⟨a, rfl⟩
    obtain ⟨e, he, he0⟩ := hg.nonneg S a
    exact (HasCommutator.eventually_eq hR hι x₀ he).mono fun n hn => by rwa [← hn] at he0
  obtain ⟨H, _, _, _, π, Ω, U, hπ, hU, hΩ, hcov, hcore⟩ := exists_groundRepresentation
    (E := ballSequence G R x₀) (h := smallTerm ι Φ) hι.isLocalNet_localRange
    ((norm_nonneg _).trans (hM ∅)) (fun i => apply_mem_localRange _ _) hsa
    (fun i => by simpa [smallTerm, hι.norm_apply] using hM i.1) hlim hτ.continuous
    hι.dense_localRange hs hnn
  have hadj : ∀ a b v w, ⟪π a v, π b w⟫_ℂ = ⟪v, π (star a * b) w⟫_ℂ := fun a b v w => by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hval : ∀ a b, ⟪π a Ω, π b Ω⟫_ℂ = ψ (star a * b) := fun a b => by
    rw [hadj, hπ.inner_apply]
  have hloc : ∀ {S : Finset V} {x c : A}, x ∈ localRange ι S → (∀ᶠ n in atTop,
      ballHamiltonian G R ι Φ x₀ n * x - x * ballHamiltonian G R ι Φ x₀ n = c) →
      ∃ a, ι S a = x ∧ HasCommutator ι Φ x c ∧ 0 ≤ ψ (star x * c) := by
    rintro S _ c ⟨a, rfl⟩ hc
    obtain ⟨e, he, he0⟩ := hg.nonneg S a
    obtain ⟨n, h1, h2⟩ := (hc.and (HasCommutator.eventually_eq hR hι x₀ he)).exists
    obtain rfl := h1.symm.trans h2
    exact ⟨a, rfl, he, he0⟩
  -- the generator is positive with a gap above zero
  have hpos : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re := fun x y h => by
    refine closure_minimal (t := {q : H × H | 0 ≤ (⟪q.1, q.2⟫_ℂ).re}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) (hcore x y h)
    rintro _ ⟨S, x, hx, c, hc, rfl⟩
    obtain ⟨a, -, -, h0⟩ := hloc hx hc
    show 0 ≤ (⟪π x Ω, π c Ω⟫_ℂ).re
    rw [hval]
    exact (Complex.nonneg_iff.1 h0).1
  have hgap : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → γ * (⟪x, y⟫_ℂ).re ≤ ‖y‖ ^ 2 :=
    fun x y h => by
      refine closure_minimal (t := {q : H × H | γ * (⟪q.1, q.2⟫_ℂ).re ≤ ‖q.2‖ ^ 2}) ?_
        (isClosed_le (by fun_prop) (by fun_prop)) (hcore x y h)
      rintro _ ⟨S, x, hx, c, hc, rfl⟩
      obtain ⟨a, rfl, hac, -⟩ := hloc hx hc
      show γ * (⟪π (ι S a) Ω, π c Ω⟫_ℂ).re ≤ ‖π c Ω‖ ^ 2
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hval, hval]
      exact hψ.mul_re_le S a c hac
  -- the derivative along the dynamics of a vector moved from a fixed one
  have hmove : ∀ {S : Finset V} {a : VolumeOp d S} {c : A} {v : H}, HasCommutator ι Φ (ι S a) c →
      (∀ t, U t v = v) → HasDerivAt (fun t => U t (π (ι S a) v)) (I • π c v) 0 :=
    fun {S a c v} hc hv => by
      let L : A →L[ℂ] H := LinearMap.mkContinuous
        { toFun := fun a => π a v
          map_add' := fun a b => by rw [map_add, add_apply]
          map_smul' := fun z a => by rw [map_smul, smul_apply, RingHom.id_apply] } ‖v‖ fun a => by
          rw [mul_comm]
          exact ((π a).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg v))
      have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_limit_dynamics hsa hlim hτ.continuous
          (HasCommutator.eventually_eq hR hι x₀ hc) 0)
      rw [show τ 0 c = c from tendsto_nhds_unique (hlim 0 c) (by simp)] at h
      refine (h.congr_deriv (map_smul L I c)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      show U t (π (ι S a) v) = π (τ t (ι S a)) v
      rw [hcov, hv]
  have hΩ1 : ⟪Ω, Ω⟫_ℂ = 1 := by
    simpa only [map_one, one_apply_eq_self, hs.apply_one] using hπ.inner_apply 1
  -- local operations on the cyclic vector come close to every vector
  have hnear : ∀ w : H, ∀ ε > 0, ∃ (X : Finset V) (c : VolumeOp d X), ∀ a,
      ‖⟪w, π a w⟫_ℂ - ψ (star (ι X c) * a * ι X c)‖ ≤ ε * ‖a‖ := fun w ε hε => by
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * (2 * ‖w‖ + δ) ≤ ε := by
      have h := (continuous_id.mul (continuous_const.add continuous_id)).tendsto'
        (f := fun δ : ℝ => δ * (2 * ‖w‖ + δ)) 0 0 (by simp)
      obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h.eventually_le_const hε)
      exact ⟨δ / 2, half_pos hδ, h (by rw [dist_zero_right, Real.norm_of_nonneg] <;> linarith)⟩
    obtain ⟨e, he⟩ := hπ.denseRange.exists_dist_lt w (half_pos hδ)
    obtain ⟨x, hx, hxe⟩ := hι.dense.exists_dist_lt e (half_pos hδ)
    obtain ⟨X, c, rfl⟩ := Set.mem_iUnion.1 hx
    refine ⟨X, c, fun a => ?_⟩
    set v := π (ι X c) Ω with hv
    have hd : ‖w - v‖ ≤ δ := by
      have h1 : ‖π e Ω - v‖ ≤ ‖e - ι X c‖ := by
        rw [hv, ← sub_apply, ← map_sub]
        refine ((π _).le_opNorm Ω).trans ?_
        have h2 : ‖Ω‖ = 1 := by
          have := inner_self_eq_norm_sq (𝕜 := ℂ) Ω
          rw [hΩ1] at this
          nlinarith [norm_nonneg Ω, this, RCLike.one_re (K := ℂ)]
        rw [h2, mul_one]
        exact NonUnitalStarAlgHom.norm_apply_le π _
      have h3 := norm_sub_le_norm_sub_add_norm_sub w (π e Ω) v
      rw [dist_eq_norm] at he hxe
      linarith
    have hvw : ‖v‖ ≤ ‖w‖ + δ := by
      have := norm_sub_norm_le v w
      rw [norm_sub_rev] at this
      linarith
    have hψv : ψ (star (ι X c) * a * ι X c) = ⟪v, π a v⟫_ℂ := by
      rw [hv, show π a (π (ι X c) Ω) = π (a * ι X c) Ω by rw [map_mul, mul_apply_eq_comp], hval,
        mul_assoc]
    rw [hψv, show ⟪w, π a w⟫_ℂ - ⟪v, π a v⟫_ℂ = ⟪w - v, π a w⟫_ℂ + ⟪v, π a (w - v)⟫_ℂ by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring]
    have hop : ∀ x, ‖π a x‖ ≤ ‖a‖ * ‖x‖ := fun x => ((π a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg x))
    calc _ ≤ δ * (‖a‖ * ‖w‖) + (‖w‖ + δ) * (‖a‖ * δ) := (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul hd (hop w) (norm_nonneg _) hδ.le))
          ((norm_inner_le_norm _ _).trans (mul_le_mul hvw ((hop _).trans
            (mul_le_mul_of_nonneg_left hd (norm_nonneg a))) (norm_nonneg _) (by positivity))))
      _ = δ * (2 * ‖w‖ + δ) * ‖a‖ := by ring
      _ ≤ ε * ‖a‖ := mul_le_mul_of_nonneg_right hδε (norm_nonneg a)
  -- a fixed vector gives the same state
  have hvec : ∀ v, (∀ t, U t v = v) → ∀ a, ⟪v, π a v⟫_ℂ = ⟪v, v⟫_ℂ * ψ a := fun v hv a => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hz : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hv0
    let φ : A →ₗ[ℂ] ℂ :=
      { toFun := fun a => (⟪v, v⟫_ℂ)⁻¹ * ⟪v, π a v⟫_ℂ
        map_add' := fun a b => by rw [map_add, add_apply, inner_add_right, mul_add]
        map_smul' := fun z a => by
          rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul,
            mul_left_comm] }
    have hφ : ∀ a, φ a = (⟪v, v⟫_ℂ)⁻¹ * ⟪v, π a v⟫_ℂ := fun a => rfl
    have hnng : ∀ v : H, 0 ≤ ⟪v, v⟫_ℂ := fun v => by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, zero_le_real]
      positivity
    have hi : 0 ≤ (⟪v, v⟫_ℂ)⁻¹ := inv_nonneg.2 (hnng v)
    have hgr : IsGroundState ι Φ φ := by
      refine ⟨hι, ⟨fun a => ?_, ?_⟩, hg.isSelfAdjoint, fun X a => ?_⟩
      · rw [hφ, ← hadj]
        exact mul_nonneg hi (hnng _)
      · rw [hφ, map_one, one_apply_eq_self, inv_mul_cancel₀ hz]
      · obtain ⟨e, he, -⟩ := hg.nonneg X a
        refine ⟨e, he, ?_⟩
        have hd := hmove he hv
        have him : (⟪π (ι X a) v, π e v⟫_ℂ).im = 0 := by
          have h := congrArg Complex.im (inner_conj_symm (π e v) (π (ι X a) v))
          rw [hU.inner_deriv_symm hd hd, conj_im] at h
          linarith
        rw [hφ, ← hadj]
        exact mul_nonneg hi (Complex.nonneg_iff.2 ⟨hpos _ _ hd, him.symm⟩)
    rw [← hu φ hgr fun ε hε => ?_, hφ, mul_inv_cancel_left₀ hz]
    obtain ⟨X, c, hc⟩ := hnear (((‖v‖⁻¹ : ℝ) : ℂ) • v) ε hε
    refine ⟨X, c, fun a => ?_⟩
    rw [hφ, show (⟪v, v⟫_ℂ)⁻¹ * ⟪v, π a v⟫_ℂ =
        ⟪((‖v‖⁻¹ : ℝ) : ℂ) • v, π a (((‖v‖⁻¹ : ℝ) : ℂ) • v)⟫_ℂ by
      rw [map_smul, inner_smul_left, inner_smul_right, conj_ofReal, ← mul_assoc,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ofReal_inv, sq, mul_inv]]
    exact hc a
  -- the fixed vectors are the multiples of the cyclic vector
  have hfix : ∀ x, (∀ t, U t x = x) → ∃ c : ℂ, x = c • Ω := fun x hx => by
    set y := x - ⟪Ω, x⟫_ℂ • Ω with hy
    have hΩy : ⟪Ω, y⟫_ℂ = 0 := by rw [hy, inner_sub_right, inner_smul_right, hΩ1, mul_one, sub_self]
    have hyU : ∀ t, U t y = y := fun t => by rw [hy, map_sub, map_smul, hx, hΩ]
    refine ⟨⟪Ω, x⟫_ℂ, sub_eq_zero.1 (hπ.denseRange.eq_zero_of_inner_right ℂ fun a => ?_)⟩
    have h : ∀ c : ℂ, c * ⟪y, π a Ω⟫_ℂ + (starRingEnd ℂ) c * ⟪Ω, π a y⟫_ℂ = 0 := fun c => by
      have h1 := hvec (y + c • Ω) (fun t => by rw [map_add, map_smul, hyU, hΩ]) a
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hΩ1, hΩy, inner_eq_zero_symm.1 hΩy, hvec y hyU, hπ.inner_apply] at h1
      linear_combination h1
    have h1 := h 1
    have hI := h I
    rw [map_one] at h1
    rw [conj_I] at hI
    refine inner_eq_zero_symm.1 ?_
    linear_combination (1 / 2) * h1 - I / 2 * hI + (⟪y, π a Ω⟫_ℂ - ⟪Ω, π a y⟫_ℂ) / 2 * I_sq
  have hd := hmove hb hΩ
  have hb0 : ψ b = 0 := by
    rw [← hπ.inner_apply, ← hU.inner_deriv_symm (a := 0)
      (by simpa [hΩ] using hasDerivAt_const 0 Ω) hd, inner_zero_left]
  have hv : π (ι X a - ψ (ι X a) • 1) Ω = π (ι X a) Ω - ψ (ι X a) • Ω := by
    rw [map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self]
  have h := hU.mul_norm_sq_le_of_fixed hψ.pos hΩ hfix hpos hgap
    (v := π (ι X a - ψ (ι X a) • 1) Ω) (w := π b Ω)
    (by rw [hπ.inner_apply, map_sub, map_smul, hs.apply_one, smul_eq_mul, mul_one, sub_self])
    (by rw [hv]; simpa only [map_sub, map_smul, hΩ] using hd.sub_const (ψ (ι X a) • Ω))
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hval, hval, RCLike.re_to_complex,
    apply_star_mul_self_sub hs, star_sub, star_smul, star_one, sub_mul, smul_mul_assoc, one_mul,
    map_sub, map_smul, hb0, smul_zero, sub_zero] at h
  exact h

/-- **The gap of a unique ground state.** For bounded terms of finite range a ground state without
another one has its bulk gap as its gap. -/
theorem isGappedGroundState_of_unique (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
    (x₀ : V) (hM : ∀ X, ‖Φ X‖ ≤ M) (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ)
    (hu : ∀ φ, IsGroundState ι Φ φ → φ = ψ) : IsGappedGroundState ι Φ ψ γ :=
  ⟨hψ.isGroundState, hψ.pos, hu, mul_variance_le hR x₀ hM hτ hψ (fun φ hφ _ => hu φ hφ)⟩

end FurtherTheory
