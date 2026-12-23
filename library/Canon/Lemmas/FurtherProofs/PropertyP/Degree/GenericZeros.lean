/-
Generic sums of transports are transverse to the translates of a connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Charge
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ZeroParameters
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.WeightSum
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Non-degenerate zeros for generic weights

The zeros of a sum of transports of the translates of a connection, over the fibre over one, are the
zeros of the moved sum on the covering.  If the weights vary in a family which is transverse to
zero, then these zeros are not degenerate for an open and dense set of parameters.

## Main definition

* `FurtherProofs.PropertyP.HasRegularZeros`: the zeros over one are not degenerate.

## Main results

* `FurtherProofs.PropertyP.exists_isOpen_det_frameDeriv_ne_zero`: generic combinations of
  functions.
* `FurtherProofs.PropertyP.IsPlaneMotion.exists_isOpen_hasRegularZeros`: generic weights.
* `FurtherProofs.PropertyP.IsPlaneMotion.exists_transportSum_eq_zero`: there are zeros if the
  charge is not zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A B B' : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]}
  {x₀ : M} {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}

/-- The condition that there are no degenerate zeros is open if the zeros are in a compact set. -/
theorem isOpen_setOf_forall_ne_zero {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace V] [T1Space V] [Zero V] [TopologicalSpace W] [T1Space W] [Zero W]
    {F : X → Y → V} {D : X → Y → W} (hF : Continuous fun z : X × Y => F z.1 z.2)
    (hD : Continuous fun z : X × Y => D z.1 z.2) {U : Set X} (hU : IsOpen U) {K : Set Y}
    (hK : IsCompact K) (hFK : ∀ c ∈ U, ∀ x, F c x = 0 → x ∈ K) :
    IsOpen {c ∈ U | ∀ x, F c x = 0 → D c x ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun c hc => ?_
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := c)
    (P := fun c x => F c x = 0 → D c x ≠ 0) fun x _ => by
      by_cases hx : F c x = 0
      · exact (hD.continuousAt.eventually_ne (x := (c, x)) (hc.2 x hx)).mono fun _ h1 _ => h1
      · exact (hF.continuousAt.eventually_ne (x := (c, x)) hx).mono fun _ h1 h2 => absurd h2 h1
  filter_upwards [hU.mem_nhds hc.1, h1] with c' hc' h2
  exact ⟨hc', fun x hx => h2 x (hFK c' hc' x hx) hx⟩

/-- **Generic combinations of functions** on a four-manifold have no degenerate zeros. -/
theorem exists_isOpen_det_frameDeriv_ne_zero [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [I.Boundaryless] [SigmaCompactSpace M] (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) {n : ℕ} {v₀ : M → ℍ[ℝ]} {v : Fin n → M → ℍ[ℝ]}
    (hv₀ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v₀) (hv : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (v k))
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {K : Set M} (hK : IsCompact K)
    (hUK : ∀ c ∈ U, ∀ x, v₀ x + ∑ k, c k • v k x = 0 → x ∈ K)
    (hs : ∀ c ∈ U, ∀ x, v₀ x + ∑ k, c k • v k x = 0 →
      Submodule.span ℝ (range fun k => v k x) = ⊤) :
    ∃ V, IsOpen V ∧ Dense V ∧ ∀ c ∈ V ∩ U, ∀ x, v₀ x + ∑ k, c k • v k x = 0 →
      quaternionBasis.det (fun l => frameDeriv e l (fun x => v₀ x + ∑ k, c k • v k x) x) ≠ 0 := by
  have hF : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun z : (Fin n → ℝ) × M => v₀ z.2 + ∑ k, z.1 k • v k z.2 :=
    (hv₀.comp contMDiff_snd).add (contMDiff_finsetSum fun k _ =>
      ((contDiff_apply ℝ ℝ k).contMDiff.comp contMDiff_fst).smul ((hv k).comp contMDiff_snd))
  have hFD : ∀ (c : Fin n → ℝ) l x, frameDeriv e l (fun x => v₀ x + ∑ k, c k • v k x) x =
      frameDeriv e l v₀ x + ∑ k, c k • frameDeriv e l (v k) x := fun c l x => by
    have h1 : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => c k • v k x := fun k =>
      (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c k)).smul (hv k)
    rw [frameDeriv_fun_add e l (hv₀.mdifferentiable (by simp) x)
      ((contMDiff_finsetSum fun k _ => h1 k).mdifferentiable (by simp) x),
      frameDeriv_finsetSum _ _ _ fun k _ => (h1 k).mdifferentiable (by simp) x]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => frameDeriv_clm_apply e l
      (c k • ContinuousLinearMap.id ℝ ℍ[ℝ]) ((hv k).mdifferentiable (by simp) x))
  have hD : Continuous fun z : (Fin n → ℝ) × M =>
      quaternionBasis.det fun l => frameDeriv e l (fun x => v₀ x + ∑ k, z.1 k • v k x) z.2 := by
    have h1 : ∀ l (f : M → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        Continuous fun z : (Fin n → ℝ) × M => frameDeriv e l f z.2 := fun l f hf =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn l)) hf).continuous.comp
        continuous_snd
    simp only [hFD]
    exact continuous_det_quaternionBasis.comp (continuous_pi fun l => (h1 l v₀ hv₀).add
      (continuous_finsetSum Finset.univ fun k _ =>
        ((continuous_apply k).comp continuous_fst).smul (h1 l (v k) (hv k))))
  obtain ⟨S, -, hS, hSU⟩ := exists_isGδ_isRegularAt hE hF (U := U) fun c hc x hx => by
    have h1 : HasFDerivAt (fun c : Fin n → ℝ => v₀ x + ∑ k, c k • v k x)
        (Fintype.linearCombination ℝ fun k => v k x).toContinuousLinearMap c :=
      (Fintype.linearCombination ℝ fun k => v k x).toContinuousLinearMap.hasFDerivAt.const_add _
    rw [h1.fderiv]
    exact (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ _).1 (hs c hc x hx)
  have hSU' : U ∩ S ⊆ {c ∈ U | ∀ x, v₀ x + ∑ k, c k • v k x = 0 →
      quaternionBasis.det (fun l => frameDeriv e l (fun x => v₀ x + ∑ k, c k • v k x) x) ≠ 0} :=
    fun c hc => ⟨hc.1, fun x hx => (hSU c hc.symm x).det_ne_zero he hx⟩
  refine ⟨_, (isOpen_setOf_forall_ne_zero hF.continuous hD hU hK hUK).union
    isClosed_closure.isOpen_compl, fun c => ?_,
    fun c hc => hc.1.elim And.right fun h1 => absurd (subset_closure hc.2) h1⟩
  rw [closure_union]
  exact or_iff_not_imp_right.2 fun hc => closure_minimal ((hS.open_subset_closure_inter hU).trans
    (closure_mono hSU')) isClosed_closure (not_not.1 fun h => hc (subset_closure h))

variable (e ρ) in
/-- The zeros over one of the sum of transports of the translates of a connection are not
degenerate. -/
def HasRegularZeros (q : G → ℍ[ℝ]) (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ) (μ : ℂ → M → M)
    (B : Fin 4 → M → ℍ[ℝ]) : Prop :=
  ∀ z y, ρ y = 1 → transportSum q γ w (fun i x => B i (μ z x)) y = 0 →
    quaternionBasis.det (movedDeriv e ρ q γ w μ (fun i x => B i (μ z x)) y) ≠ 0

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

/-- The condition is invariant under the motion. -/
theorem hasRegularZeros_comp (hB : HasRegularZeros e ρ q γ w μ B) (z : ℂ) :
    HasRegularZeros e ρ q γ w μ fun i x => B i (μ z x) := fun z' y hy h0 => by
  simp only [← h.add] at h0 ⊢
  exact hB (z + z') y hy h0

variable [IsManifold I ∞ M] [I.Boundaryless]

/-- The zeros on the covering. -/
theorem hasRegularZeros_iff (hw : IsTransportWeight γ w) (hB : IsConnection I q B) :
    HasRegularZeros e ρ q γ w μ B ↔ ∀ p, movedSum q γ w μ B (h.height p) (h.rootData.proj p) = 0 →
      quaternionBasis.det (fun l => frameDeriv (h.rootData.liftFrame e) l
        (fun p => movedSum q γ w μ B (h.height p) (h.rootData.proj p)) p) ≠ 0 := by
  simp only [h.frameDeriv_movedSum_height hw hB]
  refine ⟨fun hr p hp => hr _ _ (h.place_height p) hp, fun hr z y hy h0 => ?_⟩
  obtain ⟨p, hp, hz⟩ := h.exists_proj_eq_move hy z
  have h1 := h.move_height hz
  have h2 : μ (-h.height p) (μ z y) = y := by rw [← h1, h.neg_move]
  have h3 := hr p
  simp only [movedSum, hp, h1, h2] at h3
  exact h3 h0

variable [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
include he ht

/-- The condition is invariant under gauge transformations. -/
theorem hasRegularZeros_congr (hw : IsTransportWeight γ w) (hB : IsConnection I q B)
    (hBB' : IsGaugeEquivalent e q B B') (hr : HasRegularZeros e ρ q γ w μ B) :
    HasRegularZeros e ρ q γ w μ B' := fun z y hy h0 => by
  have h1 := h.isConnection_comp hB z
  have h2 := h.isGaugeEquivalent_comp hBB' z
  have h3 := (hw.transportSum_eq_zero_iff ht he h1 h2).1 h0
  obtain ⟨u, hu, h4⟩ := h2
  have h5 := ne_zero_of_mem_gaugeGroup hu
  rw [← h4, funext (h.movedDeriv_gaugeTransform he hw ht h1 hu h3), ← sign_ne_zero,
    sign_det_mul_mul (inv_ne_zero (h5 y)) (h5 x₀), sign_ne_zero]
  exact hr z y hy h3

/-- The sums of transports of the translates do not vanish near the ends, for all parameters in a
bounded set. -/
theorem exists_forall_transportSum_ne_zero {ν : Type*} [Fintype ν] {u : ν → κ → M → ℝ}
    (hw : IsTransportWeight γ w) (hu : ∀ k, IsTransportWeight γ (u k)) (hA : IsConnection I q A)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0)
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y ≠ 0)
    (h0 : ∀ k y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ (u k) (fun i x => A i (μ t x)) y = 0)
    (hB : IsConnection I q B) (hlim : ∀ i, Tendsto (fun x => B i x - A i x) (cocompact M) (𝓝 0))
    {U : Set (ν → ℝ)} (hU : Bornology.IsBounded U) : ∃ R, ∀ c ∈ U, ∀ z : ℂ, R < |z.re| →
      ∀ y, ρ y = 1 → transportSum q γ (w + ∑ k, c k • u k) (fun i x => B i (μ z x)) y ≠ 0 := by
  obtain ⟨a, ha, R₁, h₁⟩ := h.exists_le_norm_transportSum hw ht hA he hflat hne
  obtain ⟨R₂, h₂⟩ := h.exists_norm_transportSum_sub_lt_const hw ht hA hB hlim (half_pos ha)
  obtain ⟨C, hC, hUC⟩ := hU.exists_pos_norm_le
  have hε : 0 < a / 2 / (Fintype.card ν * C + 1) := by positivity
  have hu0 : ∀ k, ∃ R, ∀ z : ℂ, R < |z.re| → ∀ y, ρ y = 1 →
      ‖transportSum q γ (u k) (fun i x => B i (μ z x)) y‖ < a / 2 / (Fintype.card ν * C + 1) :=
      fun k => by
    obtain ⟨R, hR⟩ := h.exists_forall_transportSum_eq_zero (hu k) ht hA he hflat (h0 k)
    obtain ⟨R', hR'⟩ := h.exists_norm_transportSum_sub_lt_const (hu k) ht hA hB hlim hε
    refine ⟨max R R', fun z hz y hy => ?_⟩
    have h1 := hR' z ((le_max_right _ _).trans_lt hz) y hy
    rwa [hR z ((le_max_left _ _).trans_lt hz) y hy, sub_zero] at h1
  choose R₃ h₃ using hu0
  obtain ⟨R, hR⟩ := Finite.exists_le R₃
  refine ⟨max (max R₁ R₂) R, fun c hc z hz y hy hzero => ?_⟩
  rw [max_lt_iff, max_lt_iff] at hz
  rw [transportSum_add_sum_smul] at hzero
  have h4 : ‖∑ k, c k • transportSum q γ (u k) (fun i x => B i (μ z x)) y‖ ≤ a / 2 := by
    refine (norm_sum_le_of_le _ fun k _ => ?_ : _ ≤ ∑ k : ν, C * (a / 2 /
      (Fintype.card ν * C + 1))).trans ?_
    · rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm c k).trans (hUC c hc))
        (h₃ k z ((hR k).trans_lt hz.2) y hy).le (norm_nonneg _) hC.le
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith
  rw [← norm_neg, ← eq_neg_of_add_eq_zero_left hzero] at h4
  have h5 := h₁ z hz.1.1 y hy
  have h6 := h₂ z hz.1.2 y hy
  have h7 := norm_sub_norm_le (transportSum q γ w (fun i x => A i (μ z x)) y)
    (transportSum q γ w (fun i x => B i (μ z x)) y)
  rw [norm_sub_rev] at h6
  linarith

variable [SigmaCompactSpace M]

/-- **Generic sums of transports** are transverse to a connection and its translates. -/
theorem exists_isOpen_hasRegularZeros (hE : finrank ℝ E = 4) {n : ℕ} {u : Fin n → κ → M → ℝ}
    (hw : IsTransportWeight γ w) (hu : ∀ k, IsTransportWeight γ (u k)) (hA : IsConnection I q A)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0)
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y ≠ 0)
    (h0 : ∀ k y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ (u k) (fun i x => A i (μ t x)) y = 0)
    (hB : IsConnection I q B) (hlim : ∀ i, Tendsto (fun x => B i x - A i x) (cocompact M) (𝓝 0))
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hs : ∀ c ∈ U, ∀ z y, ρ y = 1 →
      transportSum q γ (w + ∑ k, c k • u k) (fun i x => B i (μ z x)) y = 0 →
        Submodule.span ℝ (range fun k => transportSum q γ (u k) (fun i x => B i (μ z x)) y) = ⊤) :
    ∃ V, IsOpen V ∧ Dense V ∧ ∀ c ∈ V ∩ U, HasRegularZeros e ρ q γ (w + ∑ k, c k • u k) μ B := by
  obtain ⟨R, hR⟩ := h.exists_forall_transportSum_ne_zero he ht hw hu hA hflat hne h0 hB hlim hUb
  have h1 : ∀ (c : Fin n → ℝ) p, movedSum q γ (w + ∑ k, c k • u k) μ B (h.height p)
      (h.rootData.proj p) = movedSum q γ w μ B (h.height p) (h.rootData.proj p) +
        ∑ k, c k • movedSum q γ (u k) μ B (h.height p) (h.rootData.proj p) := fun c p =>
    transportSum_add_sum_smul c _
  refine (exists_isOpen_det_frameDeriv_ne_zero hE (h.rootData.isLocalFrameOn_liftFrame he)
    (h.contMDiff_movedSum_height hw hB) (fun k => h.contMDiff_movedSum_height (hu k) hB) hU
    (RootData.isCompact_preimage_proj (h.isCompact_abs_log_le (2 * Real.pi * R)))
    (fun c hc p hp => ?_) fun c hc p hp => ?_).imp fun V hV => ⟨hV.1, hV.2.1, fun c hc =>
      (h.hasRegularZeros_iff (hw.add_sum_smul hu c) hB).2 ?_⟩
  · rw [← h1] at hp
    have h2 : |(h.height p).re| ≤ R := not_lt.1 fun h2 => hR c hc _ h2 _ (h.place_height p) hp
    rwa [h.re_height, abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀' Real.two_pi_pos] at h2
  · exact hs c hc _ _ (h.place_height p) ((h1 c p).trans hp)
  · simpa only [h1] using hV.2.2 c hc

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The moved sums of transports have zeros** if the charge is not zero. -/
theorem exists_transportSum_eq_zero (hw : IsTransportWeight γ w) (hA : IsConnection I q A)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0) (hc : charge he A ≠ 0)
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q γ w (fun i x => A i (μ t x)) y ≠ 0)
    (hB : B ∈ solutionsNear he (0 : Perturbation (I := I) e q) A)
    (hlim : ∀ i, Tendsto (fun x => B i x - A i x) (cocompact M) (𝓝 0)) :
    ∃ z y, ρ y = 1 ∧ transportSum q γ w (fun i x => B i (μ z x)) y = 0 := by
  by_contra! h1
  have hBc : IsConnection I q B := hB.1.isConnection
  have h2 := fun i => memLp_piLp_iff.1 hB.2.memLp_two i
  have h4 := fun i => memLp_piLp_iff.1 hB.2.memLp_four i
  have h3 := h.two_mul_charge he hw ht hA hBc hB.1.integrable hflat hlim h2 h4 hne
    fun p hp => absurd hp (h1 _ _ (h.place_height p))
  have h5 : {p | movedSum q γ w μ B (h.height p) (h.rootData.proj p) = 0} = ∅ :=
    eq_empty_of_forall_notMem fun p => h1 _ _ (h.place_height p)
  rw [h5, finsum_mem_empty, neg_zero, mul_eq_zero, or_iff_right two_ne_zero] at h3
  exact hc ((charge_eq_of_memLp he (h.isExhaustion he) (fun i => (hA i).1) (fun i => (hA i).2.1)
    (fun i => (hBc i).1) (fun i => (hBc i).2.1) (hA.integrable_energyDensity hflat) hB.1.integrable
    h2 h4).trans h3)

end IsPlaneMotion

end FurtherProofs.PropertyP
