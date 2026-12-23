/-
Functions of class L²_1 on a punctured surface lie in L⁴.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIntegrable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Functions of class `L²_1` on a punctured surface lie in `L⁴`

In the plane the integral of the fourth power of a function with compact support is at most a
constant times the square of its energy, by the inequality of Gagliardo, Nirenberg and Sobolev for
the square of the function.  A coordinate and a cut-off carry this to a piece of the surface.  The
charts and the half-cylinders at the punctures are finitely many such pieces.

## Main results

* `FarFloer.Taubes.IsCoordinate.exists_lintegral_pow_four_le`: the inequality in a coordinate.
* `FarFloer.Taubes.exists_isEmbedded_surface`: the embedding.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open scoped ComplexConjugate ContDiff Manifold Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Taubes

/-- Products and squares. -/
private theorem two_mul_mul_le_add_sq (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  induction a with
  | top => simp
  | coe a => induction b with
    | top => simp
    | coe b => exact_mod_cast (mul_assoc 2 a b).symm.trans_le (two_mul_le_add_sq a b)

/-- The inequality of Sobolev in the plane. -/
theorem exists_lintegral_pow_four_le : ∃ C : ℝ≥0, ∀ W : ℂ → ℝ, ContDiff ℝ 1 W →
    HasCompactSupport W →
      ∫⁻ ζ, ‖W ζ‖ₑ ^ 4 ≤ C * (∫⁻ ζ, (‖W ζ‖ₑ ^ 2 + ‖fderiv ℝ W ζ‖ₑ ^ 2)) ^ 2 := by
  refine ⟨eLpNormLESNormFDerivOneConst (volume : Measure ℂ) (2 : ℝ≥0) ^ 2, fun W hW hWc => ?_⟩
  have h0 : NNReal.HolderConjugate (finrank ℝ ℂ) 2 := by
    rw [finrank_real_complex]
    exact NNReal.HolderConjugate.two_two
  have h1 := pow_le_pow_left' (eLpNorm_le_eLpNorm_fderiv_one volume (hW.pow 2)
    (hWc.comp_left (g := (· ^ 2)) (by simp)) h0) 2
  have h2 : ∫⁻ ζ, ‖W ζ‖ₑ ^ 4 = eLpNorm (fun ζ => W ζ ^ 2) 2 ^ 2 := by
    refine Eq.trans (lintegral_congr fun ζ => ?_) (eLpNorm_pow_eq_lintegral _ _ 2).symm
    rw [enorm_pow, ← pow_mul]
  refine h2.trans_le (h1.trans ?_)
  rw [mul_pow, eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_pow]
  gcongr with ζ
  rw [fderiv_fun_pow 2 (hW.differentiable one_ne_zero ζ), enorm_smul]
  refine le_trans (le_of_eq ?_) (two_mul_mul_le_add_sq _ _)
  simp [enorm_mul, mul_assoc, Real.enorm_of_nonneg]

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}

/-- A coordinate with values in the punctured surface. -/
theorem IsCoordinate.exists_lift [T1Space v.Domain] [Nonempty (surface v)]
    (h : IsCoordinate v X Ψ b Ω) : ∃ Φ : ℂ → surface v, ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ := by
  classical
  exact ⟨fun ζ => if hζ : ζ ∈ Ω then ⟨Ψ ζ, h.mem_interior hζ⟩ else Classical.arbitrary _,
    fun ζ hζ => by simp [hζ]⟩

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Φ : ℂ → surface v}

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
theorem IsCoordinate.contMDiffAt_lift (h : IsCoordinate v X Ψ b Ω)
    (hΦ : ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) (hζ : ζ ∈ Ω) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ ζ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hζ)).congr_of_eventuallyEq
    (eventually_of_mem (h.isOpen.mem_nhds hζ) hΦ)

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The derivative of a function in a coordinate. -/
theorem IsCoordinate.enorm_fderiv_comp_sq_le (h : IsCoordinate v X Ψ b Ω)
    (hΦ : ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) (hζ : ζ ∈ Ω) {w : surface v → ℝ}
    (hw : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) w (Φ ζ)) :
    ‖fderiv ℝ (w ∘ Φ) ζ‖ₑ ^ 2 ≤
      ‖b ζ‖ₑ ^ 2 * ∑ i, ‖frameDeriv (surfaceFrame X) i w (Φ ζ)‖ₑ ^ 2 := by
  have k1 : (Subtype.val ∘ Φ) =ᶠ[𝓝 ζ] Ψ := eventually_of_mem (h.isOpen.mem_nhds hζ) hΦ
  have h1 := (h.contMDiffAt_lift hΦ hζ).mdifferentiableAt (by simp)
  have k2 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) ζ
    ((contMDiff_subtype_val (n := 1) (I := 𝓘(ℝ, ℂ)) (Φ ζ)).mdifferentiableAt one_ne_zero) h1
  rw [mfderiv_opens_subtype_val, k1.mfderiv_eq] at k2
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) w (Φ ζ) := ⟨_, rfl⟩
  have h2 (i : Fin 2) : frameDeriv (surfaceFrame X) i w (Φ ζ) = L (![1, I] i * X (Φ ζ)) := by
    rw [frameDeriv, ← hL]
    rfl
  have h3 (w' : ℂ) : fderiv ℝ (w ∘ Φ) ζ w' = L (w' * (conj (b ζ) * X (Φ ζ))) := by
    have k3 := h.mfderiv_apply hζ w'
    rw [← hΦ ζ hζ] at k3
    rw [← mfderiv_eq_fderiv, mfderiv_comp (I' := 𝓘(ℝ, ℂ)) ζ hw h1, ← hL, ← k3, k2]
    rfl
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = ⟨L (![1, I] 0 * X (Φ ζ)), L (![1, I] 1 * X (Φ ζ))⟩ := ⟨_, rfl⟩
  have h4 (c : ℂ) : L (c * X (Φ ζ)) = (conj c * d).re := by
    have h5 : c * X (Φ ζ) = c.re • (![1, I] 0 * X (Φ ζ)) + c.im • (![1, I] 1 * X (Φ ζ)) := by
      simp only [real_smul, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      linear_combination -X (Φ ζ) * re_add_im c
    rw [h5, map_add, map_smul, map_smul, hd]
    simp
  have h5 : ‖fderiv ℝ (w ∘ Φ) ζ‖ ≤ ‖b ζ * d‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w' => ?_
    rw [h3, ← mul_assoc, h4]
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    simp
    ring
  have h6 : ∑ i, ‖frameDeriv (surfaceFrame X) i w (Φ ζ)‖ₑ ^ 2 = ‖d‖ₑ ^ 2 := by
    have k3 {V : Type} [NormedAddCommGroup V] (x : V) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [Fin.sum_univ_two, h2, h2, hd, k3, k3, k3, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      Complex.sq_norm, normSq_apply]
    simp [sq]
  rw [h6, ← mul_pow, ← enorm_mul]
  gcongr
  exact enorm_le_iff_norm_le.2 h5

variable (hX : IsSurfaceField v σ l X)

/-- Integrals of functions on the punctured surface in a coordinate. -/
theorem IsCoordinate.setLIntegral_image_lift (h : IsCoordinate v X Ψ b Ω)
    (hΦ : ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) {s : Set ℂ} (hs : MeasurableSet s) (hsΩ : s ⊆ Ω)
    (hinj : InjOn Ψ s) (g : surface v → ℝ≥0∞) :
    ∫⁻ z in {z : surface v | (z : v.Domain) ∈ Ψ '' s}, g z ∂(surfaceMetric hX).volume =
      ∫⁻ ζ in s, ‖b ζ‖ₑ ^ 2 * g (Φ ζ) := by
  have h1 (z : surface v) : Function.extend Subtype.val g 0 (z : v.Domain) = g z :=
    Subtype.val_injective.extend_apply g 0 z
  have h2 := h.setLIntegral_image hX hs hsΩ hinj (Function.extend Subtype.val g 0)
  simp only [h1] at h2
  exact h2.trans (setLIntegral_congr_fun hs fun ζ hζ => by rw [← hΦ ζ (hsΩ hζ), h1])

/-- **The inequality of Sobolev in a coordinate.** -/
theorem IsCoordinate.exists_lintegral_pow_four_le (h : IsCoordinate v X Ψ b Ω) {θ : ℂ → ℝ}
    {A B : ℝ} (hθ : ContDiff ℝ 1 θ) (hA : ∀ ζ, ‖θ ζ‖ ≤ A ∧ ‖fderiv ℝ θ ζ‖ ≤ A) {κ : Type*}
    [Fintype κ] {t : κ → Set ℂ} (ht : ∀ k, MeasurableSet (t k)) (htΩ : ∀ k, t k ⊆ Ω)
    (hti : ∀ k, InjOn Ψ (t k)) (hb : ∀ k, ∀ ζ ∈ t k, ‖b ζ‖ ≤ B ∧ ‖(b ζ)⁻¹‖ ≤ B) {s : Set ℂ}
    (hs : MeasurableSet s) (hst : s ⊆ ⋃ k, t k) (hsi : InjOn Ψ s) (h1 : ∀ ζ ∈ s, θ ζ = 1) :
    ∃ C : ℝ≥0, ∀ w : surface v → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ w →
      (∃ L ⊆ ⋃ k, t k, IsCompact L ∧ ∀ ζ ∈ Ω, ζ ∉ L → ∀ z : surface v, Ψ ζ = z →
        θ ζ * w z = 0) →
      ∫⁻ z in {z : surface v | (z : v.Domain) ∈ Ψ '' s}, ‖w z‖ₑ ^ 4 ∂(surfaceMetric hX).volume ≤
        C * frameEnergy (surfaceMetric hX).frame w ^ 2 := by
  rcases isEmpty_or_nonempty (surface v) with hv | hv
  · exact ⟨0, fun w _ _ => by simp [Measure.eq_zero_of_isEmpty]⟩
  obtain ⟨Φ, hΦ⟩ := h.exists_lift
  obtain ⟨C, hC⟩ := FarFloer.Taubes.exists_lintegral_pow_four_le
  have hle {V : Type} [NormedAddCommGroup V] {x : V} {a : ℝ} (hx : ‖x‖ ≤ a) :
      ‖x‖ₑ ≤ a.toNNReal := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  have hA' (ζ : ℂ) := And.intro (hle (hA ζ).1) (hle (hA ζ).2)
  have hb' (k : κ) (ζ : ℂ) (hζ : ζ ∈ t k) := And.intro (hle (hb k ζ hζ).1) (hle (hb k ζ hζ).2)
  generalize A.toNNReal = A at hA'
  generalize B.toNNReal = B at hb'
  refine ⟨B ^ 2 * (C * (Fintype.card κ * (3 * A ^ 2 * B ^ 2)) ^ 2), fun w hw ⟨L, hL, hLc, h0⟩ => ?_⟩
  have hLΩ : L ⊆ Ω := hL.trans (iUnion_subset htΩ)
  set U := w ∘ Φ
  set W := Ω.indicator fun ζ => θ ζ * U ζ with hW
  have hW0 (ζ : ℂ) (hζ : ζ ∉ L) : W ζ = 0 := indicator_apply_eq_zero.2 fun h' =>
    h0 ζ h' hζ _ (hΦ ζ h').symm
  have hWe (ζ : ℂ) (hζ : ζ ∉ L) : W =ᶠ[𝓝 ζ] fun _ => 0 := by
    filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hζ] with y hy
    exact hW0 y hy
  have hWΩ (ζ : ℂ) (hζ : ζ ∈ Ω) : W =ᶠ[𝓝 ζ] fun ζ => θ ζ * U ζ := by
    filter_upwards [h.isOpen.mem_nhds hζ] with y hy
    exact indicator_of_mem hy _
  have hU (ζ : ℂ) (hζ : ζ ∈ Ω) : ContDiffAt ℝ ∞ U ζ :=
    ((hw _).comp ζ (h.contMDiffAt_lift hΦ hζ)).contDiffAt
  have hWs : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.2 fun ζ => by
    by_cases hζ : ζ ∈ Ω
    · exact (hθ.contDiffAt.mul ((hU ζ hζ).of_le (by simp))).congr_of_eventuallyEq (hWΩ ζ hζ)
    · exact contDiffAt_const.congr_of_eventuallyEq (hWe ζ fun h' => hζ (hLΩ h'))
  have hWc : HasCompactSupport W := HasCompactSupport.intro hLc hW0
  set E := fun z => ‖w z‖ₑ ^ 2 + ∑ i, ‖frameDeriv (surfaceFrame X) i w z‖ₑ ^ 2
  have h2 (k : κ) (ζ : ℂ) (hζ : ζ ∈ t k) : ‖W ζ‖ₑ ^ 2 + ‖fderiv ℝ W ζ‖ₑ ^ 2 ≤
      3 * A ^ 2 * B ^ 2 * (‖b ζ‖ₑ ^ 2 * E (Φ ζ)) := by
    have hζΩ := htΩ k hζ
    obtain ⟨hb1, hb2⟩ := hb' k ζ hζ
    replace hb2 : 1 ≤ B * ‖b ζ‖ₑ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_left hb2 _)
      rw [← enorm_mul, inv_mul_cancel₀ (h.ne_zero hζΩ), enorm_one]
    have h3 : ‖fderiv ℝ W ζ‖ₑ ≤ A * (‖fderiv ℝ U ζ‖ₑ + ‖U ζ‖ₑ) := by
      rw [(hWΩ ζ hζΩ).fderiv_eq, fderiv_fun_mul (hθ.differentiable one_ne_zero ζ)
        ((hU ζ hζΩ).differentiableAt (by simp)), mul_add]
      refine (enorm_add_le (θ ζ • fderiv ℝ U ζ) (U ζ • fderiv ℝ θ ζ)).trans ?_
      rw [enorm_smul, enorm_smul, mul_comm ‖U ζ‖ₑ]
      gcongr
      · exact (hA' ζ).1
      · exact (hA' ζ).2
    have h4 : ‖W ζ‖ₑ ≤ A * ‖U ζ‖ₑ := by
      rw [(hWΩ ζ hζΩ).self_of_nhds, enorm_mul]
      gcongr
      exact (hA' ζ).1
    have h5 := h.enorm_fderiv_comp_sq_le hΦ hζΩ (hw.mdifferentiableAt (by simp))
    have h6 : 1 ≤ (B * ‖b ζ‖ₑ) ^ 2 := one_le_pow₀ hb2
    have h7 : (1 : ℝ≥0∞) ≤ B ^ 2 := by
      rw [sq]
      exact hb2.trans (by gcongr)
    set u := ‖U ζ‖ₑ
    set d := ‖fderiv ℝ U ζ‖ₑ
    calc ‖W ζ‖ₑ ^ 2 + ‖fderiv ℝ W ζ‖ₑ ^ 2
        ≤ (A * u) ^ 2 + (A * (d + u)) ^ 2 := by gcongr
      _ = A ^ 2 * (u ^ 2 + (d ^ 2 + u ^ 2 + 2 * (d * u))) := by ring
      _ ≤ A ^ 2 * (u ^ 2 + (d ^ 2 + u ^ 2 + (d ^ 2 + u ^ 2)) + d ^ 2) := by
        refine mul_le_mul_right (le_add_right ?_) _
        gcongr
        exact two_mul_mul_le_add_sq d u
      _ = 3 * A ^ 2 * (1 * u ^ 2 + 1 * d ^ 2) := by ring
      _ ≤ 3 * A ^ 2 * ((B * ‖b ζ‖ₑ) ^ 2 * u ^ 2 + B ^ 2 *
            (‖b ζ‖ₑ ^ 2 * ∑ i, ‖frameDeriv (surfaceFrame X) i w (Φ ζ)‖ₑ ^ 2)) := by gcongr
      _ = _ := by
        simp only [E, u, U, Function.comp_apply]
        ring
  have h3 : ∫⁻ ζ, (‖W ζ‖ₑ ^ 2 + ‖fderiv ℝ W ζ‖ₑ ^ 2) ≤
      Fintype.card κ * (3 * A ^ 2 * B ^ 2) * frameEnergy (surfaceMetric hX).frame w := by
    have h4 : ∫⁻ ζ, (‖W ζ‖ₑ ^ 2 + ‖fderiv ℝ W ζ‖ₑ ^ 2) =
        ∫⁻ ζ in ⋃ k, t k, (‖W ζ‖ₑ ^ 2 + ‖fderiv ℝ W ζ‖ₑ ^ 2) := by
      refine (setLIntegral_eq_of_support_subset
        (Function.support_subset_iff'.2 fun ζ hζ => ?_)).symm
      have h5 : ζ ∉ L := fun h' => hζ (hL h')
      have h6 : ‖fderiv ℝ W ζ‖ₑ = 0 := by
        rw [(hWe ζ h5).fderiv_eq, fderiv_fun_const]
        exact enorm_zero (E := ℂ →L[ℝ] ℝ)
      rw [hW0 ζ h5, h6]
      simp
    rw [h4]
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype, mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    refine (setLIntegral_mono' (ht k) (h2 k)).trans ?_
    rw [lintegral_const_mul' _ _ (by finiteness),
      ← h.setLIntegral_image_lift hX hΦ (ht k) (htΩ k) (hti k)]
    gcongr
    exact setLIntegral_le_lintegral _ _
  have h4 : ∫⁻ ζ in s, ‖b ζ‖ₑ ^ 2 * ‖w (Φ ζ)‖ₑ ^ 4 ≤ B ^ 2 * ∫⁻ ζ, ‖W ζ‖ₑ ^ 4 := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine (setLIntegral_mono' hs fun ζ hζ => ?_).trans (setLIntegral_le_lintegral s _)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hst hζ)
    have h5 : W ζ = w (Φ ζ) := by
      rw [(hWΩ ζ (htΩ k hk)).self_of_nhds]
      exact (congrArg (· * U ζ) (h1 ζ hζ)).trans (one_mul _)
    rw [h5]
    gcongr
    exact (hb' k ζ hk).1
  rw [h.setLIntegral_image_lift hX hΦ hs (hst.trans (iUnion_subset htΩ)) hsi]
  refine h4.trans ?_
  push_cast
  rw [mul_assoc, mul_assoc, ← mul_pow]
  gcongr
  exact (hC W hWs hWc).trans (by gcongr)

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Products of functions of two coordinates of the plane. -/
private theorem norm_fderiv_mul_le {f g : ℝ → ℝ} {D D' : ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hf1 : ∀ t, |f t| ≤ 1) (hg1 : ∀ t, |g t| ≤ 1) (hD : ∀ t, |deriv f t| ≤ D)
    (hD' : ∀ t, |deriv g t| ≤ D') {K L : ℂ →L[ℝ] ℝ} (hK : ‖K‖ ≤ 1) (hL : ‖L‖ ≤ 1) (ζ : ℂ) :
    ‖f (K ζ) * g (L ζ)‖ ≤ max 1 (D + D') ∧
      ‖fderiv ℝ (fun ζ => f (K ζ) * g (L ζ)) ζ‖ ≤ max 1 (D + D') := by
  have h := ((hf.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt ζ K.hasFDerivAt).fun_mul
    ((hg.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt ζ L.hasFDerivAt)
  constructor
  · rw [norm_mul]
    exact (mul_le_one₀ (hf1 _) (norm_nonneg _) (hg1 _)).trans (le_max_left _ _)
  · refine (congrArg norm h.fderiv).trans_le ((norm_add_le _ _).trans ?_)
    rw [add_comm D]
    refine (add_le_add ?_ ?_).trans (le_max_right _ _)
    · rw [norm_smul, norm_smul]
      exact (mul_le_of_le_one_left (by positivity) (hf1 _)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (hD' _))
    · rw [norm_smul, norm_smul]
      exact (mul_le_of_le_one_left (by positivity) (hg1 _)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hK).trans (hD _))

/-- The inequality near a point of the punctured surface. -/
private theorem exists_mem_nhds_of_mem_interior {z₀ : v.Domain} (hz₀ : z₀ ∈ v.interior) :
    ∃ K ∈ 𝓝 z₀, ∃ C : ℝ≥0, ∀ w : surface v → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ w →
      HasCompactSupport w → ∫⁻ z in {z : surface v | (z : v.Domain) ∈ K}, ‖w z‖ₑ ^ 4
        ∂(surfaceMetric hX).volume ≤ C * frameEnergy (surfaceMetric hX).frame w ^ 2 := by
  have h := isCoordinate_chart hX z₀
  set Ω := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior
  have h0 : chartAt ℂ z₀ z₀ ∈ Ω := ⟨mem_chart_target ℂ z₀, by
    rw [mem_preimage, (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)]
    exact hz₀⟩
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds h0)
  set f : ContDiffBump (chartAt ℂ z₀ z₀) := ⟨r / 2, r, by positivity, by linarith⟩
  have hc := isCompact_closedBall (chartAt ℂ z₀ z₀) r
  have hb := h.contDiffOn.continuousOn.mono hrΩ
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hb
  obtain ⟨B', hB'⟩ := hc.exists_bound_of_continuousOn (hb.inv₀ fun ζ hζ => h.ne_zero (hrΩ hζ))
  obtain ⟨A, hA⟩ := ((f.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  have hi : InjOn (chartAt ℂ z₀).symm (Metric.closedBall (chartAt ℂ z₀ z₀) r) :=
    (chartAt ℂ z₀).symm.injOn.mono (hrΩ.trans inter_subset_left)
  have hs : Metric.closedBall (chartAt ℂ z₀ z₀) (r / 2) ⊆ Metric.closedBall (chartAt ℂ z₀ z₀) r :=
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨C, hC⟩ := h.exists_lintegral_pow_four_le hX (θ := f) (A := max 1 A) (B := max B B')
    (κ := Unit) (t := fun _ => Metric.closedBall (chartAt ℂ z₀ z₀) r) f.contDiff
    (fun ζ => ⟨((abs_of_nonneg f.nonneg).trans_le f.le_one).trans (le_max_left 1 A),
      (hA ζ).trans (le_max_right 1 A)⟩) (fun _ => measurableSet_closedBall) (fun _ => hrΩ)
    (fun _ => hi) (fun _ ζ hζ => ⟨(hB ζ hζ).trans (le_max_left B B'),
      (hB' ζ hζ).trans (le_max_right B B')⟩) measurableSet_closedBall
    (hs.trans (subset_iUnion (fun _ : Unit => _) ())) (hi.mono hs)
    fun ζ hζ => f.one_of_mem_closedBall hζ
  refine ⟨_, ?_, C, fun w hw _ => hC w hw ⟨_, subset_iUnion (fun _ : Unit => _) (), hc,
    fun ζ _ hζ z _ => ?_⟩⟩
  · have h1 := (chartAt ℂ z₀).symm.image_mem_nhds (mem_chart_target ℂ z₀)
      (Metric.closedBall_mem_nhds (chartAt ℂ z₀ z₀) (half_pos hr))
    rwa [(chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)] at h1
  · rw [f.zero_of_le_dist (not_le.1 hζ).le, zero_mul]

/-- The inequality near a puncture. -/
private theorem exists_mem_nhds_of_mem_punctures {z₀ : v.Domain} (hz₀ : z₀ ∈ v.punctures) :
    ∃ K ∈ 𝓝 z₀, ∃ C : ℝ≥0, ∀ w : surface v → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ w →
      HasCompactSupport w → ∫⁻ z in {z : surface v | (z : v.Domain) ∈ K}, ‖w z‖ₑ ^ 4
        ∂(surfaceMetric hX).volume ≤ C * frameEnergy (surfaceMetric hX).frame w ^ 2 := by
  obtain ⟨R₁, h, -⟩ := exists_isCoordinate_end hX hz₀ (P := fun _ => True) (by simp)
  obtain ⟨R₂, hi⟩ := exists_injOn_endStrip z₀ (σ z₀)
  set R := max R₁ R₂
  have hp : Function.Periodic (endMap v z₀ (σ z₀)) I := endMap_add_I v z₀ (σ z₀)
  set f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ := ((f.contDiff (n := 1)).continuous_deriv
    le_rfl).bounded_above_of_compact_support f.hasCompactSupport.deriv
  obtain ⟨D', -, hD'⟩ := exists_bound_deriv_stepCutoff
  set L : ℂ →L[ℝ] ℝ := (-(σ z₀ : ℤ) : ℝ) • reCLM
  have hL : ‖L‖ ≤ 1 := by
    rw [norm_smul, reCLM_norm, mul_one, norm_neg, Int.norm_cast_real, Int.norm_eq_abs,
      ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (σ z₀).isUnit, Int.cast_one]
  have hg : ContDiff ℝ 1 (stepCutoff (-(R + 2))) := (contDiff_stepCutoff _).of_le (by simp)
  have hf : ContDiff ℝ 1 f := f.contDiff
  have hθ : ContDiff ℝ 1 fun ζ => f (imCLM ζ) * stepCutoff (-(R + 2)) (L ζ) :=
    (hf.comp imCLM.contDiff).mul (hg.comp L.contDiff)
  have hA := norm_fderiv_mul_le hf hg (fun t => (abs_of_nonneg f.nonneg).trans_le f.le_one)
    (abs_stepCutoff_le_one _) hD (hD' _) imCLM_norm.le hL
  set t : Finset.Icc (-1 : ℤ) 1 → Set ℂ := fun k => {ζ | ζ - (k : ℤ) * I ∈ endStrip (σ z₀) R}
  have ht (k) (ζ : ℂ) (hζ : ζ ∈ t k) : R < σ z₀ * ζ.re := by
    simpa using hζ.1
  have hi' : InjOn (endMap v z₀ (σ z₀)) (endStrip (σ z₀) R) :=
    hi.mono fun ζ (hζ : ζ ∈ endStrip (σ z₀) R) => show ζ ∈ endStrip (σ z₀) R₂ from
      ⟨(le_max_right _ _).trans_lt hζ.1, hζ.2⟩
  have hti (k) : InjOn (endMap v z₀ (σ z₀)) (t k) := fun ζ hζ ζ' hζ' e => by
    rw [← hp.sub_int_mul_eq k, ← hp.sub_int_mul_eq (x := ζ') k] at e
    exact sub_left_injective (hi' hζ hζ' e)
  have hs : endStrip (σ z₀) (R + 2) ⊆ endStrip (σ z₀) R := fun ζ hζ =>
    ⟨(by linarith : R < R + 2).trans hζ.1, hζ.2⟩
  have hst : endStrip (σ z₀) (R + 2) ⊆ ⋃ k, t k := fun ζ hζ =>
    mem_iUnion.2 ⟨⟨0, by simp⟩, by simpa [t] using hs hζ⟩
  have hLζ (ζ : ℂ) : L ζ = -(σ z₀ * ζ.re) := (neg_mul _ _)
  have h1 (ζ : ℂ) (hζ : ζ ∈ endStrip (σ z₀) (R + 2)) :
      f (imCLM ζ) * stepCutoff (-(R + 2)) (L ζ) = 1 := by
    rw [hLζ, stepCutoff_eq_one (neg_le_neg hζ.1.le), f.one_of_mem_closedBall, one_mul]
    rw [Real.closedBall_eq_Icc]
    norm_num
    exact ⟨hζ.2.1, hζ.2.2.le⟩
  have hb (ζ : ℂ) : ‖exp (2 * Real.pi * l z₀ * ζ.im * I)‖ = 1 := by
    rw [← norm_exp_ofReal_mul_I (2 * Real.pi * l z₀ * ζ.im)]
    push_cast
    rfl
  obtain ⟨C, hC⟩ := h.exists_lintegral_pow_four_le hX hθ hA (B := 1)
    (fun k => (measurableSet_endStrip R).preimage (by fun_prop))
    (fun k ζ hζ => (le_max_left _ _).trans_lt (ht k ζ hζ)) hti (fun k ζ _ => by simp [hb])
    (measurableSet_endStrip _) hst (hi'.mono hs) h1
  have h2 : {z : surface v | (z : v.Domain) ∈
      {z | z ≠ z₀ → z ∈ endMap v z₀ (σ z₀) '' endStrip (σ z₀) (R + 2)}} ⊆
        {z : surface v | (z : v.Domain) ∈ endMap v z₀ (σ z₀) '' endStrip (σ z₀) (R + 2)} :=
    fun z hz => hz fun e => z.2 (e ▸ hz₀)
  refine ⟨_, eventually_nhdsWithin_iff.1 (eventually_mem_endStrip z₀ (σ z₀) (R + 2)), C,
    fun w hw hwc => (lintegral_mono_set h2).trans (hC w hw ?_)⟩
  have h3 : ∀ᶠ z in 𝓝[≠] z₀, z ∉ Subtype.val '' tsupport w := by
    refine nhdsWithin_le_nhds
      ((hwc.isCompact.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨z, -, rfl⟩
    exact z.2 hz₀
  obtain ⟨R', hR'⟩ := exists_endMap (σ z₀) h3
  have hσ : ((σ z₀ : ℤ) : ℝ) * (σ z₀ : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine ⟨(fun q : ℝ × ℝ => (⟨σ z₀ * q.1, q.2⟩ : ℂ)) '' Icc (R + 1) R' ×ˢ Icc (-1 / 2) (3 / 2), ?_,
    (isCompact_Icc.prod isCompact_Icc).image ?_, fun ζ _ hζ z hz => ?_⟩
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have h4 : -1 ≤ ⌊q.2⌋ := Int.le_floor.2 (by push_cast; linarith [hq2.1])
    have h5 : ⌊q.2⌋ < 2 := Int.floor_lt.2 (by push_cast; linarith [hq2.2])
    refine mem_iUnion.2 ⟨⟨⌊q.2⌋, Finset.mem_Icc.2 ⟨h4, by omega⟩⟩, ?_, ?_⟩
    · have h6 : ((⟨σ z₀ * q.1, q.2⟩ : ℂ) - (⌊q.2⌋ : ℤ) * I).re = σ z₀ * q.1 := by simp
      rw [h6, ← mul_assoc, hσ, one_mul]
      exact (lt_add_one R).trans_le hq1.1
    · have h6 : ((⟨σ z₀ * q.1, q.2⟩ : ℂ) - (⌊q.2⌋ : ℤ) * I).im = Int.fract q.2 := by simp
      exact h6 ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · exact equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  · by_contra h4
    obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 h4
    obtain ⟨h7, h8⟩ := mul_ne_zero_iff.1 h5
    have h9 : dist ζ.im (1 / 2) < 1 := by_contra fun h => h7 (f.zero_of_le_dist (not_lt.1 h))
    rw [Real.dist_eq, abs_lt] at h9
    refine hζ ⟨(σ z₀ * ζ.re, ζ.im), ⟨⟨?_, ?_⟩, ?_, ?_⟩, Complex.ext ?_ rfl⟩
    · refine le_of_not_gt fun h => h8 (stepCutoff_eq_zero ?_)
      rw [hLζ]
      linarith
    · exact le_of_not_gt fun h => (hR' ζ h).2.2 ⟨z, subset_tsupport w h6, hz.symm⟩
    · linarith
    · linarith
    · simp [← mul_assoc, hσ]

variable [CompactSpace v.Domain]

/-- The inequality of Sobolev on a punctured surface. -/
theorem exists_isSobolevPiece_surface :
    ∃ C : ℝ≥0, IsSobolevPiece 𝓘(ℝ, ℂ) (surfaceMetric hX).frame univ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.induction_on (p := fun K : Set v.Domain => ∃ C : ℝ≥0,
    ∀ w : surface v → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
      ∫⁻ z in {z : surface v | (z : v.Domain) ∈ K}, ‖w z‖ₑ ^ 4 ∂(surfaceMetric hX).volume ≤
        C * frameEnergy (surfaceMetric hX).frame w ^ 2) ⟨0, by simp⟩
    (fun K L hKL ⟨C, hC⟩ => ⟨C, fun w hw hwc => (lintegral_mono_set fun (z : surface v) hz =>
      hKL hz).trans (hC w hw hwc)⟩)
    (fun K L ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, fun w hw hwc => (lintegral_union_le _ _ _).trans
      ((add_le_add (hC w hw hwc) (hD w hw hwc)).trans_eq (by rw [ENNReal.coe_add, add_mul]))⟩)
    fun z _ => by
      rw [nhdsWithin_univ]
      by_cases hz : z ∈ v.punctures
      · exact exists_mem_nhds_of_mem_punctures hX hz
      · exact exists_mem_nhds_of_mem_interior hX hz
  exact ⟨C, fun w hw hwc _ => by simpa using hC w hw hwc⟩

/-- **Functions of class `L²_1` on a punctured surface lie in `L⁴`.** -/
theorem exists_isEmbedded_surface :
    ∃ C : ℝ≥0, (MetricBundle.trivial (surfaceMetric hX) ℂ).IsEmbedded C := by
  obtain ⟨C, hC⟩ := exists_isSobolevPiece_surface hX
  exact ⟨C + 1, MetricBundle.isEmbedded _ hC⟩

end FarFloer.Taubes
