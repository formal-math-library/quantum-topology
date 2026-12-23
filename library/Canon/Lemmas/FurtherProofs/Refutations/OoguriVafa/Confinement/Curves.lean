/-
Almost holomorphic curves of area zero stay in a ball.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.Radial
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SmallEnergy
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair

/-!
# Confinement of curves

Let `w` be a holomorphic map from a symplectic manifold to a hermitian space.  A curve that is
holomorphic for small perturbations of the complex structure has image in a ball under `w` if its
boundary lies outside the ball and the image has area zero.

## Main result

* `FurtherProofs.OoguriVafa.exists_forall_norm_lt`
-/

open Manifold Module Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- For a structure close to a compatible one the area density of a curve is at least half of that
for the compatible one. -/
theorem apply_le_two_mul_of_isWithin (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) {ε : ℝ} (hε : (2 * ε) ^ 2 < 1)
    {x : X} {A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hA : IsWithin σ J ε x A (J x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    σ.toFun x ![v, J x v] ≤ 2 * σ.toFun x ![v, A v] := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h (y) : σ.toFun x ![0, y] = 0 := (σ.toFun x).map_coord_zero 0 rfl
    rw [h, h, mul_zero]
  have hswap (y z) : σ.toFun x ![y, z] = -σ.toFun x ![z, y] := by
    refine Eq.trans (congrArg (σ.toFun x) (funext fun i => ?_))
      ((σ.toFun x).toAlternatingMap.map_swap ![z, y] (i := 0) (j := 1) (by decide))
    fin_cases i <;> rfl
  have hsmul (c : ℝ) (y z) : σ.toFun x ![c • y, z] = c * σ.toFun x ![y, z] :=
    (σ.toFun x).vecCons_smul ![z] c y
  have hadd (y z w) : σ.toFun x ![y + z, w] = σ.toFun x ![y, w] + σ.toFun x ![z, w] :=
    (σ.toFun x).vecCons_add ![w] y z
  have h1 : IsWithin σ J (2 * ε) x ((2 : ℝ) • A - J x) (J x) := fun y => by
    have h2 : ((2 : ℝ) • A - J x - J x) y = (2 : ℝ) • (A - J x) y := by
      simp only [sub_apply, smul_apply]
      module
    rw [h2, map_smul, hsmul, hswap, hsmul, hswap]
    linarith [hA y]
  have h2 := pos_of_isWithin hJ ht hc hε h1 hv
  have h3 : ((2 : ℝ) • A - J x) v + J x v = (2 : ℝ) • A v := sub_add_cancel _ _
  have h4 := hadd (((2 : ℝ) • A - J x) v) (J x v) v
  rw [h3, hsmul] at h4
  linarith [hswap v (A v), hswap v (J x v), hswap v (((2 : ℝ) • A - J x) v)]

/-- The standard symplectic form on two vectors that almost span a complex line is not very
negative. -/
theorem neg_norm_sub_sq_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {τ : V [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ∀ v w : V, τ ![v, w] = (inner ℂ v w).im) (v w : V) :
    -‖w - Complex.I • v‖ ^ 2 ≤ 4 * τ ![v, w] := by
  have h1 : (inner ℂ v (Complex.I • v)).im = ‖v‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) v (w - Complex.I • v)))).1
  rw [inner_sub_right, Complex.sub_im, h1, ← hτ] at h2
  nlinarith [sq_nonneg (2 * ‖v‖ - ‖w - Complex.I • v‖)]

/-- A map whose derivative vanishes on an open set is locally constant there. -/
theorem eventually_eq_of_mfderiv_eq_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {O : Set S} (hO : IsOpen O)
    (h : ∀ p ∈ O, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p = 0) {p : S} (hp : p ∈ O) :
    ∀ᶠ q in 𝓝 p, u q = u p := by
  set U := O ∩ u ⁻¹' (chartAt E (u p)).source
  have hU : IsOpen U := hO.inter ((chartAt E (u p)).open_source.preimage hu.continuous)
  have hpU : p ∈ U := ⟨hp, mem_chart_source E (u p)⟩
  have hc (q) (hq : q ∈ U) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (u p)) (u q) :=
    mdifferentiableAt_atlas (chart_mem_atlas E (u p)) hq.2
  have hd (q) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u q := (hu q).mdifferentiableAt (by simp)
  filter_upwards [Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) hU
    (s := chartAt E (u p) ∘ u) (fun q hq => (hc q hq).comp q (hd q)) (fun q hq => by
      rw [mfderiv_comp q (hc q hq) (hd q), h q hq.1]
      exact ContinuousLinearMap.comp_zero _) hpU, hU.mem_nhds hpU] with q hq hqU
  exact (chartAt E (u p)).injOn hqU.2 hpU.2 hq

/-- **Confinement.**  Let `w` be a holomorphic map to a hermitian space whose derivative is
injective outside a ball.  Curves of bounded area with boundary outside a larger ball, which are
holomorphic for small perturbations of the structure and whose images have area zero, are mapped
into the larger ball. -/
theorem exists_forall_norm_lt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w])
    {w : X → V} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hwJ : ∀ x v, (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x (J x v)) =
      Complex.I • (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v))
    {τ : V [⋀^Fin 2]→L[ℝ] ℝ} (hτ : ∀ v w : V, τ ![v, w] = (inner ℂ v w).im)
    {K r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hK : ∀ x v, ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v)‖ ^ 2 ≤ K * σ.toFun x ![v, J x v])
    (hK' : ∀ x, r₀ ≤ ‖w x‖ → ∀ v, σ.toFun x ![v, J x v] ≤
      K * ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w x v)‖ ^ 2)
    {L : Set X} (hL : ∀ x ∈ L, r₁ ≤ ‖w x‖) (a : ℝ) :
    ∃ ε > 0, ∀ (u : BareMap L)
      (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ p x, IsWithin σ J ε x (J' p x) (J x)) → u.IsHolomorphic J' →
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
        (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) ≤ a →
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
        (pullback (𝓡∂ 2) 𝓘(ℝ, V) (w ∘ u.toFun) fun _ => τ) = 0 →
      ∀ p, ‖w (u.toFun p)‖ < r₁ := by
  -- the constants
  obtain ⟨M, hM, hKM⟩ : ∃ M : ℝ, 0 < M ∧ K ≤ M := ⟨max K 1, by positivity, le_max_left _ _⟩
  have hσ (x v) : 0 ≤ σ.toFun x ![v, J x v] := by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [((σ.toFun x).map_coord_zero 0 rfl).ge, (ht x v hv).le]
  replace hK (x v) := (hK x v).trans (mul_le_mul_of_nonneg_right hKM (hσ x v))
  replace hK' (x) (hx : r₀ ≤ ‖w x‖) (v) :=
    (hK' x hx v).trans (mul_le_mul_of_nonneg_right hKM (sq_nonneg _))
  obtain ⟨c, hc0, hcV⟩ := exists_forall_mfderiv_eq_zero V (C := 7) (by norm_num)
  -- the levels of half the square of the norm, scaled
  have hr₁ : 0 < r₁ := hr₀.trans hr
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (r₁ ^ 2 - r₀ ^ 2) / (2 * r₁) / 3 := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    have : r₀ ^ 2 < r₁ ^ 2 := by gcongr
    exact div_pos (div_pos (by linarith) (by linarith)) (by norm_num)
  have hm3 : r₀ ^ 2 / (2 * r₁) + 3 * m = r₁ ^ 2 / (2 * r₁) := by
    rw [hm]
    ring
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ : ∃ ε : ℝ, (M * ε ≤ 1 / 2 ∧ (2 * ε) ^ 2 < 1 ∧
      M * ε ^ 2 * |a| < c * m ^ 2) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, M * ε < 1 / 2 :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (by norm_num)
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, (2 * ε) ^ 2 < 1 :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (by norm_num)
    have h3 : ∀ᶠ ε : ℝ in 𝓝 0, M * ε ^ 2 * |a| < c * m ^ 2 :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (by positivity)
    obtain ⟨ε, hε, h⟩ := (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨ε, ⟨hε.1.le, hε.2⟩, h⟩
  refine ⟨ε, hε, fun u J' hJ' hu ha h0 p => not_le.1 fun hp => ?_⟩
  -- the derivatives of the image
  let f : u.carrier → V := w ∘ u.toFun
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f := hw.comp hu.1
  let b (q : u.carrier) : E :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))
  have hf1 (q) : partialDeriv f 1 q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun q) (b q) :=
    mfderiv_comp_apply q ((hw _).mdifferentiableAt (by simp)) ((hu.1 q).mdifferentiableAt (by simp))
      (EuclideanSpace.single 1 (1 : ℝ))
  have hf0 (q) : partialDeriv f 0 q =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun q) (J' q (u.toFun q) (b q)) :=
    (mfderiv_comp_apply q ((hw _).mdifferentiableAt (by simp))
      ((hu.1 q).mdifferentiableAt (by simp)) (EuclideanSpace.single 0 (1 : ℝ))).trans
      (congrArg _ (hu.2 q))
  have hδ (q) : ‖partialDeriv f 0 q - Complex.I • partialDeriv f 1 q‖ ^ 2 ≤
      M * (ε ^ 2 * σ.toFun (u.toFun q) ![b q, J (u.toFun q) (b q)]) := by
    have h1 : partialDeriv f 0 q - Complex.I • partialDeriv f 1 q =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun q) ((J' q (u.toFun q) - J (u.toFun q)) (b q)) := by
      rw [hf0, hf1, ← hwJ]
      exact (map_sub _ _ _).symm
    rw [h1]
    exact (hK _ _).trans (mul_le_mul_of_nonneg_left (hJ' q _ _) hM.le)
  have hq (q) (h : r₀ ≤ ‖f q‖) : ‖partialDeriv f 0 q - Complex.I • partialDeriv f 1 q‖ ≤
      1 / 2 * ‖partialDeriv f 1 q‖ := by
    have h1 := hK' _ h (b q)
    rw [← hf1] at h1
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((hδ q).trans ?_)
    calc _ ≤ M * (ε ^ 2 * (M * ‖partialDeriv f 1 q‖ ^ 2)) := by gcongr
      _ = (M * ε) ^ 2 * ‖partialDeriv f 1 q‖ ^ 2 := by ring
      _ ≤ (1 / 2) ^ 2 * ‖partialDeriv f 1 q‖ ^ 2 := by gcongr
      _ = _ := by ring
  -- the area outside the small ball
  obtain ⟨κ, hκ, hprim⟩ := exists_hasPrimitiveBeyond hτ hf hr₀ hr hq
    (fun q hq => hL _ (u.mapsTo_boundary hq)) h0
  let ρ : u.carrier → ℝ := fun q => ‖f q‖ ^ 2 / (2 * r₁)
  have hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ :=
    ((contDiff_norm_sq ℂ).div_const _).contMDiff.comp hf
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - r₀ ^ 2 / (2 * r₁)) / m)
  have hχ : Continuous χ :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hγ := (((isSmoothForm_self_iff fun _ => τ).2 contDiff_const).pullback hf).continuousInCharts
  have hE : integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      (fun q => χ (ρ q) • pullback (𝓡∂ 2) 𝓘(ℝ, V) f (fun _ => τ) q) ≤ M * ε ^ 2 * |a| := by
    have hη := (((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback
      hu.1).const_smul (M * ε ^ 2)).continuousInCharts
    have h1 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation _)
      hγ hη finrank_euclideanSpace_fin.symm
    refine (integral_le_integral (fun c v =>
      (hχ.comp hρ.continuous).continuousOn.smul (hγ c v))
      (fun c v => (hγ c v).add (hη c v)) fun q => ?_).trans (h1.trans_le ?_)
    · have h2 := neg_norm_sub_sq_le hτ (partialDeriv f 1 q) (partialDeriv f 0 q)
      have h3 := apply_le_two_mul_of_isWithin hJ ht hc hε2 (hJ' q (u.toFun q)) (b q)
      have h4 : density (pullback (𝓡∂ 2) 𝓘(ℝ, V) f fun _ => τ) q =
          τ ![partialDeriv f 1 q, partialDeriv f 0 q] :=
        congrArg τ (funext fun i => by fin_cases i <;> rfl)
      have h5 : density (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) q =
          σ.toFun (u.toFun q) ![b q, J' q (u.toFun q) (b q)] :=
        congrArg (σ.toFun (u.toFun q)) (funext fun i => by
          fin_cases i
          exacts [rfl, hu.2 q])
      change χ (ρ q) * density (pullback (𝓡∂ 2) 𝓘(ℝ, V) f fun _ => τ) q ≤
        density (pullback (𝓡∂ 2) 𝓘(ℝ, V) f fun _ => τ) q +
          M * ε ^ 2 * density (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) q
      rw [h4, h5]
      have h6 := hσ (u.toFun q) (b q)
      have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ M * ε ^ 2 by positivity)
      have h8 := mul_nonneg (show 0 ≤ M * ε ^ 2 by positivity) (h6.trans h3)
      have h9 := hδ q
      have h10 : χ (ρ q) ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      rcases le_total 0 (τ ![partialDeriv f 1 q, partialDeriv f 0 q]) with h | h
      · linarith [mul_le_of_le_one_left h h10.2]
      · linarith [mul_nonpos_of_nonneg_of_nonpos h10.1 h]
    · rw [h0, zero_add]
      exact (integral_const_smul _).trans_le (mul_le_mul_of_nonneg_left
        (ha.trans (le_abs_self a)) (by positivity))
  have h1 := hcV hprim hγ hf hκ hρ (a := r₀ ^ 2 / (2 * r₁) + m) (b := r₀ ^ 2 / (2 * r₁) + 2 * m)
    (by linarith) (by linarith) (by linarith) hχ (fun t => Real.smoothTransition.nonneg _)
    (fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le))
    (fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div hm0).2 (by linarith)))
    (hE.trans_lt (hε3.trans_eq (by ring)))
  -- the curve is constant on a component
  let O : Set u.carrier := {q | r₀ ^ 2 / (2 * r₁) + 2 * m < ρ q}
  have hO : IsOpen O := isOpen_lt continuous_const hρ.continuous
  have h2 : ∀ q ∈ O, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q = 0 := fun q hqO => by
    have h3 : b q = 0 := by
      by_contra hne
      have h4 : r₀ ^ 2 < ‖f q‖ ^ 2 := (div_lt_div_iff_of_pos_right (by linarith)).1
        ((lt_add_of_pos_right _ (by linarith)).trans hqO)
      have h5 := hK' (u.toFun q) (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4).le (b q)
      have h6 : partialDeriv f 1 q = 0 := by
        rw [partialDeriv, h1 q hqO]
        rfl
      rw [← hf1, h6, norm_zero, zero_pow two_ne_zero, mul_zero] at h5
      exact h5.not_gt (ht (u.toFun q) _ hne)
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    fin_cases i
    · exact (hu.2 q).trans ((congrArg (J' q (u.toFun q)) h3).trans (map_zero _))
    · exact h3
  have hpO : r₀ ^ 2 / (2 * r₁) + 2 * m < ρ p := by
    have h3 : r₁ ^ 2 / (2 * r₁) ≤ ρ p :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.le hp 2) (by linarith)
    linarith
  have h3 : IsClopen {q | u.toFun q = u.toFun p} := by
    have h4 : ∀ q, u.toFun q = u.toFun p → q ∈ O := fun q hq => by
      change _ < ‖w (u.toFun q)‖ ^ 2 / _
      rw [hq]
      exact hpO
    refine ⟨⟨isOpen_iff_eventually.2 fun q hq => ?_⟩, isOpen_iff_eventually.2 fun q hq => ?_⟩
    · by_cases hqO : q ∈ O
      · filter_upwards [eventually_eq_of_mfderiv_eq_zero hu.1 hO h2 hqO] with y hy h
        exact hq (hy.symm.trans h)
      · filter_upwards [hρ.continuous.continuousAt.eventually_lt_const
          ((not_lt.1 hqO).trans_lt hpO)] with y hy h
        exact hy.ne (congrArg (fun x => ‖w x‖ ^ 2 / (2 * r₁)) h)
    · filter_upwards [eventually_eq_of_mfderiv_eq_zero hu.1 hO h2 (h4 q hq)] with y hy
      exact hy.trans hq
  obtain ⟨q, hq, hne⟩ := u.isBare p
  exact hne (h3.connectedComponent_subset rfl hq)

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
