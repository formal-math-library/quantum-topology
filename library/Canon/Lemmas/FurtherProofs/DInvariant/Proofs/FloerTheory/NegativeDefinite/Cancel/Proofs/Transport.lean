import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Have

/-!
# Transport of fields and orbits

A field is carried along a partial diffeomorphism, a pseudo-gradient is changed to a given field
near a closed set, and a curve whose velocity is a positive multiple of the field stays on one
orbit.  So orbits in one manifold are found again in another into which parts of it are mapped.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.contMDiffOn_image_field`: the carried field
  is smooth;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isPseudoGradient_eventuallyEq`: the
  changed field;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_flow_eq_of_velocity`: the curve lies
  on the orbit. -/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

section Image

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace H' Q] [IsManifold J ∞ Q]

/-- The image of a smooth field under a partial diffeomorphism is smooth on its target. -/
theorem contMDiffOn_image_field (Φ : PartialDiffeomorph I J P Q ∞)
    {v : ∀ z : P, TangentSpace I z}
    (hv : ContMDiffOn I I.tangent ∞ (fun z => (⟨z, v z⟩ : TangentBundle I P)) Φ.source) :
    ContMDiffOn J J.tangent ∞
      (fun x => (⟨x, mfderiv I J Φ (Φ.symm x) (v (Φ.symm x))⟩ : TangentBundle J Q))
      Φ.target := by
  have hT : ContMDiffOn I.tangent J.tangent ∞ (tangentMapWithin I J Φ Φ.source)
      (Bundle.TotalSpace.proj ⁻¹' Φ.source) :=
    Φ.contMDiffOn_toFun.contMDiffOn_tangentMapWithin le_rfl Φ.open_source.uniqueMDiffOn
  have h1 := hT.comp (hv.comp Φ.contMDiffOn_invFun fun x hx => Φ.map_target hx)
    fun x hx => Φ.map_target hx
  refine h1.congr fun x hx => ?_
  have e : Φ (Φ.symm x) = x := Φ.right_inv hx
  refine Bundle.TotalSpace.ext e.symm (heq_of_eq ?_)
  exact (DFunLike.congr_fun (mfderivWithin_of_isOpen (f := Φ) (I := I) (I' := J) Φ.open_source
    (Φ.map_target hx)) _).symm

end Image

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- A pseudo-gradient is changed to a field which raises the function, given on an open set, near
a closed subset of it and only in the open set. -/
theorem exists_isPseudoGradient_eventuallyEq (hX : IsPseudoGradient f X) {P K : Set M}
    (hP : IsOpen P) (hK : IsClosed K) (hKP : K ⊆ P) {C : M → EuclideanSpace ℝ (Fin n)}
    (hC : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, C x⟩ : TangentBundle (𝓡 n) M)) P)
    (hzero : ∀ x ∈ P, Canon.IsCriticalPoint (𝓡 n) f x → C x = 0)
    (hpos : ∀ x ∈ P, ¬Canon.IsCriticalPoint (𝓡 n) f x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (C x)) :
    ∃ Y : M → EuclideanSpace ℝ (Fin n), IsPseudoGradient f Y ∧
      (∀ᶠ x in 𝓝ˢ K, Y x = C x) ∧ ∀ x ∉ P, Y x = X x := by
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 n)
    (n := (⊤ : ℕ∞)) hP.isClosed_compl hK (disjoint_left.2 fun x hx hx' => hx (hKP hx'))
  have hθC : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, θ x • C x⟩ : TangentBundle (𝓡 n) M) := fun x => by
    by_cases hx : x ∈ P
    · exact (θ.contMDiff x).smul_section (hC.contMDiffAt (hP.mem_nhds hx))
    · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n))) x).congr_of_eventuallyEq ?_
      filter_upwards [hθ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      show (⟨y, θ y • C y⟩ : TangentBundle (𝓡 n) M) = ⟨y, 0⟩
      rw [hy, zero_smul]
      rfl
  refine ⟨fun x => θ x • C x + (1 - θ x) • X x, ⟨hθC.add_section
    ((contMDiff_const.sub θ.contMDiff).smul_section hX.contMDiff_field), fun x hx => ?_,
    fun x hx => ?_⟩, hθ1.mono fun x hx => ?_, fun x hx => ?_⟩
  · rw [hX.eq_zero x hx, smul_zero, add_zero]
    by_cases hxP : x ∈ P
    · rw [hzero x hxP hx, smul_zero]
    · rw [hθ0.self_of_nhdsSet x hxP, zero_smul]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hxP : x ∈ P
    · exact convex_Ioi (0 : ℝ) (hpos x hxP hx) (hX.pos x hx) (hθ x).1 (sub_nonneg.2 (hθ x).2)
        (add_sub_cancel _ _)
    · rw [hθ0.self_of_nhdsSet x hxP]
      simpa using hX.pos x hx
  · simp [hx]
  · simp [hθ0.self_of_nhdsSet x hx]

omit [CompactSpace M] in
/-- **A curve with velocity a positive multiple of a pseudo-gradient lies on one orbit.** -/
theorem exists_flow_eq_of_velocity (hX : IsPseudoGradient f X) (hF : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → M} {u v : ℝ} (huv : u ≤ v) {U : Set ℝ}
    (hU : IsOpen U) (hUv : Icc u v ⊆ U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hd : ∀ t ∈ U, ∃ s : ℝ, 0 < s ∧ differential 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = s • X (γ t))
    (hnc : ∀ t ∈ U, ¬Canon.IsCriticalPoint (𝓡 n) f (γ t)) :
    ∃ τ, 0 ≤ τ ∧ φ τ (γ u) = γ v := by
  obtain ⟨ε, hε, hεU⟩ := isCompact_Icc.exists_cthickening_subset_open hU hUv
  set u' := u - ε
  set v' := v + ε
  have hIU : Icc u' v' ⊆ U := fun t ht => hεU <| by
    refine Metric.mem_cthickening_of_dist_le t (max u (min t v)) ε _
      ⟨le_max_left _ _, max_le huv (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total t v with h | h <;> rcases le_total u t with h' | h' <;>
      constructor <;> simp [h, h', huv] <;> linarith [ht.1, ht.2]
  -- the factor is continuous
  set D : M → ℝ := fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)
  have hDc : Continuous D := continuous_differential_apply hX.contMDiff_field hf
  set k : ℝ → ℝ := f ∘ γ
  have hk : ContDiffOn ℝ ∞ k U := contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hγ)
  set s : ℝ → ℝ := fun t => deriv k t / D (γ t)
  have hs : ∀ t ∈ U, 0 < s t ∧ differential 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = s t • X (γ t) := fun t ht => by
    obtain ⟨a, ha, he⟩ := hd t ht
    have h2 : deriv k t = a * D (γ t) := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp t
        (hf.mdifferentiable (by simp) _)
        ((hγ.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp))]
      show differential (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (differential 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = _
      rw [he, map_smul, smul_eq_mul]
    have hD0 := hX.pos _ (hnc t ht)
    rw [show s t = a by simp only [s, h2]; exact mul_div_cancel_right₀ a hD0.ne']
    exact ⟨ha, he⟩
  have hsc : ContinuousOn s U := (hk.continuousOn_deriv_of_isOpen hU (by simp)).div
    (hDc.comp_continuousOn hγ.continuousOn) fun t ht => (hX.pos _ (hnc t ht)).ne'
  -- the new parameter
  have huv' : u' ≤ v' := by simp only [u', v']; linarith
  set σ : ℝ → ℝ := fun t => s (max u' (min t v'))
  have hcl : ∀ t, max u' (min t v') ∈ Icc u' v' := fun t =>
    ⟨le_max_left _ _, max_le huv' (min_le_right _ _)⟩
  have hσc : Continuous σ := hsc.comp_continuous (by fun_prop) fun t => hIU (hcl t)
  obtain ⟨m, hm, hσm⟩ : ∃ m, 0 < m ∧ ∀ t, m ≤ σ t := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv') (hsc.mono hIU)
    exact ⟨s t₀, (hs _ (hIU ht₀)).1, fun t => hmin (hcl t)⟩
  set S : ℝ → ℝ := fun t => ∫ r in u..t, σ r
  have hS : ∀ t, HasDerivAt S (σ t) t := fun t => hσc.integral_hasStrictDerivAt u t |>.hasDerivAt
  have hmono : StrictMono S := strictMono_of_hasDerivAt_pos hS fun t => hm.trans_le (hσm t)
  have hlow : Monotone fun t => S t - m * t := monotone_of_hasDerivAt_nonneg
    (fun t => (hS t).sub ((hasDerivAt_id t).const_mul m)) fun t => by
      simpa using sub_nonneg.2 (hσm t)
  have hcont : Continuous S := continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
  have hsurj : Surjective S := hcont.surjective
    (tendsto_atTop_mono' atTop (f₁ := fun t => S 0 + m * t) (f₂ := S) (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hlow ht
      simp at this
      linarith) (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm)))
    (tendsto_atBot_mono' atBot (f₂ := S) (f₁ := fun t => S 0 + m * t) (by
      filter_upwards [eventually_le_atBot 0] with t ht
      have := hlow ht
      simp at this
      linarith) (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm)))
  set T := (hmono.orderIsoOfSurjective S hsurj).symm
  have hTS : ∀ t, T (S t) = t := fun t =>
    (hmono.orderIsoOfSurjective S hsurj).symm_apply_apply t
  have hST : ∀ τ, S (T τ) = τ := fun τ =>
    (hmono.orderIsoOfSurjective S hsurj).apply_symm_apply τ
  have hSu : S u = 0 := intervalIntegral.integral_same
  have hIoo : ∀ τ ∈ Ioo (S u') (S v'), T τ ∈ Ioo u' v' := fun τ hτ =>
    ⟨hTS u' ▸ T.strictMono hτ.1, hTS v' ▸ T.strictMono hτ.2⟩
  have hα : IsMIntegralCurveOn (I := 𝓡 n) (γ ∘ T) (fun x => X x) (Ioo (S u') (S v')) := by
    intro τ hτ
    have hT1 := hIoo τ hτ
    have hTU : T τ ∈ U := hIU (Ioo_subset_Icc_self hT1)
    have hσs : σ (T τ) = s (T τ) := by
      simp only [σ, min_eq_left hT1.2.le, max_eq_right hT1.1.le]
    have hT : HasDerivAt T (s (T τ))⁻¹ τ := hσs ▸ HasDerivAt.of_local_left_inverse
      T.continuous.continuousAt (hS (T τ)) (hm.trans_le (hσm _)).ne' (Eventually.of_forall hST)
    have h1 := ((hγ.contMDiffAt (hU.mem_nhds hTU)).mdifferentiableAt (by simp)).hasMFDerivAt.comp τ
      hT.hasFDerivAt.hasMFDerivAt
    refine (h1.congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) => ?_)).hasMFDerivWithinAt
    show differential 𝓘(ℝ, ℝ) (𝓡 n) γ (T τ) (a * (s (T τ))⁻¹) = a • X (γ (T τ))
    rw [show a * (s (T τ))⁻¹ = (a * (s (T τ))⁻¹) • (1 : ℝ) by simp, map_smul, (hs _ hTU).2,
      smul_smul, inv_mul_cancel_right₀ (hs _ hTU).1.ne']
  have h0 : (0 : ℝ) ∈ Ioo (S u') (S v') := hSu ▸
    ⟨hmono (by simp only [u']; linarith), hmono (by simp only [v']; linarith)⟩
  have key := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0
    (hX.contMDiff_field.of_le (by simp)) ((hF.isIntegralCurve (γ u)).isMIntegralCurveOn _) hα
    (by rw [hF.map_zero, comp_apply, ← hSu, hTS])
  refine ⟨S v, hSu ▸ hmono.monotone huv, ?_⟩
  have hv : S v ∈ Ioo (S u') (S v') :=
    ⟨hmono (by simp only [u']; linarith), hmono (by simp only [v']; linarith)⟩
  rw [show φ (S v) (γ u) = _ from key hv, comp_apply, hTS]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
