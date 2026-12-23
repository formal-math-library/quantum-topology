/-
A closed surface without finitely many points is squeezed off discs around them.
-/
import Canon.Bridge.Proofs.Surface.CappingPush

/-!
# Squeezing a punctured surface off the discs of a capping

A closed surface without the centres of the discs of a capping is carried onto the complement of the
closed discs by radial maps in the planes around the discs, which are joined to the identity by such
maps.

## Main results

* `FurtherNotions.CappedBoundary.exists_puncturedStretch`: the radial maps of the punctured plane.
* `FurtherNotions.CappedBoundary.exists_squeeze`: the squeeze.
-/

open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherNotions.CappedBoundary

/-- The inverse of an equivalence carries orientations back. -/
private theorem map_symm_eq {E ι : Type*} [AddCommGroup E] [Module ℝ E] {e : E ≃ₗ[ℝ] E}
    {a b : _root_.Orientation ℝ E ι} (h : _root_.Orientation.map ι e a = b) :
    _root_.Orientation.map ι e.symm b = a := by
  rw [← h, ← _root_.Orientation.map_symm]
  exact Equiv.symm_apply_apply _ _

/-- Near a bijective member, the members of a continuous family of linear maps differ from it by
equivalences of positive determinant. -/
private theorem eventually_exists_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : ℝ → E →L[ℝ] E} {s : ℝ} (hD : ContinuousAt D s)
    (h : Bijective (D s)) : ∀ᶠ t in 𝓝 s, ∃ C : E ≃ₗ[ℝ] E, (∀ v, C (D s v) = D t v) ∧
      0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (D s : E →ₗ[ℝ] E) h).toContinuousLinearEquiv
  have he : ∀ v, e.symm (D s v) = v := fun v => e.symm_apply_apply v
  have hF : ContinuousAt (fun t => ((D t).comp (e.symm : E →L[ℝ] E)).det) s :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hD.clm_comp continuousAt_const)
  have h1 : (D s).comp (e.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => e.apply_symm_apply v
  have h0 : 0 < ((D s).comp (e.symm : E →L[ℝ] E)).det := by
    rw [h1]
    show (0 : ℝ) < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    simp
  filter_upwards [hF.eventually (lt_mem_nhds h0)] with t ht
  let C : E ≃ₗ[ℝ] E := (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero
    ((D t).comp (e.symm : E →L[ℝ] E)) ht.ne').toLinearEquiv
  have hC : ∀ v, C v = D t (e.symm v) := fun v => rfl
  refine ⟨C, fun v => by rw [hC, he], ?_⟩
  rw [show (C : E →ₗ[ℝ] E) = ((D t).comp (e.symm : E →L[ℝ] E)).toLinearMap from
    LinearMap.ext hC]
  exact ht

/-- A jointly `C¹` family of maps whose differentials at a fixed point are all bijective preserves
orientation there for every value of the parameter as soon as it does so for one value. -/
private theorem preservesAt_of_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (uncurry f) (t, x₀))
    (hbij : ∀ t, Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  have hlc : ∀ s, ∀ᶠ t in 𝓝 s,
      o.PreservesAt o (f t) x₀ = o.PreservesAt o (f s) x₀ := by
    intro s
    let D : ℝ → E →L[ℝ] E := inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) s
    have hD : ContinuousAt D s :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf s) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) s := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) s := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf s).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f s x₀ ∈ (chartAt H (f s x₀)).source := mem_chart_source H (f s x₀)
    have hDs : D s = mfderiv I I (f s) x₀ := by
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀)
        (fun t => f t x₀) (fun t => mfderiv I I (f t) x₀) (x₀ := s) (x := s) hx₀ hfx₀
      refine key.trans ?_
      ext v
      have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h2 : ∀ u, tangentCoordChange I (f s x₀) (f s x₀) (f s x₀) u = u := fun u =>
        tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
      exact (h2 _).trans (congrArg (mfderiv I I (f s) x₀) h1)
    have hDb : Bijective (D s) := by
      rw [hDs]
      exact hbij s
    filter_upwards [eventually_exists_equiv hD hDb,
      hc.eventually ((chartAt H (f s x₀)).open_source.mem_nhds hfx₀),
      hc.eventually (o.locally_const (f s x₀))] with t ht3 ht5 ht7
    obtain ⟨C, hC, hdet⟩ := ht3
    obtain ⟨B, hB, hBo⟩ := ht7
    have hDx : ∀ v, D t v = B (mfderiv I I (f t) x₀ v) := by
      intro v
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀)
        (fun t => f t x₀) (fun t => mfderiv I I (f t) x₀) (x₀ := s) (x := t) hx₀ ht5
      have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h9 : D t v = tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
          (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
        congrArg (fun L : E →L[ℝ] E => L v) key
      rw [h9, hB (mfderiv I I (f t) x₀ v)]
      exact congrArg (fun u => tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
        (mfderiv I I (f t) x₀ u)) h8
    have hCx : ∀ v, C (mfderiv I I (f s) x₀ v) = D t v := fun v =>
      (congrArg (fun L : E →L[ℝ] E => C (L v)) hDs).symm.trans (hC v)
    have : FiniteDimensional ℝ (TangentSpace I (f s x₀)) := ‹FiniteDimensional ℝ E›
    have hCo : _root_.Orientation.map _ C (o.toFun (f s x₀)) = o.toFun (f s x₀) :=
      (_root_.Orientation.map_eq_iff_det_pos (o.toFun (f s x₀)) C
        (by exact Fintype.card_fin _)).2 hdet
    have hr : _root_.Orientation.map _ (LinearEquiv.refl ℝ E) (o.toFun x₀) = o.toFun x₀ := by
      rw [_root_.Orientation.map_refl]
      rfl
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f t x₀))
          (mfderiv I I (f t) x₀) := h
      have h1 : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f s x₀)) (D t) :=
        CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B.symm hr
          (map_symm_eq hBo) h' fun v =>
            (B.symm_apply_apply _).symm.trans (congrArg B.symm (hDx v).symm)
      exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C hr hCo h1
        fun v => (hCx v).symm
    · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f s x₀))
          (mfderiv I I (f s) x₀) := h
      have h1 : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o.toFun (f s x₀)) (D t) :=
        CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C.symm hr
          (map_symm_eq hCo) h' fun v =>
            (C.symm_apply_apply _).symm.trans (congrArg C.symm (hCx v))
      exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B hr hBo h1 hDx
  have hconst : IsLocallyConstant fun t => o.PreservesAt o (f t) x₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 hlc
  exact (hconst.apply_eq_of_preconnectedSpace t₀ t).mp h₀

/-- Radial maps of the plane from the identity, the identity outside a ball, ending in one that
carries the plane without the origin onto the complement of the closed unit disc. -/
theorem exists_puncturedStretch :
    ∃ (k : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      (∀ u y, y ≠ 0 → ContDiffAt ℝ ∞ (uncurry k) (u, y)) ∧ (∀ u, Injective (k u)) ∧
      (∀ u y, y ≠ 0 → Bijective (fderiv ℝ (k u) y)) ∧ (∀ y, k 0 y = y) ∧ (∀ u, k u 0 = 0) ∧
      (∀ u y, ρ < ‖y‖ → k u y = y) ∧ k 1 '' {0}ᶜ = (closedBall 0 1)ᶜ := by
  obtain ⟨M, hM0, hM⟩ := QuantumRep.exists_abs_deriv_smoothTransition_le
  set N : ℝ := M + 1 with hN
  have hN0 : 0 < N := by linarith
  let v : ℝ → ℝ := Real.smoothTransition
  let χ : ℝ → ℝ := fun r => Real.smoothTransition (2 - r / N)
  let k : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u y =>
    (1 + v u * χ ‖y‖ / ‖y‖) • y
  have hv : ∀ u, 0 ≤ v u ∧ v u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hχ0 : ∀ r, 0 ≤ χ r := fun r => Real.smoothTransition.nonneg _
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
  have hf : ∀ u (y : EuclideanSpace ℝ (Fin 2)), 0 < 1 + v u * χ ‖y‖ / ‖y‖ := fun u y => by
    have := div_nonneg (mul_nonneg (hv u).1 (hχ0 ‖y‖)) (norm_nonneg y)
    linarith
  have hnorm : ∀ u y, y ≠ 0 → ‖k u y‖ = ‖y‖ + v u * χ ‖y‖ := fun u y hy => by
    have hn := norm_pos_iff.2 hy
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (hf u y)]
    field_simp
  -- the new distance is an increasing function of the old one
  have hχd : ∀ r, 0 ≤ r → ∃ a, HasDerivAt χ a r ∧ |a| < 1 := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => 2 - r / N) (-(1 / N)) r :=
      ((hasDerivAt_id r).div_const N).const_sub 2
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - r / N))
        (2 - r / N) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    refine ⟨_, HasDerivAt.comp (h := fun r : ℝ => 2 - r / N) (h₂ := Real.smoothTransition) r h2 h1,
      ?_⟩
    have hd : |deriv Real.smoothTransition (2 - r / N)| ≤ M := hM _ (by
      have := div_nonneg hr hN0.le
      linarith)
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hN0), mul_one_div, div_lt_one hN0]
    linarith
  have hφd : ∀ u r, 0 ≤ r → ∃ a, HasDerivAt (fun r => r + v u * χ r) a r ∧ 0 < a := by
    intro u r hr
    obtain ⟨a, ha, ha1⟩ := hχd r hr
    refine ⟨_, (hasDerivAt_id r).add (ha.const_mul (v u)), ?_⟩
    have h1 : |v u * a| < 1 := by
      rw [abs_mul, abs_of_nonneg (hv u).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hv u).2).trans_lt ha1
    have := (abs_lt.1 h1).1
    linarith
  have hmono : ∀ u, StrictMonoOn (fun r => r + v u * χ r) (Ici 0) := fun u => by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s hs => ?_) fun s hs => ?_
    · exact (hφd u s hs).choose_spec.1.continuousAt.continuousWithinAt
    · rw [interior_Ici] at hs
      obtain ⟨a, h1, h2⟩ := hφd u s (le_of_lt hs)
      rwa [h1.deriv]
  have hk0 : ∀ u, k u 0 = 0 := fun u => smul_zero _
  have hne : ∀ u y, y ≠ 0 → k u y ≠ 0 := fun u y hy => smul_ne_zero (hf u y).ne' hy
  have hinj : ∀ u, Injective (k u) := by
    intro u y y' h
    rcases eq_or_ne y 0 with rfl | hy
    · by_contra hy'
      exact hne u y' (Ne.symm hy') (h ▸ hk0 u)
    rcases eq_or_ne y' 0 with rfl | hy'
    · exact absurd (h.trans (hk0 u)) (hne u y hy)
    have hn : ‖y‖ = ‖y'‖ := (hmono u).injOn (norm_nonneg y) (norm_nonneg y') (by
      show ‖y‖ + v u * χ ‖y‖ = ‖y'‖ + v u * χ ‖y'‖
      rw [← hnorm u y hy, ← hnorm u y' hy', h])
    simp only [k, hn] at h
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (hf u y').ne' h
  have hsm : ∀ u y, y ≠ 0 → ContDiffAt ℝ ∞ (uncurry k) (u, y) := fun u y hy => by
    have hn : ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖p.2‖) (u, y) :=
      (contDiffAt_norm ℝ hy).comp (u, y) contDiffAt_snd
    refine ContDiffAt.smul (contDiffAt_const.add (ContDiffAt.div (ContDiffAt.mul ?_ ?_) hn
      (norm_ne_zero_iff.2 hy))) contDiffAt_snd
    · exact (Real.smoothTransition.contDiff.contDiffAt).comp (u, y) contDiffAt_fst
    · exact hχs.contDiffAt.comp (u, y) hn
  refine ⟨k, 2 * N, hsm, hinj, fun u y hy => ?_, fun y => ?_, hk0, fun u y hy => ?_, ?_⟩
  · -- the differential is injective
    have hn := norm_pos_iff.2 hy
    obtain ⟨a, ha, -⟩ := hχd ‖y‖ hn.le
    obtain ⟨b, hb, hb0⟩ := hφd u ‖y‖ hn.le
    have hh : HasDerivAt (fun r => 1 + v u * χ r / r)
        ((v u * a * ‖y‖ - v u * χ ‖y‖ * 1) / ‖y‖ ^ 2) ‖y‖ :=
      ((ha.const_mul (v u)).div (hasDerivAt_id _) hn.ne').const_add 1
    set h' : ℝ := (v u * a * ‖y‖ - v u * χ ‖y‖ * 1) / ‖y‖ ^ 2 with hh'
    have hpos : 0 < 1 + v u * χ ‖y‖ / ‖y‖ + h' * ‖y‖ := by
      have h1 := ((hasDerivAt_id ‖y‖).add (ha.const_mul (v u))).unique hb
      have h2 : 1 + v u * χ ‖y‖ / ‖y‖ + h' * ‖y‖ = 1 + v u * a := by
        rw [hh']
        field_simp
        ring
      rw [h2, h1]
      exact hb0
    have hnd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖)
        (‖y‖⁻¹ • innerSL ℝ y) y := by
      have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hn.ne')
      have h2 : (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖) = fun y => √(‖y‖ ^ 2) :=
        funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm
      rw [h2]
      refine h1.congr_fderiv ?_
      ext w
      simp only [Real.sqrt_sq (norm_nonneg y), smul_apply, coe_innerSL_apply, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
    have h1 := (hh.comp_hasFDerivAt y hnd).smul (hasFDerivAt_id y)
    have hfd : ∀ w, fderiv ℝ (k u) y w = (1 + v u * χ ‖y‖ / ‖y‖) • w +
        (h' * (‖y‖⁻¹ * ⟪y, w⟫)) • y := fun w => by
      rw [show fderiv ℝ (k u) y = _ from h1.fderiv]
      simp [smul_apply, coe_innerSL_apply]
    have hi : Injective (fderiv ℝ (k u) y) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      rw [hfd] at hw
      have h2 : ⟪y, w⟫ * (1 + v u * χ ‖y‖ / ‖y‖ + h' * ‖y‖) = 0 := by
        have := congrArg (fun z => ⟪y, z⟫) hw
        simp only [inner_add_right, inner_smul_right, inner_zero_right,
          real_inner_self_eq_norm_sq] at this
        rw [← this]
        field_simp
      rw [mul_eq_zero, or_iff_left hpos.ne'] at h2
      rw [h2, mul_zero, mul_zero, zero_smul, add_zero] at hw
      exact (smul_eq_zero.1 hw).resolve_left (hf u y).ne'
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (k u) y).toLinearMap)).1 hi⟩
  · simp [k, v]
  · have h1 : χ ‖y‖ = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : 2 ≤ ‖y‖ / N := by rw [le_div_iff₀ hN0]; exact hy.le
      linarith)
    simp [k, h1]
  · -- the range
    have hv1 : v 1 = 1 := Real.smoothTransition.one
    have hχ1 : ∀ r ≤ N, χ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by
      have : r / N ≤ 1 := (div_le_one hN0).2 hr
      linarith)
    ext w
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hnorm 1 y hy, hv1, one_mul]
      have hn := norm_pos_iff.2 hy
      have h1 := (hmono 1) (mem_Ici.2 le_rfl) (mem_Ici.2 hn.le) hn
      simp only [hv1, one_mul, zero_add, hχ1 0 hN0.le] at h1
      exact h1
    · intro hw
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
      have hcont : ContinuousOn (fun r => r + v 1 * χ r) (Icc 0 ‖w‖) := fun s hs =>
        (hφd 1 s hs.1).choose_spec.1.continuousAt.continuousWithinAt
      obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc (norm_nonneg w) hcont
        (show ‖w‖ ∈ Icc ((0 : ℝ) + v 1 * χ 0) (‖w‖ + v 1 * χ ‖w‖) by
          rw [hv1, hχ1 0 hN0.le]
          exact ⟨by linarith, by linarith [hχ0 ‖w‖]⟩)
      have hr' : r ≠ 0 := fun h => by
        simp only [h, hv1, hχ1 0 hN0.le] at hr
        linarith
      have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
      have hwn := norm_pos_iff.2 hw0
      have hy : ‖(r / ‖w‖) • w‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hwn.le), div_mul_cancel₀ _ hwn.ne']
      refine ⟨(r / ‖w‖) • w, smul_ne_zero (div_ne_zero hr' hwn.ne') hw0, ?_⟩
      simp only [k, hy, smul_smul]
      have h1 : (1 + v 1 * χ r / r) * (r / ‖w‖) = 1 := by
        have h2 : r + v 1 * χ r = ‖w‖ := hr
        field_simp
        exact h2
      rw [h1, one_smul]

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [T2Space X] {n : ℕ}

/-- **The squeeze.**  The capped surface without the centres of the discs is carried onto the
interior of the bordered surface by the last of a family of injective orientation preserving maps
which is smooth off the centres, starts at the identity and fixes the points off the planes about
the discs. -/
theorem exists_squeeze (c : QuantumRep.Capping S X n) (o : Manifold.Orientation (𝓡 2) X) :
    ∃ Φ : ℝ → X → X,
      (∀ u, ∀ x ∉ c.centres, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry Φ) (u, x)) ∧
      (∀ u, Injective (Φ u)) ∧ (∀ u, ∀ x ∉ c.centres, Φ u x ∉ c.centres) ∧
      (∀ u, ∀ x ∉ c.centres, o.PreservesAt o (Φ u) x) ∧
      (∀ u, ∀ x ∉ c.centres, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Φ u) x) ∧ Φ 0 = id ∧
      (∀ u x, (∀ i, x ∉ range (c.disc i)) → Φ u x = x) ∧
      Φ 1 '' c.centresᶜ = c.map '' (𝓡∂ 2).interior S := by
  obtain ⟨k, ρ, hk, hkinj, hkd, hk0, hk00, hkid, hk1⟩ := exists_puncturedStretch
  have hinj : ∀ j, InjOn (c.disc j) univ := fun j => (c.injective_disc j).injOn
  have hdisj : Pairwise fun i j => Disjoint (c.disc i '' univ) (c.disc j '' univ) := by
    simpa only [image_univ] using c.disjoint
  have hq : ∀ j, ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c.disc j) z := fun j z _ =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => c.contMDiff_disc j y) (c.bijective_mfderiv_disc j z)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 ρ
  have hid : ∀ u, ∀ z ∉ C, k u z = z := fun u z hz => hkid u z (by simpa [C] using hz)
  have hC : IsClosed (⋃ j, c.disc j '' C) := isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall _ _).image (c.contMDiff_disc j).continuous).isClosed
  let Φ : ℝ → X → X := fun u => implantFamily c.disc univ (k u)
  have hΦ : ∀ u j z, Φ u (c.disc j z) = c.disc j (k u z) := fun u j z =>
    implantFamily_apply hinj hdisj _ j (mem_univ z)
  have hcen : ∀ j z, c.disc j z ∈ c.centres ↔ z = 0 := fun j z => by
    constructor
    · rintro ⟨i, hi⟩
      exact (c.eq_of_disc_eq hi).2.symm
    · rintro rfl
      exact ⟨j, rfl⟩
  have hkne : ∀ u z, k u z = 0 ↔ z = 0 := fun u z =>
    ⟨fun h => hkinj u (h.trans (hk00 u).symm), fun h => h ▸ hk00 u⟩
  have hout : ∀ u x, (¬ ∃ j, x ∈ range (c.disc j)) → Φ u x = x := fun u x hx =>
    implantFamily_of_notMem _ fun j hj => hx ⟨j, by simpa using hj⟩
  have hΦinj : ∀ u, Injective (Φ u) := fun u =>
    injective_implantFamily hinj hdisj (hkinj u).injOn (mapsTo_univ _ _)
  have hΦcen : ∀ u, ∀ x ∉ c.centres, Φ u x ∉ c.centres := fun u x hx => by
    by_cases hx' : ∃ j, x ∈ range (c.disc j)
    · obtain ⟨j, z, rfl⟩ := hx'
      rw [hΦ, hcen, hkne, ← hcen j]
      exact hx
    · rwa [hout u x hx']
  -- near a point off the planes the maps are the identity
  have hnear : ∀ x, (¬ ∃ j, x ∈ range (c.disc j)) → (⋃ j, c.disc j '' C)ᶜ ∈ 𝓝 x := fun x hx =>
    hC.isOpen_compl.mem_nhds fun h => by
      obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 h
      exact hx ⟨j, z, rfl⟩
  have hnearid : ∀ u, ∀ x ∈ (⋃ j, c.disc j '' C)ᶜ, Φ u x = x := fun u x hx =>
    implantFamily_of_notMem_image hinj hdisj (hid u) fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩)
  have hsm : ∀ u, ∀ x ∉ c.centres,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (uncurry Φ) (u, x) := by
    intro u x hxc
    by_cases hx : ∃ j, x ∈ range (c.disc j)
    · obtain ⟨j, z, rfl⟩ := hx
      have hz : z ≠ 0 := fun h => hxc ((hcen j z).2 h)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × X => invFunOn (c.disc j) univ p.2) (u, c.disc j z) :=
        (isLocalDiffeomorphAt_invFunOn isOpen_univ (hinj j) (mem_univ z)
          (hq j z trivial)).contMDiffAt.comp (u, c.disc j z) contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × X => c.disc j (k p.1 (invFunOn (c.disc j) univ p.2))) (u, c.disc j z) := by
        refine (c.contMDiff_disc j).contMDiffAt.comp _ (ContMDiffAt.comp
          (g := uncurry k) (u, c.disc j z) (ContDiffAt.contMDiffAt ?_)
          (contMDiffAt_fst.prodMk_space h1))
        show ContDiffAt ℝ ∞ (uncurry k) (u, invFunOn (c.disc j) univ (c.disc j z))
        rw [(hinj j).leftInvOn_invFunOn (mem_univ z)]
        exact hk u z hz
      refine h2.congr_of_eventuallyEq ?_
      have hopen : IsOpen (c.disc j '' univ) :=
        isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_univ (hq j)
      filter_upwards [(hopen.preimage continuous_snd).mem_nhds
        (show (u, c.disc j z).2 ∈ c.disc j '' univ from mem_image_of_mem _ trivial)]
      rintro ⟨u', _⟩ ⟨z', -, rfl⟩
      show Φ u' (c.disc j z') = _
      rw [hΦ, (hinj j).leftInvOn_invFunOn (mem_univ z')]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (x := (u, x)) (hnear x hx)]
        with p hp
      exact hnearid p.1 p.2 hp
  have hloc : ∀ u, ∀ x ∉ c.centres, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Φ u) x := by
    intro u x hxc
    by_cases hx : ∃ j, x ∈ range (c.disc j)
    · obtain ⟨j, z, rfl⟩ := hx
      have hz : z ≠ 0 := fun h => hxc ((hcen j z).2 h)
      have hz' : invFunOn (c.disc j) univ (c.disc j z) = z :=
        (hinj j).leftInvOn_invFunOn (mem_univ z)
      have h1 := isLocalDiffeomorphAt_invFunOn isOpen_univ (hinj j) (mem_univ z) (hq j z trivial)
      have hkl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (k u) z := by
        have hku : ∀ y, y ≠ 0 → ContMDiffAt (𝓡 2) (𝓡 2) ∞ (k u) y := fun y hy =>
          ((hk u y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt
        refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint ?_ (by rw [mfderiv_eq_fderiv]; exact hkd u z hz)
        filter_upwards [isOpen_ne.mem_nhds hz] with y hy
        exact hku y hy
      have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (k u ∘ invFunOn (c.disc j) univ) (c.disc j z) :=
        IsLocalDiffeomorphAt.comp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) h1 (g := k u)
          (by rw [hz']; exact hkl)
      have h3 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
          (c.disc j ∘ (k u ∘ invFunOn (c.disc j) univ)) (c.disc j z) :=
        IsLocalDiffeomorphAt.comp (𝓡 2) X h2 (g := c.disc j) (hq j _ trivial)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
      exact (implantFamily_eventuallyEq isOpen_univ hq hinj hdisj (k u)
        (mem_image_of_mem _ trivial)).symm
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) X ∞).isLocalDiffeomorph x) ?_
      filter_upwards [hnear x hx] with y hy
      exact (hnearid u y hy).symm
  have h0 : Φ 0 = id := funext fun x => by
    by_cases hx : ∃ j, x ∈ range (c.disc j)
    · obtain ⟨j, z, rfl⟩ := hx
      rw [hΦ, hk0]
      rfl
    · exact hout 0 x hx
  refine ⟨Φ, hsm, hΦinj, hΦcen, fun u x hx => ?_, hloc, h0,
    fun u x hx => hout u x fun ⟨i, hi⟩ => hx i hi, ?_⟩
  · refine preservesAt_of_family (f := Φ) (t₀ := 0)
      (fun t => (hsm t x hx).of_le (by simp))
      (fun t => (hloc t x hx).bijective_mfderiv (by simp)) ?_ u
    rw [h0]
    exact Manifold.Orientation.Preserves.id o x
  · -- the range
    have hbd : ∀ j z, c.disc j z ∈ c.map '' (𝓡∂ 2).interior S ↔ 1 < ‖z‖ := fun j z => by
      constructor
      · rintro ⟨s, hs, hsz⟩
        refine lt_of_le_of_ne (c.one_le_norm_of_eq hsz) fun h => ?_
        have h1 : c.disc j z ∈ c.map '' (𝓡∂ 2).boundary S := by
          rw [c.image_boundary]
          exact mem_iUnion.2 ⟨j, z, by simp [← h], rfl⟩
        obtain ⟨s', hs', hs'z⟩ := h1
        obtain rfl := c.injective_map (hs'z.trans hsz.symm)
        exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint s').1 hs' hs
      · intro hz
        rcases c.exists_eq_map_or_disc (c.disc j z) with ⟨s, hs⟩ | ⟨i, w, hw, hwz⟩
        · refine ⟨s, ?_, hs⟩
          by_contra hb
          have h1 : c.map s ∈ c.map '' (𝓡∂ 2).boundary S :=
            mem_image_of_mem _ ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint s).2 hb)
          rw [c.image_boundary, mem_iUnion] at h1
          obtain ⟨i, w, hw, hws⟩ := h1
          rw [(c.eq_of_disc_eq (hws.trans hs)).2, mem_sphere_zero_iff_norm] at hw
          exact hz.ne' hw
        · rw [(c.eq_of_disc_eq hwz).2] at hw
          exact absurd hw hz.not_gt
    have hoff : ∀ x, (¬ ∃ j, x ∈ range (c.disc j)) → x ∈ c.map '' (𝓡∂ 2).interior S := by
      intro x hx
      rcases c.exists_eq_map_or_disc x with ⟨s, rfl⟩ | ⟨i, w, -, rfl⟩
      · refine mem_image_of_mem _ ?_
        by_contra hb
        have h1 : c.map s ∈ c.map '' (𝓡∂ 2).boundary S :=
          mem_image_of_mem _ ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint s).2 hb)
        rw [c.image_boundary, mem_iUnion] at h1
        obtain ⟨i, w, -, hws⟩ := h1
        exact hx ⟨i, w, hws⟩
      · exact absurd ⟨i, w, rfl⟩ hx
    ext y
    constructor
    · rintro ⟨x, hxc, rfl⟩
      by_cases hx : ∃ j, x ∈ range (c.disc j)
      · obtain ⟨j, z, rfl⟩ := hx
        have h1 : k 1 z ∈ k 1 '' {0}ᶜ := mem_image_of_mem _ fun h => hxc ((hcen j z).2 h)
        rw [hk1, mem_compl_iff, mem_closedBall_zero_iff, not_le] at h1
        rw [hΦ, hbd]
        exact h1
      · rw [hout 1 x hx]
        exact hoff x hx
    · intro hy
      by_cases hy' : ∃ j, y ∈ range (c.disc j)
      · obtain ⟨j, w, rfl⟩ := hy'
        have h1 : w ∈ k 1 '' {0}ᶜ := by
          rw [hk1, mem_compl_iff, mem_closedBall_zero_iff, not_le]
          exact (hbd j w).1 hy
        obtain ⟨z, hz, rfl⟩ := h1
        exact ⟨c.disc j z, fun h => hz ((hcen j z).1 h), hΦ 1 j z⟩
      · refine ⟨y, fun h => ?_, hout 1 y hy'⟩
        obtain ⟨i, rfl⟩ := h
        exact hy' ⟨i, 0, rfl⟩

end FurtherNotions.CappedBoundary
