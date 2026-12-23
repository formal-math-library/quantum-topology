/-
Dual loops are Legendrian for an adapted contact form.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualForms
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopFunctions
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.AdaptedChange
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RadialPrimitive
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonPaths
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix

/-!
# Legendrian realisation

An open book has an adapted contact form for which given loops on a page, dual to strips of the
page, are Legendrian.

## Main results

* `ContactClass.exists_isAdapted_isLegendrianCurve`: the contact form.
-/

open Set Function Filter FarFloer.Contact Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- The line is immersed near the unit interval, and near this interval the map is the identity. -/
theorem exists_lineShrink {c : ℝ} (hc : 0 < c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, deriv φ t ≠ 0) ∧ (∀ t, φ t ∈ Ioo (-c) (1 + c)) ∧
      ∀ t ∈ Icc (-(c / 4)) (1 + c / 4), φ t = t := by
  have hσ := SmoothReparam.contDiff_shrink c
  have hd : ∀ t, HasDerivAt (SmoothReparam.shrink c) (deriv (SmoothReparam.shrink c) t) t :=
    fun t => (hσ.differentiable (by simp) t).hasDerivAt
  have hpos := SmoothReparam.deriv_shrink_pos hc
  refine ⟨fun t => -SmoothReparam.shrink c (-(1 + SmoothReparam.shrink c (t - 1))), ?_, fun t => ?_,
    fun t => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · exact (hσ.comp (contDiff_const.add (hσ.comp (contDiff_id.sub contDiff_const))).neg).neg
  · have h1 := (hd (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)
    have h2 := (hd (-(1 + SmoothReparam.shrink c (t - 1)))).comp t (h1.const_add 1).neg
    rw [show deriv (fun t => -SmoothReparam.shrink c (-(1 + SmoothReparam.shrink c (t - 1)))) t = _
      from h2.neg.deriv]
    have h3 := mul_pos (hpos (-(1 + SmoothReparam.shrink c (t - 1)))) (hpos (t - 1))
    exact fun h4 => by linarith
  · exact neg_lt_neg (SmoothReparam.shrink_lt hc _)
  · have h1 := SmoothReparam.shrink_lt hc (t - 1)
    rcases le_total (-(1 + SmoothReparam.shrink c (t - 1))) (c / 4) with h2 | h2
    · simp only [SmoothReparam.shrink_of_le hc h2]
      linarith
    · have h3 := (strictMono_of_deriv_pos hpos).monotone h2
      rw [SmoothReparam.shrink_of_le hc le_rfl] at h3
      linarith
  · have h1 : SmoothReparam.shrink c (t - 1) = t - 1 :=
      SmoothReparam.shrink_of_le hc (by linarith [ht.2])
    simp only [h1]
    rw [SmoothReparam.shrink_of_le hc (by linarith [ht.1])]
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The velocity of a curve run through with another speed. -/
theorem mfderiv_comp_apply_one {γ : ℝ → M} {φ : ℝ → ℝ} {s t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ (φ t)) (hφ : HasDerivAt φ s t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ ∘ φ) t (1 : ℝ) = s • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (φ t) (1 : ℝ) := by
  rw [(HasMFDerivAt.comp t hγ.hasMFDerivAt hφ.hasFDerivAt.hasMFDerivAt).mfderiv]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (φ t)) (mul_comm (1 : ℝ) s)).trans
    (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (φ t)) s (1 : ℝ))

/-- Dual loops run through with another speed off the unit interval are dual loops. -/
theorem IsDualLoops.comp {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {κ : Type*}
    {F : κ → ℝ × ℝ → M} {w : M} {g : κ → ℝ → M} (hg : IsDualLoops π L F w g) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ t, deriv φ t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hφ1 : ∀ t ∈ Icc (-ε) (1 + ε), φ t = t) : IsDualLoops π L F w fun i => g i ∘ φ := by
  have hφI : ∀ t ∈ Icc (0 : ℝ) 1, φ t = t := fun t ht =>
    hφ1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have himg : ∀ i, (g i ∘ φ) '' Icc 0 1 = g i '' Icc 0 1 := fun i =>
    image_congr fun u hu => congrArg (g i) (hφI u hu)
  have hball : ∀ᶠ u : ℝ in 𝓝 0, |u| < min ε (1 / 2) :=
    continuous_abs.continuousAt.eventually_lt_const (by simp [hε])
  obtain ⟨χ, a, hχ, hχd, hχπ, ha, ha1, hga⟩ := hg.exists_star
  exact
    { contMDiff := fun i => (hg.contMDiff i).comp hφ.contMDiff
      mfderiv_ne_zero := fun i u => by
        rw [mfderiv_comp_apply_one ((hg.contMDiff i).mdifferentiableAt (by simp))
          (hφ.differentiable (by simp) u).hasDerivAt]
        exact smul_ne_zero (hφ0 u) (hg.mfderiv_ne_zero i _)
      mem_page := fun i u => hg.mem_page i (φ u)
      apply_zero := fun i => by
        rw [comp_apply, hφI 0 (by norm_num), hg.apply_zero]
      apply_one := fun i => by
        rw [comp_apply, hφI 1 (by norm_num), hg.apply_one]
      eq_of_eq := fun i k u hu v hv e => by
        rw [comp_apply, comp_apply, hφI u (Ioo_subset_Icc_self hu), hφI v hv] at e
        exact hg.eq_of_eq i k u hu v hv e
      exists_star := ⟨χ, a, hχ, hχd, hχπ, ha, ha1, fun i => by
        filter_upwards [hga i, hball] with u hu hu'
        obtain ⟨h1, h2⟩ := abs_lt.1 (hu'.trans_le (min_le_left _ _))
        rw [comp_apply, comp_apply, hφ1 u ⟨by linarith, by linarith⟩,
          hφ1 (1 - u) ⟨by linarith, by linarith⟩]
        exact hu⟩
      eq_of_mem_strip := fun i k u hu p hp e => by
        rw [comp_apply, hφI u hu] at e
        exact hg.eq_of_mem_strip i k u hu p hp e
      exists_crossing := fun i => by
        obtain ⟨c, hc, hcu⟩ := hg.exists_crossing i
        refine ⟨c, hc, ?_⟩
        filter_upwards [hcu, hball] with u hu hu'
        obtain ⟨h1, h2⟩ := abs_lt.1 (hu'.trans_le (min_le_right _ _))
        rw [comp_apply, hφI _ ⟨by linarith, by linarith⟩, hu]
      exists_reaching := fun x => by
        simp only [himg]
        exact hg.exists_reaching x }

/-- If a function changes along a curve as a one-form says, then it does so along the curve run
through with another speed. -/
theorem eventually_apply_eq_deriv {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {γ h : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {s u₀ : ℝ} (hs : s ≠ 0)
    (hγh : ∀ᶠ v in 𝓝 0, γ (u₀ + s * v) = h v)
    (hd : ∀ᶠ v in 𝓝 0, HasDerivAt (fun v => f (h v))
      (α (h v) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) h v (1 : ℝ)]) v) :
    ∀ᶠ u in 𝓝 u₀, α (γ u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)] = deriv (f ∘ γ) u := by
  have key : ∀ᶠ v in 𝓝 0, α (γ (u₀ + s * v)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (u₀ + s * v) (1 : ℝ)] =
      deriv (f ∘ γ) (u₀ + s * v) := by
    filter_upwards [hγh.eventually_nhds, hd] with v hv hd
    have h1 : HasDerivAt (fun v => u₀ + s * v) s v :=
      (((hasDerivAt_id' v).const_mul s).const_add u₀).congr_deriv (mul_one s)
    have h3 : HasDerivAt (fun v => f (γ (u₀ + s * v))) (deriv (f ∘ γ) (u₀ + s * v) * s) v :=
      HasDerivAt.comp v ((hf.comp hγ).contDiff.differentiable (by simp) _).hasDerivAt h1
    have h4 := hd.unique (h3.congr_of_eventuallyEq (hv.mono fun _ h => congrArg f h.symm))
    have h5 : h =ᶠ[𝓝 v] γ ∘ fun v => u₀ + s * v := hv.mono fun _ h => h.symm
    have h6 := mfderiv_comp_apply_one (φ := fun v => u₀ + s * v) (hγ.mdifferentiableAt (by simp)) h1
    rw [← h5.mfderiv_eq] at h6
    have h7 : ∀ x y : M, x = y → ∀ v w : EuclideanSpace ℝ (Fin 3), v = s • w →
        α x ![v] = α y ![w] * s := by
      rintro x _ rfl _ w rfl
      exact ((α x).toMultilinearMap.cons_smul ![] s w).trans (mul_comm _ _)
    exact mul_right_cancel₀ hs ((h7 _ _ hv.self_of_nhds.symm _ _ h6).symm.trans h4)
  have h1 : Tendsto (fun u => (u - u₀) / s) (𝓝 u₀) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h1.eventually key] with u hu
  rwa [mul_div_cancel₀ _ hs, add_sub_cancel] at hu

/-- If a function changes along the image of a ray as a one-form says, then its differential is the
one-form in this direction. -/
theorem mfderiv_eq_of_hasDerivAt_ray {f : M → ℝ} {χ : ℂ → M} {a z : ℂ} (hz : (0 : ℝ) • a = z)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (χ z)) (hχ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) χ z)
    (h : HasDerivAt (fun u : ℝ => f (χ (u • a)))
      (α (χ ((0 : ℝ) • a)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => χ (u • a)) 0 (1 : ℝ)]) 0) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (χ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ z a)) =
      α (χ z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ z a] := by
  subst hz
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => u • a) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight a) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight a).hasFDerivAt.hasMFDerivAt
  have h1 := HasMFDerivAt.comp (0 : ℝ) hχ.hasMFDerivAt hc
  have h2 := DFunLike.congr_fun (hasMFDerivAt_unique (HasMFDerivAt.comp (0 : ℝ) hf.hasMFDerivAt h1)
    h.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => χ (u • a)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ ((0 : ℝ) • a) ((1 : ℝ) • a) :=
    DFunLike.congr_fun h1.mfderiv (1 : ℝ)
  rw [one_smul] at h3
  rw [h3] at h2
  have h4 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (χ ((0 : ℝ) • a))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ ((0 : ℝ) • a) ((1 : ℝ) • a))) = (1 : ℝ) • α (χ ((0 : ℝ) • a))
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ ((0 : ℝ) • a) a] := h2
  rwa [one_smul, one_smul] at h4

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {κ : Type*} [Finite κ]
  [Nonempty κ] {F : κ → ℝ × ℝ → M} {δ : ℝ} {w : M} {g : κ → ℝ → M}

/-- **Realisation.**  Loops dual to strips of a page have an adapted one-form that vanishes on them,
on somewhat longer curves, and on the tangent plane of the page at their common point. -/
theorem exists_isAdapted_apply_eq_zero (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem π T δ F)
    (hg : IsDualLoops π L F w g) :
    ∃ β, Manifold.IsSmoothForm (𝓡 3) β ∧ IsSupportingOpenBook.IsAdapted o L π β ∧
      (∀ v, dC π w v = 0 → β w ![v] = 0) ∧ ∃ c > 0, ∀ i, ∀ u ∈ Ioo (-c) (1 + c),
        β (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hBc : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  -- the one-form is exact on the rays at the base point
  obtain ⟨χ, a, hχ, hχd, hχπ, -, -, hga⟩ := hg.exists_star
  have hχ0 : χ 0 = w := by
    have h1 := (hga i₀).self_of_nhds.1
    rwa [Complex.ofReal_zero, zero_mul, hg.apply_zero, eq_comm] at h1
  obtain ⟨f₀, hf₀, hf₀B, hf₀d⟩ := exists_radialFunction hα hχ hχd
    (hBc.isOpen_compl.mem_nhds (by rw [hχ0, ← hg.apply_zero i₀]; exact (hg.mem_page i₀ 0).2))
  let k : κ → ℝ → ℝ := fun i u =>
    α (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] - deriv (f₀ ∘ g i) u
  have hk : ∀ i, ContDiff ℝ ∞ (k i) := fun i => (contDiff_curve_apply hα (hg.contMDiff i)).sub
    (contDiff_infty_iff_deriv.1 (hf₀.comp (hg.contMDiff i)).contDiff).2
  have hk0 : ∀ i, ∀ᶠ u in 𝓝 0, k i u = 0 := fun i => by
    have h1 := eventually_apply_eq_deriv hf₀ (hg.contMDiff i) one_ne_zero (u₀ := 0)
      (h := fun v : ℝ => χ (v • a (i, false))) ((hga i).mono fun v hv => by
        rw [zero_add, one_mul, hv.1, Complex.real_smul]) (hf₀d _)
    exact h1.mono fun u hu => sub_eq_zero.2 hu
  have hk1 : ∀ i, ∀ᶠ u in 𝓝 1, k i u = 0 := fun i => by
    have h1 := eventually_apply_eq_deriv hf₀ (hg.contMDiff i) (neg_ne_zero.2 one_ne_zero) (u₀ := 1)
      (h := fun v : ℝ => χ (v • a (i, true))) ((hga i).mono fun v hv => by
        rw [neg_one_mul, ← sub_eq_add_neg, hv.2, Complex.real_smul]) (hf₀d _)
    exact h1.mono fun u hu => sub_eq_zero.2 hu
  -- thin tubes
  obtain ⟨ρ, hρ, hcore⟩ := exists_coreFunction_eq_zero (T := T) hB hπ
    (G := ⋃ i, g i '' Icc (-1) 2) (isCompact_iUnion fun i =>
      isCompact_Icc.image (hg.contMDiff i).continuous) (by
        rintro x hx
        obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
        exact (hg.mem_page i u).2)
  choose V S hV hV0 hVk hVi hS hSr hVd using fun i =>
    exists_dualFunction hB.1 hπ hF hg i (mul_pos hρ one_half_pos)
  have hη := fun i => isSmoothForm_turningForm (hV i)
  have hzero : ∀ i x v, V i x = 0 → turningForm (V i) x ![v] = 0 := fun i x v h => by
    rw [turningForm_apply (hV i), h]
    simp
  have hw0 : ∀ i k, ∀ᶠ u in 𝓝 0, V i (g k u) = 0 := fun i k =>
    (hg.contMDiff k).continuous.continuousAt.eventually (by
      rw [hg.apply_zero]
      exact hV0 i w (mem_insert _ _))
  have hw1 : ∀ i k, ∀ᶠ u in 𝓝 1, V i (g k u) = 0 := fun i k =>
    (hg.contMDiff k).continuous.continuousAt.eventually (by
      rw [hg.apply_one]
      exact hV0 i w (mem_insert _ _))
  choose c m hm hm0 hm1 hmd using fun i => exists_endPrimitive (hk i)
    (contDiff_curve_apply (hη i) (hg.contMDiff i))
    ((hk0 i).and ((hw0 i i).mono fun u hu => hzero i _ _ hu))
    ((hk1 i).and ((hw1 i i).mono fun u hu => hzero i _ _ hu)) (hVi i)
  obtain ⟨f₁, hf₁, hf₁C, hf₁m⟩ := exists_loopFunction hg.contMDiff hg.mfderiv_ne_zero hg.eq_of_eq
    (C := insert w (⋃ i, range (L i))) (isClosed_singleton.union hBc) (by
      rintro i u hu (h | h)
      · exact hu.1.ne' (hg.eq_of_eq i i u hu 0 ⟨le_rfl, zero_le_one⟩
          (h.trans (hg.apply_zero i).symm)).2
      · exact (hg.mem_page i u).2 h) (fun i => Or.inl (hg.apply_zero i))
    (fun i => Or.inl (hg.apply_one i)) hm hm0 hm1
  -- the change
  have := Fintype.ofFinite κ
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f₀ x + f₁ x := hf₀.add hf₁
  have hdf := Manifold.isSmoothForm_differential hf
  have hsum : Manifold.IsSmoothForm (𝓡 3) (∑ i, c i • turningForm (V i)) :=
    CechDeRham.isSmoothForm_sum _ fun i _ => (hη i).const_smul _
  set ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := (-1 : ℝ) •
    (Manifold.differential (𝓡 3) (fun x => f₀ x + f₁ x) + ∑ i, c i • turningForm (V i)) with hνdef
  have hν : Manifold.IsSmoothForm (𝓡 3) ν := (hdf.add hsum).const_smul _
  have hνv : ∀ x v, ν x ![v] = -(Manifold.differential (𝓡 3) (fun x => f₀ x + f₁ x) x ![v] +
      ∑ i, c i * turningForm (V i) x ![v]) := fun x v => by
    simp only [hνdef, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul, neg_one_mul]
  have hν0 : ∀ x ∈ ⋃ i, range (L i), ν x = 0 := fun x hx => by
    have h1 : (fun x => f₀ x + f₁ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hf₀B h hx,
        hf₁C x (mem_insert_of_mem _ hx)] with y h2 h3
      rw [h2, h3, Pi.zero_apply, add_zero]
    ext v
    rw [show v = ![v 0] from funext fun j => by fin_cases j; rfl, hνv,
      Manifold.differential_apply (hf.mdifferentiableAt (by simp)), h1.mfderiv_eq, mfderiv_const,
      Finset.sum_eq_zero fun i _ => by
        rw [hzero i x _ (hV0 i x (mem_insert_of_mem _ hx)).self_of_nhds, mul_zero]]
    exact neg_eq_zero.2 (add_zero (0 : ℝ))
  obtain ⟨K, hK⟩ := exists_isAdapted_add (T := T.scale ρ hρ.ne') hB
    (Knot.Tube.scale_preservesOrientation' hT hρ) (fun i t w => angle_scale hρ hπ i t) hα hα' hν hν0
    (S := ⋃ i, S i) (isCompact_iUnion hS) (fun x hx => by
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      obtain ⟨j, p, rfl, hp0, hp⟩ := hSr i x hx
      have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      refine ⟨j, (p.1, (ρ : ℂ)⁻¹ * p.2), ?_, mul_ne_zero (inv_ne_zero hρ') hp0, ?_⟩
      · rw [Knot.Tube.scale_apply, mul_inv_cancel_left₀ hρ']
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ]
        exact hp) (fun x hx _ a b ha hb => by
      rw [hνdef, Manifold.extDeriv_smul, Manifold.extDeriv_add hdf hsum,
        CechDeRham.extDeriv_sum _ fun i _ => (hη i).const_smul _,
        show Manifold.extDeriv (𝓡 3) (Manifold.differential (𝓡 3) fun x => f₀ x + f₁ x) = 0 from
          Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm hf), zero_add]
      simp only [Manifold.extDeriv_smul, Pi.smul_apply, Finset.sum_apply,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
        hVd _ x (fun h => hx (mem_iUnion.2 ⟨_, h⟩)) a b ha hb, smul_zero, Finset.sum_const_zero])
  -- the values on the loops
  have hd : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ i u,
      HasDerivAt (f ∘ g i) (deriv (f ∘ g i) u) u := fun f hf i u =>
    ((hf.comp (hg.contMDiff i)).contDiff.differentiable (by simp) u).hasDerivAt
  have hval : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 2,
      (α + ν + K • turningForm (coreFunction (T.scale ρ hρ.ne'))) (g i u)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = k i u - deriv (f₁ ∘ g i) u -
          ∑ j, c j * turningForm (V j) (g i u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] := by
    intro i u hu
    have h1 : Manifold.differential (𝓡 3) (fun x => f₀ x + f₁ x) (g i u)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = deriv (f₀ ∘ g i) u + deriv (f₁ ∘ g i) u := by
      rw [Manifold.differential_apply (hf.mdifferentiableAt (by simp))]
      have h2 := mfderiv_comp_apply u (hf.mdifferentiableAt (by simp))
        ((hg.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at h2
      have h3 : fderiv ℝ ((fun x => f₀ x + f₁ x) ∘ g i) u (1 : ℝ) =
          deriv (f₀ ∘ g i) u + deriv (f₁ ∘ g i) u :=
        fderiv_apply_one_eq_deriv.trans ((hd f₀ hf₀ i u).add (hd f₁ hf₁ i u)).deriv
      exact h2.symm.trans h3
    have h2 : turningForm (coreFunction (T.scale ρ hρ.ne')) (g i u)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = 0 := by
      rw [turningForm_apply contMDiff_coreFunction, hcore _ (mem_iUnion.2 ⟨i, u, hu, rfl⟩)]
      simp
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hνv, h1, h2, smul_zero, k]
    ring
  have hend : ∀ u₀ ∈ Icc (0 : ℝ) 1, (∀ i, ∀ᶠ u in 𝓝 u₀, k i u = 0) → (∀ i, g i u₀ = w) →
      (∀ i j, ∀ᶠ u in 𝓝 u₀, V i (g j u) = 0) → ∀ᶠ u in 𝓝 u₀, ∀ i,
        (α + ν + K • turningForm (coreFunction (T.scale ρ hρ.ne'))) (g i u)
          ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)] = 0 := fun u₀ hu₀ h1 h2 h3 => by
    refine eventually_all.2 fun i => ?_
    have h4 : ∀ᶠ u in 𝓝 u₀, (f₁ ∘ g i) u = 0 :=
      (hg.contMDiff i).continuous.continuousAt.eventually (by
        rw [h2]
        exact hf₁C w (mem_insert _ _))
    filter_upwards [h1 i, h4.eventually_nhds, eventually_all.2 fun j => h3 j i,
      Icc_mem_nhds (show -1 < u₀ by linarith [hu₀.1]) (show u₀ < 2 by linarith [hu₀.2])]
      with u hu hu1 hu2 hu3
    rw [hval i u hu3, hu, EventuallyEq.deriv_eq (f := fun _ => 0) hu1, deriv_const,
      Finset.sum_eq_zero fun j _ => by rw [hzero j _ _ (hu2 j), mul_zero]]
    simp
  -- the values at the base point
  have hbase : ∀ v, dC π w v = 0 →
      (α + ν + K • turningForm (coreFunction (T.scale ρ hρ.ne'))) w ![v] = 0 := fun v hv => by
    subst hχ0
    have hwB : χ 0 ∉ ⋃ i, range (L i) := hg.apply_zero i₀ ▸ (hg.mem_page i₀ 0).2
    have hχm := hχ.self_of_nhds.mdifferentiableAt (n := ∞) (by simp)
    obtain ⟨b, rfl⟩ : ∃ b, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 b = v := by
      have h1 := mfderiv_comp (0 : ℂ) ((hB.1 _ hwB).1.mdifferentiableAt (by simp)) hχm
      rw [EventuallyEq.mfderiv_eq (f := fun _ => -1) (by exact hχπ), mfderiv_const] at h1
      obtain ⟨b, hb⟩ := FurtherProofs.ContactClass.exists_eq_of_comp_eq_zero
        (A := (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0).comp
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))
        (hχd.comp Complex.equivRealProdCLM.symm.injective) (hB.1 _ hwB).2.2
        (ContinuousLinearMap.ext fun v => (DFunLike.congr_fun h1 _).symm) hv
      exact ⟨_, hb⟩
    have h1 := mfderiv_eq_of_hasDerivAt_ray (zero_smul ℝ b) (hf₀.mdifferentiableAt (by simp))
      hχm (hf₀d b).self_of_nhds
    have h2 : (fun x => f₀ x + f₁ x) =ᶠ[𝓝 (χ 0)] f₀ := by
      filter_upwards [hf₁C _ (mem_insert _ _)] with x hx
      rw [hx, Pi.zero_apply, add_zero]
    have h3 : turningForm (coreFunction (T.scale ρ hρ.ne')) (χ 0)
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 b] = 0 := by
      rw [turningForm_apply contMDiff_coreFunction,
        hcore _ (mem_iUnion.2 ⟨i₀, 0, by norm_num, hg.apply_zero i₀⟩)]
      simp
    have h4 : Manifold.differential (𝓡 3) (fun x => f₀ x + f₁ x) (χ 0)
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 b] = α (χ 0) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 b] := by
      rw [Manifold.differential_apply (hf.mdifferentiableAt (by simp)), h2.mfderiv_eq]
      exact h1
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hνv, h3, h4, smul_zero, add_zero]
    rw [Finset.sum_eq_zero fun i _ => by
      rw [hzero i _ _ (hV0 i _ (mem_insert _ _)).self_of_nhds, mul_zero], add_zero, add_neg_cancel]
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1
    (hend 0 ⟨le_rfl, zero_le_one⟩ hk0 hg.apply_zero hw0)
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1
    (hend 1 ⟨zero_le_one, le_rfl⟩ hk1 hg.apply_one hw1)
  refine ⟨_, (hα.add hν).add ((isSmoothForm_turningForm contMDiff_coreFunction).const_smul K), hK,
    hbase, min ε₀ ε₁, lt_min hε₀ hε₁, fun i u hu => ?_⟩
  rcases le_or_gt u 0 with h2 | h2
  · refine h0 ?_ i
    rw [Real.dist_eq, sub_zero, abs_of_nonpos h2]
    linarith [min_le_left ε₀ ε₁, hu.1]
  rcases le_or_gt 1 u with h3 | h3
  · refine h1 ?_ i
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h3)]
    linarith [min_le_right ε₀ ε₁, hu.2]
  · have h4 : f₁ ∘ g i =ᶠ[𝓝 u] m i := by
      filter_upwards [Icc_mem_nhds h2 h3] with v hv using hf₁m i v hv
    rw [hval i u ⟨by linarith, by linarith⟩, h4.deriv_eq, (hmd i u).deriv,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [hzero j _ _ (hVk j i hj.symm u ⟨h2.le, h3.le⟩), mul_zero]) (by simp)]
    ring

/-- **Legendrian realisation.**  Given loops dual to strips of a page, changed outside the unit
interval, are Legendrian for some contact form adapted to the open book, whose plane at their common
point is tangent to the page. -/
theorem exists_isAdapted_isLegendrianCurve (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem π T δ F)
    (hg : IsDualLoops π L F w g) :
    ∃ (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (γ : κ → ℝ → M),
      IsContactForm o β ∧ IsSupportingOpenBook.IsAdapted o L π β ∧ IsDualLoops π L F w γ ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, γ i u = g i u) ∧ (∀ i, IsLegendrianCurve β (γ i)) ∧
      ∀ v, dC π w v = 0 → β w ![v] = 0 := by
  obtain ⟨μ, hμ, hμ', hw, c, hc, h0⟩ := exists_isAdapted_apply_eq_zero hB hα.1 hα' hT hπ hF hg
  obtain ⟨β, hβ, hβ', hβμ⟩ := exists_isContactForm_of_isAdapted hB hμ hμ'
  obtain ⟨φ, hφ, hφ0, hφc, hφ1⟩ := exists_lineShrink hc
  have hpage : ∀ i u, dC π (g i u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)) = 0 := fun i u => by
    have h1 := mfderiv_comp_apply u ((hB.1 _ (hg.mem_page i u).2).1.mdifferentiableAt (by simp))
      ((hg.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [show π ∘ g i = fun _ => -1 from funext fun u => (hg.mem_page i u).1, mfderiv_const] at h1
    exact h1.symm
  have hγ := hg.comp hφ hφ0 (by positivity) hφ1
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  refine ⟨β, _, hβ, hβ', hγ, fun i u hu => congrArg (g i) (hφ1 u ⟨by linarith [hu.1],
      by linarith [hu.2]⟩), fun i => ⟨hγ.contMDiff i, fun t => ?_, hγ.mfderiv_ne_zero i⟩,
    fun v hv => (hβμ w (hg.apply_zero i₀ ▸ (hg.mem_page i₀ 0).2) v hv).trans (hw v hv)⟩
  rw [mfderiv_comp_apply_one ((hg.contMDiff i).mdifferentiableAt (by simp))
    (hφ.differentiable (by simp) t).hasDerivAt]
  refine ((β (g i (φ t))).toMultilinearMap.cons_smul ![] (deriv φ t) _).trans ?_
  exact (congrArg (deriv φ t • ·) ((hβμ _ (hg.mem_page i _).2 _ (hpage i _)).trans
    (h0 i _ (hφc t)))).trans (smul_zero _)

end ContactClass
