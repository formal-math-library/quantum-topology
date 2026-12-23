/-
Obstructions on the ends of a four-dimensional orbifold solve the adjoint equation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsObstructions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.FourthPower

/-!
# Obstructions on the ends of an orbifold

On the ends of a four-orbifold let the terms of the equation of anti-self-duality only depend on the
slices, and for some time be a perturbation of the slices of an end, multiplied by a function of the
time.  An obstruction of the linearised equation is a path of forms on the slices of the end, if it
has no part in the direction of the gauge group.  These forms are coclosed and solve the adjoint of
the linearised equation of gradient lines.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt.hasDerivAt`: the adjoint equation.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasTerms.integral_inner`: products with the terms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt.exists_integral_le`: square-integrable
  forms are small at some late times.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (pathForm pathVelocity timeSlice headForm)

noncomputable section

namespace FurtherProofs.Orbifold

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] {T' : MetricFrame I' L n}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M}
  {b : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Forms with compact support in a piece** are forms over the orbifold. -/
theorem QuaternionBundle.IsConnection.exists_comp_eq (hb : F'.IsConnection b)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hc : HasCompactSupport b)
    (hs : tsupport b ⊆ j.source) : ∃ c, F.IsConnection c ∧ HasCompactSupport c ∧
      tsupport c ⊆ j '' tsupport b ∧ ∀ x ∈ j.source, c (j x) = b x := by
  have hK : IsCompact (j '' tsupport b) := hc.image_of_continuousOn (j.continuousOn.mono hs)
  set c := j.target.indicator (b ∘ j.symm)
  have h1 : ∀ x ∈ j.source, c (j x) = b x := fun x hx =>
    (indicator_of_mem (j.map_source hx) _).trans (congrArg b (j.left_inv hx))
  have h0 : ∀ y ∉ j '' tsupport b, c y = 0 := fun y hy => indicator_apply_eq_zero.2 fun hy' =>
    image_eq_zero_of_notMem_tsupport (f := b) fun h => hy ⟨_, h, j.right_inv hy'⟩
  refine ⟨c, ⟨MetricBundle.isSmooth_of_isClosed hK.isClosed (fun y hy => ?_) h0, fun y i => ?_⟩,
    .intro hK h0, closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK.isClosed, h1⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    refine (hj.forms.isSmoothAt_comp_iff (hs hx)).1
      ((hb.1.isSmoothAt x).congr_of_eventuallyEq ?_)
    filter_upwards [j.open_source.mem_nhds (hs hx)] with z hz using h1 z hz
  · by_cases hy : y ∈ j.target
    · exact (congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => (a i).re)
        (indicator_of_mem hy _)).trans (hb.2 _ i)
    · exact congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => (a i).re) (indicator_of_notMem hy _)

end Extension

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {A c : M → FormSpace} {k : κ} {P : Perturbation F} {δ : ℝ}
  {φ : ℝ → ℝ} {S : SliceTerm (N k).bundle} {O : Set ℝ}

/-- **The derivative of a weighted slice term** in the direction of a form on some slices of an
end. -/
theorem IsSymmetricAfter.ae_deriv_eq (hP : W.IsSymmetricAfter P δ) (hδ : 0 < δ)
    (hk : (W.toEnd k).IsWeightedTerm S φ O P.toFun) (hO : ∀ t ∈ O, 0 < ε k * t)
    (hA : F.IsConnection A) (hc : F.IsConnection c) (h2 : eLpNorm c 2 T.volume ≠ ⊤)
    (h0 : ∀ x ∉ (W.endAt k).map '' (Prod.fst ⁻¹' O), c x = 0) : ∀ᵐ x ∂T.volume,
      (x ∉ (W.endAt k).map '' (Prod.fst ⁻¹' O) → P.deriv A c x = 0) ∧
        ∀ t ∈ O, ∀ y, (W.endAt k).map (t, y) = x → P.deriv A c x = φ t •
          liftForm (S.deriv ((W.toEnd k).slice A t) ((W.toEnd k).slice c t) y) := by
  filter_upwards [Perturbation.ae_majorant_ne_top (P := P) hc.1 h2] with x hx
  have h1 := Perturbation.hasDerivAt_toFun hA hc x hx
  have hAc (s : ℝ) := hA.add (hc.const_smul s)
  refine ⟨fun hxk => h1.unique ((hasDerivAt_const (0 : ℝ) (P.toFun A x)).congr_of_eventuallyEq
    (.of_forall fun s => ?_)), ?_⟩
  · rcases lt_or_ge (W.time x) δ with hx0 | hx0
    · exact (hP.isSliced.eq_zero (hAc s) hx0).trans (hP.isSliced.eq_zero hA hx0).symm
    · obtain ⟨l, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hδ.trans_le hx0)
      refine hP.isSliced.eq_of_slice l (hAc s) hA ((W.endAt l).map.map_source hp) fun y hy hyt => ?_
      have h3 : c y = 0 := h0 y fun ⟨q, hq, hqy⟩ => by
        have hq' := ((W.endAt k).mem_source_map q).2 (hO _ hq)
        obtain rfl : l = k := by_contra fun hlk =>
          disjoint_left.1 (W.isEndSystem.disjoint hlk) hy (hqy ▸ (W.endAt k).map.map_source hq')
        have h4 : q.1 = p.1 := (congrArg Prod.fst ((W.endAt l).map.left_inv hq')).symm.trans
          ((congrArg (fun y => ((W.endAt l).map.symm y).1) hqy).trans
            (hyt.trans (congrArg Prod.fst ((W.endAt l).map.left_inv hp))))
        exact hxk ⟨p, (h4 ▸ hq : p.1 ∈ O), rfl⟩
      show A y + s • c y = A y
      rw [h3, smul_zero, add_zero]
  · rintro t ht y rfl
    have h3 := S.hasDerivAt_line ((W.toEnd k).isConnection_slice hA (hO t ht))
      ((W.toEnd k).isConnection_slice hc (hO t ht)) y
    exact h1.unique ((((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      h3).const_smul (φ t)).congr_of_eventuallyEq (.of_forall fun s => hk _ (hAc s) t ht y))

variable {ψ : M → FormSpace} {a w : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

section Adjoint

variable [T2Space M] (ha : W.IsPathAt k A a) (hw : W.IsPathAt k ψ w) (hA : F.IsConnection A)
  (hP : W.IsSymmetricAfter P δ) (hδ : 0 < δ) (hk : (W.toEnd k).IsWeightedTerm S φ O P.toFun)
  (hO : ∀ t ∈ O, 1 / 4 < ε k * t) (hψ : P.IsObstruction A ψ)
include ha hw hA hP hδ hk hO hψ

/-- **The equation of an obstruction** on some slices of an end. -/
theorem IsPathAt.integral_eq_zero {b : ℝ × (N k).Slice → FormSpace}
    (hb : (N k).bundle.cylinder.IsConnection b) (hc : HasCompactSupport b)
    (hs : tsupport b ⊆ Prod.fst ⁻¹' O) :
    ∫ p, ⟪pathForm w p, (N k).bundle.cylinder.deformation (pathForm a) b p +
      φ p.1 • S.line.deriv (pathForm a) b p⟫ ∂(N k).frame.cylinder.volume = 0 := by
  have hO' : ∀ t ∈ O, 0 < ε k * t := fun t ht => lt_trans (by norm_num) (hO t ht)
  have hs' : tsupport b ⊆ (W.endAt k).map.source := fun p hp =>
    ((W.endAt k).mem_source_map p).2 (hO' _ (hs hp))
  obtain ⟨c, hcF, hcc, hct, hcb⟩ := hb.exists_comp_eq (W.endAt k).isIdentification hc hs'
  have hct' : tsupport c ⊆ (W.endAt k).map '' (Prod.fst ⁻¹' O) := hct.trans (image_mono hs)
  have hOt : (W.endAt k).map '' (Prod.fst ⁻¹' O) ⊆ (W.endAt k).map.target :=
    image_subset_iff.2 fun p hp =>
      (W.endAt k).map.map_source (((W.endAt k).mem_source_map p).2 (hO' _ hp))
  have h2 := hP.ae_deriv_eq hδ hk hO' hA hcF (hcF.1.memLp 2 hcc).eLpNorm_ne_top fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hct' h)
  have hf : Continuous fun x => ⟪ψ x, F.deformation A c x + P.deriv A c x⟫ :=
    (hψ.isSmooth.contMDiff_inner ((MetricBundle.isSmooth_iff.2 fun x => isSmoothAt_deformation
      (hA.1.isSmoothAt x) (hcF.1.isSmoothAt x)).add (P.isSmooth_deriv hA hcF))).continuous
  have hd {x : M} (hx : x ∉ tsupport c) : F.deformation A c x = 0 :=
    deformation_eq_zero A (notMem_tsupport_iff_eventuallyEq.1 hx)
  have h0 {p : ℝ × (N k).Slice} (hp : p.1 ∉ O) :
      (N k).bundle.cylinder.deformation (pathForm a) b p +
        φ p.1 • S.line.deriv (pathForm a) b p = 0 := by
    rw [deformation_eq_zero _ (notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hs h)),
      S.line_deriv_eq_zero ha.isConnectionPath.isConnection_pathForm hb fun y =>
        image_eq_zero_of_notMem_tsupport fun h => hp (hs h : (p.1, y) ∈ Prod.fst ⁻¹' O),
      smul_zero, add_zero]
  rw [← hψ.integral_eq_zero hcF hcc, ← setIntegral_eq_integral_of_ae_compl_eq_zero
    (s := (W.endAt k).map.target) (h2.mono fun x hx hxk => by
      rw [hd fun h => hxk (hOt (hct' h)), hx.1 fun h => hxk (hOt h), zero_add, inner_zero_right]),
    ← (W.endAt k).isIdentification.toIsIdentification.integral_comp hf.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (W.endAt k).map.source) fun p hp => ?_]
  · refine setIntegral_congr_ae (W.endAt k).map.open_source.measurableSet ?_
    filter_upwards [(W.endAt k).isIdentification.toIsIdentification.ae_comp h2] with p hp hps
    by_cases hpO : p.1 ∈ O
    · have h4 : F.deformation A c ((W.endAt k).map p) =
          (N k).bundle.cylinder.deformation (pathForm a) b p := by
        have h5 : c ∘ (W.endAt k).map =ᶠ[𝓝 p] b := by
          filter_upwards [(W.endAt k).map.open_source.mem_nhds hps] with q hq using hcb q hq
        rw [deformation_eq, deformation_eq, hcb p hps, ha.apply_map p.1 p.2 (hO _ hpO).le]
        refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
        exact ((W.endAt k).isIdentification.forms.deriv_comp hps (hcF.1.isDiffAt _) i).symm.trans
          (MetricBundle.deriv_congr_of_eventuallyEq h5 i)
      have h5 : P.deriv A c ((W.endAt k).map p) = φ p.1 • S.line.deriv (pathForm a) b p := by
        have h6 : (W.toEnd k).slice c p.1 = timeSlice b p.1 := funext fun y => PiLp.ext fun i =>
          congrArg (fun a : FormSpace => a i.succ)
            (hcb (p.1, y) (((W.endAt k).mem_source_map _).2 (hO' _ hpO)))
        rw [SliceTerm.line_deriv]
        exact ((hp hps).2 p.1 hpO p.2 rfl).trans
          (congrArg (fun v : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
            φ p.1 • liftForm (v p.2)) (congrArg₂ S.deriv (ha.slice_eq (hO _ hpO).le) h6))
      rw [h4, h5, hw.apply_map p.1 p.2 (hO _ hpO).le]
      rfl
    · have h4 : (W.endAt k).map p ∉ (W.endAt k).map '' (Prod.fst ⁻¹' O) := fun ⟨q, hq, hqp⟩ =>
        hpO ((W.endAt k).map.injOn (((W.endAt k).mem_source_map q).2 (hO' _ hq)) hps hqp ▸ hq)
      rw [h0 hpO, inner_zero_right, hd fun h => h4 (hct' h), (hp hps).1 h4, zero_add,
        inner_zero_right]
  · rw [h0 fun h => hp (((W.endAt k).mem_source_map p).2 (hO' _ h)), inner_zero_right]

/-- **Obstructions solve the adjoint equation** on an end. -/
theorem IsPathAt.hasDerivAt (hOo : IsOpen O) (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (ht : t ∈ O) :
    (N k).bundle.covDivergence (a t) (w t) = 0 ∧ ∀ y, HasDerivAt (fun s => w s y)
      (WithLp.toLp 2 fun i => (N k).bundle.covExtDeriv (a t) (w t) (i + 1) (i + 2) y +
        φ t • S.deriv (a t) (w t) y i) t :=
  SliceTerm.hasDerivAt_of_hessian_path ha.isConnectionPath hw.isConnectionPath
    (SliceTerm.hessian_path_of_integral_eq_zero ha.isConnectionPath hφ
      hw.isConnectionPath.isConnection_pathForm hOo
        (fun _ hb hc hs => ha.integral_eq_zero hw hA hP hδ hk hO hψ hb hc hs) ht)

end Adjoint

/-- **Products with weighted slice terms** which vanish at late times. -/
theorem HasTerms.integral_inner [T2Space M] [Fintype κ] {S : ∀ k, SliceTerm (N k).bundle}
    {a w : ∀ k, ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hP : W.HasTerms φ S P)
    (hA : F.IsConnection A) (hψ : F.values.IsSmooth ψ) (ha : ∀ k, W.IsPathAt k A (a k))
    (hw : ∀ k, W.IsPathAt k ψ (w k)) (hφ : ∀ t ≤ 1 / 4, φ t = 0)
    (h0 : ∀ k, ∃ R, ∀ t, R ≤ ε k * t → φ (ε k * t) • (S k).toFun (a k t) = 0) :
    ∫ x, ⟪ψ x, P.toFun A x⟫ ∂T.volume =
      ∑ k, ∫ t, ∫ y, ⟪(S k).toFun (a k t) y, φ (ε k * t) • w k t y⟫ ∂(N k).frame.volume := by
  have hm {k : κ} {t : ℝ} (ht0 : 0 < ε k * t) (y : (N k).Slice) :
      ⟪ψ ((W.endAt k).map (t, y)), P.toFun A ((W.endAt k).map (t, y))⟫ =
        ⟪(S k).toFun (a k t) y, φ (ε k * t) • w k t y⟫ := by
    have h1 := congrArg (fun q : FormSpace => ⟪ψ ((W.endAt k).map (t, y)), q⟫)
      (hP.isWeightedTerm k A hA t ht0 y)
    refine h1.trans ?_
    rcases le_or_gt (ε k * t) (1 / 4) with ht | ht
    · simp only [hφ _ ht, zero_smul, inner_zero_right]
    · simp only [(hw k).apply_map t y ht.le, (ha k).slice_eq ht.le, inner_smul_right]
      exact congrArg _ ((End.inner_liftForm _ _).trans (real_inner_comm _ _))
  have hf : Continuous fun x => ⟪ψ x, P.toFun A x⟫ :=
    (hψ.contMDiff_inner (P.isSmooth hA)).continuous
  choose R hR using h0
  have hc : HasCompactSupport fun x => ⟪ψ x, P.toFun A x⟫ := by
    refine .intro (W.isEndSystem.isCompact_le (∑ k, |R k|)) fun x hx => ?_
    have hx' : ∑ k, |R k| < W.time x := not_le.1 hx
    obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq
      ((Finset.sum_nonneg fun k _ => abs_nonneg (R k)).trans_lt hx')
    have ht : W.time ((W.endAt k).map (t, y)) = ε k * t := W.isEndSystem.apply_map k _ hp
    have h1 : R k ≤ ε k * t := (le_abs_self _).trans ((Finset.single_le_sum
      (fun k _ => abs_nonneg (R k)) (Finset.mem_univ k)).trans (ht ▸ hx'.le))
    refine (hm (((W.endAt k).mem_source_map _).1 hp) y).trans ?_
    rw [inner_smul_right, ← real_inner_smul_left]
    exact (congrArg (⟪·, w k t y⟫) (congrFun (hR k t h1) y)).trans (inner_zero_left _)
  have hi := hf.integrable_of_hasCompactSupport (μ := T.volume) hc
  rw [W.isEndSystem.integral_eq_sum_pull hi fun x hx => by
    rw [hP.toFun_eq_zero hA hx, inner_zero_right]]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := memLp_one_iff_integrable.1
    ((W.endAt k).isIdentification.toIsIdentification.memLp_indicator_comp
      (memLp_one_iff_integrable.2 hi))
  rw [MetricFrame.volume_cylinder] at h1 ⊢
  refine (integral_prod _ h1).trans (integral_congr_ae (.of_forall fun t =>
    integral_congr_ae (.of_forall fun y => ?_)))
  rcases le_or_gt (ε k * t) 0 with ht | ht
  · refine (indicator_of_notMem (fun h =>
      ht.not_gt (((W.endAt k).mem_source_map _).1 h)) _).trans ?_
    simp only [hφ _ (ht.trans (by norm_num)), zero_smul, inner_zero_right]
  · exact (indicator_of_mem (((W.endAt k).mem_source_map _).2 ht) _).trans (hm ht y)

/-- Square-integrable forms are small on some slices far out. -/
theorem IsPathAt.exists_integral_le (hw : W.IsPathAt k ψ w) (hψ : MemLp ψ 2 T.volume) (R : ℝ) :
    ∃ t, R ≤ ε k * t ∧ ∫ y, ‖w t y‖ ^ 2 ∂(N k).frame.volume ≤ 1 := by
  by_contra! h
  have h1 := ((W.endAt k).isIdentification.toIsIdentification.memLp_indicator_comp
    hψ).integrable_norm_pow two_ne_zero
  rw [MetricFrame.volume_cylinder] at h1
  refine (h1.integral_prod_left.measure_norm_ge_lt_top one_pos).not_ge
    (le_trans ?_ (measure_mono (s := {t | max R (1 / 4) ≤ ε k * t}) fun t ht => ?_))
  · rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h2 | h2
    · simp only [h2, one_mul]
      exact (Real.volume_Ici (a := max R (1 / 4))).ge
    · simp only [h2, neg_one_mul, le_neg (a := max R (1 / 4))]
      exact (Real.volume_Iic (a := -max R (1 / 4))).ge
  · obtain ⟨h2, h3⟩ : R ≤ ε k * t ∧ 1 / 4 ≤ ε k * t := max_le_iff.1 ht
    refine (h t h2).le.trans ((integral_congr_ae (.of_forall fun y => ?_)).trans_le
      (Real.le_norm_self _))
    have h4 := ((W.endAt k).mem_source_map (t, y)).2 (lt_of_lt_of_le (by norm_num) h3)
    rw [indicator_of_mem h4, Function.comp_apply, hw.apply_map t y h3]
    exact congrArg (· ^ 2) (InstantonKnot.norm_headForm (w t y)).symm

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
