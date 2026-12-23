/-
Curves in the interior of a planar surface as periodic plane curves.
-/
import Canon.Lemmas.Goldman.Loops.ClosedCurves
import Canon.Lemmas.Goldman.Loops.TransverseFamily
import Canon.Lemmas.GoldmanTuraev.FigureEight
import Canon.GoldmanTuraev.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Plane curves

A smooth closed curve in the interior of a planar surface is read as a curve of the plane of
period `2π`.  The velocities of a generic pair or of a generic immersion are independent at the
crossings, which are finitely many, and almost every abscissa is a regular value of the abscissas
of finitely many curves.

## Main definitions and results

* `GoldmanTuraev.planeCurve`, `GoldmanTuraev.planeVel`: the plane curve and its velocity.
* `GoldmanTuraev.intersectionSign_eq_sign_planeDet`: the sign of a crossing.
* `GoldmanTuraev.isGenericPair_facts`, `GoldmanTuraev.isGenericImmersion_facts`.
* `GoldmanTuraev.exists_regular_abscissa`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter MeasureTheory
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n}

/-- A curve in the interior as a periodic plane curve. -/
def planeCurve (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  α (Circle.exp u)

/-- Its velocity. -/
def planeVel (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Goldman.circleVelocity α (Circle.exp u)

variable (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)

/-- The plane curve has period `2π`. -/
theorem periodic_planeCurve : Function.Periodic (planeCurve α) (2 * π) := fun u => by
  simp only [planeCurve, Circle.exp_add_two_pi]

/-- The plane curve is smooth. -/
theorem contDiff_planeCurve : ContDiff ℝ ∞ (planeCurve α) :=
  (contMDiff_subtype_val.comp (α.contMDiff.comp contMDiff_circleExp)).contDiff

/-- The velocity is the derivative of the plane curve. -/
theorem hasDerivAt_planeCurve (u : ℝ) : HasDerivAt (planeCurve α) (planeVel α u) u := by
  have hd : HasDerivAt (planeCurve α) (deriv (planeCurve α) u) u :=
    ((contDiff_planeCurve α).differentiable (by simp)).differentiableAt.hasDerivAt
  have h : Goldman.circleVelocity α (Circle.exp u) = deriv (planeCurve α) u := by
    refine FigureEight.circleVelocity_eq ?_
    simp only [← Circle.exp_add]
    exact HasDerivAt.comp_const_add u 0 (by rwa [add_zero])
  rwa [← h] at hd

/-- The velocity is continuous. -/
theorem continuous_planeVel : Continuous (planeVel α) := by
  rw [show planeVel α = deriv (planeCurve α) from
    funext fun u => (hasDerivAt_planeCurve α u).deriv.symm]
  exact (contDiff_planeCurve α).continuous_deriv (by simp)

/-- The sign of a crossing is that of the determinant of the velocities. -/
theorem intersectionSign_eq_sign_planeDet (s t : ℝ) :
    Goldman.intersectionSign P.orientation α β (Circle.exp s) (Circle.exp t) =
      SignType.sign (planeDet (planeVel α s) (planeVel β t)) :=
  FigureEight.intersectionSign_eq P α β _ _

/-- The velocities of a generic pair are independent at the crossings, which are finitely many. -/
theorem isGenericPair_facts (h : Goldman.IsGenericPair α β) :
    (∀ u, planeVel α u ≠ 0) ∧ (∀ u, planeVel β u ≠ 0) ∧
      (∀ s t, planeCurve α s = planeCurve β t → planeDet (planeVel α s) (planeVel β t) ≠ 0) ∧
      {st : Circle × Circle | α st.1 = β st.2}.Finite :=
  ⟨fun _ => h.1 _, fun _ => h.2.1 _, fun _ _ e =>
    Goldman.planeDet_ne_zero_of_linearIndependent (h.areTransverse _ _ (Subtype.ext e)),
    Goldman.finite_crossingPairs P.orientation h.2.1 h.areTransverse⟩

variable {α} in
/-- The velocities of a generic immersion do not vanish. -/
theorem planeVel_ne_zero_of_isGenericImmersion (h : IsGenericImmersion α) (u : ℝ) :
    planeVel α u ≠ 0 := by
  intro h0
  have e := FigureEight.mfderiv_circleExpVelocity α u
  rw [planeVel] at h0
  rw [h0] at e
  exact Manifold.circleExpVelocity_ne_zero u
    ((injective_iff_map_eq_zero (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 1) (𝓡 2) α (Circle.exp u))).1 (h.injective_mfderiv _) _ e)

variable {α} in
/-- A line of the plane that contains the differential at a parameter. -/
theorem planeDet_eq_zero_of_mem_range {v : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (hv : planeDet v (planeVel α a) = 0) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a)).toLinearMap) : planeDet v w = 0 := by
  obtain ⟨x, rfl⟩ := hw
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin
    (Manifold.circleExpVelocity_ne_zero a) x
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a)
  have e : L (Manifold.circleExpVelocity a) = planeVel α a :=
    FigureEight.mfderiv_circleExpVelocity α a
  change planeDet v (L (c • Manifold.circleExpVelocity a)) = 0
  rw [map_smul, e]
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at hv ⊢
  linear_combination c * hv

/-- The velocities of a generic immersion are independent at its self-crossings, which are
finitely many. -/
theorem isGenericImmersion_facts (h : IsGenericImmersion α) :
    (∀ u, planeVel α u ≠ 0) ∧
      (∀ s t, planeCurve α s = planeCurve α t → Circle.exp s ≠ Circle.exp t →
        planeDet (planeVel α s) (planeVel α t) ≠ 0) ∧
      {st : Circle × Circle | st.1 ≠ st.2 ∧ α st.1 = α st.2}.Finite := by
  have hne := planeVel_ne_zero_of_isGenericImmersion h
  have htr : ∀ s t, planeCurve α s = planeCurve α t → Circle.exp s ≠ Circle.exp t →
      planeDet (planeVel α s) (planeVel α t) ≠ 0 := by
    intro s t e hst h0
    refine hne s (PiLp.ext fun i => ?_)
    have hall : ∀ w, planeDet (planeVel α s) w = 0 := fun w => by
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1
        (h.transverse _ _ hst (Subtype.ext e) ▸ Submodule.mem_top (x := w))
      have h1 := planeDet_eq_zero_of_mem_range (v := planeVel α s)
        (by simp [planeDet, mul_comm]) hw₁
      have h2 := planeDet_eq_zero_of_mem_range (v := planeVel α s) h0 hw₂
      simp only [planeDet, PiLp.add_apply] at h1 h2 ⊢
      linarith
    have h1 := hall !₂[1, 0]
    have h2 := hall !₂[0, 1]
    simp [planeDet] at h1 h2
    fin_cases i <;> simp [h1, h2]
  refine ⟨hne, htr, ?_⟩
  -- near each pair of equal values there are no other self-crossings
  set c := planeCurve α
  set Z : Set (ℝ × ℝ) := (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) ∩ {p | c p.1 = c p.2}
  have hcc := (contDiff_planeCurve α).continuous
  have hZ : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (hcc.comp continuous_fst) (hcc.comp continuous_snd))
  have hloc : ∀ q ∈ Z, ∀ᶠ p in 𝓝 q, c p.1 = c p.2 → p = q ∨ Circle.exp p.1 = Circle.exp p.2 := by
    intro q hq
    by_cases hdiag : Circle.exp q.1 = Circle.exp q.2
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hdiag
      have hstrict : HasStrictDerivAt c (planeVel α q.1) q.1 :=
        (contDiff_planeCurve α).contDiffAt.hasStrictDerivAt' (hasDerivAt_planeCurve α q.1) (by simp)
      have hv := norm_pos_iff.2 (hne q.1)
      have hmap : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 + k * (2 * π))) (𝓝 q) (𝓝 (q.1, q.1)) := by
        exact (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto' _ _
          (Prod.ext rfl hk.symm)
      have hb := hmap.eventually ((hasStrictFDerivAt_iff_isLittleO.1 hstrict.hasStrictFDerivAt).def
        (half_pos hv))
      filter_upwards [hb] with p hp hcp
      refine Or.inr ?_
      have hper : c (p.2 + k * (2 * π)) = c p.2 := (periodic_planeCurve α).int_mul k p.2
      simp only [ContinuousLinearMap.toSpanSingleton_apply, hper, hcp, sub_self, zero_sub,
        norm_neg, norm_smul] at hp
      have hd : p.1 - (p.2 + k * (2 * π)) = 0 := norm_eq_zero.1
        (le_antisymm (by nlinarith [norm_nonneg (p.1 - (p.2 + k * (2 * π)))]) (norm_nonneg _))
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    · set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planeVel α q.1) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planeVel α q.2) with hL
      have hF : HasFDerivAt (fun p : ℝ × ℝ => c p.1 - c p.2) L q := by
        refine (((hasDerivAt_planeCurve α q.1).hasFDerivAt.comp q hasFDerivAt_fst).sub
          ((hasDerivAt_planeCurve α q.2).hasFDerivAt.comp q hasFDerivAt_snd)).congr_fderiv ?_
        ext <;> simp [hL]
      have hd := htr q.1 q.2 hq.2 hdiag
      have hanti : ∃ C, AntilipschitzWith C L := by
        obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
          (LinearMap.ker_eq_bot'.2 fun x hx => by
            have h1 : x.1 * planeVel α q.1 0 - x.2 * planeVel α q.2 0 = 0 := by
              simpa [hL] using congrArg (fun v => v 0) hx
            have h2 : x.1 * planeVel α q.1 1 - x.2 * planeVel α q.2 1 = 0 := by
              simpa [hL] using congrArg (fun v => v 1) hx
            have e1 : x.1 * planeDet (planeVel α q.1) (planeVel α q.2) = 0 := by
              simp only [planeDet]
              linear_combination planeVel α q.2 1 * h1 - planeVel α q.2 0 * h2
            have e2 : x.2 * planeDet (planeVel α q.1) (planeVel α q.2) = 0 := by
              simp only [planeDet]
              linear_combination planeVel α q.1 1 * h1 - planeVel α q.1 0 * h2
            exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hd)
              ((mul_eq_zero.1 e2).resolve_right hd))
        exact ⟨K, hK⟩
      have he := hF.eventually_ne hanti (c := 0)
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with p hp hcp
      exact Or.inl (by_contra fun hpq => hp hpq (sub_eq_zero.2 hcp))
  obtain ⟨T, hTZ, hcover⟩ := hZ.elim_nhds_subcover
    (fun q => {p | c p.1 = c p.2 → p = q ∨ Circle.exp p.1 = Circle.exp p.2}) hloc
  refine (T.finite_toSet.image fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, he⟩
  have hrep : ∀ z : Circle, ∃ a ∈ Icc 0 (2 * π), Circle.exp a = z := fun z => by
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg (z : ℂ)), ?_, ?_⟩
    · exact Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (z : ℂ).arg)
    · rw [toIcoMod, Circle.exp_sub, Circle.exp_arg, zsmul_eq_mul, Circle.exp_int_mul_two_pi,
        div_one]
  obtain ⟨a, ha, rfl⟩ := hrep x
  obtain ⟨b, hb, rfl⟩ := hrep y
  have hab : ((a, b) : ℝ × ℝ) ∈ Z := ⟨⟨ha, hb⟩, congrArg Subtype.val he⟩
  obtain ⟨q, hq, hqab⟩ := mem_iUnion₂.1 (hcover hab)
  rcases hqab hab.2 with e | e
  · exact ⟨q, hq, by rw [← e]⟩
  · exact absurd e hxy

/-- In every interval there is an abscissa outside a given finite set that is a regular value of
the abscissas of finitely many smooth periodic curves. -/
theorem exists_regular_abscissa {ι : Type*} [Finite ι]
    (α : ι → C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) {bad : Set ℝ} (hbad : bad.Finite) {a b : ℝ}
    (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∉ bad ∧ ∀ i u, planeCurve (α i) u 0 = x → planeVel (α i) u 0 ≠ 0 := by
  have hcrit : ∀ i, volume ((fun u => planeCurve (α i) u 0) '' {u | planeVel (α i) u 0 = 0}) = 0 :=
    fun i => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun u _ => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_planeCurve (α i) u)).hasFDerivAt.hasFDerivWithinAt)
      fun u (hu : planeVel (α i) u 0 = 0) => by
        simp [hu, ContinuousLinearMap.det]
  obtain ⟨x, hx, hxN⟩ : ∃ x ∈ Ioo a b,
      x ∉ bad ∪ ⋃ i, (fun u => planeCurve (α i) u 0) '' {u | planeVel (α i) u 0 = 0} := by
    refine Set.not_subset.1 fun hsub => ?_
    have h := measure_mono (μ := volume) hsub
    rw [measure_union_null (hbad.measure_zero volume) (measure_iUnion_null hcrit), Real.volume_Ioo,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith
  refine ⟨x, hx, fun h => hxN (Or.inl h), fun i u hu h0 => hxN (Or.inr ?_)⟩
  exact mem_iUnion.2 ⟨i, u, h0, hu⟩

end GoldmanTuraev

end
