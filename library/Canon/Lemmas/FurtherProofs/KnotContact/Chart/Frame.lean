/-
Complex frames of a family of almost complex structures.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EllipticBounds

/-!
# Complex frames of a family

The almost complex structures of a family that is closed under the scalings of the covectors and
sequentially compact have uniformly bounded derivatives, and their complex frames are uniformly
bounded in the cylindrical metric, with their inverses.

## Main results

* `KnotContact.exists_complexFrame_bound`: the bounds for the frames.
* `KnotContact.hasUniformDerivBounds_acs`: the bounds for the derivatives of the structures.
-/

open Set Topology
open scoped ContDiff RealInnerProductSpace

namespace KnotContact

open Compactness (Target IsFamily punctured fibreScaling)

variable {𝒯 : Set Target}

/-- A linear map `ℂ³ → T_x (T*ℝ³)` without kernel is invertible. -/
theorem isInvertible_of_forall_eq_zero {P : Vec →L[ℝ] Phase} (hP : ∀ v, P v = 0 → v = 0) :
    P.IsInvertible := by
  have h : Module.finrank ℝ Vec = Module.finrank ℝ Phase := by
    rw [Module.finrank_pi_fintype]
    simp
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq P.toLinearMap
    ((injective_iff_map_eq_zero _).2 hP) h).toContinuousLinearEquiv, rfl⟩

/-- The complex frames of a family are uniformly bounded with their inverses. -/
theorem exists_complexFrame_bound (h𝒯 : IsFamily 𝒯) (R : ℝ) :
    ∃ C > 0, ∀ T ∈ 𝒯, ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ R →
      (complexFrame T.acs x).IsInvertible ∧ ∀ v : Vec,
        C⁻¹ * ‖v‖ ≤ ‖(complexFrame T.acs x v).1‖ + ‖x.2‖⁻¹ * ‖(complexFrame T.acs x v).2‖ ∧
        ‖(complexFrame T.acs x v).1‖ + ‖x.2‖⁻¹ * ‖(complexFrame T.acs x v).2‖ ≤ C * ‖v‖ := by
  have hK : IsCompact (Metric.closedBall (0 : Space) R ×ˢ Metric.sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hK' : Metric.closedBall (0 : Space) R ×ˢ Metric.sphere (0 : Space) 1 ⊆ punctured :=
    fun x hx => ne_of_mem_of_not_mem hx.2 (by simp)
  let F (p : (Phase × (Phase →L[ℝ] Phase)) × Vec) : Phase :=
    horizontalRe p.2 + p.1.2 (horizontalIm p.2)
  have hF : Continuous fun p => ‖(F p).1‖ + ‖(F p).2‖ := by fun_prop
  have hZ := (h𝒯.isCompact_acs hK hK').prod (isCompact_sphere (0 : Vec) 1)
  have h0 (T) (hT : T ∈ 𝒯) (x : Phase) (hx : x.2 ≠ 0) (v : Vec)
      (hv : complexFrame T.acs x v = 0) : v = 0 := by
    have h1 : T.acs x (horizontalIm v) = -horizontalRe v := eq_neg_of_add_eq_zero_right hv
    have h2 : horizontalIm v = 0 := by
      by_contra h
      refine (h𝒯.liouvillePairing_pos T hT x hx _ h).ne' ?_
      rw [h1]
      simp [liouvillePairing, horizontalRe, horizontalIm]
    rw [h2, map_zero, zero_eq_neg] at h1
    ext i
    exact Complex.ext (congrArg (fun y : Phase => y.1 i) h1) (congrArg (fun y : Phase => y.1 i) h2)
  obtain ⟨a, ha, h1⟩ := hZ.exists_forall_le' hF.continuousOn (a := 0) (by
    rintro ⟨_, v⟩ ⟨⟨⟨T, x⟩, ⟨hT, hx⟩, rfl⟩, hv⟩
    refine (by positivity : (0 : ℝ) ≤ _).lt_of_ne' fun h => ?_
    obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h
    exact ne_of_mem_of_not_mem hv (by simp) (h0 T hT x (hK' hx) v
      (Prod.ext (norm_eq_zero.1 h2) (norm_eq_zero.1 h3))))
  obtain ⟨b, hb⟩ := hZ.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max a⁻¹ b, lt_max_of_lt_left (inv_pos.2 ha), fun T hT x hx hxR =>
    ⟨isInvertible_of_forall_eq_zero (h0 T hT x hx), fun v => ?_⟩⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h2 : F ((scaleFibre ‖x.2‖⁻¹ x, (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ x)), v) =
      fibreScaling ‖x.2‖⁻¹ (complexFrame T.acs x v) := by
    have h3 : scaleFibre ‖x.2‖ (scaleFibre ‖x.2‖⁻¹ x) = x := by simp [scaleFibre, smul_smul, hc.ne']
    have h4 (c : ℝ) (y : Phase) (hy : y.2 = 0) : fibreScaling c y = y := by
      simp [fibreScaling, Prod.ext_iff, hy]
    simp only [F, complexFrame, Target.scale, h3, ContinuousLinearMap.comp_apply,
      add_apply, map_add, h4 _ (horizontalIm v) rfl, h4 _ (horizontalRe v) rfl]
  have h3 : ‖(complexFrame T.acs x v).1‖ + ‖x.2‖⁻¹ * ‖(complexFrame T.acs x v).2‖ =
      ‖(F ((scaleFibre ‖x.2‖⁻¹ x, (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ x)), v)).1‖ +
        ‖(F ((scaleFibre ‖x.2‖⁻¹ x, (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ x)), v)).2‖ := by
    rw [h2]
    simp [fibreScaling, norm_smul]
  rw [h3]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [F]
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h4 : ((scaleFibre ‖x.2‖⁻¹ x, (T.scale ‖x.2‖).acs (scaleFibre ‖x.2‖⁻¹ x)), ‖v‖⁻¹ • v) ∈
      ((fun q : Target × Phase => (q.2, q.1.acs q.2)) '' 𝒯 ×ˢ
        (Metric.closedBall (0 : Space) R ×ˢ Metric.sphere (0 : Space) 1)) ×ˢ
          Metric.sphere (0 : Vec) 1 :=
    ⟨⟨(T.scale ‖x.2‖, scaleFibre ‖x.2‖⁻¹ x), ⟨h𝒯.scale_mem T hT _ hc,
      by simpa [scaleFibre] using hxR, by simp [scaleFibre, norm_smul, hc.ne']⟩, rfl⟩,
      by simp [norm_smul, hv'.ne']⟩
  have h5 := h1 _ h4
  have h6 := (le_abs_self _).trans (hb _ h4)
  simp only [F, map_smul, ← smul_add, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, norm_norm,
    ← mul_add] at h5 h6
  rw [le_inv_mul_iff₀ hv', mul_comm] at h5
  rw [inv_mul_le_iff₀ hv', mul_comm] at h6
  exact ⟨(mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ ha (le_max_left _ _)) hv'.le).trans h5,
    h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv'.le)⟩

/-- The structures of a family have uniformly bounded derivatives. -/
theorem hasUniformDerivBounds_acs (h𝒯 : IsFamily 𝒯) (R : ℝ) :
    FloerAnalysis.HasUniformDerivBounds ⊤ (fun T : 𝒯 => T.1.acs)
      {x | 1 / 4 < ‖x.2‖ ∧ ‖x.2‖ < 4 ∧ ‖x.1‖ < R} := by
  have hK : IsCompact (Metric.closedBall (0 : Space) R ×ˢ
      (Metric.closedBall (0 : Space) 4 ∩ {y | 1 / 4 ≤ ‖y‖})) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))
  refine h𝒯.hasUniformDerivBounds_acs (fun T : 𝒯 => T.2) ?_ (fun x hx => ?_) hK fun x hx => ?_
  · exact (isOpen_lt continuous_const continuous_snd.norm).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt continuous_fst.norm continuous_const))
  · exact ⟨by simpa using hx.2.2.le, by simpa using hx.2.1.le, hx.1.le⟩
  · exact norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hx.2.2)

end KnotContact
