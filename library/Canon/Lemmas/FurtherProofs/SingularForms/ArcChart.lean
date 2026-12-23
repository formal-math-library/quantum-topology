/-
Coordinates of the quaternions near the arc of a link with an arc.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# Coordinates near the arc

The inner points of the arc of a link with an arc in the sphere of unit quaternions have
neighbourhoods in the quaternions with coordinates in which the cone over the link and the arc is a
plane.

## Main result

* `FurtherProofs.InstantonKnot.exists_arcCoordinates`: the coordinates.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A plane of imaginary quaternions which does not contain a given one. -/
private theorem exists_plane {w : ℍ[ℝ]} (hw : w ≠ 0) (hre : w.re = 0) :
    ∃ J : ℂ →L[ℝ] ℍ[ℝ], (∀ z, (J z).re = 0) ∧
      ∀ (x : ℝ) (z : ℂ), x • w + J z = 0 → x = 0 ∧ z = 0 := by
  have key (u v : ℍ[ℝ]) (hu : u.re = 0) (hv : v.re = 0)
      (h : ∀ x a b : ℝ, x • w + (a • u + b • v) = 0 → x = 0 ∧ a = 0 ∧ b = 0) :
      ∃ J : ℂ →L[ℝ] ℍ[ℝ], (∀ z, (J z).re = 0) ∧
        ∀ (x : ℝ) (z : ℂ), x • w + J z = 0 → x = 0 ∧ z = 0 :=
    ⟨Complex.reCLM.smulRight u + Complex.imCLM.smulRight v, fun z => by simp [hu, hv],
      fun x z h0 => ⟨(h _ _ _ h0).1, Complex.ext (h _ _ _ h0).2.1 (h _ _ _ h0).2.2⟩⟩
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k : ℍ[ℝ], k.re = 0 ∧ k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = 1 :=
    ⟨⟨0, 0, 0, 1⟩, rfl, rfl, rfl, rfl⟩
  have hc {x a b : ℝ} {u v : ℍ[ℝ]} (h : x • w + (a • u + b • v) = 0) :
      x * w.imI + (a * u.imI + b * v.imI) = 0 ∧ x * w.imJ + (a * u.imJ + b * v.imJ) = 0 ∧
        x * w.imK + (a * u.imK + b * v.imK) = 0 :=
    ⟨congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h,
      congrArg QuaternionAlgebra.imK h⟩
  by_cases h1 : w.imI = 0
  · by_cases h2 : w.imJ = 0
    · have h3 : w.imK ≠ 0 := fun h3 => hw (Quaternion.ext _ _ hre h1 h2 h3)
      refine key i j i0 j0 fun x a b h => ?_
      obtain ⟨h4, h5, h6⟩ := hc h
      simp only [i1, i2, i3, j1, j2, j3, h1, h2, h3, mul_zero, mul_one, add_zero, zero_add,
        mul_eq_zero, or_false] at h4 h5 h6
      exact ⟨h6, h4, h5⟩
    · refine key i k i0 k0 fun x a b h => ?_
      obtain ⟨h4, h5, h6⟩ := hc h
      simp only [i1, i2, i3, k1, k2, k3, h1, h2, mul_zero, mul_one, add_zero, zero_add,
        mul_eq_zero, or_false] at h4 h5 h6
      exact ⟨h5, h4, by simpa [h5] using h6⟩
  · refine key j k j0 k0 fun x a b h => ?_
    obtain ⟨h4, h5, h6⟩ := hc h
    simp only [j1, j2, j3, k1, k2, k3, h1, mul_zero, mul_one, add_zero, zero_add,
      mul_eq_zero, or_false] at h4 h5 h6
    exact ⟨h4, by simpa [h4] using h5, by simpa [h4] using h6⟩

variable {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- **Coordinates near an inner point of the arc**: the parameter of the arc, the length minus one,
and a complex number which is zero over the arc. -/
theorem exists_arcCoordinates {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {O : Set ℍ[ℝ]}
    (hO : O ∈ 𝓝 (toQuaternion (Γ.arcCoe s))) :
    ∃ (e : OpenPartialHomeomorph ℍ[ℝ] ((ℝ × ℝ) × ℂ)) (J : ℂ →L[ℝ] ℍ[ℝ]), e.source ⊆ O ∧
      toQuaternion (Γ.arcCoe s) ∈ e.source ∧ e (toQuaternion (Γ.arcCoe s)) = ((s, 0), 0) ∧
      (∀ q ∈ e.target, e.symm q =
        (1 + q.1.2) • (toQuaternion (Γ.arcCoe q.1.1) * NormedSpace.exp (J q.2))) ∧
      (∀ z, (J z).re = 0) ∧ (∀ (x : ℝ) (z : ℂ), x • toQuaternion (deriv Γ.arcCoe s) +
        toQuaternion (Γ.arcCoe s) * J z = 0 → x = 0 ∧ z = 0) ∧
      ∀ x ∈ e.source, x ≠ 0 ∧ (‖x‖⁻¹ • x ∈ Γ.singularSet ↔ (e x).2 = 0) := by
  set c : ℝ → ℍ[ℝ] := fun t => toQuaternion (Γ.arcCoe t)
  have hc : ContDiff ℝ ∞ c := contDiff_toQuaternion.comp Γ.contDiff_arcCoe
  have hc1 (t) : ‖c t‖ = 1 := ArcLink.norm_arc t
  set v := toQuaternion (deriv Γ.arcCoe s)
  have hcs : HasDerivAt c v s :=
    hasDerivAt_toQuaternion (Γ.contDiff_arcCoe.differentiable (by simp) s).hasDerivAt
  have hcc : c s * star (c s) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hc1]
    simp
  have hv : v = c s * (star (c s) * v) := by rw [← mul_assoc, hcc, one_mul]
  have hv0 : v ≠ 0 := fun h => Γ.deriv_arcCoe_ne_zero (Ioo_subset_Icc_self hs)
    (Quaternion.linearIsometryEquivTuple.symm.injective (h.trans (map_zero _).symm))
  have hvre : (star (c s) * v).re = 0 := by
    have h := inner_deriv_eq_zero_of_norm_eq_one hc1 hcs
    rw [inner_eq_components] at h
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linarith
  obtain ⟨J, hJre, hJ⟩ := exists_plane (fun h => hv0 (hv.trans (by rw [h, mul_zero]))) hvre
  -- the inverse of the coordinates
  set H : (ℝ × ℝ) × ℂ → ℍ[ℝ] := fun q => (1 + q.1.2) • (c q.1.1 * NormedSpace.exp (J q.2))
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hH : ContDiff ℝ ∞ H :=
    (contDiff_const.add (contDiff_snd.comp contDiff_fst)).smul
      ((hc.comp (contDiff_fst.comp contDiff_fst)).mul (hexp.comp (J.contDiff.comp contDiff_snd)))
  obtain ⟨D, hD, hDH⟩ : ∃ D : (ℝ × ℝ) × ℂ →L[ℝ] ℍ[ℝ], (∀ q, D q = c s *
      ((q.1.2 : ℍ[ℝ]) + (q.1.1 • (star (c s) * v) + J q.2))) ∧ HasFDerivAt H D ((s, 0), 0) := by
    have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℂ => 1 + q.1.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ))
        ((s, 0), 0) := (hasFDerivAt_snd.comp _ hasFDerivAt_fst).const_add 1
    have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℂ => c q.1.1) (((1 : ℝ →L[ℝ] ℝ).smulRight v).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ)))
        ((s, 0), 0) := HasFDerivAt.comp (g := c) (f := fun q : (ℝ × ℝ) × ℂ => q.1.1) ((s, 0), 0)
      hcs.hasFDerivAt (hasFDerivAt_fst.comp _ hasFDerivAt_fst)
    have h3 : HasFDerivAt (fun q : (ℝ × ℝ) × ℂ => NormedSpace.exp (J q.2))
        ((1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).comp (J.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ))) ((s, 0), 0) :=
      HasFDerivAt.comp (g := NormedSpace.exp) (f := fun q : (ℝ × ℝ) × ℂ => J q.2) ((s, 0), 0)
        (by rw [map_zero]; exact hasFDerivAt_exp_zero) (J.hasFDerivAt.comp _ hasFDerivAt_snd)
    refine ⟨_, fun q => ?_, h1.smul (h2.mul' h3)⟩
    have h4 : c s * J q.2 + q.1.1 • v + q.1.2 • c s =
        c s * ((q.1.2 : ℍ[ℝ]) + (q.1.1 • (star (c s) * v) + J q.2)) := by
      rw [mul_add, mul_add, Quaternion.mul_coe_eq_smul, mul_smul_comm, ← hv]
      abel
    simpa using h4
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun q hq => by
    rw [hD] at hq
    have h1 := (mul_eq_zero.1 hq).resolve_left fun h => by simpa [h] using hc1 s
    have h2 : q.1.2 = 0 := by simpa [hvre, hJre] using congrArg QuaternionAlgebra.re h1
    rw [h2, Quaternion.coe_zero, zero_add] at h1
    exact Prod.ext (Prod.ext (hJ _ _ h1).1 h2) (hJ _ _ h1).2
  set L : ((ℝ × ℝ) × ℂ) ≃L[ℝ] ℍ[ℝ] := (LinearMap.linearEquivOfInjective D.toLinearMap hinj
    (by simp [Module.finrank_prod, Complex.finrank_real_complex,
      Quaternion.finrank_eq_four])).toContinuousLinearEquiv
  obtain ⟨Φ, hΦs, -, hΦ, -, -⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ ((s, 0), 0)) hH.contDiffOn (A := L) hDH
  have hΦ0 : Φ ((s, 0), 0) = c s := by simp [hΦ, H]
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds hΦs)
    (prod_mem_nhds (prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (Ioi_mem_nhds neg_one_lt_zero))
      univ_mem) : Φ.source ∩ (Ioo 0 1 ×ˢ Ioi (-1)) ×ˢ univ ∈ 𝓝 ((s, (0 : ℝ)), (0 : ℂ)))
  -- the other points of the link and the arc
  set K : Set ℍ[ℝ] := (⋃ i, range fun t => toQuaternion (Γ.link i t)) ∪ c '' (Icc 0 1 \ ball s δ)
  have hK : IsClosed K := by
    refine (isClosed_iUnion_of_finite fun i => ?_).union
      ((isCompact_Icc.diff isOpen_ball).image hc.continuous).isClosed
    have h1 := ((Γ.link.isCompact_range i).image continuous_subtype_val).image
      contDiff_toQuaternion.continuous
    rw [← range_comp, ← range_comp] at h1
    exact h1.isClosed
  have hinj' {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : c t = c t') :
      t = t' := Γ.injOn_arcCoe ht ht' (Quaternion.linearIsometryEquivTuple.symm.injective h)
  have hKs : c s ∉ K := by
    rintro (h | ⟨t, ht, h⟩)
    · obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact Γ.arcCoe_ne_link hs i t (Quaternion.linearIsometryEquivTuple.symm.injective h.symm)
    · exact ht.2 (hinj' ht.1 (Ioo_subset_Icc_self hs) h ▸ mem_ball_self hδ)
  have hU : {x : ℍ[ℝ] | x ∈ O ∧ x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ Kᶜ ∧ ‖x‖ - 1 ∈ ball (0 : ℝ) δ} ∈ 𝓝 (c s) := by
    have hcs0 : c s ≠ 0 := fun h => by simpa [h] using hc1 s
    have h1 : ContinuousAt (fun x : ℍ[ℝ] => ‖x‖⁻¹ • x) (c s) :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hcs0)).smul continuousAt_id
    have h2 : Continuous fun x : ℍ[ℝ] => ‖x‖ - 1 := continuous_norm.sub continuous_const
    filter_upwards [hO, isOpen_ne.mem_nhds hcs0, h1.eventually (hK.isOpen_compl.mem_nhds (by
      simpa [hc1] using hKs)), (isOpen_ball.preimage h2).mem_nhds
        (show ‖c s‖ - 1 ∈ ball (0 : ℝ) δ by simpa [hc1] using hδ)] with x h3 h4 h5 h6
    exact ⟨h3, h4, h5, h6⟩
  obtain ⟨U, hUO, hUo, hsU⟩ := _root_.mem_nhds_iff.1 hU
  set e := (Φ.restrOpen (ball ((s, 0), 0) δ) isOpen_ball).symm.restrOpen U hUo
  have he (x) : x ∈ e.source ↔ (x ∈ Φ.target ∧ Φ.symm x ∈ ball ((s, 0), 0) δ) ∧ x ∈ U := by
    simp [e]
  refine ⟨e, J, fun x hx => (hUO hx.2).1, (he _).2 ⟨⟨?_, ?_⟩, hsU⟩, ?_, fun q _ => hΦ q, hJre,
    fun x z h => hJ x z ?_, fun x hx => ⟨(hUO hx.2).2.1, fun h => ?_, fun h => ?_⟩⟩
  · change c s ∈ Φ.target
    exact hΦ0 ▸ Φ.map_source hΦs
  · change Φ.symm (c s) ∈ _
    rw [← hΦ0, Φ.left_inv hΦs]
    exact mem_ball_self hδ
  · exact (congrArg Φ.symm hΦ0.symm).trans (Φ.left_inv hΦs)
  · have h1 : c s * (x • (star (c s) * v) + J z) = 0 := by
      rw [mul_add, mul_smul_comm, ← hv]
      exact h
    exact (mul_eq_zero.1 h1).resolve_left fun h => by simpa [h] using hc1 s
  · -- a point of the arc
    have h1 := hUO hx.2
    obtain ⟨t, ht, h2⟩ : ∃ t ∈ Icc (0 : ℝ) 1 ∩ ball s δ, ‖x‖⁻¹ • x = c t := by
      obtain ⟨i, t, h⟩ | ⟨t, ht, h⟩ := h
      · exact (h1.2.2.1 (Or.inl (mem_iUnion.2 ⟨i, t, h.symm⟩))).elim
      · exact ⟨t, ⟨ht, by_contra fun h2 => h1.2.2.1 (Or.inr ⟨t, ⟨ht, h2⟩, h.symm⟩)⟩, h⟩
    have h3 : ((t, ‖x‖ - 1), (0 : ℂ)) ∈ ball ((s, (0 : ℝ)), (0 : ℂ)) δ := by
      rw [← ball_prod_same, ← ball_prod_same]
      exact ⟨⟨ht.2, h1.2.2.2⟩, mem_ball_self hδ⟩
    have h4 : Φ ((t, ‖x‖ - 1), 0) = x := by
      rw [hΦ]
      change (1 + (‖x‖ - 1)) • (c t * NormedSpace.exp (J 0)) = x
      rw [map_zero, NormedSpace.exp_zero, mul_one, ← h2, add_sub_cancel, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 h1.2.1), one_smul]
    change (Φ.symm x).2 = 0
    rw [← h4, Φ.left_inv (hδΦ h3).1]
  · change (Φ.symm x).2 = 0 at h
    have h1 := ((he x).1 hx).1
    have h2 := (hδΦ h1.2).2
    refine Or.inr ⟨(Φ.symm x).1.1, Ioo_subset_Icc_self h2.1.1, ?_⟩
    have h3 : 0 < 1 + (Φ.symm x).1.2 := by linarith [show -1 < (Φ.symm x).1.2 from h2.1.2]
    have h4 : x = (1 + (Φ.symm x).1.2) • c (Φ.symm x).1.1 := by
      conv_lhs => rw [← Φ.right_inv h1.1, hΦ]
      simp [H, h]
    refine (congrArg (fun x => ‖x‖⁻¹ • x) h4).trans ?_
    rw [norm_smul, hc1, mul_one, Real.norm_of_nonneg h3.le, smul_smul, inv_mul_cancel₀ h3.ne',
      one_smul]

end FurtherProofs.InstantonKnot
