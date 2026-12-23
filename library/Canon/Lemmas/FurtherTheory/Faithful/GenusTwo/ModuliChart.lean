/-
Conical charts at all points of the moduli space of flat SU(2)-connections in genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.AbelianChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.CentralChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Symmetry
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas

/-!
# Conical charts of the moduli space

Every point of the moduli space of flat `SU(2)`-connections on a surface of genus two has a conical
chart: at an irreducible representation a slice, at the others the charts of quadruples of
quaternions.

## Main results

* `FurtherTheory.Faithful.Tip.hasConeChart`
-/

open Quaternion Filter Topology Matrix FlatConnection QuantumRep.SUn Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

theorem one_add_one_ne_zero : (1 : ℍ[ℝ]) + 1 ≠ 0 := fun h => by
  rw [← Quaternion.coe_one, ← Quaternion.coe_add, ← Quaternion.coe_zero, Quaternion.coe_inj] at h
  norm_num at h

theorem isSlit_one : IsSlit fun _ => 1 := fun i h => by
  have h1 : sym 1 1 = (1 : ℍ[ℝ]) := by
    rw [sym, mul_one, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h1, norm_one, Quaternion.coe_one] at h
  exact one_add_one_ne_zero h

theorem IsCommuting.altSum_eq_zero {a : Quadruple} (h : IsCommuting a) : altSum a = 0 := by
  rw [altSum, alt, alt, (h (0, 0) (0, 1)).eq, (h (1, 0) (1, 1)).eq, sub_self, sub_self, smul_zero,
    add_zero]

/-- A representation with values in the centre has a conical chart. -/
theorem hasConeChart_of_central {ρ : Rep} (h : ∀ x, quad ρ x = (((quad ρ x).re : ℝ) : ℍ[ℝ])) :
    HasConeChart (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0) IsSmoothCurve
      (irreducibleModuli 2 2 0) (Quotient.mk'' ρ) := by
  have hε : ∀ x, (quad ρ x).re * (quad ρ x).re = 1 := fun x => by
    have h1 := isUnitary_quad ρ x
    rw [h x, Quaternion.norm_coe, Real.norm_eq_abs] at h1
    rw [← abs_mul_abs_self, h1, one_mul]
  refine isQuadChart_centralCone.hasConeChart isSlit_one (fun _ _ => Commute.refl _)
    (isSymmetry_shift hε 0) (funext fun x => ?_)
  rw [shift_apply]
  refine (h x).trans ?_
  ext <;> simp

/-- A representation with commuting values that are not all central is conjugate, up to a symmetry,
to one with values in the complex numbers. -/
theorem exists_quad_eq_shift {ρ : Rep} (h : IsCommuting (quad ρ)) {x₀ : Fin 2 × Fin 2}
    (h0 : dotIm (quad ρ x₀) (quad ρ x₀) ≠ 0) :
    ∃ (ε c s : Fin 2 × Fin 2 → ℝ) (hε : ∀ x, ε x * ε x = 1) (ρ' : Rep),
      (Quotient.mk'' ρ' : SpecialUnitaryModuli 2 2 0) = Quotient.mk'' ρ ∧
        (∀ x, c x ^ 2 + s x ^ 2 = 1) ∧ 0 < s (0, 0) ∧ (IsSlit fun x => flat (c x, s x, 0)) ∧
          quad ρ' = shift hε x₀ fun x => flat (c x, s x, 0) := by
  let b : Quadruple := fun x => quad ρ (x + x₀)
  have hb : IsCommuting b := fun x y => h _ _
  have hu : IsUnitary b := fun x => isUnitary_quad ρ _
  obtain ⟨k₁, hk₁, hK₁⟩ := exists_conj_imK_eq_zero hb.altSum_eq_zero
  obtain ⟨k₂, hk₂, hK, hJ, hI⟩ := exists_conj_imJ_eq_zero hK₁ (by
    have h1 := Quaternion.normSq_eq_norm_mul_self (conjQuad k₁ b (0, 0))
    rw [hu.conjQuad hk₁, Quaternion.normSq_def', hK₁, conjQuad, re_conj hk₁] at h1
    have h2 := Quaternion.normSq_eq_norm_mul_self (b (0, 0))
    rw [hu, Quaternion.normSq_def'] at h2
    have h3 : dotIm (b (0, 0)) (b (0, 0)) ≠ 0 := by
      simpa only [b, show ((0, 0) : Fin 2 × Fin 2) + x₀ = x₀ from zero_add x₀] using h0
    have h4 : 0 < dotIm (b (0, 0)) (b (0, 0)) := lt_of_le_of_ne (add_nonneg (add_nonneg
      (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) h3.symm
    rw [dotIm] at h4
    rw [conjQuad]
    linarith)
  rw [conjQuad_conjQuad] at hK hJ hI
  have hk : ‖k₂ * k₁‖ = 1 := by rw [norm_mul, hk₁, hk₂, mul_one]
  set k := k₂ * k₁
  set b' := conjQuad k b with hb'
  have hc' : IsCommuting b' := hb.conjQuad hk
  have hu' : IsUnitary b' := hu.conjQuad hk
  have hIJ : ∀ x, (b' x).imJ = 0 := fun x => by
    have h1 := hc' x (0, 0)
    rw [← flat_eq_of_imJ hJ (hK (0, 0))] at h1
    exact (imJ_imK_eq_zero hI.ne' h1).1
  have hflat : ∀ x, flat ((b' x).re, (b' x).imI, 0) = b' x := fun x =>
    flat_eq_of_imJ (hIJ x) (hK x)
  -- the signs that make the sums of products not negative
  classical
  let ε : Fin 2 × Fin 2 → ℝ := fun x => if x.2 = 1 ∧
    (‖sym (b' (x.1, 0)) (b' (x.1, 1))‖ : ℍ[ℝ]) + sym (b' (x.1, 0)) (b' (x.1, 1)) = 0 then -1 else 1
  have hε : ∀ x, ε x * ε x = 1 := fun x => by
    simp only [ε]
    split_ifs <;> norm_num
  let c : Fin 2 × Fin 2 → ℝ := fun x => ε x * (b' x).re
  let s : Fin 2 × Fin 2 → ℝ := fun x => ε x * (b' x).imI
  have ha : ∀ x, flat (c x, s x, 0) = ε x • b' x := fun x => by
    rw [← hflat x, ← map_smul]
    simp [c, s]
  have hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1 := fun x => by
    have h1 := (norm_flat_eq_one_iff _).1 (by rw [hflat x]; exact hu' x)
    simp only [c, s]
    linear_combination ((b' x).re ^ 2 + (b' x).imI ^ 2) * hε x + h1
  have hs : 0 < s (0, 0) := by simpa [s, ε] using hI
  obtain ⟨U, hU⟩ := exists_quat_eq hk
  refine ⟨fun x => ε (x + x₀), c, s, fun x => hε _, ConjAct.toConjAct U • ρ,
    Quotient.sound ⟨ConjAct.toConjAct U, rfl⟩, hcs, hs, fun i => ?_, funext fun x => ?_⟩
  · have h1 : ε (i, 0) = 1 := if_neg fun h => zero_ne_one h.1
    have h2 : sym (ε (i, 0) • b' (i, 0)) (ε (i, 1) • b' (i, 1)) =
        ε (i, 1) • sym (b' (i, 0)) (b' (i, 1)) := by
      rw [h1, one_smul, sym, sym, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
    simp only [ha, h2]
    by_cases h3 : (‖sym (b' (i, 0)) (b' (i, 1))‖ : ℍ[ℝ]) + sym (b' (i, 0)) (b' (i, 1)) = 0
    · have h4 : ε (i, 1) = -1 := if_pos ⟨rfl, h3⟩
      have h5 : ‖sym (b' (i, 0)) (b' (i, 1))‖ = 1 := by
        have h6 := sym_add_alt (b' (i, 0)) (b' (i, 1))
        rw [alt, (hc' (i, 0) (i, 1)).eq, sub_self, smul_zero, add_zero] at h6
        rw [h6, norm_mul, hu', hu', one_mul]
      rw [h5, Quaternion.coe_one] at h3
      rw [h4, neg_one_smul, norm_neg, h5, Quaternion.coe_one, ← sub_eq_add_neg,
        eq_neg_of_add_eq_zero_right h3, sub_neg_eq_add]
      exact one_add_one_ne_zero
    · rw [show ε (i, 1) = 1 from if_neg fun h => h3 h.2, one_smul]
      exact h3
  · rw [quad_smul, hU, shift_apply, ha, smul_smul, hε, one_smul, hb', conjQuad, conjQuad]
    simp only [b, add_add_self]

/-- A representation with commuting values that are not all central has a conical chart. -/
theorem hasConeChart_of_abelian {ρ : Rep} (h : IsCommuting (quad ρ)) {x₀ : Fin 2 × Fin 2}
    (h0 : dotIm (quad ρ x₀) (quad ρ x₀) ≠ 0) :
    HasConeChart (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0) IsSmoothCurve
      (irreducibleModuli 2 2 0) (Quotient.mk'' ρ) := by
  obtain ⟨ε, c, s, hε, ρ', hρ, hcs, hs, hsl, hq⟩ := exists_quad_eq_shift h h0
  obtain ⟨r, hr⟩ := exists_isQuadChart_abelian hcs hs
  rw [← hρ]
  exact hr.hasConeChart hsl (fun x y => (commute_flat_iff _ _).2 (by simp))
    (isSymmetry_shift hε x₀) hq

/-- The whole space is a cone. -/
theorem smoothCone_univ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    SmoothCone (univ : Set W) := by
  have h := smoothCone_image (f := id) (g := id) contDiff_id (isOpen_univ (X := W)) convex_univ
    (by rw [inter_univ]; exact isPreconnected_univ) (fun v _ => ⟨rfl, continuousAt_id⟩)
      fun r _ v _ => ⟨r • v, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  rwa [inter_univ, image_id] at h

/-- An irreducible representation has a conical chart. -/
theorem hasConeChart_of_irreducible (ρ₀ : IrreducibleRep 2 2 0) :
    HasConeChart (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0) IsSmoothCurve
      (irreducibleModuli 2 2 0) (Quotient.mk'' ρ₀.1) := by
  obtain ⟨c, hc, hρ⟩ := exists_chart two_pos ρ₀
  set y₀ := c.toOpenPartialHomeomorph ρ₀.toModuli with hy₀
  have hyt : y₀ ∈ c.target := c.map_source hc
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 c.open_target y₀ hyt
  have hball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (moduliDim 2 2))) r, y₀ + y ∈ c.target :=
    fun y hy => hrt (by rwa [mem_ball, dist_self_add_left, ← mem_ball_zero_iff])
  have hF : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (moduliDim 2 2))) r,
      (Quotient.mk'' (c.family (y₀ + y)).1 : SpecialUnitaryModuli 2 2 0) =
        (c.toOpenPartialHomeomorph.symm (y₀ + y)).1 := fun y hy =>
    congrArg Subtype.val (c.toModuli_family _ (hball y hy))
  refine ⟨_, _, _, inferInstance, univ, r, fun y => (c.family (y₀ + y)).1, smoothCone_univ,
    univ_nonempty, hr, fun w hw hwK x i j => ?_, ?_, fun y hy => ?_, ?_, ?_,
    fun y hy z hz hyz s hs => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    have h1 := (c.isSmoothFamilyAt (hball _ (hwK t).1) x i j).contDiffAt
    refine (h1.comp t (contDiffAt_const.add hw.contDiffAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [IrreducibleRep.holonomy]
  · rw [closure_univ, univ_inter]
    refine ContinuousOn.congr (fun y hy => ?_) hF
    exact (continuous_subtype_val.continuousAt.comp
      (ContinuousAt.comp (c.toOpenPartialHomeomorph.continuousAt_symm (hball y hy))
        (continuous_const.add continuous_id).continuousAt)).continuousWithinAt
  · exact iff_of_true (hF y hy.2 ▸ Subtype.coe_prop _) (mem_univ y)
  · simp only [add_zero, hρ]
  · have h1 : (Quotient.mk'' ρ₀.1 : SpecialUnitaryModuli 2 2 0) = ρ₀.toModuli.1 := rfl
    have h2 := c.toOpenPartialHomeomorph.symm.map_nhds_eq (x := y₀) hyt
    rw [hy₀, c.toOpenPartialHomeomorph.left_inv hc, ← hy₀, ← map_add_left_nhds_zero,
      Filter.map_map] at h2
    rw [h1, nhdsWithin_eq_map_subtype_coe ρ₀.toModuli.2, nhdsWithin_univ, Subtype.coe_eta, ← h2,
      Filter.map_map]
    exact (Filter.map_congr (eventually_of_mem (ball_mem_nhds _ hr) hF)).ge
  · have h1 := (hF y hy.2).symm.trans (hyz.trans (hF z hz.2))
    rw [add_left_cancel (c.toOpenPartialHomeomorph.symm.injOn (hball y hy.2) (hball z hz.2)
      (Subtype.ext h1))]

/-- **Every point of the moduli space has a conical chart.** -/
theorem hasConeChart (m : SpecialUnitaryModuli 2 2 0) :
    HasConeChart (Quotient.mk'' : Rep → SpecialUnitaryModuli 2 2 0) IsSmoothCurve
      (irreducibleModuli 2 2 0) m := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk''_surjective m
  by_cases h : IsCommuting (quad ρ)
  · by_cases h0 : ∃ x₀, dotIm (quad ρ x₀) (quad ρ x₀) ≠ 0
    · obtain ⟨x₀, hx₀⟩ := h0
      exact hasConeChart_of_abelian h hx₀
    · push Not at h0
      exact hasConeChart_of_central fun x => eq_coe_of_dotIm_self (h0 x)
  · exact hasConeChart_of_irreducible
      ⟨ρ, isIrreducible_of_mk_mem (mk_mem_irreducibleModuli.2 h)⟩

end FurtherTheory.Faithful.Tip

end
