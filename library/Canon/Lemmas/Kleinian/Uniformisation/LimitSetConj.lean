/-
Limit sets of conjugate groups of isometries of hyperbolic 3-space.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.IdealMoebius

/-!
# Limit sets of conjugate groups

Points of hyperbolic space at bounded distance from each other tend to the same point at infinity.
So the limit set of a group of isometries moves by the Möbius transformation of a matrix when the
group is conjugated by the isometry of the matrix.

## Main results

* `Hyperbolic.UpperHalfSpace.tendsto_idealNhds_of_dist_le`: bounded distance at infinity.
* `Kleinian.Uniformisation.image_limitSet_eq`: the limit set of a conjugate group.
-/

open Filter Set Topology Hyperbolic
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic.UpperHalfSpace

/-- Points at bounded distance from points tending to a point at infinity tend to it as well. -/
theorem tendsto_idealNhds_of_dist_le {ι : Type*} {l : Filter ι} {x y : ι → UpperHalfSpace}
    {R : ℝ} (h : ∀ i, dist (y i) (x i) ≤ R) {w : OnePoint ℂ} (hx : Tendsto x l (idealNhds w)) :
    Tendsto y l (idealNhds w) := by
  set C := Real.exp R
  have hC : 0 < C := Real.exp_pos R
  have hle : ∀ i, dist (coords (y i)) (coords (x i)) ≤ (x i).t * (C - 1) := fun i =>
    (dist_coords_le _ _).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 (h i)) 1) (x i).t_pos.le)
  have hle' : ∀ i, dist (coords (x i)) (coords (y i)) ≤ (y i).t * (C - 1) := fun i =>
    (dist_coords_le _ _).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.2 (dist_comm (x i) (y i) ▸ h i)) 1) (y i).t_pos.le)
  induction w using OnePoint.rec with
  | infty =>
    rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded] at hx ⊢
    refine tendsto_atTop_mono (fun i => ?_) (hx.atTop_div_const hC)
    rw [div_le_iff₀ hC]
    have hC1 : 0 ≤ C - 1 := sub_nonneg.2 (Real.one_le_exp (dist_nonneg.trans (h i)))
    calc ‖coords (x i)‖ ≤ dist (coords (x i)) (coords (y i)) + ‖coords (y i)‖ := by
          rw [dist_eq_norm]
          exact norm_le_norm_sub_add _ _
      _ ≤ (y i).t * (C - 1) + ‖coords (y i)‖ := by gcongr; exact hle' i
      _ ≤ ‖coords (y i)‖ * (C - 1) + ‖coords (y i)‖ := by
          gcongr
          exact le_trans (le_abs_self _) (norm_snd_le (coords (y i)))
      _ = ‖coords (y i)‖ * C := by ring
  | coe b =>
    rw [tendsto_idealNhds_coe_iff] at hx ⊢
    refine (tendsto_iff_dist_tendsto_zero.2 ?_ : Tendsto (fun i => coords (y i)) l (𝓝 (b, 0)))
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (coords (x i)) _) ?_
    have h1 : Tendsto (fun i => dist (coords (y i)) (coords (x i))) l (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) hle <| by
        simpa using ((continuous_snd.tendsto _).comp hx).mul_const (C - 1)
    have h2 : Tendsto (fun i => dist (coords (x i)) (b, 0)) l (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hx
    simpa using h1.add h2

end Hyperbolic.UpperHalfSpace

namespace Kleinian.Uniformisation

/-- The Möbius transformation of a matrix carries limit points of a group to limit points of the
conjugate group. -/
theorem moebiusAtInfinity_mem_limitSet_map {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (g : SL(2, ℂ)) {p : OnePoint ℂ} (hp : p ∈ limitSet Γ) :
    moebiusAtInfinity g p ∈ limitSet (Γ.map (MulAut.conj (moebius g)).toMonoidHom) := by
  set o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  set F := idealNhds p ⊓ 𝓟 {x | ∃ γ ∈ Γ, γ o = x}
  have : F.NeBot := frequently_mem_iff_neBot.1 hp
  choose! a ha hao using fun x (hx : ∃ γ ∈ Γ, γ o = x) => hx
  have hev : ∀ᶠ x in F, ∃ γ ∈ Γ, γ o = x := mem_inf_of_right (mem_principal_self _)
  classical
  set u : UpperHalfSpace → UpperHalfSpace := fun x =>
    if hx : ∃ γ ∈ Γ, γ o = x then a x ((moebius g)⁻¹ o) else x
  have hu : Tendsto u F (idealNhds p) := by
    refine UpperHalfSpace.tendsto_idealNhds_of_dist_le (x := id)
      (R := max (dist ((moebius g)⁻¹ o) o) 0) (fun x => ?_) (tendsto_id.mono_left inf_le_left)
    simp only [u, id]
    split_ifs with hx
    · calc dist (a x ((moebius g)⁻¹ o)) x = dist (a x ((moebius g)⁻¹ o)) (a x o) := by
            rw [hao x hx]
        _ ≤ _ := ((a x).isometry.dist_eq _ _).trans_le (le_max_left _ _)
    · simp
  refine ((tendsto_smul_idealNhds g p).comp hu).frequently (hev.mono fun x hx => ?_).frequently
  refine ⟨_, Subgroup.mem_map_of_mem _ (ha x hx), ?_⟩
  simp only [u, Function.comp_apply, dif_pos hx]
  rfl

/-- The limit set of a conjugate group is the Möbius image of the limit set. -/
theorem image_limitSet_eq (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (g : SL(2, ℂ)) :
    moebiusAtInfinity g '' limitSet Γ =
      limitSet (Γ.map (MulAut.conj (moebius g)).toMonoidHom) := by
  refine Subset.antisymm (fun _ ⟨p, hp, hq⟩ => hq ▸ moebiusAtInfinity_mem_limitSet_map g hp)
    fun p hp => ⟨moebiusAtInfinity g⁻¹ p, ?_, ?_⟩
  · have h := moebiusAtInfinity_mem_limitSet_map g⁻¹ hp
    rwa [Subgroup.map_map, show (MulAut.conj (moebius g⁻¹)).toMonoidHom.comp
      (MulAut.conj (moebius g)).toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext fun a => by simp [mul_assoc], Subgroup.map_id] at h
  · change Matrix.SpecialLinearGroup.toGL g • Matrix.SpecialLinearGroup.toGL g⁻¹ • p = p
    rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

end Kleinian.Uniformisation

end
