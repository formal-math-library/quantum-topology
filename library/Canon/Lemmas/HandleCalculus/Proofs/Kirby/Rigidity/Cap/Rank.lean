/-
The boundary of a model one-handlebody determines the number of its handles.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.HollowGroup
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Model

/-!
# The rank of the boundary of a model

The boundary of the model with `k` handles, as that of a hollow ball, has the group of the disc
with `k` holes, to which the model retracts: a free group of rank `k`.

## Main results

* `HandleCalculus.Model.nonempty_mulEquiv_frontier`: the group of the boundary;
* `HandleCalculus.Model.eq_of_homeomorph_frontier`: homeomorphic boundaries have equal ranks.
-/

noncomputable section

open Set Metric Filter Topology Function
open Kirby (hollowSphere hollowBall hollowDisc hollowBallProj hollowSphereIncl)
open Surface.StandardModel (profile)

namespace HandleCalculus.Model

variable {k : ℕ}

/-- The push is continuous on the disc with holes. -/
theorem continuousOn_push (k : ℕ) : ContinuousOn (push k) (region k) := by
  unfold push
  refine continuousOn_id.add (continuousOn_finsetSum _ fun i _ => ?_)
  refine (continuousOn_const.sup ((continuousOn_const.div
    (continuous_id.sub continuous_const).norm.continuousOn fun v hv => ?_).sub
      continuousOn_const)).smul (continuous_id.sub continuous_const).continuousOn
  exact ((Surface.StandardModel.radius_pos i).trans_le (hv.2 i)).ne'

/-- The segment from a point to its push stays in the disc with holes. -/
theorem segment_push_mem {v : ℂ} (hv : v ∈ region k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • push k v + t • v ∈ region k := by
  have hio := (inner_lt_outer k).1
  rcases near_or_far k v with ⟨i, hi⟩ | h
  swap
  · rw [(push_of_far h).1, ← add_smul, sub_add_cancel, one_smul]
    exact hv
  have hs : 0 < ‖v - centre k i‖ := (Surface.StandardModel.radius_pos i).trans_le (hv.2 i)
  set r : ℝ := (1 - t) * (outer k / ‖v - centre k i‖) + t
  have e : (1 - t) • push k v + t • v = centre k i + r • (v - centre k i) := by
    rw [(push_of_near (hv.2 i) hi.le).1]
    simp only [r, Complex.real_smul]
    push_cast
    ring
  have hn : ‖r • (v - centre k i)‖ = (1 - t) * outer k + t * ‖v - centre k i‖ := by
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg (mul_nonneg (by linarith [ht.2])
      (div_nonneg (inner_lt_outer k).2.1.le hs.le)) ht.1)]
    field_simp
  have hup : ‖r • (v - centre k i)‖ ≤ outer k := by
    rw [hn]; nlinarith [ht.1, hi.le]
  rw [e]
  refine ⟨?_, fun j => ?_⟩
  · linarith [norm_add_le (centre k i) (r • (v - centre k i)), norm_centre_add_outer i]
  · rcases eq_or_ne i j with rfl | hj
    · rw [add_sub_cancel_left, hn]
      nlinarith [ht.2, hv.2 i, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hio.le)]
    · exact le_trans hio.le
        (outer_lt_of_le hj (v := centre k i + r • (v - centre k i))
          (by rwa [add_sub_cancel_left])).le

/-- The disc with greater holes is a deformation retract of the disc with holes. -/
def regionHomotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv (hollowDisc (range (centre k)) (outer k)) (region k) where
  toFun := ⟨fun v => ⟨v.1, v.2.1, fun i =>
      (inner_lt_outer k).1.le.trans (v.2.2 _ (mem_range_self i))⟩, by fun_prop⟩
  invFun := ⟨fun v => ⟨push k v.1, (push_mem v.2).1, by
      rintro _ ⟨i, rfl⟩; exact (push_mem v.2).2 i⟩,
    ((continuousOn_push k).comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  left_inv := by
    refine ⟨.cast (ContinuousMap.Homotopy.refl _) ?_ rfl⟩
    ext v
    exact ((push_of_far fun i => v.2.2 _ (mem_range_self i)).1).symm
  right_inv := ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • push k p.2.1 + (p.1 : ℝ) • p.2.1,
      segment_push_mem p.2.2 p.1.2⟩
    continuous_toFun := by
      have hc : Continuous fun p : unitInterval × region k => push k p.2.1 :=
        (continuousOn_push k).comp_continuous
          (continuous_subtype_val.comp continuous_snd) fun p => p.2.2
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hc).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun v => Subtype.ext (by simp)
    map_one_left := fun v => Subtype.ext (by simp) }⟩

/-- The model retracts by deformation onto the disc with holes. -/
def planeHomotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv (Trisection.model k) (region k) where
  toFun := ⟨fun q => ⟨base q.1, (profile_nonneg_iff_mem _).1 (by
      have h := mem_model_iff.1 q.2
      unfold height at h
      show 0 ≤ profile k (q.1 0) (q.1 1)
      nlinarith [sq_nonneg (q.1 2), sq_nonneg (q.1 3)])⟩, by
    have e : base = fun q => ((q 0 : ℝ) : ℂ) + ((q 1 : ℝ) : ℂ) * Complex.I := by
      funext q; apply Complex.ext <;> simp [base]
    simp only [e]
    fun_prop⟩
  invFun := ⟨fun v => ⟨point v.1 0 0, by
      rw [mem_model_iff, height_point]
      linarith [(profile_nonneg_iff_mem v.1).2 v.2]⟩, by unfold point; fun_prop⟩
  left_inv := ⟨{
    toFun := fun p => ⟨point (base p.2.1) ((p.1 : ℝ) * p.2.1 2) ((p.1 : ℝ) * p.2.1 3), by
      have h := mem_model_iff.1 p.2.2
      rw [mem_model_iff, height_point]
      unfold height at h
      show _ - profile k (p.2.1 0) (p.2.1 1) ≤ 0
      have ht : (p.1 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ p.1.2.1 p.1.2.2
      nlinarith [sq_nonneg (p.2.1 2), sq_nonneg (p.2.1 3)]⟩
    continuous_toFun := by unfold point base; fun_prop
    map_zero_left := fun q => by
      refine Subtype.ext ?_
      simp
    map_one_left := fun q => by
      refine Subtype.ext ?_
      simp only [Set.Icc.coe_one, one_mul]
      exact point_eta q.1 }⟩
  right_inv := by
    refine ⟨.cast (ContinuousMap.Homotopy.refl _) ?_ rfl⟩
    ext v
    exact Complex.ext (by simp [point, base]) (by simp [point, base])

/-- **The boundary of the model has a free group of the rank of the model.** -/
theorem nonempty_mulEquiv_frontier (k : ℕ) (x : frontier (Trisection.model k)) :
    Nonempty (FundamentalGroup (frontier (Trisection.model k)) x ≃* FreeGroup (Fin k)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_hollowSphere k
  have h := isDotConfiguration_centre k
  let i := hollowSphereIncl (range (centre k)) (outer k)
  let p := hollowBallProj (range (centre k)) (outer k)
  let f := (MulEquiv.ofBijective _ (Kirby.bijective_map_hollowSphereIncl h (e x))).trans
    (MulEquiv.ofBijective _ (Kirby.bijective_map_hollowBallProj (i (e x))))
  let E := (regionHomotopyEquiv k).trans (planeHomotopyEquiv k).symm
  obtain ⟨ψ⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup k (E (p (i (e x))))
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans f).trans
    ((FundamentalGroup.mulEquivOfHomotopyEquiv E _).trans ψ)⟩

/-- **Homeomorphic boundaries of models have equal ranks.** -/
theorem eq_of_homeomorph_frontier {l : ℕ}
    (e : frontier (Trisection.model k) ≃ₜ frontier (Trisection.model l)) : k = l := by
  obtain ⟨E⟩ := nonempty_homeomorph_hollowSphere k
  have := (isDotConfiguration_centre k).pathConnectedSpace_hollowSphere
  obtain ⟨p⟩ := (inferInstance : Nonempty (hollowSphere (range (centre k)) (outer k)))
  obtain ⟨a⟩ := nonempty_mulEquiv_frontier k (E.symm p)
  obtain ⟨b⟩ := nonempty_mulEquiv_frontier l (e (E.symm p))
  exact OneHandlebody.rank_unique
    ((a.symm.trans (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv _)).trans b)

end HandleCalculus.Model

end
