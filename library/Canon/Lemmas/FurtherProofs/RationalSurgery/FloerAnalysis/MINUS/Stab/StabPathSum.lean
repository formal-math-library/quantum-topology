/-
The pinch of the function of a long neck and the sum in the torus of a pair in the neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathTwist

/-!
# The sum in the torus of a long neck

The pinch by the function of a long neck sends the points outside the cut-off to the centre, is
close to the centre off the piece of the torus and is holomorphic where the cut-off is locally
constant.  So a tuple with one point of the old piece in the disc, one further point and the rest
outside the cut-off has the sum of the blend of the pair.

## Main results

* `FloerAnalysis.Stab.IsShrunkCoordinate.eventually_mdifferentiableAt_pinchMap`: holomorphy.
* `FloerAnalysis.Stab.IsShrunkCoordinate.torusSum_eq_blend`: the sum of a pair.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open FloerAnalysis.PairBlend

/-- The point of the torus with coordinate zero at the puncture is the centre. -/
theorem torusCoord_symm_zero : (torusCoordinates.coord 0).symm 0 = torusCenter := by
  have h := (torusCoordinates.coord 0).left_inv (torusCoordinates.point_mem 0)
  rwa [torusCoordinates.coord_point 0] at h

/-- The shift of the blend where the cut-off varies is small against the disc. -/
theorem norm_shift_le {β : ℂ → ℝ} {B r l : ℝ} (hβ : IsNeckCutoff β B r) (hl : 0 ≤ l)
    (hlr : 8 * l ≤ r) {ζ : ℂ} (hζ : r / 2 ≤ ‖ζ‖) :
    ‖(β ζ : ℂ) * (((l / 4 : ℝ) : ℂ) / ζ)‖ ≤ 1 / 16 := by
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hβ.mem_Icc _).1, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) (hβ.mem_Icc _).2).trans ?_
  rw [div_le_iff₀ (by linarith [hβ.pos])]
  linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l r B : ℝ} {β : ℂ → ℝ} (hc : IsShrunkCoordinate c c₀ l)
  (hβ : IsNeckCutoff β B r) (hlr : 4 * l ≤ r)

include hc hβ hlr

/-- A point outside the cut-off is pinched to the centre. -/
theorem IsShrunkCoordinate.pinchMap_eq_center {a : X} (ha : a ∈ (oldMap c).source)
    (h : a ∈ (c₀.coord 0).source → 2 * r ≤ ‖c₀.coord 0 a‖) :
    pinchMap c (neckFunction c₀ β l) (oldMap c a) = torusCenter := by
  rw [(hc.isPinchFunction hβ hlr).pinchMap_oldMap ha, neckFunction]
  split_ifs with h₀
  · rw [hβ.eq_zero _ (h h₀), Complex.ofReal_zero, zero_mul, torusCoord_symm_zero]
  · exact torusCoord_symm_zero

/-- A point of the disc is pinched to the multiple of the inverse of its coordinate. -/
theorem IsShrunkCoordinate.pinchMap_eq_centredProj {a : X} (ha : a ∈ (oldMap c).source)
    (ha₀ : a ∈ (c₀.coord 0).source) :
    pinchMap c (neckFunction c₀ β l) (oldMap c a) =
      centredProj ((β (c₀.coord 0 a) : ℂ) * (((l / 4 : ℝ) : ℂ) / c₀.coord 0 a)) := by
  rw [(hc.isPinchFunction hβ hlr).pinchMap_oldMap ha, neckFunction, if_pos ha₀,
    torusCoord_symm_eq]
  refine congrArg centredProj ?_
  push_cast
  ring

/-- A point off the piece of the torus is pinched near the centre. -/
theorem IsShrunkCoordinate.pinchMap_mem_closedBall {z : ModelSurface c}
    (hz : z ∉ (newMap c).target) :
    pinchMap c (neckFunction c₀ β l) z ∈
      (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (oldMap c).source, oldMap c a = z :=
    ⟨_, (oldMap c).map_target ((mem_oldMap_target_or c z).resolve_right hz),
      (oldMap c).right_inv ((mem_oldMap_target_or c z).resolve_right hz)⟩
  rw [(hc.isPinchFunction hβ hlr).pinchMap_oldMap ha]
  refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
  rw [neckFunction]
  split_ifs with h₀
  · have h4 : 4 * l ≤ ‖c₀.coord 0 a‖ :=
      not_lt.1 fun h => hz (hc.oldMap_mem_newMap_target ha h₀ h)
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hβ.mem_Icc _).1, Real.norm_of_nonneg hc.pos.le]
    refine (mul_le_of_le_one_left (div_nonneg hc.pos.le (norm_nonneg _))
      (hβ.mem_Icc _).2).trans ?_
    rw [div_le_iff₀ (lt_of_lt_of_le (by linarith [hc.pos]) h4)]
    linarith
  · norm_num

/-- **The pinch is holomorphic** near a point of the torus and near a point of the old piece off
the annulus of the cut-off. -/
theorem IsShrunkCoordinate.eventually_mdifferentiableAt_pinchMap {z : ModelSurface c}
    (hz : ∀ a ∈ (oldMap c).source, oldMap c a = z → a ∈ (c₀.coord 0).source →
      ‖c₀.coord 0 a‖ < r ∨ 2 * r < ‖c₀.coord 0 a‖) :
    ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pinchMap c (neckFunction c₀ β l)) w := by
  have hg := hc.isPinchFunction hβ hlr
  set g := neckFunction c₀ β l with hgdef
  by_cases hn : z ∈ (newMap c).target
  · filter_upwards [(newMap c).open_target.mem_nhds hn] with w hw
    refine (((contMDiffOn_newMap c).2.contMDiffAt
      ((newMap c).open_target.mem_nhds hw)).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [(newMap c).open_target.mem_nhds hw] with v hv
    rw [pinchMap, if_pos hv]
  have hzt := (mem_oldMap_target_or c z).resolve_right hn
  set a := (oldMap c).symm z with hadef
  have ha : a ∈ (oldMap c).source := (oldMap c).map_target hzt
  obtain ⟨U, hU, haU, hgU⟩ : ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
    by_cases ha₀ : a ∈ (c₀.coord 0).source
    · have hne : ∀ x ∈ (oldMap c).source, x ∈ (c₀.coord 0).source → c₀.coord 0 x ≠ 0 := by
        intro x hx hx₀ h0
        have hxc : x ∈ (c.coord 0).source :=
          (hc.mem_source x).2 ⟨hx₀, by rw [h0, norm_zero]; linarith [hc.pos]⟩
        rw [oldMap_source c] at hx
        refine hx ⟨c.coord 0 x, mem_closedBall_zero_iff.2 ?_, (c.coord 0).left_inv hxc⟩
        rw [hc.coord_eq x hxc, mul_eq_zero] at h0
        rw [h0.resolve_left (by exact_mod_cast hc.pos.ne'), norm_zero]
        norm_num
      obtain ⟨I, hI, haI, k, hk⟩ : ∃ I : Set ℂ, IsOpen I ∧ c₀.coord 0 a ∈ I ∧
          ∃ k : ℝ, ∀ w ∈ I, β w = k := by
        rcases hz a ha ((oldMap c).right_inv hzt) ha₀ with h | h
        · exact ⟨{w | ‖w‖ < r}, isOpen_lt continuous_norm continuous_const, h, 1,
            fun w hw => hβ.eq_one w (le_of_lt hw)⟩
        · exact ⟨{w | 2 * r < ‖w‖}, isOpen_lt continuous_const continuous_norm, h, 0,
            fun w hw => hβ.eq_zero w (le_of_lt hw)⟩
      refine ⟨(oldMap c).source ∩ ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' I),
        (oldMap c).open_source.inter ((c₀.coord 0).isOpen_inter_preimage hI), ⟨ha, ha₀, haI⟩,
        fun x hx => ?_⟩
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c₀.coord 0) x :=
        ((contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)).contMDiffAt
          ((c₀.coord 0).open_source.mem_nhds hx.2.1)).mdifferentiableAt (by simp)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (k : ℂ) * ((l : ℂ) / w)) (c₀.coord 0 x) :=
        (differentiableAt_const _).mul
          ((differentiableAt_const _).div differentiableAt_id (hne x hx.1 hx.2.1))
      refine (h2.mdifferentiableAt.comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [((c₀.coord 0).isOpen_inter_preimage hI).mem_nhds hx.2] with y hy
      rw [hgdef, neckFunction, if_pos hy.1, hk _ hy.2]
      rfl
    · have hr : 2 * r < 4 := by linarith [hβ.le_one]
      refine ⟨((c₀.coord 0).symm '' closedBall 0 (2 * r))ᶜ,
        (isClosed_disc hc.target₀ hr).isOpen_compl, ?_, fun x hx => ?_⟩
      · rintro ⟨w, hw, he⟩
        exact ha₀ (he ▸ (c₀.coord 0).map_target
          (hc.target₀ ▸ closedBall_subset_ball hr hw))
      · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_disc hc.target₀ hr).isOpen_compl.mem_nhds hx] with y hy
        rw [hgdef, neckFunction]
        split_ifs with h₀
        · rw [hβ.eq_zero _ (not_lt.1 fun hlt => hy ⟨_, mem_closedBall_zero_iff.2 hlt.le,
            (c₀.coord 0).left_inv h₀⟩), Complex.ofReal_zero, zero_mul]
        · rfl
  have hW := (oldMap c).isOpen_inter_preimage_symm hU
  filter_upwards [hW.mem_nhds ⟨hzt, haU⟩] with w hw
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (oldMap c).symm w :=
    ((contMDiffOn_oldMap c).2.contMDiffAt
      ((oldMap c).open_target.mem_nhds hw.1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (torusCoordinates.coord 0).symm
      (g ((oldMap c).symm w)) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (torusCoordinates.coord_mem 0)).contMDiffAt
      ((torusCoordinates.coord 0).open_target.mem_nhds (by
        rw [torusCoordinates_target, mem_ball_zero_iff]
        exact hg.norm_lt _ ((oldMap c).map_target hw.1)))).mdifferentiableAt (by simp)
  refine ((h2.comp _ (hgU _ hw.2)).comp w h1).congr_of_eventuallyEq ?_
  filter_upwards [(oldMap c).open_target.mem_nhds hw.1] with v hv
  conv_lhs => rw [← (oldMap c).right_inv hv]
  exact hg.pinchMap_oldMap ((oldMap c).map_target hv)

/-- **The sum of a pair**: with one point of the old piece in the disc, one further point and the
rest pinched to the centre the sum is that of the blend. -/
theorem IsShrunkCoordinate.torusSum_eq_blend {d : ℕ}
    {y : SymmetricProductSpace (ModelSurface c) d} {a : X} {b : ModelSurface c}
    {R : Multiset (ModelSurface c)} (ha : a ∈ (oldMap c).source) (ha₀ : a ∈ (c₀.coord 0).source)
    (hy : points y = b ::ₘ oldMap c a ::ₘ R)
    (hR : ∀ z ∈ R, pinchMap c (neckFunction c₀ β l) z = torusCenter) :
    torusSum (pinchMap c (neckFunction c₀ β l)) y =
      (torusBlend (l / 4) β (c₀.coord 0 a, pinchMap c (neckFunction c₀ β l) b)).2 := by
  set π' := pinchMap c (neckFunction c₀ β l)
  rw [torusSum_eq_centredProj_sum (h := fun z => centredLift (π' z))
    fun _ _ => centredProj_centredLift _, torusBlend_snd, hy, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
  refine (centredProj_eq_iff _ _).2 ?_
  set u := (β (c₀.coord 0 a) : ℂ) * (((l / 4 : ℝ) : ℂ) / c₀.coord 0 a) with hu
  have h1 : centredLift (π' (oldMap c a)) - u ∈ torusPeriods.lattice :=
    (centredProj_eq_iff _ _).1
      ((hc.pinchMap_eq_centredProj hβ hlr ha ha₀).symm.trans (centredProj_centredLift _).symm)
  have h2 : (R.map fun z => centredLift (π' z)).sum ∈ torusPeriods.lattice := by
    refine multiset_sum_mem _ fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    have h := (centredProj_eq_iff (centredLift (π' z)) 0).1 (by
      rw [centredProj_centredLift, hR z hz, ← torusCoord_symm_zero, torusCoord_symm_eq, zero_div])
    simpa using neg_mem h
  have key := neg_mem (add_mem h1 h2)
  convert key using 1
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
