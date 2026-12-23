/-
Parameters along the arcs of a component.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideEnds
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideZones
import Canon.Lemmas.FurtherNotions.KirbyCable.ThirdCoordinate
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap

/-!
# Parameters along the arcs

The component over which another one slides is divided into arcs.  Every arc has a parameter with
which the tube round it runs at both ends through the coordinates of the coupons there.

## Main result

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.exists_isArcs`.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinates of the cube have the orientation of the picture. -/
theorem det3_fderiv_toCube_pos {h : ℝ} (hh : 0 < h) (p : Space) {u v w : Space}
    (hdet : 0 < det3 (-u 1, u 0, u 2) (-v 1, v 0, v 2) (-w 1, w 0, w 2)) :
    0 < det3 (fderiv ℝ (toCube h) p u) (fderiv ℝ (toCube h) p v) (fderiv ℝ (toCube h) p w) := by
  have h1 : 0 < 1 / (1 + p 1 ^ 2) / Real.pi := by positivity
  have h2 : 0 < 1 / (1 + p 0 ^ 2) / Real.pi := by positivity
  have h3 : 0 < (h + 2)⁻¹ := by positivity
  refine (mul_pos (mul_pos (mul_pos h1 h2) h3) hdet).trans_eq ?_
  simp only [fderiv_toCube, det3]
  ring

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyCable

open FurtherNotions.RelativeHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The coordinates of the end of a box are smooth. -/
theorem contDiff_endMap (e up : Bool) (y η ε : ℝ) : ContDiff ℝ ∞ (endMap e up y η ε) := by
  unfold endMap
  fun_prop

/-- The coordinates of the end of a box preserve the orientation. -/
theorem det3_fderiv_endMap_pos (e up : Bool) (y : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (q : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ (endMap e up y η ε) q (1, 0, 0))
      (fderiv ℝ (endMap e up y η ε) q (0, 1, 0)) (fderiv ℝ (endMap e up y η ε) q (0, 0, 1)) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) q :=
    hasFDerivAt_snd
  have h2 := h1.fst
  have h3 := h1.snd
  have h : HasFDerivAt (endMap e up y η ε) _ q :=
    (((hasFDerivAt_fst.sub_const (1 / 2)).const_mul ε).const_add (1 / 2)).prodMk
      (((((h2.sub_const (3 / 4)).const_mul η).const_mul (outward (xor e up))).const_add y).prodMk
        ((((((h3.sub_const (level e)).const_mul (outward !e)).const_mul (5 / 2)).const_add
          (1 / 6)).const_mul (outward up)).const_add (level !up)))
  rw [h.fderiv]
  cases e <;> cases up <;> simp [det3, outward] <;> positivity

/-- The coordinates of the cube at a side of a coupon are smooth. -/
theorem contDiff_sideChart (r a b : AttachingMap → Bool → ℝ) (x : CouponSide) :
    ContDiff ℝ ∞ (sideChart S r a b x) := by
  cases x
  · exact (contDiff_toCube _).comp (contDiff_const.add ((contDiff_shellBox _ _ _).const_smul _))
  · exact ((contDiff_toCube _).comp (contDiff_slidePoint _ _)).comp (by fun_prop)

/-- The derivatives of the coordinates at a side of a coupon have positive determinant. -/
theorem det3_fderiv_sideChart_pos {r a b : AttachingMap → Bool → ℝ} (x : CouponSide)
    (hx : ∀ φ e, x = .inl (φ, e) → 0 < r φ e ∧ 0 < a φ e ∧ a φ e < b φ e) (q : ℝ × ℝ × ℝ) :
    let D := fderiv ℝ (sideChart S r a b x) q
    0 < det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) := by
  intro D
  have hT := fun p => ((contDiff_toCube V.height).differentiable (by simp) p).hasFDerivAt
  obtain ⟨φ, e⟩ | top := x
  · obtain ⟨hr, ha, hab⟩ := hx φ e rfl
    have h : HasFDerivAt (sideChart S r a b (.inl (φ, e))) _ q := (hT _).comp q
      ((((contDiff_shellBox (V.legSide φ) (a φ e) (b φ e)).differentiable (by simp) q).hasFDerivAt
        |>.const_smul (r φ e)).const_add (φ e 0))
    rw [show D = _ from h.fderiv]
    refine det3_fderiv_toCube_pos V.height_pos _ ?_
    have h1 := mul_pos (pow_pos hr 3) (det3_fderiv_shellBox_pos (V.legSide φ) ha hab q)
    refine h1.trans_eq ?_
    simp [det3]
    ring
  · let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, (q.2.2 + 2 * level top) / 3)
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) q :=
      hasFDerivAt_snd
    have hA : HasFDerivAt A _ q := hasFDerivAt_fst.prodMk
      (h1.fst.prodMk ((h1.snd.add_const (2 * level top)).mul_const (3 : ℝ)⁻¹))
    have hs := (contDiff_slidePoint S.centre S.scale).differentiable (by simp) (A q)
    have h : HasFDerivAt (sideChart S r a b (.inr top)) _ q :=
      (hT _).comp q (hs.hasFDerivAt.comp q hA)
    rw [show D = _ from h.fderiv]
    refine det3_fderiv_toCube_pos V.height_pos _ ?_
    have h2 := S.scale_pos
    simp [fderiv_slidePoint, det3, boxVector_apply]
    positivity

end FurtherNotions.KirbyCable

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} (C : S.Crossings) {y : ℝ}

/-- Off its crossings the tube does not meet the spheres of the cut. -/
theorem mem_free_of_ne (hy : y ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : ∀ i, x ≠ C.crossing i y) : (0, y, x) ∈ S.free := by
  refine ⟨by simp, abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩, hx, ?_⟩
  rintro ⟨φ, hφ, v, hv, p, hp, h1⟩
  obtain ⟨δ, hδ, h2⟩ := C.exists_zone
  obtain ⟨e, w, hw, h3⟩ : ∃ e w, ‖w‖ = cutRadius (fun _ => S.radius) φ e ∧ (p : Space) = φ e w := by
    obtain h1 | h1 := h1
    · exact ⟨false, v, hv, h1⟩
    · exact ⟨true, invert v, by rw [norm_invert, hv]; rfl, h1⟩
  obtain ⟨i, hi, rfl, h4⟩ := h2 y hy x (Ioo_subset_Icc_self hx) φ hφ e w
    ⟨hw.ge, hw.le.trans_lt (lt_add_of_pos_right _ hδ)⟩ (h3 ▸ ⟨p.2, hp⟩)
  obtain ⟨h5, h6⟩ := C.crossing_mem i hy
  refine h i ((C.strictMonoOn_dist i hy).injOn (Ioo_subset_Icc_self hi) (Ioo_subset_Icc_self h5) ?_)
  show C.dist i (0, y, x) = C.dist i (0, y, C.crossing i y)
  rw [h6]
  rw [hw] at h4
  split_ifs at h4 with h7
  · rw [← h4, h7]
  · rw [← inv_inv (C.dist i (0, y, x)), ← h4, ← cutRadius_not, Bool.not_eq.2 h7]

/-- The parameters of the arc `k`. -/
def between (k : Fin (C.count + 1)) (y : ℝ) : Set ℝ :=
  Ioo 0 1 ∩ ⋂ i : Fin C.count, if i.castSucc < k then Ioi (C.crossing i y) else Iio (C.crossing i y)

/-- The parameters of an arc form an interval. -/
theorem ordConnected_between (k : Fin (C.count + 1)) (y : ℝ) : (C.between k y).OrdConnected :=
  ordConnected_Ioo.inter (ordConnected_iInter fun i => by
    split_ifs
    exacts [ordConnected_Ioi, ordConnected_Iio])

/-- The tube does not meet the spheres of the cut at the parameters of an arc. -/
theorem mem_free_of_mem_between (hy : y ∈ Icc (0 : ℝ) 1) {k : Fin (C.count + 1)} {x : ℝ}
    (hx : x ∈ C.between k y) : (0, y, x) ∈ S.free :=
  C.mem_free_of_ne hy hx.1 fun i => by
    have h := mem_iInter.1 hx.2 i
    split_ifs at h
    exacts [ne_of_gt h, ne_of_lt h]

/-- The parameters near the ends of an arc are parameters of the arc. -/
theorem range_subset_between (hy : y ∈ Icc (0 : ℝ) 1) :
    ∀ x : Fin (C.count + 1) × Bool, C.range x y ⊆ C.between x.1 y := by
  have hc := fun i => C.crossing_mem i hy
  have hl := fun i => (C.isCrossing i).lower_mem
  have hu := fun i => (C.isCrossing i).upper_mem
  rintro ⟨k, _ | _⟩ x hx
  · cases k using Fin.cases with
    | zero =>
      have hx : x ∈ Ioo (0 : ℝ) (63 / 500) := hx
      refine ⟨⟨hx.1, by linarith [hx.2]⟩, mem_iInter.2 fun i => ?_⟩
      rw [if_neg (Fin.not_lt_zero _)]
      exact hx.2.trans ((hl i).1.trans (hc i).1.1)
    | succ j =>
      have hx : x ∈ Ioo (C.crossing j y) (C.upper j) := hx
      refine ⟨⟨by linarith [(hl j).1, (hc j).1.1, hx.1], by linarith [hx.2, (hu j).2]⟩,
        mem_iInter.2 fun i => ?_⟩
      split_ifs with h
      · exact ((C.crossing_strictMono hy).monotone (Fin.castSucc_lt_succ_iff.1 h)).trans_lt hx.1
      · have h1 : j < i := by
          by_contra! h1
          exact h (Fin.castSucc_lt_succ_iff.2 h1)
        exact hx.2.trans ((C.upper_lt j i h1).trans (hc i).1.1)
  · cases k using Fin.lastCases with
    | last =>
      have hx : x ∈ Ioo (437 / 500 : ℝ) 1 := by simpa [range] using hx
      refine ⟨⟨by linarith [hx.1], hx.2⟩, mem_iInter.2 fun i => ?_⟩
      rw [if_pos (Fin.castSucc_lt_last i)]
      exact (hc i).1.2.trans ((hu i).2.trans hx.1)
    | cast j =>
      have hx : x ∈ Ioo (C.lower j) (C.crossing j y) := by simpa [range] using hx
      refine ⟨⟨by linarith [(hl j).1, hx.1], by linarith [hx.2, (hu j).2, (hc j).1.2]⟩,
        mem_iInter.2 fun i => ?_⟩
      split_ifs with h
      · exact (hc i).1.2.trans ((C.upper_lt i j (Fin.castSucc_lt_castSucc_iff.1 h)).trans hx.1)
      · exact hx.2.trans_le ((C.crossing_strictMono hy).monotone
          (not_lt.1 fun h1 => h (Fin.castSucc_lt_castSucc_iff.2 h1)))

/-- The ends of an arc lie in the order of the arc. -/
theorem lt_of_mem_range {k : Fin (C.count + 1)} {x x' : ℝ} (hx : x ∈ C.range (k, false) y)
    (hx' : x' ∈ C.range (k, true) y) : x < x' := by
  have hl := fun i => (C.isCrossing i).lower_mem
  have hu := fun i => (C.isCrossing i).upper_mem
  obtain ⟨a, ha, ha'⟩ : ∃ a, x < a ∧ (a = 63 / 500 ∨ ∃ i, k = i.succ ∧ a = C.upper i) := by
    cases k using Fin.cases with
    | zero => exact ⟨_, hx.2, .inl rfl⟩
    | succ j => exact ⟨_, hx.2, .inr ⟨j, rfl, rfl⟩⟩
  refine ha.trans ?_
  cases k using Fin.lastCases with
  | last =>
    have hx' : x' ∈ Ioo (437 / 500 : ℝ) 1 := by simpa [range] using hx'
    obtain rfl | ⟨i, -, rfl⟩ := ha'
    · linarith [hx'.1]
    · exact (hu i).2.trans hx'.1
  | cast j =>
    have hx' : x' ∈ Ioo (C.lower j) (C.crossing j y) := by simpa [range] using hx'
    obtain rfl | ⟨i, h, rfl⟩ := ha'
    · exact (hl j).1.trans hx'.1
    · exact (C.upper_lt i j (Fin.castSucc_lt_castSucc_iff.1 (h ▸ Fin.castSucc_lt_succ))).trans hx'.1

/-- The widths of the tube at the ends of the arcs are positive. -/
theorem endWidth_pos (hup : ∀ φ ∈ V.region.feet, IsUpright φ) (x : Fin (C.count + 1) × Bool) :
    0 < C.endWidth x := by
  have h := fun i => abs_pos.2 (right_ne_zero_of_mul ((C.isCrossing i).width_pos hup).ne')
  obtain ⟨k, _ | _⟩ := x
  · refine Fin.cases ?_ h k
    norm_num [endWidth]
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · norm_num [endWidth]
    · simpa [endWidth] using h i

/-- The feet at the ends of the arcs are feet of the handlebody. -/
theorem mem_feet_of_side_eq {x : Fin (C.count + 1) × Bool} {φ : AttachingMap} {e : Bool}
    (hx : C.side x = .inl (φ, e)) : φ ∈ V.region.feet := by
  obtain ⟨i, rfl⟩ : ∃ i, C.handle i = φ := by
    obtain ⟨k, _ | _⟩ := x
    · cases k using Fin.cases with
      | zero => simp [side] at hx
      | succ i => exact ⟨i, congrArg Prod.fst (Sum.inl_injective hx)⟩
    · cases k using Fin.lastCases with
      | last => simp [side] at hx
      | cast i => exact ⟨i, by simpa [side] using congrArg (Sum.elim Prod.fst fun _ => φ) hx⟩
  exact (C.isCrossing i).mem_feet

/-- The coordinates near the ends of the arcs are smooth. -/
theorem contDiff_endChart (r a b : AttachingMap → Bool → ℝ) (x : Fin (C.count + 1) × Bool) :
    ContDiff ℝ ∞ (C.endChart r a b x) :=
  (contDiff_sideChart S r a b _).comp ((contDiff_endMap ..).comp (by fun_prop))

/-- The coordinates near the ends of the arcs have the orientation of the picture. -/
theorem det3_fderiv_endChart_pos {r a b : AttachingMap → Bool → ℝ} {δ : ℝ}
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)) (hab : S.IsNear δ a b)
    (x : Fin (C.count + 1) × Bool) (q : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (C.endChart r a b x) q (1, 0, 0)) (fderiv ℝ (C.endChart r a b x) q (0, 1, 0))
      (fderiv ℝ (C.endChart r a b x) q (0, 0, 1)) := by
  have hA : (fun q : ℝ × ℝ × ℝ => (q.1 + 1 / 2, q.2.1, q.2.2)) = fun q => q + (1 / 2, 0, 0) := by
    funext q
    ext <;> simp
  refine Pushdown.det3_fderiv_comp_pos ((contDiff_sideChart S r a b _).differentiable (by simp))
    (f := fun q => endMap x.2 _ _ _ _ (q.1 + 1 / 2, q.2.1, q.2.2))
    (((contDiff_endMap ..).differentiable (by simp)).comp (by fun_prop)) q ?_
    (det3_fderiv_sideChart_pos S _ (fun φ e hx => ?_) _)
  · have h1 := congrFun hA
    simp only [h1]
    rw [fderiv_comp_add_right]
    refine det3_fderiv_endMap_pos _ _ _ (C.endWidth_pos hup x) ?_ _
    cases C.side x <;> norm_num [depthScale]
  · have hφ := C.mem_feet_of_side_eq hx
    obtain ⟨h1, h2, -⟩ := hab φ hφ e
    exact ⟨(hr φ hφ e).1, by linarith [(S.isCut.mem φ hφ e).1], h2⟩

/-- **There are parameters along the arcs.** -/
theorem exists_isArcs {r : AttachingMap → Bool → ℝ} (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    (hr : ∀ φ ∈ V.region.feet, ∀ e, IsUprightFoot φ e (r φ e)) :
    ∃ δ > 0, ∀ a b, S.IsNear δ a b → ∃ L, C.IsArcs r a b L := by
  obtain ⟨δ, hδ, h⟩ := C.exists_end hup hr
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  have hinj : InjOn (toCube V.height ∘ S.drawn) S.free :=
    (LeftInverse.injective (fromCube_toCube V.height_pos)).comp_injOn injOn_drawn
  have hK : ∀ e, IsClosed ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights e) := fun e =>
    isClosed_singleton.prod (isClosed_Icc.prod (by cases e <;> exact isClosed_Icc))
  choose P hP hPK using fun x => exists_third isOpen_free
    ((contDiff_toCube V.height).comp_contDiffOn contDiffOn_drawn) hinj
    (fun q hq => det_drawn_pos hq) (C.contDiff_endChart r a b x)
    (C.det3_fderiv_endChart_pos hup hr hab x) (hK x.2) (h a b hab x).1
  have hrange : ∀ x : Fin (C.count + 1) × Bool, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ endHeights x.2,
      P x (0, y, z) ∈ C.range x y := fun x y hy z hz => by
    obtain ⟨p, hp, hpe⟩ := (h a b hab x).2 y hy z hz
    have h1 := (hPK x).self_of_nhdsSet (0, y, z) ⟨rfl, hy, hz⟩
    have h2 := hinj h1.1 (C.mem_free_of_mem_between hy (C.range_subset_between hy x hp))
      (h1.2.1.trans hpe.symm)
    rwa [show P x (0, y, z) = p from congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h2]
  let c : Bool → ℝ := fun e => if e then 331 / 500 else 169 / 500
  have hc : ∀ e, c e ∈ endHeights e := fun e => by cases e <;> norm_num [c, endHeights]
  choose L hL hLP hpos using fun k => exists_grown (fun e => hP (k, e)) (z := c) (by norm_num [c])
    (fun y hy => C.lt_of_mem_range (hrange (k, false) y hy _ (hc false))
      (hrange (k, true) y hy _ (hc true)))
    fun e y hy => ((hPK (k, e)).self_of_nhdsSet (0, y, c e) ⟨rfl, hy, hc e⟩).2.2
  have heq : ∀ (x : Fin (C.count + 1) × Bool) (q : ℝ × ℝ × ℝ), q.2.2 ∈ endHeights x.2 →
      L x.1 =ᶠ[𝓝 q] P x := by
    rintro ⟨k, e⟩ q hq
    obtain ⟨η, hη, h1⟩ := hLP k
    have h2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
    cases e
    · have h3 := gt_mem_nhds (hq.2.trans_lt (lt_add_of_pos_right _ hη))
      exact (h2.continuousAt.eventually h3).mono fun q => (h1 q).1
    · have h3 := lt_mem_nhds ((sub_lt_self _ hη).trans_le hq.1)
      exact (h2.continuousAt.eventually h3).mono fun q => (h1 q).2
  have hmem : ∀ x : Fin (C.count + 1) × Bool, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ endHeights x.2,
      L x.1 (0, y, z) ∈ C.range x y := fun x y hy z hz => by
    rw [(heq x _ hz).eq_of_nhds]
    exact hrange x y hy z hz
  have hderiv : ∀ k, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      0 < fderiv ℝ (L k) (0, y, z) (0, 0, 1) := fun k y hy z hz => by
    have h1 : ∀ e, z ∈ endHeights e → 0 < fderiv ℝ (L k) (0, y, z) (0, 0, 1) := fun e he => by
      rw [(heq (k, e) _ he).fderiv_eq]
      exact ((hPK (k, e)).self_of_nhdsSet (0, y, z) ⟨rfl, hy, he⟩).2.2
    rcases le_total z (c false) with h2 | h2
    · exact h1 false ⟨hz.1, h2⟩
    rcases le_total (c true) z with h3 | h3
    · exact h1 true ⟨h3, hz.2⟩
    · exact hpos k y hy z ⟨h2, h3⟩
  refine ⟨L, hL, hderiv, fun k y hy z hz => C.mem_free_of_mem_between (k := k) hy ?_, hmem,
    fun x => ?_⟩
  · have h1 : MonotoneOn (fun z => L k (0, y, z)) (Icc 0 1) :=
      (strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun z _ => (hasDerivAt_third (hL k) y z).continuousAt.continuousWithinAt) fun z hz => by
          rw [(hasDerivAt_third (hL k) y z).deriv]
          exact hderiv k y hy z (interior_subset hz)).monotoneOn
    exact (C.ordConnected_between k y).out
      (C.range_subset_between hy (k, false) (hmem (k, false) y hy 0 (by norm_num [endHeights])))
      (C.range_subset_between hy (k, true) (hmem (k, true) y hy 1 (by norm_num [endHeights])))
      ⟨h1 ⟨le_rfl, zero_le_one⟩ hz hz.1, h1 hz ⟨zero_le_one, le_rfl⟩ hz.2⟩
  · filter_upwards [hPK x, eventually_nhdsSet_iff_forall.2 fun q hq => heq x q hq.2.2] with q h1 h2
    rw [h2]
    exact h1.2.1

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings

end
