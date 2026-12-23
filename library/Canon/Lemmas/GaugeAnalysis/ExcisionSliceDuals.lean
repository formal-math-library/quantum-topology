/-
The classes of the hypersurfaces of a standard cobordism reach the classes of both ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SliceClasses
import Canon.Lemmas.GaugeAnalysis.ExcisionTorusDuals

/-!
# The classes of the hypersurfaces restrict onto the groups of the ends

For each push-off at height `1` the standard cobordism has a map to the circle that is one on its
hypersurface alone: the angle of a collar of the push-off on the first piece and constant near the
core of the neck.  Its winding is dual to the hypersurfaces, and at either end it restricts to the
dual of the torus that the push-off accompanies.  As these duals generate the groups of the ends,
the classes of the hypersurfaces restrict onto both groups, as cobordism data ask.

## Main results

* `GaugeAnalysis.Excision.exists_sliceClass_left`: onto the group of the tori at the early end.
* `GaugeAnalysis.Excision.exists_sliceClass_right`: onto the group of the new tori at the late end.
-/

open scoped Topology
open Set Topology Filter
open FarTopology.Excision FarTopology.Excision.TorusModel FarTopology.Excision.CircleModel

noncomputable section

namespace GaugeAnalysis.Excision

variable {Y : Type} [TopologicalSpace Y]

/-- Maps to the circle that differ by a real function have one winding class. -/
theorem windingClass_eq_of_lift (f g : C(Y, Circle)) (F : C(Y, ℝ))
    (h : ∀ y, f y = Circle.exp (F y) * g y) : windingClass f = windingClass g :=
  Subtype.ext (funext fun x => funext fun γ => by
    show (winding (γ.map f.continuous) : ZMod 2) = winding (γ.map g.continuous)
    obtain ⟨a, b, Γ, hΓ, e⟩ := hasWinding_winding (γ.map g.continuous)
    refine congrArg Int.cast (winding_eq ⟨F x + a, F x + b,
      ⟨⟨fun t => F (γ t) + Γ t, by fun_prop⟩, by simp, by simp⟩, fun t => ?_, by linarith⟩)
    show Circle.exp (F (γ t) + Γ t) = f (γ t)
    rw [Circle.exp_add, hΓ t, h]
    rfl)

/-- The winding of a map that is one on a set alone is dual to that set. -/
theorem windingClass_mem_dualClasses (f : C(Y, Circle)) {A : Set Y} (h : ∀ y, f y = 1 → y ∈ A) :
    windingClass f ∈ dualClasses A := by
  intro x γ hγ
  show (winding (γ.map f.continuous) : ZMod 2) = 0
  rw [winding_eq_zero _ (a := 0), Int.cast_zero]
  rintro ⟨t, ht⟩
  exact hγ ⟨t, rfl⟩ (h _ (ht.trans Circle.exp_zero))

/-- A half turn is not one. -/
theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 :=
  exp_ne_one (abs_pos.2 Real.pi_ne_zero)
    ((abs_of_pos Real.pi_pos).le.trans_lt (by linarith [Real.pi_pos]))

/-- The collar of the push-off at height `1`: the heights from `3/4` to `5/4`. -/
def pushed (c : TorusLine → Y) : TorusLine → Y := fun q => c (q.1, q.2 / 4 + 1)

/-- It is an open embedding. -/
theorem isOpenEmbedding_pushed {c : TorusLine → Y} (hc : IsOpenEmbedding c) :
    IsOpenEmbedding (pushed c) := by
  have h : IsHomeomorph fun q : TorusLine => (q.1, q.2 / 4 + 1) :=
    isHomeomorph_iff_exists_homeomorph.2
      ⟨(Homeomorph.refl _).prodCongr
        (affineHomeomorph (4⁻¹ : ℝ) 1 (by norm_num)), funext fun q => by
          simp [affineHomeomorph, div_eq_inv_mul, Prod.map]⟩
  exact hc.comp h.isOpenEmbedding

section Angle

variable [T2Space Y] {c : TorusLine → Y} (hc : IsOpenEmbedding c)

/-- The angle of the push-off. -/
def pushedAngle : C(Y, Circle) := collarAngle (isOpenEmbedding_pushed hc)

/-- The angle of the push-off on the collar. -/
theorem pushedAngle_apply (p : Circle × Circle) (s : ℝ) :
    pushedAngle hc (c (p, s)) = Circle.exp (clampedHeight (p, 4 * (s - 1))) := by
  conv_lhs => rw [show c (p, s) = pushed c (p, 4 * (s - 1)) by
    show c (p, s) = c (p, 4 * (s - 1) / 4 + 1); congr 2; ring]
  exact collarAngle_apply _ _

/-- The angle of the push-off off the collar is a half turn. -/
theorem pushedAngle_apply' {y : Y} (hy : y ∉ range c) : pushedAngle hc y = Circle.exp Real.pi :=
  collarAngle_apply' _ fun ⟨_, hq⟩ => hy ⟨_, hq⟩

/-- Up to the height `3/4` it is a half turn. -/
theorem pushedAngle_of_le (p : Circle × Circle) {s : ℝ} (hs : s ≤ 3 / 4) :
    pushedAngle hc (c (p, s)) = Circle.exp Real.pi := by
  rw [pushedAngle_apply]
  refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
  simp only [clampedHeight]
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  push_cast
  ring

/-- It is one on the push-off alone. -/
theorem eq_push_of_pushedAngle_eq_one {y : Y} (h : pushedAngle hc y = 1) :
    ∃ p, y = c (p, 1) := by
  by_contra hne
  refine collarAngle_ne_one (isOpenEmbedding_pushed hc) (y := y) ?_ h
  rintro ⟨p, rfl⟩
  exact hne ⟨p, by simp [pushed]⟩

/-- Its winding is the dual of the collared torus. -/
theorem windingClass_pushedAngle : windingClass (pushedAngle hc) = collarDual hc := by
  have hh : IsHomeomorph fun q : TorusLine => (q.1, 2 * q.2) :=
    isHomeomorph_iff_exists_homeomorph.2
      ⟨(Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero),
        funext fun q => by simp [Prod.map]⟩
  set c₂ : TorusLine → Y := fun q => c (q.1, 2 * q.2) with hc₂
  have hemb : IsOpenEmbedding c₂ := hc.comp hh.isOpenEmbedding
  set d : TorusLine → ℝ := fun q =>
    clampedHeight (q.1, 4 * (2 * q.2 - 1)) - clampedHeight (q.1, 2 * q.2) with hd
  have hdc : Continuous d :=
    (continuous_clampedHeight.comp (by fun_prop)).sub (continuous_clampedHeight.comp (by fun_prop))
  have hfar : ∀ q : TorusLine, 1 < |q.2| → d q = 0 := fun q hq => by
    simp only [hd, clampedHeight]
    rcases lt_abs.1 hq with h1 | h1
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), sub_self]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith), sub_self]
  refine windingClass_eq_of_lift _ _ ⟨Function.extend c₂ d 0,
    continuous_extend hemb hdc _ fun y hy => ?_⟩ fun y => ?_
  · filter_upwards [(isClosed_band hemb.continuous).isOpen_compl.mem_nhds hy] with y' hy'
    by_cases h : y' ∈ range c₂
    · obtain ⟨q, rfl⟩ := h
      rw [hemb.injective.extend_apply]
      exact hfar q (not_le.1 fun hq => hy' ⟨q, hq, rfl⟩)
    · exact Function.extend_apply' _ _ _ h
  · show pushedAngle hc y = Circle.exp (Function.extend c₂ d 0 y) * collarAngle hc y
    by_cases hy : y ∈ range c
    · obtain ⟨⟨p, s⟩, rfl⟩ := hy
      have e : c (p, s) = c₂ (p, s / 2) := by
        show c (p, s) = c (p, 2 * (s / 2)); congr 2; ring
      rw [pushedAngle_apply, collarAngle_apply, e, hemb.injective.extend_apply, ← Circle.exp_add]
      simp only [hd]
      rw [show 2 * (s / 2) = s by ring, sub_add_cancel]
    · rw [pushedAngle_apply' hc hy, collarAngle_apply' hc hy,
        Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hy ⟨_, hq⟩]
      simp

end Angle

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

open Classical in
/-- The map of the cobordism to the circle for the push-off at height `1` of the torus `k`. -/
def sliceAngleFun (k : Fin 2) (w : S.W) : Circle :=
  if h : w ∈ S.body '' (univ ×ˢ D.toriᶜ) then
    pushedAngle (D.isCollarPair.1 k).1 h.choose.2
  else Circle.exp Real.pi

/-- On the first piece it is the angle of the push-off. -/
theorem sliceAngleFun_body (k : Fin 2) (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) :
    sliceAngleFun S k (S.body (t, y)) = pushedAngle (D.isCollarPair.1 k).1 y := by
  have hm : S.body (t, y) ∈ S.body '' (univ ×ˢ D.toriᶜ) := ⟨(t, y), ⟨trivial, hy⟩, rfl⟩
  rw [sliceAngleFun, dif_pos hm]
  have e := S.injOn_body hm.choose_spec.1 (⟨trivial, hy⟩ : (t, y) ∈ univ ×ˢ D.toriᶜ)
    hm.choose_spec.2
  rw [e]

/-- Over the rays of the neck it is a half turn. -/
theorem sliceAngleFun_ray (k : Fin 2) (θ : Circle × Circle) {z : ℂ} (h : (z ^ 2).im = 0) :
    sliceAngleFun S k (S.neck (θ, z)) = Circle.exp Real.pi :=
  dif_neg (S.neck_notMem θ z h)

/-- On the neck off the rays it is the angle at the height `Im z²`. -/
theorem sliceAngleFun_neck (k : Fin 2) (θ : Circle × Circle) {z : ℂ} (h : (z ^ 2).im ≠ 0) :
    sliceAngleFun S k (S.neck (θ, z)) = pushedAngle (D.isCollarPair.1 k).1
      (D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)) := by
  rw [S.neck_eq θ z h, sliceAngleFun_body S k _ (D.isCollarPair.notMem_coreTori _ θ h)]

/-- The angle of the push-off of one torus up to the height `3/4` of either collar. -/
theorem pushedAngle_collar_of_le (k j : Fin 2) (θ : Circle × Circle) {s : ℝ} (hs : s ≤ 3 / 4) :
    pushedAngle (D.isCollarPair.1 k).1 (D.collar j (θ, s)) = Circle.exp Real.pi := by
  rcases eq_or_ne j k with rfl | hjk
  · exact pushedAngle_of_le _ θ hs
  · refine pushedAngle_apply' _ fun ⟨q, hq⟩ => ?_
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨q, hq⟩
    · exact disjoint_left.1 D.isCollarPair.2 ⟨q, hq⟩ ⟨_, rfl⟩
    · exact hjk rfl

/-- It is continuous. -/
theorem continuous_sliceAngleFun (k : Fin 2) : Continuous (sliceAngleFun S k) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases (S.cover ▸ mem_univ w : w ∈ S.body '' (univ ×ˢ D.toriᶜ) ∪ range S.neck) with
    ⟨⟨t, y⟩, hp, rfl⟩ | ⟨⟨θ, z⟩, rfl⟩
  · rw [ContinuousAt, ← S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.map_nhds_eq hp,
      tendsto_map'_iff, sliceAngleFun_body S k t hp.2]
    refine (((pushedAngle _).continuous.comp continuous_snd).tendsto (t, y)).congr' ?_
    filter_upwards [(isOpen_univ.prod (isClosed_tori D).isOpen_compl).mem_nhds hp] with q hq
    exact (sliceAngleFun_body S k q.1 hq.2).symm
  · rw [ContinuousAt, ← S.isLocalDiffeomorph_neck.isLocalHomeomorph.map_nhds_eq (θ, z),
      tendsto_map'_iff]
    change ContinuousAt (fun q => sliceAngleFun S k (S.neck q)) (θ, z)
    by_cases hz : (z ^ 2).im < 3 / 4
    · refine ContinuousAt.congr (f := fun _ => Circle.exp Real.pi) continuousAt_const ?_
      filter_upwards [(isOpen_lt (Complex.continuous_im.comp (continuous_snd.pow 2))
        continuous_const).mem_nhds (show ((θ, z).2 ^ 2).im < 3 / 4 from hz)] with q hq
      by_cases h : (q.2 ^ 2).im = 0
      · exact (sliceAngleFun_ray S k q.1 h).symm
      · exact ((sliceAngleFun_neck S k q.1 h).trans (pushedAngle_collar_of_le k _ _ hq.le)).symm
    · have him : (z ^ 2).im ≠ 0 := fun h => hz (by rw [h]; norm_num)
      have hzi : z.im ≠ 0 := fun h => him (by rw [sq, Complex.mul_im, h]; ring)
      have hopen : IsOpen {q : (Circle × Circle) × ℂ |
          (q.2 ^ 2).im ≠ 0 ∧ ((0 < q.2.im) ↔ (0 < z.im)) ∧ q.2.im ≠ 0} := by
        refine (isOpen_ne_fun (Complex.continuous_im.comp (continuous_snd.pow 2))
          continuous_const).inter ?_
        rcases hzi.lt_or_gt with hs | hs
        · refine (Eq.subst (motive := IsOpen) (Set.ext fun q => ?_) (isOpen_lt
            (Complex.continuous_im.comp continuous_snd) (continuous_const (y := (0 : ℝ)))))
          simp only [mem_ofPred_eq, Function.comp_apply]
          exact ⟨fun h => ⟨iff_of_false h.not_gt hs.not_gt, h.ne⟩,
            fun h => lt_of_le_of_ne (le_of_not_gt fun h' => hs.not_gt (h.1.1 h')) h.2⟩
        · refine (Eq.subst (motive := IsOpen) (Set.ext fun q => ?_) (isOpen_lt
            (continuous_const (y := (0 : ℝ))) (Complex.continuous_im.comp continuous_snd)))
          simp only [mem_ofPred_eq, Function.comp_apply]
          exact ⟨fun h => ⟨iff_of_true h hs, h.ne'⟩, fun h => h.1.2 hs⟩
      refine ContinuousAt.congr (f := fun q => pushedAngle (D.isCollarPair.1 k).1
        (D.collar (if 0 < z.im then 0 else 1) (q.1, (q.2 ^ 2).im))) ?_ ?_
      · exact ((pushedAngle _).continuous.comp ((D.isCollarPair.1 _).1.continuous.comp
          (by fun_prop))).continuousAt
      · filter_upwards [hopen.mem_nhds ⟨him, Iff.rfl, hzi⟩] with q hq
        simp only [← hq.2.1]
        exact (sliceAngleFun_neck S k q.1 hq.1).symm

/-- The map of the cobordism to the circle for the push-off at height `1` of the torus `k`. -/
def sliceAngle (k : Fin 2) : C(S.W, Circle) := ⟨_, continuous_sliceAngleFun S k⟩

/-- Its winding is dual to the hypersurfaces. -/
theorem windingClass_sliceAngle_mem (k : Fin 2) :
    windingClass (sliceAngle S k) ∈ dualClasses S.slices := by
  refine windingClass_mem_dualClasses _ fun w hw => ?_
  change sliceAngleFun S k w = 1 at hw
  by_cases h : w ∈ S.body '' (univ ×ˢ D.toriᶜ)
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ := h
    rw [sliceAngleFun_body S k t hp.2] at hw
    obtain ⟨p, rfl⟩ := eq_push_of_pushedAngle_eq_one _ hw
    exact mem_iUnion.2 ⟨k, (t, D.collar k (p, 1)),
      ⟨trivial, (p, 1), ⟨trivial, Or.inr rfl⟩, rfl⟩, rfl⟩
  · exact absurd ((dif_neg h).symm.trans hw) exp_pi_ne_one

/-- A map that agrees along `f` with a map of the source restricts to its winding class. -/
theorem isRestriction_windingClass {W : Type} [TopologicalSpace W] (e : Y → W)
    (F : C(W, Circle)) (g : C(Y, Circle)) (h : ∀ y, F (e y) = g y) :
    CobordismData.IsRestriction e (windingClass F) (windingClass g) := by
  intro x γ δ hδ
  show (winding (δ.map F.continuous) : ZMod 2) = winding (γ.map g.continuous)
  exact congrArg Int.cast (winding_congr _ _ fun u => by
    show F (δ u) = g (γ u)
    rw [hδ, h])

/-- The elements that classes in a group restrict to contain what their members generate. -/
theorem exists_restriction_of_mem_closure {W : Type} [TopologicalSpace W] (e : Y → W)
    {φ : AddSubgroup (signClasses W)} {A : Set (signClasses Y)}
    (hA : ∀ s₀ ∈ A, ∃ s ∈ φ, CobordismData.IsRestriction e s s₀) {s₀ : signClasses Y}
    (h : s₀ ∈ AddSubgroup.closure A) : ∃ s ∈ φ, CobordismData.IsRestriction e s s₀ := by
  induction h using AddSubgroup.closure_induction with
  | mem s hs => exact hA s hs
  | zero => exact ⟨0, φ.zero_mem, fun _ _ _ _ => rfl⟩
  | add s u _ _ hs hu =>
    obtain ⟨s', hs', hs''⟩ := hs
    obtain ⟨u', hu', hu''⟩ := hu
    exact ⟨s' + u', φ.add_mem hs' hu', fun x γ δ hδ => by
      show s'.1 _ δ + u'.1 _ δ = s.1 x γ + u.1 x γ
      rw [hs'' x γ δ hδ, hu'' x γ δ hδ]⟩
  | neg s _ hs =>
    obtain ⟨s', hs', hs''⟩ := hs
    exact ⟨-s', φ.neg_mem hs', fun x γ δ hδ => by
      show -s'.1 _ δ = -s.1 x γ
      rw [hs'' x γ δ hδ]⟩

/-- **The classes of the hypersurfaces restrict at the early end onto the group of the tori**, at
every time. -/
theorem exists_sliceClass_left (t : ℝ) {s₀ : signClasses X.Y}
    (hs₀ : s₀ ∈ dualClasses D.tori) :
    ∃ s ∈ dualClasses S.slices, CobordismData.IsRestriction (fun y => S.left (t, y)) s s₀ := by
  rw [dualClasses_torusExcision_eq_closure] at hs₀
  refine exists_restriction_of_mem_closure _ ?_ hs₀
  rintro _ ⟨k, rfl⟩
  refine ⟨_, windingClass_sliceAngle_mem S k, ?_⟩
  show CobordismData.IsRestriction _ _ (collarDual (D.isCollarPair.1 k).1)
  rw [← windingClass_pushedAngle]
  refine isRestriction_windingClass _ _ _ fun y => ?_
  show sliceAngleFun S k (S.left (t, y)) = _
  by_cases hy : y ∈ D.tori
  · obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hy
    rw [left_of_core, sliceAngleFun_ray S k θ,
      pushedAngle_collar_of_le k j θ (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    split_ifs <;> simp [sq, Complex.mul_im]
  · rw [left_of_off S t hy, sliceAngleFun_body S k t hy]

/-- **The classes of the hypersurfaces restrict at the late end onto the group of the new
tori**, at every time. -/
theorem exists_sliceClass_right (t : ℝ) {s₀ : signClasses X'.Y}
    (hs₀ : s₀ ∈ dualClasses D.symm.tori) :
    ∃ s ∈ dualClasses S.slices, CobordismData.IsRestriction (fun y => S.right (t, y)) s s₀ := by
  rw [dualClasses_torusExcision_eq_closure] at hs₀
  refine exists_restriction_of_mem_closure _ ?_ hs₀
  rintro _ ⟨k, rfl⟩
  refine ⟨_, windingClass_sliceAngle_mem S k.rev, ?_⟩
  show CobordismData.IsRestriction _ _ (collarDual (D.symm.isCollarPair.1 k).1)
  rw [← windingClass_pushedAngle]
  refine isRestriction_windingClass _ _ _ fun y => ?_
  show sliceAngleFun S k.rev (S.right (t, y)) = _
  by_cases hy : y ∈ D.symm.tori
  · obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hy
    change sliceAngleFun S k.rev (S.right (t, D.collar' j (θ, 0))) = _
    rw [right_of_core, sliceAngleFun_ray S k.rev θ]
    · exact (pushedAngle_collar_of_le (D := D.symm) k j θ (by norm_num : (0 : ℝ) ≤ 3 / 4)).symm
    · split_ifs <;> simp [sq, Complex.mul_im]
  · rw [right_of_off S t hy, sliceAngleFun_body S k.rev t (D.mapsTo_uncut hy)]
    have hback : ∀ j θ s, y = D.collar' j (θ, s) →
        D.uncut y = D.collar (if 0 < s then j.rev else j) (θ, s) := by
      rintro j θ s rfl
      have hs : s ≠ 0 := fun h => hy (mem_iUnion.2 ⟨j, θ, by rw [h]; rfl⟩)
      rcases hs.lt_or_gt with hneg | hpos
      · rw [if_neg hneg.not_gt]; exact D.symm.cut_neg j θ s hneg
      · rw [if_pos hpos]; exact D.symm.cut_pos j θ s hpos
    by_cases hk : y ∈ range (D.collar' k)
    · obtain ⟨⟨θ, s⟩, rfl⟩ := hk
      rw [hback k θ s rfl]
      show _ = pushedAngle _ (D.symm.collar k (θ, s))
      split_ifs with hpos
      · rw [pushedAngle_apply, pushedAngle_apply]
      · rw [pushedAngle_collar_of_le k.rev k θ (by linarith [not_lt.1 hpos]),
          pushedAngle_of_le _ θ (by linarith [not_lt.1 hpos])]
    · refine Eq.trans ?_ (pushedAngle_apply' _ hk).symm
      by_cases hr : D.uncut y ∈ range (D.collar k.rev)
      · obtain ⟨⟨θ, s⟩, hs⟩ := hr
        rw [← hs]
        have hy' : y = D.cut (D.collar k.rev (θ, s)) := by rw [hs, D.cut_uncut y hy]
        rcases le_or_gt s 0 with hle | hpos
        · exact pushedAngle_of_le _ θ (by linarith)
        · exact absurd ⟨(θ, s), by rw [hy', D.cut_pos _ _ _ hpos, Fin.rev_rev]⟩ hk
      · exact pushedAngle_apply' _ hr

end GaugeAnalysis.Excision

end
