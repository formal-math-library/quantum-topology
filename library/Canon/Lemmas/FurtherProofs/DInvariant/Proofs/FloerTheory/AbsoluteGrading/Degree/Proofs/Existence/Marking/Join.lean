import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Marking.JoinPlane
import Canon.Lemmas.FloerAnalysis.MOV.RadialIsotopy
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.IsotopicCircles

/-!
# The join circle

The circle centred on the line that goes through the gaps round exactly the first two discs of the
left sides is carried by the inverse of the drawing to an embedded circle of the surface.  Its
class is the span of these two discs.  It does not separate: the partners of the two discs lie
outside it and the basepoint is at infinity.  Against a section without turns on the circles and
with zeros drawn farther out, its drawn velocity turns once and the drawn section four times round
each of the two discs, so its turns are minus four.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.representsLoop_join`: the class.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.isPreconnected_compl_join`: it
  does not separate.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.circleTurning_join`: the turns.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_joinCircle`: all together.
  -/

noncomputable section

open Set Function Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LinePlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} [NeZero n]
  {z : S} {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β) (hn : 1 < n) {σ : S → ℂ}

/-- The centre of the join circle. -/
def joinCentre : ℝ :=
  ((L.centre (sideA 0)).re - L.wide (sideA 0) + ((L.centre (sideA ⟨1, hn⟩)).re +
    L.wide (sideA ⟨1, hn⟩))) / 2

/-- The radius of the join circle. -/
def joinRadius : ℝ :=
  ((L.centre (sideA ⟨1, hn⟩)).re + L.wide (sideA ⟨1, hn⟩) -
    ((L.centre (sideA 0)).re - L.wide (sideA 0))) / 2

omit [NeZero n] in
/-- The distance of a centre from a point of the line. -/
theorem norm_centre_sub (q : Fin (n * 2)) (x : ℝ) :
    ‖L.centre q - x‖ = |(L.centre q).re - x| := by
  rw [show L.centre q - x = (((L.centre q).re - x : ℝ) : ℂ) from
    Complex.ext (by simp) (by simp [L.centre_im]), Complex.norm_real, Real.norm_eq_abs]

/-- The first two discs are inside and the others outside. -/
theorem join_margin (q : Fin (n * 2)) :
    (q = sideA 0 ∨ q = sideA ⟨1, hn⟩) ∧
        ‖L.centre q - L.joinCentre hn‖ + L.wide q ≤ L.joinRadius hn ∨
      ¬(q = sideA 0 ∨ q = sideA ⟨1, hn⟩) ∧
        L.joinRadius hn + L.wide q ≤ ‖L.centre q - L.joinCentre hn‖ := by
  have h01 : (0 : Fin n) < ⟨1, hn⟩ := Fin.lt_def.2 (by simp)
  have hlt := L.wide_lt (L.re_sideA_lt h01)
  have hpos := L.wide_pos (sideA 0)
  have hpos' := L.wide_pos (sideA ⟨1, hn⟩)
  by_cases hq : q = sideA 0 ∨ q = sideA ⟨1, hn⟩
  · refine .inl ⟨hq, ?_⟩
    rw [L.norm_centre_sub, joinRadius, joinCentre, ← le_sub_iff_add_le, abs_le]
    rcases hq with rfl | rfl <;> constructor <;> linarith
  · refine .inr ⟨hq, ?_⟩
    have hright : (L.centre (sideA ⟨1, hn⟩)).re < (L.centre q).re := by
      obtain ⟨k, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
      · push Not at hq
        have h0 : k.val ≠ 0 := fun e => hq.1 (congrArg sideA (Fin.ext (by simpa using e)))
        have h1 : k.val ≠ 1 := fun e => hq.2 (congrArg sideA (Fin.ext e))
        exact L.re_sideA_lt (Fin.lt_def.2 (show 1 < k.val by omega))
      · exact L.re_sideA_lt_sideB _ _
    have := L.wide_lt hright
    rw [L.norm_centre_sub, joinRadius, joinCentre]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- The discs keep the margin from the join circle. -/
theorem join_margin_radius (q : Fin (n * 2)) :
    ‖L.centre q - L.joinCentre hn‖ + L.radius q + L.gap ≤ L.joinRadius hn ∨
      L.joinRadius hn + L.radius q + L.gap ≤ ‖L.centre q - L.joinCentre hn‖ := by
  rcases L.join_margin hn q with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl (by unfold wide at h; linarith)
  · exact .inr (by unfold wide at h; linarith)

theorem gap_le_joinRadius : L.gap ≤ L.joinRadius hn := by
  rcases L.join_margin hn (sideA 0) with ⟨-, h⟩ | ⟨h, -⟩
  · unfold wide at h
    linarith [norm_nonneg (L.centre (sideA 0) - L.joinCentre hn), L.radius_pos (sideA 0)]
  · exact absurd (.inl rfl) h

theorem joinRadius_pos : 0 < L.joinRadius hn := L.gap_pos.trans_le (L.gap_le_joinRadius hn)

/-- The circle is nearer than the far circle. -/
theorem join_lt_outer : |L.joinCentre hn| + L.joinRadius hn < L.outer := by
  have h0 := L.wide_add_lt_outer (sideA 0)
  have h1 := L.wide_add_lt_outer (sideA ⟨1, hn⟩)
  have e0 := abs_le.1 ((Complex.abs_re_le_norm (L.centre (sideA 0))))
  have e1 := abs_le.1 ((Complex.abs_re_le_norm (L.centre (sideA ⟨1, hn⟩))))
  have hlt := L.wide_lt (L.re_sideA_lt (show (0 : Fin n) < ⟨1, hn⟩ from Fin.lt_def.2 (by simp)))
  rw [← lt_sub_iff_add_lt, abs_lt, joinCentre, joinRadius]
  constructor <;> linarith [L.wide_pos (sideA 0), L.wide_pos (sideA ⟨1, hn⟩)]

/-- The drawn join circle. -/
def joinLoop : C(Circle, ↥L.widePlane) :=
  ⟨fun u => ⟨(L.joinCentre hn : ℂ) + L.joinRadius hn * u, fun q => by
    have h : ‖(L.joinCentre hn : ℂ) + L.joinRadius hn * u - L.joinCentre hn‖ = L.joinRadius hn := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (L.joinRadius_pos hn).le]
    set w : ℂ := (L.joinCentre hn : ℂ) + L.joinRadius hn * u
    have e₁ := norm_sub_le_norm_sub_add_norm_sub w (L.centre q) (L.joinCentre hn)
    have e₂ := norm_sub_le_norm_sub_add_norm_sub (L.centre q) w (L.joinCentre hn)
    rw [norm_sub_rev (L.centre q) w] at e₂
    rcases L.join_margin hn q with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith⟩, by fun_prop⟩

@[simp]
theorem coe_joinLoop (u : Circle) :
    (L.joinLoop hn u : ℂ) = (L.joinCentre hn : ℂ) + L.joinRadius hn * u := rfl

/-- Its points have the distance of the radius from the centre. -/
theorem norm_joinLoop_sub (u : Circle) :
    ‖(L.joinLoop hn u : ℂ) - L.joinCentre hn‖ = L.joinRadius hn := by
  rw [coe_joinLoop, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (L.joinRadius_pos hn).le]

/-- Its points are nearer than the far circle. -/
theorem norm_joinLoop_lt (u : Circle) : ‖(L.joinLoop hn u : ℂ)‖ < L.outer := by
  refine lt_of_le_of_lt ((norm_add_le _ _).trans_eq ?_) (L.join_lt_outer hn)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (L.joinRadius_pos hn).le]
  rfl

/-- **The class of the join circle** is the span of the first two left sides. -/
theorem representsLoop_join : FundamentalGroup.RepresentsLoop
    (FundamentalGroup.map L.surfaceMap L.summit (L.spanA ⟨1, hn⟩))
    (L.surfaceMap.comp (L.joinLoop hn)) := by
  refine FundamentalGroup.RepresentsLoop.map ?_ L.surfaceMap
  set R := L.joinLoop hn
  let a₁ : halfPlane L.centre L.wide 1 := ⟨R 1, by simp [halfPlane, R]⟩
  let l : Path (a₁ : ↥L.widePlane) a₁ := FundamentalGroup.circleLoop R
  have hspan := tie_circle_eq_span L.centre_im L.summit (c := L.joinCentre hn)
    (L.joinRadius_pos hn).le
    (fun θ => by
      have := (R (Circle.exp θ)).2
      simpa [R, Circle.coe_exp] using this)
    l ⟨fun t : unitInterval => 2 * π * (t : ℝ), by fun_prop⟩ ⟨by simp, by simp [Real.pi_pos.le]⟩ (by simp)
    (fun t => by simp [l, R, FundamentalGroup.circleLoop, Circle.coe_exp])
    (u := L.left (sideA 0)) (v := L.right (sideA ⟨1, hn⟩))
    (by simp [left, joinCentre, joinRadius]; ring) (by simp [right, joinCentre, joinRadius]; ring)
  show FundamentalGroup.RepresentsLoop (L.spanOf _ _) R
  rw [show L.spanOf _ _ = _ from hspan.symm, tie]
  have hc := contractibleSpace_halfPlane (P := L.centre) (r := L.wide) L.centre_im (ε := 1) (.inl rfl)
  obtain ⟨p⟩ : Nonempty (Path L.summit a₁) := ⟨PathConnectedSpace.somePath _ _⟩
  rw [← mk_eq_arc L.centre_im (.inl rfl) (p.map continuous_subtype_val) fun t => (p t).2,
    ← mk_eq_arc L.centre_im (.inl rfl) ((p.map continuous_subtype_val).symm) fun t => (p _).2]
  have h := (FundamentalGroup.representsLoop_mulEquivOfPath_iff (p.map continuous_subtype_val).symm).2
    (FundamentalGroup.representsLoop_circleClass R)
  convert h using 1
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp]
  show _ = FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk
    (p.map continuous_subtype_val).symm).symm.trans ((Path.Homotopic.Quotient.mk l).trans
      (Path.Homotopic.Quotient.mk (p.map continuous_subtype_val).symm)))
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.trans_assoc]

omit [NeZero n] [RiemannSurface S] in
/-- A point of a surface is no isolated point. -/
theorem neBot_nhdsNE (z : S) : NeBot (𝓝[≠] z) := by
  refine neBot_iff.2 fun hbot => ?_
  have ho := (chartAt ℂ z).isOpen_image_of_subset_source
    (isOpen_singleton_iff_punctured_nhds z |>.2 hbot)
    (singleton_subset_iff.2 (mem_chart_source ℂ z))
  rw [image_singleton] at ho
  exact not_isOpen_singleton _ ho

/-- **The join circle does not separate.** -/
theorem isPreconnected_compl_join :
    IsPreconnected (range fun u => (L.surfaceMap (L.joinLoop hn u) : S))ᶜ := by
  set c := L.joinCentre hn
  set ρ := L.joinRadius hn
  set g : Circle → S := fun u => (L.surfaceMap (L.joinLoop hn u) : S)
  set K := holedPlane L.centre L.radius
  have hgc : ContinuousOn L.glue K := L.toCutDrawing.continuousOn_glue L.circle_continuous
  set U : Set S := L.glue '' (K ∩ {w | ‖w - c‖ < ρ}) ∪ L.glue '' (K ∩ {w | ρ < ‖w - c‖})
  have hrim : ∀ (q : Fin (n * 2)) (w : ℂ), ‖w - L.centre q‖ = L.radius q →
      w ∈ K ∧ ∃ i, L.glue w ∈ range (a i) := fun q w hw => by
    have hK : w ∈ K := fun p => by
      rcases eq_or_ne p q with rfl | hp
      exacts [hw.ge, (L.toCutDrawing.radius_lt_of_rim hp hw).le]
    obtain ⟨i, t, ht, e⟩ := L.toCutDrawing.exists_rim_eq L.circle_continuous hw
    refine ⟨hK, i, t, ?_⟩
    rw [← e, L.toCutDrawing.glue_sideMap ht (e ▸ hw.ge)]
  have hmem : ∀ w ∈ K, ‖w - c‖ ≠ ρ → L.glue w ∈ (range g)ᶜ := fun w hw hne => by
    rintro ⟨u, hu⟩
    have hu' : (L.surfaceMap (L.joinLoop hn u) : S) = L.glue w := hu
    obtain ⟨hc, hd⟩ := L.surfaceMap_mem (L.joinLoop hn u)
    by_cases hs : ∀ q, L.radius q < ‖w - L.centre q‖
    · obtain ⟨x, hx, rfl⟩ : w ∈ L.draw '' cutDomain z a := L.image_eq ▸ hs
      rw [L.toCutDrawing.glue_draw hx] at hu'
      rw [hu'] at hd
      exact hne (hd ▸ L.norm_joinLoop_sub hn u)
    · push Not at hs
      obtain ⟨q, hq⟩ := hs
      obtain ⟨-, i, hi⟩ := hrim q w (le_antisymm hq (hw q))
      exact notMem_cutDomain_of_mem_range (hu' ▸ hi) hc
  have hsub : U ⊆ (range g)ᶜ := by
    rintro _ (⟨w, ⟨hw, hlt⟩, rfl⟩ | ⟨w, ⟨hw, hlt⟩, rfl⟩)
    exacts [hmem w hw (ne_of_lt hlt), hmem w hw (ne_of_gt hlt)]
  have hU : IsPreconnected U := by
    have hA : ∀ t, L.sideMap (sideA 0) (a 0 t) ∈ K ∩ {w | ‖w - c‖ < ρ} := fun t => by
      have hn' := L.toCutDrawing.norm_rim 0 t
      refine ⟨(hrim _ _ hn').1, ?_⟩
      have e := norm_sub_le_norm_sub_add_norm_sub (L.sideMap (sideA 0) (a 0 t))
        (L.centre (sideA 0)) c
      rcases L.join_margin hn (sideA 0) with ⟨-, h⟩ | ⟨h, -⟩
      · show _ < ρ
        unfold wide at h
        linarith [L.gap_pos]
      · exact absurd (.inl rfl) h
    obtain ⟨hB, hBn⟩ : L.sideMap (sideB 0) (a 0 1) ∈ K ∩ {w | ρ < ‖w - c‖} ∧
        L.radius (sideB 0) ≤ ‖L.sideMap (sideB 0) (a 0 1) - L.centre (sideB 0)‖ := by
      have hn' := (L.sideB_rim 0 _ (L.range_subset 0 (mem_range_self 1)).2).2 (mem_range_self 1)
      refine ⟨⟨(hrim _ _ hn').1, ?_⟩, hn'.ge⟩
      have e := norm_sub_le_norm_sub_add_norm_sub (L.centre (sideB 0))
        (L.sideMap (sideB 0) (a 0 1)) c
      rw [norm_sub_rev (L.centre (sideB 0)) (L.sideMap _ _)] at e
      rcases L.join_margin hn (sideB 0) with ⟨h, -⟩ | ⟨-, h⟩
      · rcases h with h | h <;> exact absurd h (sideA_ne_sideB _ _).symm
      · show ρ < _
        unfold wide at h
        linarith [L.gap_pos]
    refine IsPreconnected.union (a 0 1) ⟨_, hA 1, ?_⟩ ⟨_, hB, ?_⟩
      ((isPreconnected_inner L.centre_im (L.join_margin_radius hn) L.gap_pos
        (L.gap_le_joinRadius hn)).image _ (hgc.mono inter_subset_left))
      ((isPreconnected_outer L.centre_im (L.joinRadius_pos hn).le).image _
        (hgc.mono inter_subset_left))
    · exact L.toCutDrawing.glue_sideMap (L.range_subset 0 (mem_range_self 1)).1
        (L.toCutDrawing.norm_rim 0 1).ge
    · exact L.toCutDrawing.glue_sideMap (L.range_subset 0 (mem_range_self 1)).2 hBn
  refine hU.subset_closure hsub fun x hx => ?_
  by_cases hcut : x ∈ cutDomain z a
  · have hK : L.draw x ∈ K := fun q => (L.toCutDrawing.radius_lt_draw hcut q).le
    refine subset_closure ?_
    rcases lt_trichotomy ‖L.draw x - c‖ ρ with h | h | h
    · exact .inl ⟨_, ⟨hK, h⟩, L.toCutDrawing.glue_draw hcut⟩
    · set u : Circle := Circle.exp (Complex.arg (L.draw x - c))
      refine absurd ⟨u, ?_⟩ hx
      refine L.injOn (L.surfaceMap_mem _).1 hcut ((L.surfaceMap_mem _).2.trans ?_)
      rw [coe_joinLoop, Circle.coe_exp]
      show (c : ℂ) + (ρ : ℂ) * _ = _
      rw [← h, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    · exact .inr ⟨_, ⟨hK, h⟩, L.toCutDrawing.glue_draw hcut⟩
  rcases Classical.not_not.1 hcut with rfl | hxa
  · have := neBot_nhdsNE x
    refine mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] x) _)
      ?_
    have ha : ∀ᶠ y in 𝓝 x, y ∉ ⋃ i, range (a i) :=
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (L.circle_continuous i)).isClosed).isOpen_compl.eventually_mem
          fun h => L.circle_attaching.2.2.2 h
    filter_upwards [L.tendsto_draw.eventually_gt_atTop (|c| + ρ), self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds ha] with y hy hyz hya
    have hycut : y ∈ cutDomain x a := fun h => h.elim hyz hya
    refine .inr ⟨_, ⟨fun q => (L.toCutDrawing.radius_lt_draw hycut q).le, ?_⟩,
      L.toCutDrawing.glue_draw hycut⟩
    show ρ < ‖_‖
    have := norm_sub_norm_le (L.draw y) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxa
    have hn' := L.toCutDrawing.norm_rim i t
    obtain ⟨hK, -⟩ := hrim _ _ hn'
    have e : L.glue (L.sideMap (sideA i) (a i t)) = a i t :=
      L.toCutDrawing.glue_sideMap (L.range_subset i (mem_range_self t)).1 hn'.ge
    refine subset_closure ?_
    rcases lt_trichotomy ‖L.sideMap (sideA i) (a i t) - c‖ ρ with h | h | h
    · exact .inl ⟨_, ⟨hK, h⟩, e⟩
    · have := L.join_margin_radius hn (sideA i)
      have e₁ := norm_sub_le_norm_sub_add_norm_sub (L.sideMap (sideA i) (a i t))
        (L.centre (sideA i)) (c : ℂ)
      have e₂ := norm_sub_le_norm_sub_add_norm_sub (L.centre (sideA i))
        (L.sideMap (sideA i) (a i t)) (c : ℂ)
      rw [norm_sub_rev (L.centre (sideA i)) (L.sideMap _ _)] at e₂
      rcases this with h' | h' <;> linarith [L.gap_pos]
    · exact .inr ⟨_, ⟨hK, h⟩, e⟩

/-- **The join circle is smoothly embedded.** -/
theorem isSmoothEmbedding_join :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      fun u => (L.surfaceMap (L.joinLoop hn u) : S) := by
  have := SmoothEmbedding.isManifold_real S
  set c : ℂ := (L.joinCentre hn : ℂ)
  have hO := isOpen_cutDomain (z := z) L.circle_continuous
  set V : Set ℂ := {v | c + v ∈ L.draw '' cutDomain z a}
  have hV : IsOpen V := by
    have e : V = ⋂ q, {v : ℂ | L.radius q < ‖c + v - L.centre q‖} := by
      ext v
      simp [V, L.image_eq]
    rw [e]
    exact isOpen_iInter_of_finite fun q => isOpen_lt continuous_const (by fun_prop)
  have hR : ∀ u : Circle, (L.joinRadius hn : ℂ) * u ∈ V := fun u =>
    ⟨_, (L.surfaceMap_mem (L.joinLoop hn u)).1, (L.surfaceMap_mem _).2⟩
  have hG : ∀ v ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v => L.glue (c + v)) v := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := hv
    let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L.draw x
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L.glue (L.draw x) :=
      Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (L.draw_smooth.contMDiffAt (hO.mem_nhds hx))
        (A.toContinuousLinearEquivOfDetNeZero (L.preserves x hx).ne').bijective contMDiffAt_id
        (Filter.mem_of_superset (hO.mem_nhds hx) fun y hy => L.toCutDrawing.glue_draw hy)
    exact h.comp_of_eq ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt) hxv.symm
  refine isSmoothEmbedding_roundCircle (f := fun v => L.glue (c + v)) hV (L.joinRadius_pos hn)
    (fun v hv => ?_) (fun v hv => (hG v hv).contMDiffWithinAt) (fun v hv => ?_) fun v hv w hw e => ?_
  · rw [mem_sphere_zero_iff_norm] at hv
    have e : (L.joinRadius hn : ℂ) * (Circle.exp (Complex.arg v) : ℂ) = v := by
      rw [Circle.coe_exp, ← hv, Complex.norm_mul_exp_arg_mul_I]
    exact e ▸ hR _
  · obtain ⟨x, hx, hxv⟩ := id hv
    have hcomp : L.draw ∘ (fun v => L.glue (c + v)) =ᶠ[𝓝 v] fun v => c + v := by
      filter_upwards [hV.mem_nhds hv] with w ⟨y, hy, hyw⟩
      show L.draw (L.glue (c + w)) = c + w
      rw [← hyw, L.toCutDrawing.glue_draw hy]
    have hx' : L.glue (c + v) = x := by rw [← hxv, L.toCutDrawing.glue_draw hx]
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L.draw (L.glue (c + v)) :=
      hx'.symm ▸ (L.draw_smooth.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
    have e := (mfderiv_comp v hd ((hG v hv).mdifferentiableAt (by simp))).symm.trans
      hcomp.mfderiv_eq
    intro p q hpq
    have h := congrArg (fun T => T p = T q) e
    have hT : fderiv ℝ (fun v => c + v) v = ContinuousLinearMap.id ℝ ℂ :=
      ((hasFDerivAt_id v).const_add c).fderiv
    simp only [mfderiv_eq_fderiv, hT, ContinuousLinearMap.coe_comp, Function.comp_apply] at h
    exact h.mp (by rw [hpq])
  · rw [mem_sphere_zero_iff_norm] at hv hw
    obtain ⟨x, hx, hxv⟩ : c + v ∈ L.draw '' cutDomain z a := by
      have := hR (Circle.exp (Complex.arg v))
      rwa [Circle.coe_exp, ← hv, Complex.norm_mul_exp_arg_mul_I] at this
    obtain ⟨y, hy, hyw⟩ : c + w ∈ L.draw '' cutDomain z a := by
      have := hR (Circle.exp (Complex.arg w))
      rwa [Circle.coe_exp, ← hw, Complex.norm_mul_exp_arg_mul_I] at this
    simp only [← hxv, ← hyw, L.toCutDrawing.glue_draw hx, L.toCutDrawing.glue_draw hy] at e
    exact add_left_cancel (hxv.symm.trans (e ▸ hyw))

/-- The turns of a round loop round a point off it. -/
theorem loopTurns_round_sub {c P : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ‖P - c‖ < ρ) :
    loopTurns (fun u : Circle => c + (ρ : ℂ) * u - P) = 1 := by
  have e := loopTurns_eq_of_homotopy
    (H := fun p : ℝ × Circle => (ρ : ℂ) * p.2 + (p.1 : ℂ) * (c - P)) (by fun_prop) fun s hs u e => by
      have hn : ρ = ‖(s : ℂ) * (c - P)‖ := by
        rw [← norm_neg ((s : ℂ) * (c - P)), ← eq_neg_of_add_eq_zero_left e, norm_mul,
          Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, norm_sub_rev] at hn
      nlinarith [hs.2, norm_nonneg (P - c)]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul] at e
  rw [← loopTurns_round hρ, e]
  exact congrArg loopTurns (funext fun u => by ring)

/-- **The turns of the join circle.** -/
theorem circleTurning_join
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ x, σ x = 0 → x ∈ cutDomain z a ∧ L.outer < ‖L.draw x‖)
    (hA : ∀ i, circleTurning σ (a i) = 0)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun θ : ℝ => (L.surfaceMap (L.joinLoop hn (Circle.exp θ)) : S))
    (hv : ∀ u, velocity (fun u => (L.surfaceMap (L.joinLoop hn u) : S)) u ≠ 0) :
    circleTurning σ (fun u => (L.surfaceMap (L.joinLoop hn u) : S)) = -4 := by
  have hfar : L.far ≤ L.outer := by unfold outer; linarith
  let C : CutDrawing z D a σ stem β :=
    { L.toCutDrawing with
      far_of_zero := fun x _ h => hfar.trans_lt (hzero x h).2 }
  have ha1 : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a i (Circle.exp θ) := fun i =>
    ((L.circle_attaching.1 i).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  obtain ⟨f, hf⟩ := C.exists_im_increment_drawnFun_of_le ha1
    (fun i => velocity_ne_zero_of_isSmoothEmbedding (L.circle_attaching.1 i)) hσ
    (fun i t h => notMem_cutDomain_of_mem_range (mem_range_self t) (hzero _ h).1) hA
    (Nat.pos_of_ne_zero (NeZero.ne n)) (M := L.outer) hfar fun x _ h => (hzero x h).2
  set c : ℂ := (L.joinCentre hn : ℂ)
  set ρ := L.joinRadius hn
  have hρ : 0 < ρ := L.joinRadius_pos hn
  set g : Circle → S := fun u => (L.surfaceMap (L.joinLoop hn u) : S)
  set γ : ℝ → S := fun θ => g (Circle.exp θ)
  set W : ℝ → ℂ := fun θ => c + (ρ : ℂ) * (Circle.exp θ : ℂ)
  have hmem : ∀ θ, γ θ ∈ cutDomain z a := fun θ => (L.surfaceMap_mem _).1
  have hdraw : L.draw ∘ γ = W := funext fun θ => (L.surfaceMap_mem _).2
  have hout := L.norm_joinLoop_lt hn
  have hσ0 : ∀ u, σ (g u) ≠ 0 := fun u h => by
    have := (hzero _ h).2
    rw [(L.surfaceMap_mem _).2] at this
    linarith [hout u]
  have hpv : ∀ θ, pathVelocity γ θ = velocity g (Circle.exp θ) := pathVelocity_circle hc
  have hv' : ∀ θ, pathVelocity γ θ ≠ 0 := fun θ => hpv θ ▸ hv _
  have e2 := increment_pathRatio_drawn (a := 0) (b := 2 * π)
    (isOpen_cutDomain L.circle_continuous) L.smooth L.preserves hσ hc (fun θ _ => hmem θ)
    (fun θ _ => hv' θ) fun θ _ => hσ0 _
  have hper : Function.Periodic W (2 * π) := fun θ => by
    simp only [W, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hder : ∀ θ : ℝ, HasDerivAt W ((ρ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I)) θ :=
    fun θ => by
      simp only [W, Circle.coe_exp]
      simpa using
        ((((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp.const_mul (ρ : ℂ)).const_add c)
  have hD : increment (deriv W) 0 (2 * π) = 2 * π * Complex.I := by
    rw [increment_eq (L := fun θ : ℝ => Complex.log (ρ * Complex.I) + θ * Complex.I) (by fun_prop)
      fun θ _ => by
        rw [(hder θ).deriv, Complex.exp_add,
          Complex.exp_log (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') Complex.I_ne_zero)]
        ring]
    push_cast
    ring
  have htw : drawnTwist L.draw γ (2 * π) = drawnTwist L.draw γ 0 := by
    simp only [drawnTwist, hdraw, hpv, (hder _).deriv]
    simp only [γ, Circle.exp_two_pi, Circle.exp_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    simp
  rw [htw, sub_self, mul_zero, sub_zero, hdraw, hD,
    increment_congr (f := pathRatio σ γ) (g := fun θ => velocityRatio σ g (Circle.exp θ))
      fun θ _ => by rw [pathRatio, hpv θ]; rfl,
    increment_congr (f := drawnSection L.draw σ ∘ γ) (g := fun θ => C.drawnFun (W θ))
      fun θ _ => by
        show _ = C.drawnFun (W θ)
        rw [← congrFun hdraw θ]
        exact (C.drawnFun_draw (hmem θ)).symm] at e2
  have e1 := loopTurns_mul_two_pi (continuous_velocityRatio hσ hc hσ0)
    (velocityRatio_ne_zero hv hσ0) 0
  rw [zero_add] at e1
  rw [← e1] at e2
  have e3 := congrArg Complex.im e2
  rw [Complex.sub_im, hf 0 (2 * π) W (by fun_prop) fun θ _ => ⟨fun q => le_trans
      (by unfold wide; linarith [L.gap_pos] : L.radius q ≤ L.wide q)
      ((L.joinLoop hn (Circle.exp θ)).2 q), (hout _).le⟩,
    show W (2 * π) = W 0 by rw [← hper 0, zero_add], sub_self, zero_add] at e3
  have hne : ∀ q u, (L.joinLoop hn u : ℂ) - L.centre q ≠ 0 := fun q u e => by
    have := (L.joinLoop hn u).2 q
    rw [e, norm_zero] at this
    linarith [L.wide_pos q]
  have hq : ∀ q, (increment (fun θ => W θ - L.centre q) 0 (2 * π)).im =
      if q = sideA 0 ∨ q = sideA ⟨1, hn⟩ then 2 * π else 0 := fun q => by
    have e := loopTurns_mul_two_pi (f := fun u => (L.joinLoop hn u : ℂ) - L.centre q)
      (by fun_prop) (hne q) 0
    rw [zero_add] at e
    rcases L.join_margin hn q with ⟨hq, h⟩ | ⟨hq, h⟩
    · rw [if_pos hq, show (increment (fun θ => W θ - L.centre q) 0 (2 * π)) = _ from e.symm,
        show loopTurns (fun u => (L.joinLoop hn u : ℂ) - L.centre q) = 1 from
          loopTurns_round_sub hρ (by linarith [L.wide_pos q])]
      simp
    · rw [if_neg hq, show (increment (fun θ => W θ - L.centre q) 0 (2 * π)) = _ from e.symm,
        show loopTurns (fun u => (L.joinLoop hn u : ℂ) - L.centre q) = 0 from
          loopTurns_sub_eq_zero (by fun_prop) (fun u => (L.norm_joinLoop_sub hn u).le)
            (by rw [norm_sub_rev]; linarith [L.wide_pos q])]
      simp
  have h01 : sideA (0 : Fin n) ≠ sideA ⟨1, hn⟩ := fun e =>
    (L.re_sideA_lt (show (0 : Fin n) < ⟨1, hn⟩ from Fin.lt_def.2 (by simp))).ne (by rw [e])
  have hsum : ∑ q, (increment (fun θ => W θ - C.centre q) 0 (2 * π)).im = 4 * π := by
    show ∑ q, (increment (fun θ => W θ - L.centre q) 0 (2 * π)).im = _
    simp only [hq]
    rw [Finset.sum_eq_add (sideA 0) (sideA ⟨1, hn⟩) h01 (fun q _ hq' => if_neg (by tauto))
      (by simp) (by simp), if_pos (.inl rfl), if_pos (.inr rfl)]
    ring
  rw [hsum] at e3
  simp at e3
  refine Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
  show (loopTurns (velocityRatio σ g) : ℝ) * (2 * π) = _
  push_cast
  linarith

/-- **The join circle**: an embedded circle nearer than the far circle that does not separate, of
the class of the span of the first two left sides, with the turns minus four. -/
theorem exists_joinCircle
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ x, σ x = 0 → x ∈ cutDomain z a ∧ L.outer < ‖L.draw x‖)
    (hA : ∀ i, circleTurning σ (a i) = 0) :
    ∃ c : C(Circle, ↥({z}ᶜ : Set S)),
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => (c u : S)) ∧
      (∀ u, (c u : S) ∈ cutDomain z a ∧ ‖L.draw (c u)‖ < L.outer) ∧
      IsPreconnected (range fun u => (c u : S))ᶜ ∧
      FundamentalGroup.RepresentsLoop
        (FundamentalGroup.map L.surfaceMap L.summit (L.spanA ⟨1, hn⟩)) c ∧
      circleTurning σ (fun u => (c u : S)) = -4 := by
  have h := L.isSmoothEmbedding_join hn
  refine ⟨L.surfaceMap.comp (L.joinLoop hn), h, fun u => ?_, L.isPreconnected_compl_join hn,
    L.representsLoop_join hn, L.circleTurning_join hn hσ hzero hA
      ((h.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (velocity_ne_zero_of_isSmoothEmbedding h)⟩
  obtain ⟨hm, he⟩ := L.surfaceMap_mem (L.joinLoop hn u)
  exact ⟨hm, by simpa only [ContinuousMap.comp_apply, he] using L.norm_joinLoop_lt hn u⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
