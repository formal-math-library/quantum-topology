/-
Columns that change between the colours of pairs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Anchored
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Columns

/-!
# Columns that change between the colours of pairs

Columns coloured by pairs of an object and a retract of it are recoloured when their coupons are
extended.  When the coupons are only cut, the ribbons with two colours may end at the boundary.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsColumns.isRecoloured`: columns with extended coupons.
* `FurtherTheorems.GeneralisedOrbifolds.IsColumns.isRecolouredUpTo_inEnd`,
  `FurtherTheorems.GeneralisedOrbifolds.IsColumns.isRecolouredUpTo_outEnd`: columns with cut coupons.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB RibbonGraphB Set Manifold Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : BordismB.ExtendedSurface} {ι : Type} {m : ι → MarkedPoint PUnit.{1} E.surface}
  {c c' : ι → RetractPair C}
  {e : ∀ i, RibbonDiagramB.signedObj (c i, (m i).positive) ⟶
    RibbonDiagramB.signedObj (c' i, (m i).positive)}
  {F : BordismFigure (RetractPair C) (cylinder E.surface).carrier} {a b : ℝ}

section

variable (h : IsColumns m e F a b)

include h

theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsColumns.below_mem {i : ι}
    (hi : ¬ IsIso (c i).retract.i) {v : ℝ} (hv : v ∈ Ioc 0 a) :
    CGP.cylinderPoint E.surface v (m i).pt ∈ differing F := by
  refine ⟨_, h.ribbons.ge (Or.inl (mem_ribbonsOver_iff.2
    ⟨_, ⟨i, rfl⟩, v, hv, 1, one_pos, 1, one_pos, 0, rfl⟩)), rfl, hi⟩

theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsColumns.above_mem {i : ι}
    (hi : ¬ IsIso (c' i).retract.i) {v : ℝ} (hv : v ∈ Ico b 1) :
    CGP.cylinderPoint E.surface v (m i).pt ∈ differing F := by
  refine ⟨_, h.ribbons.ge (Or.inr (mem_ribbonsOver_iff.2
    ⟨_, ⟨i, rfl⟩, v, hv, 1, one_pos, 1, one_pos, 0, rfl⟩)), rfl, hi⟩

theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsColumns.mem_differing
    {x : (cylinder E.surface).carrier} (hx : x ∈ differing F) :
    (∃ i, ¬ IsIso (c i).retract.i ∧ ∃ v ∈ Ioc 0 a, CGP.cylinderPoint E.surface v (m i).pt = x) ∨
      ∃ i, ¬ IsIso (c' i).retract.i ∧ ∃ v ∈ Ico b 1,
        CGP.cylinderPoint E.surface v (m i).pt = x := by
  obtain ⟨z, hz, rfl, hi⟩ := hx
  obtain hz | hz := h.ribbons.le hz
  · obtain ⟨_, ⟨i, rfl⟩, v, hv, _, -, _, -, _, rfl⟩ := mem_ribbonsOver_iff.1 hz
    exact Or.inl ⟨i, hi, v, hv, rfl⟩
  · obtain ⟨_, ⟨i, rfl⟩, v, hv, _, -, _, -, _, rfl⟩ := mem_ribbonsOver_iff.1 hz
    exact Or.inr ⟨i, hi, v, hv, rfl⟩

omit h in
/-- A choice that does not jump is constant along a vertical line. -/
private theorem eq_of_ordConnected {f : (cylinder E.surface).carrier → Bool}
    {s : Set (cylinder E.surface).carrier} (hf : ContinuousOn f s) {I : Set ℝ} (hI : OrdConnected I)
    {x : E.surface.carrier} (hs : ∀ v ∈ I, CGP.cylinderPoint E.surface v x ∈ s) {v v' : ℝ}
    (hv : v ∈ I) (hv' : v' ∈ I) :
    f (CGP.cylinderPoint E.surface v x) = f (CGP.cylinderPoint E.surface v' x) :=
  hI.isPreconnected.constant (f := fun v => f (CGP.cylinderPoint E.surface v x))
    (hf.comp (((cylinderDiffeomorph E.surface).symm.continuous.comp
      (continuous_projIcc.prodMk continuous_const)).continuousOn) hs) hv hv'

/-- Columns with extended coupons are recoloured. -/
theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsColumns.isRecoloured
    (he : ∀ i, IsExtended (e i)) : IsRecoloured F := by
  refine ⟨fun w hw => ?_, fun f hf hc x hx => ?_⟩
  · obtain ⟨i, hi⟩ := h.arrow w hw
    rw [hi]
    exact (he i).isCut
  · obtain ⟨i, hi, v, hv, rfl⟩ | ⟨i, hi, v, hv, rfl⟩ := h.mem_differing hx
    · obtain ⟨w, hw, hwe, ⟨q, hq⟩, -⟩ := h.coupon i
      have ha : a ∈ Ioc 0 a := ⟨h.pos, le_rfl⟩
      rw [eq_of_ordConnected hf ordConnected_Ioc (fun v hv => h.below_mem hi hv) hv ha, ← hq]
      exact hc w hw (by rw [hwe]; exact he i) q (hq ▸ h.below_mem hi ha)
    · obtain ⟨w, hw, hwe, -, ⟨q, hq⟩⟩ := h.coupon i
      have hb : b ∈ Ico b 1 := ⟨le_rfl, h.lt_one⟩
      rw [eq_of_ordConnected hf ordConnected_Ico (fun v hv => h.above_mem hi hv) hv hb, ← hq]
      exact hc w hw (by rw [hwe]; exact he i) q (hq ▸ h.above_mem hi hb)

/-- Columns from pairs to constant pairs. -/
theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsColumns.isRecolouredUpTo_inEnd
    (he : ∀ i, IsCut (e i)) (hc' : ∀ i, IsIso (c' i).retract.i) {P : Set E.surface.carrier}
    (hP : ∀ i, ¬ IsIso (c i).retract.i → (m i).pt ∈ P) :
    IsRecolouredUpTo F ((cylinder E.surface).inEnd '' P) := by
  refine ⟨fun w hw => ?_, fun f hf h0 hc x hx => ?_⟩
  · obtain ⟨i, hi⟩ := h.arrow w hw
    rw [hi]
    exact he i
  · obtain ⟨i, hi, v, hv, rfl⟩ | ⟨i, hi, -⟩ := h.mem_differing hx
    · refine (eq_of_ordConnected hf (I := Icc 0 a) ordConnected_Icc (fun v hv => ?_)
        (Ioc_subset_Icc_self hv) ⟨le_rfl, h.pos.le⟩).trans
          ((congrArg f (CGP.cylinder_inEnd_eq _ _).symm).trans (h0 _ ⟨_, hP i hi, rfl⟩))
      obtain rfl | hv0 := hv.1.eq_or_lt
      · exact Or.inr ⟨_, hP i hi, CGP.cylinder_inEnd_eq _ _⟩
      · exact Or.inl (h.below_mem hi ⟨hv0, hv.2⟩)
    · exact absurd (hc' i) hi

/-- Columns from constant pairs to pairs. -/
theorem _root_.FurtherTheorems.GeneralisedOrbifolds.IsColumns.isRecolouredUpTo_outEnd
    (he : ∀ i, IsCut (e i)) (hc : ∀ i, IsIso (c i).retract.i) {P : Set E.surface.carrier}
    (hP : ∀ i, ¬ IsIso (c' i).retract.i → (m i).pt ∈ P) :
    IsRecolouredUpTo F ((cylinder E.surface).outEnd '' P) := by
  refine ⟨fun w hw => ?_, fun f hf h0 _ x hx => ?_⟩
  · obtain ⟨i, hi⟩ := h.arrow w hw
    rw [hi]
    exact he i
  · obtain ⟨i, hi, -⟩ | ⟨i, hi, v, hv, rfl⟩ := h.mem_differing hx
    · exact absurd (hc i) hi
    · refine (eq_of_ordConnected hf (I := Icc b 1) ordConnected_Icc (fun v hv => ?_)
        (Ico_subset_Icc_self hv) ⟨h.lt_one.le, le_rfl⟩).trans
          ((congrArg f (CGP.cylinder_outEnd_eq _ _).symm).trans (h0 _ ⟨_, hP i hi, rfl⟩))
      obtain rfl | hv0 := hv.2.eq_or_lt
      · exact Or.inr ⟨_, hP i hi, CGP.cylinder_outEnd_eq _ _⟩
      · exact Or.inl (h.above_mem hi ⟨hv.1, hv0⟩)

end

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
