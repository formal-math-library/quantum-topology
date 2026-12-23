/-
Lifts of the trivial bundle on two open sets whose frames differ by the sign of the height.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.GaugeAnalysis.Marking.SlitDisc

/-!
# Lifts whose frames differ by the sign of the height

Two open sets of space that meet off the plane of height zero carry a lift of the trivial bundle,
trivial on each, whose frames differ by the sign of the height.  It extends across no point round
which a small circle runs through the two sets in turn.

## Main definitions

* `GaugeAnalysis.Marking.heightLift`: the lift.

## Main results

* `GaugeAnalysis.Marking.not_isCompatible_of_slitDisc`: the lift does not extend.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Complex InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.Marking

variable {R T V W : Set (Coord 3)}

open Classical in
/-- The lift of the trivial bundle over two open sets which is trivial on each, with frames that
differ by the sign of the height. -/
def heightLift (hV : IsOpen V) (hW : IsOpen W) (h : ∀ x ∈ V ∩ W, x 2 ≠ 0) (hR : V ∪ W = R) :
    SpinLift trivialBundle R where
  pieces := {((), V), ((), W)}
  isOpen_piece := by
    rintro p (rfl | rfl)
    · exact ⟨hV, fun x hx => ⟨⟨mem_univ _, isFree_empty x⟩, hR ▸ .inl hx⟩⟩
    · exact ⟨hW, fun x hx => ⟨⟨mem_univ _, isFree_empty x⟩, hR ▸ .inr hx⟩⟩
  exists_piece m hm := by
    rw [← hR] at hm
    exact hm.elim (fun h => ⟨_, .inl rfl, m, h, rfl⟩) fun h => ⟨_, .inr rfl, m, h, rfl⟩
  lift p q x _ := if p = q then 1 else heightSign x
  liftsRotation p _ q _ x _ y _ _ := by
    unfold heightSign
    split_ifs <;> first | exact liftsRotation_one | exact liftsRotation_neg_one
  lift_comp p hp q hq o ho x _ y _ z _ h1 _ := by
    obtain rfl : x = y := h1
    by_cases e1 : p = q
    · simp [e1]
    · by_cases e2 : q = o
      · simp [e2]
      · have e3 : p = o := by
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases ho with rfl | rfl <;>
            first | rfl | exact absurd rfl e1 | exact absurd rfl e2
        rw [if_neg e2, if_neg e1, if_pos e3, heightSign]
        split_ifs <;> simp
  continuousOn_lift p hp q hq U ψ hl := by
    by_cases e : p = q
    · simp only [if_pos e]
      exact continuousOn_const
    · simp only [if_neg e]
      rintro r ⟨⟨hrU, hrp⟩, hrq⟩
      rw [(smoothAtlas_lift hl hrU).2] at hrq
      refine (continuousAt_heightSign ?_).continuousWithinAt
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        first | exact absurd rfl e | exact h r ⟨hrp, hrq⟩ | exact h r ⟨hrq, hrp⟩

/-- A lift of the trivial bundle whose frames on two pieces differ by the sign of the height does
not extend across the centre of a disc that meets the pieces off either half of the real axis. -/
theorem not_isCompatible_of_slitDisc {N : Set (Coord 3)} {L : SpinLift trivialBundle R}
    {L' : SpinLift trivialBundle N} {p p' : (smoothAtlas 3).Index × Set (Coord 3)}
    (hp : p ∈ L.pieces) (hp' : p' ∈ L.pieces) {κ : ℂ → Coord 3} (hκ : Continuous κ) (h0 : κ 0 ∈ N)
    (hT : N ∩ R ⊆ T) (hκp : ∀ z ∈ slitPlane, κ z ∈ p.2) (hκp' : ∀ z ∈ -slitPlane, κ z ∈ p'.2)
    (h : ∀ z, z.im ≠ 0 → L.lift p' p (κ z) (κ z) = if 0 < z.im then 1 else -1) :
    ¬ L.IsCompatible L' T fun _ _ => 1 := by
  rintro ⟨u, hu, hu', huc⟩
  obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ h0
  obtain rfl : y = κ 0 := e
  obtain ⟨hqo, hq'⟩ := L'.isOpen_piece q hq
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hqo.preimage hκ) 0 hy
  have hm : ∀ {o z}, o ∈ L.pieces → z ∈ ball 0 δ → κ z ∈ o.2 → κ z ∈ T := fun ho hz hzo =>
    hT ⟨(hq' _ (hb hz)).2, ((L.isOpen_piece _ ho).2 _ hzo).2⟩
  have hc : ∀ {o}, o ∈ L.pieces → ∀ {D : Set ℂ}, (∀ z ∈ D, κ z ∈ o.2) →
      ContinuousOn (fun z => u o q (κ z) (κ z)) (ball 0 δ ∩ D) := fun ho D hD =>
    (huc _ ho q hq univ id ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id,
      fun _ _ => rfl⟩).comp hκ.continuousOn fun z hz =>
        ⟨⟨mem_univ _, hD z hz.2⟩, hb hz.1, hm ho hz.1 (hD z hz.2)⟩
  have hv : ∀ {o}, o ∈ L.pieces → ∀ {D : Set ℂ}, (∀ z ∈ D, κ z ∈ o.2) →
      ∀ z ∈ ball 0 δ ∩ D, u o q (κ z) (κ z) = 1 ∨ u o q (κ z) (κ z) = -1 :=
    fun ho D hD z hz => FarTopology.Excision.CircleModel.eq_or_neg_of_lifts
      (by simpa [trivialBundle] using
        hu _ ho q hq _ (hD z hz.2) _ (hb hz.1) rfl (hm ho hz.1 (hD z hz.2))) liftsRotation_one
  refine not_exists_signs_slitDisc hδ (hc hp hκp) (hc hp' hκp') (hv hp hκp) (hv hp' hκp')
    fun z hz hz0 => ?_
  have hzp := hκp z (.inr hz0)
  have hzp' := hκp' z (.inr (by simpa using hz0))
  have h1 := hu' _ hp' _ hp q hq q hq _ hzp' _ hzp _ (hb hz) _ (hb hz) rfl rfl rfl (hm hp' hz hzp')
  rw [lift_self L' hq (hb hz), one_mul, h z hz0] at h1
  rw [← h1]
  split_ifs <;> simp

/-- Such a disc for the lift over two open sets, with the height as second coordinate. -/
theorem not_isCompatible_heightLift {N : Set (Coord 3)} {hV : IsOpen V} {hW : IsOpen W}
    {h : ∀ x ∈ V ∩ W, x 2 ≠ 0} {hR : V ∪ W = R} {L' : SpinLift trivialBundle N} {κ : ℂ → Coord 3}
    (hκ : Continuous κ) (h0 : κ 0 ∈ N) (hT : N ∩ R ⊆ T) (hκV : ∀ z ∈ slitPlane, κ z ∈ V)
    (hκW : ∀ z ∈ -slitPlane, κ z ∈ W) (hκ' : ∀ z, κ z 2 = z.im) :
    ¬ (heightLift hV hW h hR).IsCompatible L' T fun _ _ => 1 := by
  refine not_isCompatible_of_slitDisc (p := ((), V)) (p' := ((), W)) (.inl rfl) (.inr rfl) hκ h0 hT
    hκV hκW fun z _ => ?_
  have e : W ≠ V := fun e => h (κ 1) ⟨hκV 1 one_mem_slitPlane, e ▸ hκV 1 one_mem_slitPlane⟩
    (by simp [hκ'])
  simp only [heightLift, heightSign, hκ']
  rw [if_neg fun h => e (congrArg Prod.snd h)]

end GaugeAnalysis.Marking

end
