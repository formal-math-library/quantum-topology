/-
The curves and the generators of the diagram of a stage on the map of the stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Domains
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageValues

/-!
# Curves and generators on the map of a stage

The lower and the upper circles of a stage label the darts of its map.  A generator of the bordered
diagram of a based stage is read as the set of the darts at its points, and these sets are the
tuples of the map.

## Main definitions

* `FurtherProofs.BorderedNice.stageCurves`: the curves of a stage.
* `FurtherProofs.BorderedNice.IsBased.generatorEquiv`: the generators as tuples.

## Main results

* `FurtherProofs.BorderedNice.IsBased.mem_occupied_iff`: the occupied arcs.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

open BorderedSlides (Curves IsTuple AtCrossing)

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}

section

variable (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)

/-- A dart is at a point of the circle on a side of which it lies, and on no other circle. -/
theorem mem_circle_iff {a : Bool} {i : Fin (curveCount C H)} (d : (stageSystem γ b w).Dart) :
    (d.1 : Capped C H) ∈ (stageSystem γ b w).circle a i ↔ (G.sideOf a d).1 = i := by
  obtain ⟨j, t, σ, v, hd⟩ := G.exists_dartAt a d
  have hj : (d.1 : Capped C H) ∈ (stageSystem γ b w).circle a j := hd.1 ▸ G.core_mem_circle a j t
  rw [hd.sideOf_eq]
  refine ⟨fun hi => ?_, fun e => e ▸ hj⟩
  by_contra hne
  exact Set.disjoint_left.1 (G.disjoint a hne) hj hi

/-- The darts at one point are at one circle of each family. -/
theorem sideOf_fst_eq {a : Bool} {d d' : (stageSystem γ b w).Dart} (h : d.1 = d'.1) :
    (G.sideOf a d).1 = (G.sideOf a d').1 :=
  (mem_circle_iff G d).1 (h ▸ (mem_circle_iff G d').2 rfl)

/-- The curves of a stage, by their numbers: the lower and the upper circles.  The crossings on the
side of the diagram are free, and its circles are full. -/
def stageCurves : Curves G.toSquareMap ((Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k))
    (Fin C.genus ⊕ Fin H.genus) where
  alpha d := lowerIndex C H (G.sideOf true d).1
  beta d := upperIndex C H (G.sideOf false d).1
  free := {d | (d.1 : Capped C H) ∈ outer C H}
  fullA := range fun i => .inl (.inr i)
  fullB := range .inr
  alpha_sA d := congrArg (fun x => lowerIndex C H x.1) (G.sideOf_edgeStep true d)
  alpha_fA _ := congrArg (lowerIndex C H) (sideOf_fst_eq G rfl)
  alpha_fB _ := congrArg (lowerIndex C H) (sideOf_fst_eq G rfl)
  beta_sB d := congrArg (fun x => upperIndex C H x.1) (G.sideOf_edgeStep false d)
  beta_fA _ := congrArg (upperIndex C H) (sideOf_fst_eq G rfl)
  beta_fB _ := congrArg (upperIndex C H) (sideOf_fst_eq G rfl)
  free_fA _ := Iff.rfl
  free_fB _ := Iff.rfl

/-- The lower circle at a dart. -/
theorem stageCurves_alpha_eq_iff {d : (stageSystem γ b w).Dart}
    {i : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} :
    (stageCurves G).alpha d = i ↔ (d.1 : Capped C H) ∈ range (lowerCircle C H i) := by
  rw [← (lowerIndex C H).apply_symm_apply i]
  exact (lowerIndex C H).injective.eq_iff.trans (mem_circle_iff G (a := true) d).symm

/-- The upper circle at a dart. -/
theorem stageCurves_beta_eq_iff {d : (stageSystem γ b w).Dart} {j : Fin C.genus ⊕ Fin H.genus} :
    (stageCurves G).beta d = j ↔ (d.1 : Capped C H) ∈ range (Sum.elim γ b j) := by
  rw [← (upperIndex C H).apply_symm_apply j]
  exact (upperIndex C H).injective.eq_iff.trans (mem_circle_iff G (a := false) d).symm

/-- Darts are at one crossing of the map when they are at one point. -/
theorem atCrossing_iff {d d' : (stageSystem γ b w).Dart} :
    AtCrossing (M := G.toSquareMap) d d' ↔ d.1 = d'.1 := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> rfl
  · obtain ⟨p, j⟩ := d
    obtain ⟨p', j'⟩ := d'
    rintro rfl
    have key : ∀ j j' : Fin 4, j' = j ∨ j' = flipSide true j ∨ j' = flipSide false j ∨
      j' = flipSide true (flipSide false j) := by decide
    rcases key j j' with e | e | e | e
    exacts [.inl (congrArg _ e), .inr (.inl (congrArg _ e)), .inr (.inr (.inl (congrArg _ e))),
      .inr (.inr (.inr (congrArg _ e)))]

end

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)

/-- The points of the β-circles are off the disc about the puncture. -/
theorem notMem_of_mem_betaSet {q : h.isFreeSystem.bordered.Surface}
    (hq : q ∈ h.isFreeSystem.bordered.betaSet) :
    q ∉ H.endChart.symm '' closedBall 0 h.sideRadius := by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
  exact h.pulled_notMem j t

/-- A free circle on the side of the diagram. -/
theorem side_pulled (j : Fin H.genus) (t : Circle) :
    h.side (pulled b j t : H.Surface) = b j t :=
  (h.side_eq_right (h.pulled_notMem j t)).trans (h.isFreeSystem.pulled_spec j t).2.2

/-- A free circle in the diagram. -/
theorem side_symm_free (j : Fin H.genus) (t : Circle) :
    h.side.symm (b j t) = (pulled b j t : H.Surface) := by
  rw [← h.side_pulled j t]
  refine h.side.left_inv fun e => h.pulled_notMem j t ?_
  rw [show pulled b j t = H.puncture from e]
  exact image_mono ball_subset_closedBall (puncture_mem H (by linarith [h.sideRadius_mem.1]))

section

variable {d : (stageSystem γ b (stageBase C H ρ w)).Dart} (hd : (d.1 : Capped C H) ∈ outer C H)
include hd

/-- The α-circle at a dart of the diagram. -/
theorem alpha_eq_inl_iff {i : Fin H.alphaCount} :
    (stageCurves G).alpha d = .inl (.inr i) ↔
      h.side.symm d.1 ∈ range (h.isFreeSystem.bordered.alpha i) := by
  rw [stageCurves_alpha_eq_iff]
  have hq := h.notMem_of_mem_betaSet (h.side_symm_mem d.1.2 hd).2
  have hside : right C H (h.side.symm d.1) = d.1 :=
    (h.side_eq_right hq).symm.trans (h.side.right_inv hd)
  refine ⟨fun ⟨s, hs⟩ => ⟨s, ?_⟩, fun ⟨s, hs⟩ => ⟨s, ?_⟩⟩
  · refine (right C H).injOn (mem_piece' C H (notMem_disc H (alpha_notMem H i s)
      (ball_subset_ball (by norm_num)))) ?_ (hs.trans hside.symm)
    exact outside_subset_source C H fun h' =>
      hq (image_mono (closedBall_subset_closedBall h.sideRadius_mem.1.le) h')
  · exact (congrArg (right C H) hs).trans hside

/-- The arc at a dart of the diagram. -/
theorem alpha_eq_inr_iff {i : Fin (2 * k)} :
    (stageCurves G).alpha d = .inr i ↔
      h.side.symm d.1 ∈ range (h.isFreeSystem.bordered.arc i) := by
  rw [stageCurves_alpha_eq_iff]
  refine Iff.trans ?_ (sideMap_mem_gluedArc_iff C H h.sideRadius_mem (h.side.map_target hd) i)
  rw [← range_gluedArcCircle, show sideMap C H h.sideRadius_mem (h.side.symm d.1) = d.1 from
    h.side.right_inv hd]
  rfl

/-- The β-circle at a dart of the diagram. -/
theorem beta_eq_inr_iff {j : Fin H.genus} :
    (stageCurves G).beta d = .inr j ↔
      h.side.symm d.1 ∈ range (h.isFreeSystem.bordered.beta j) := by
  rw [stageCurves_beta_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht]
    exact (h.side_symm_free j t).symm
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← h.side.right_inv hd, ← ht]
    exact (h.side_pulled j t).symm

end

/-- The darts at the points of a set in the diagram. -/
def dartsAt (x : Set h.isFreeSystem.bordered.Surface) :
    Set (stageSystem γ b (stageBase C H ρ w)).Dart :=
  {d | (d.1 : Capped C H) ∈ outer C H ∧ h.side.symm d.1 ∈ x}

/-- The points of a set of crossings have darts. -/
theorem exists_mem_dartsAt {x : Set h.isFreeSystem.bordered.Surface}
    {q : h.isFreeSystem.bordered.Surface} (hqx : q ∈ x)
    (hq : q ∈ h.isFreeSystem.bordered.alphaSet ∩ h.isFreeSystem.bordered.betaSet) :
    ∃ d ∈ h.dartsAt x, h.side.symm d.1 = q := by
  obtain ⟨hne, hqc⟩ := h.side_mem_crossings hq
  have hback : h.side.symm (h.side q) = q := h.side.left_inv hne
  exact ⟨(⟨_, hqc⟩, 0), ⟨h.side.map_source hne, hback.symm ▸ hqx⟩, hback⟩

/-- The darts at the points of a generator are a tuple on the map. -/
theorem isTuple_dartsAt (x : h.isFreeSystem.bordered.Generator) :
    IsTuple (stageCurves G) (h.dartsAt x.1) := by
  obtain ⟨hsub, hβ, hα, harc⟩ := x.2
  have hcross : ∀ {d d' : (stageSystem γ b (stageBase C H ρ w)).Dart}, d ∈ h.dartsAt x.1 →
      d' ∈ h.dartsAt x.1 → h.side.symm d.1 = h.side.symm d'.1 →
        AtCrossing (M := G.toSquareMap) d d' := fun hd hd' e =>
    (atCrossing_iff G).2 (Subtype.ext (h.side.symm.injOn hd.1 hd'.1 e))
  refine ⟨fun d hd => hd.1, fun d hd => hd, fun d hd => hd, ?_, ?_, ?_, ?_⟩
  · intro d hd d' hd' e
    rcases hl : (stageCurves G).alpha d with (i | i) | i
    · obtain ⟨s, hs⟩ := (stageCurves_alpha_eq_iff G).1 hl
      have hs' : left C H (C.alpha i s) = d.1 := hs
      exact absurd (.inl (hs' ▸ hd.1)) (left_outside_mem_capSide C H
        (notMem_disc C (alpha_notMem C i s) (ball_subset_ball (by norm_num))))
    · have h1 := (h.alpha_eq_inl_iff G hd.1).1 hl
      have h2 := (h.alpha_eq_inl_iff G hd'.1).1 (e.symm.trans hl)
      exact hcross hd hd' ((hα i).unique ⟨hd.2, h1⟩ ⟨hd'.2, h2⟩)
    · have h1 := (h.alpha_eq_inr_iff G hd.1).1 hl
      have h2 := (h.alpha_eq_inr_iff G hd'.1).1 (e.symm.trans hl)
      exact hcross hd hd' (harc i ⟨hd.2, h1⟩ ⟨hd'.2, h2⟩)
  · intro d hd d' hd' e
    rcases hl : (stageCurves G).beta d with l | j
    · obtain ⟨t, ht⟩ := (stageCurves_beta_eq_iff G).1 hl
      have ht' : γ l t = d.1 := ht
      exact absurd (ht' ▸ hd.1) (h.isFreeSystem.isCapSystem.notMem_outer l t)
    · have h1 := (h.beta_eq_inr_iff G hd.1).1 hl
      have h2 := (h.beta_eq_inr_iff G hd'.1).1 (e.symm.trans hl)
      exact hcross hd hd' ((hβ j).unique ⟨hd.2, h1⟩ ⟨hd'.2, h2⟩)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨q, ⟨hqx, hqi⟩, -⟩ := hα i
    obtain ⟨d, hd, rfl⟩ := h.exists_mem_dartsAt hqx ⟨(hsub hqx).1.1, (hsub hqx).2⟩
    exact ⟨d, hd, (h.alpha_eq_inl_iff G hd.1).2 hqi⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨q, ⟨hqx, hqj⟩, -⟩ := hβ j
    obtain ⟨d, hd, rfl⟩ := h.exists_mem_dartsAt hqx ⟨(hsub hqx).1.1, (hsub hqx).2⟩
    exact ⟨d, hd, (h.beta_eq_inr_iff G hd.1).2 hqj⟩

/-- The points of a tuple on the map are a generator. -/
theorem isGenerator_of_isTuple {X : Set (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hX : IsTuple (stageCurves G) X) :
    h.isFreeSystem.bordered.IsGenerator ((fun d => h.side.symm d.1) '' X) := by
  have hcross : ∀ {d d' : (stageSystem γ b (stageBase C H ρ w)).Dart},
      AtCrossing (M := G.toSquareMap) d d' → h.side.symm d.1 = h.side.symm d'.1 := fun hd => by
    rw [(atCrossing_iff G).1 hd]
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i => ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    have hc := h.side_symm_mem d.1.2 (hX.free hd)
    exact ⟨⟨hc.1, h.side.map_target (hX.free hd)⟩, hc.2⟩
  · obtain ⟨d, hd, hdj⟩ := hX.beta_exists _ ⟨j, rfl⟩
    refine ⟨_, ⟨⟨d, hd, rfl⟩, (h.beta_eq_inr_iff G (hX.free hd)).1 hdj⟩, ?_⟩
    rintro _ ⟨⟨d', hd', rfl⟩, hj⟩
    exact hcross (hX.beta_unique _ hd' _ hd
      (((h.beta_eq_inr_iff G (hX.free hd')).2 hj).trans hdj.symm))
  · obtain ⟨d, hd, hdi⟩ := hX.alpha_exists _ ⟨i, rfl⟩
    refine ⟨_, ⟨⟨d, hd, rfl⟩, (h.alpha_eq_inl_iff G (hX.free hd)).1 hdi⟩, ?_⟩
    rintro _ ⟨⟨d', hd', rfl⟩, hi⟩
    exact hcross (hX.alpha_unique _ hd' _ hd
      (((h.alpha_eq_inl_iff G (hX.free hd')).2 hi).trans hdi.symm))
  · rintro _ ⟨⟨d, hd, rfl⟩, hi⟩ _ ⟨⟨d', hd', rfl⟩, hi'⟩
    exact hcross (hX.alpha_unique _ hd _ hd' (((h.alpha_eq_inr_iff G (hX.free hd)).2 hi).trans
      ((h.alpha_eq_inr_iff G (hX.free hd')).2 hi').symm))

/-- **Generators on the map.**  The generators of the diagram of a stage are the tuples on its
map. -/
def generatorEquiv :
    h.isFreeSystem.bordered.Generator ≃ {X // IsTuple (stageCurves G) X} where
  toFun x := ⟨h.dartsAt x.1, h.isTuple_dartsAt G x⟩
  invFun X := ⟨_, h.isGenerator_of_isTuple G X.2⟩
  left_inv x := Subtype.ext (by
    ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨d, hd, rfl⟩
      exact hd.2
    · obtain ⟨d, hd, hdq⟩ := h.exists_mem_dartsAt hq ⟨(x.2.1 hq).1.1, (x.2.1 hq).2⟩
      exact ⟨d, hd, hdq⟩)
  right_inv X := Subtype.ext (by
    ext d
    refine ⟨?_, fun hd => ⟨X.2.free hd, d, hd, rfl⟩⟩
    rintro ⟨hd, d', hd', e⟩
    have he : d'.1 = d.1 := Subtype.ext (h.side.symm.injOn (X.2.free hd') hd e)
    rcases (atCrossing_iff G).2 he with rfl | rfl | rfl | rfl
    exacts [hd', X.2.fA_mem _ hd', X.2.fB_mem _ hd', X.2.fA_mem _ (X.2.fB_mem _ hd')])

/-- An arc is occupied by a generator exactly when its tuple has a dart there. -/
theorem mem_occupied_iff (x : h.isFreeSystem.bordered.Generator) (i : Fin (2 * k)) :
    i ∈ h.isFreeSystem.bordered.occupied x ↔
      ∃ d ∈ (h.generatorEquiv G x).1, (stageCurves G).alpha d = .inr i := by
  classical
  refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))).trans ⟨?_, ?_⟩
  · rintro ⟨q, hq, hqi⟩
    obtain ⟨d, hd, rfl⟩ := h.exists_mem_dartsAt hq ⟨(x.2.1 hq).1.1, (x.2.1 hq).2⟩
    exact ⟨d, hd, (h.alpha_eq_inr_iff G hd.1).2 hqi⟩
  · rintro ⟨d, hd, hdi⟩
    exact ⟨_, hd.2, (h.alpha_eq_inr_iff G hd.1).1 hdi⟩

end IsBased

end FurtherProofs.BorderedNice
