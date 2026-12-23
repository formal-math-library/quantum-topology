/-
Free circles with three crossings.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CircleDarts
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TrackedStage

/-!
# Three crossings

A finger gives a free circle at least three crossings with the lower circles.  Then one does not
come back along the circle after two edges.

## Main results

* `FurtherProofs.BorderedSlides.turn_turn_ne`: two edges along a circle with three crossings.
* `FurtherProofs.BorderedSlides.IsFull.exists_three_crossings`: a finger gives three crossings.
-/

open scoped Manifold ContDiff
open Filter Set Function Topology HeegaardFloer BorderedFloer BorderedFloer.Gluing Manifold3
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap poked)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {i : Fin H.genus}

/-- **Two edges along a circle with three crossings** do not lead back. -/
theorem turn_turn_ne (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (h : 2 < (range (b i) ∩ circleSet (lowerCircle C H)).encard) {u : (stageSystem γ b w).Dart}
    (hu : (u.1 : Capped C H) ∈ range (b i)) :
    G.toSquareMap.sB (G.toSquareMap.fA (G.toSquareMap.sB (G.toSquareMap.fA u))) ≠ u := by
  intro he
  have h2 : (turn G.toSquareMap ^ (2 : ℤ)) u = u := he
  refine h.not_ge ((encard_le_encard (t := {(u.1 : Capped C H),
    ((turn G.toSquareMap u).1 : Capped C H)}) ?_).trans ((encard_insert_le _ _).trans (by
      rw [encard_singleton, one_add_one_eq_two])))
  rintro p ⟨hp, hl⟩
  have hc : p ∈ (stageSystem γ b w).crossings := by
    refine ⟨(alphaUnion_stageSystem w).symm.subset hl, (betaUnion_stageSystem w).symm.subset ?_⟩
    exact .inr (mem_iUnion.2 ⟨i, hp⟩)
  let x : (stageSystem γ b w).Dart := ⟨⟨p, hc⟩, 0⟩
  obtain ⟨z, hz⟩ := exists_mem_crossing_turn G (x := x) (e := u) ((upperIndex C H).injective
    (((stageCurves_beta_eq_iff G (d := x) (j := .inr i)).2 hp).trans
      ((stageCurves_beta_eq_iff G (j := .inr i)).2 hu).symm))
  have hz' : p = (((turn G.toSquareMap ^ z) u).1 : Capped C H) :=
    congrArg Subtype.val ((atCrossing_iff G).1 hz).symm
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' z
  · left
    rw [hz', zpow_mul, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h2]
  · right
    rw [hz', add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_mul,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h2]
    rfl

/-- The faces at a free circle are on the side of the diagram. -/
theorem regionSet_subset_outer_of_free (hb : IsFreeSystem γ b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {u : (stageSystem γ b w).Dart} (hu : (u.1 : Capped C H) ∈ range (b i)) :
    (stageSystem γ b w).regionSet (dartRegion G.isTransverse u) ⊆ outer C H := by
  obtain ⟨i', x, v, hx⟩ := exists_onEdge_dart G false u
  have hi : upperIndex C H i' = .inr i := by
    rw [← (stageCurves_beta_eq_iff G (d := u) (j := .inr i)).2 hu]
    exact congrArg (fun y => upperIndex C H y.1) hx.sideOf_eq.symm
  have hcore : G.core false i' x ∈ outer C H := by
    have h := G.core_mem_circle false i' x
    change _ ∈ range (upperFamily γ b i') at h
    rw [upperFamily, hi] at h
    obtain ⟨s, hs⟩ := h
    exact hs ▸ hb.mem_outer i s
  have hev := hx.dartRegion.and ((tendsto_nhdsWithin_of_tendsto_nhds
    (((G.continuous_band false i').comp (continuous_const.prodMk
      (continuous_const.mul continuous_id))).tendsto' 0 (G.core false i' x)
        (show G.band false i' (x, sgn v * 0) = G.band false i' (x, 0) by rw [mul_zero]))).eventually
          ((isOpen_outer C H).mem_nhds hcore))
  obtain ⟨z, hz, hzo⟩ := hev.exists
  exact regionSet_subset_outer hb.isCapSystem hz hzo

/-- **A finger gives three crossings** to a free circle of a full stage. -/
theorem IsFull.exists_three_crossings {φ : Capped C H → Capped C H}
    (hφ : Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ) (h : IsFull γ w b₀ fun l => φ ∘ b₀ l)
    (i : Fin H.genus) :
    ∃ φ' : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ' ∧
      IsFull γ w b₀ (fun l => φ' ∘ b₀ l) ∧
      2 < (range (φ' ∘ b₀ i) ∩ circleSet (lowerCircle C H)).encard := by
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  obtain ⟨p, hp, hl⟩ := h.isCrossed.free i
  have hc : p ∈ (stageSystem γ (fun l => φ ∘ b₀ l) w).crossings :=
    ⟨(alphaUnion_stageSystem w).symm.subset hl,
      (betaUnion_stageSystem w).symm.subset (.inr (mem_iUnion.2 ⟨i, hp⟩))⟩
  let t : (lineMap G).toMap.Dart := ⟨⟨p, hc⟩, 0⟩
  have hmark : ¬ (lineMap G).toMap.marked t := fun ⟨l, hl⟩ => (h.isCapBase.mem l).1
    (.inl (regionSet_subset_outer_of_free (i := i) h.isFreeSystem G hp hl))
  have hcan : (lineMap G).toMap.CanPush t fun _ : Fin 1 => (lineMap G).toMap.sB t :=
    { parity_eq := fun _ => (lineMap G).toMap.parity_sB t
      separated := fun i l hil => absurd (Fin.ext (by omega)) hil
      not_marked := hmark
      not_marked_near := fun _ hm => hmark (((lineMap G).toMap.marked_sB t).1 hm)
      not_marked_far := fun i => i.elim0 }
  have hfree : ¬ (lineMap G).fixedB t := fun hx => Set.disjoint_left.1
    h.isFreeSystem.isCapSystem.disjoint_outer hx (by
      obtain ⟨s, rfl⟩ := hp
      exact h.isFreeSystem.mem_outer i s)
  have hL : IsTrackedStage γ w b₀ (fun b => IsFull γ w b₀ b) ∅ i i (lineMap G) (fun _ => False)
      (fun d => ((show (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart from d).1 : Capped C H) ∈
        range (φ ∘ b₀ i)) (fun _ => False) :=
    ⟨φ, hφ, h, G, .refl _, fun _ => False.elim, fun _ => id, fun _ => False.elim⟩
  obtain ⟨φ', hφ', h', G', g, -, hi, -⟩ := hL.poke isStageClass_full isClosed_empty hcan
    (SquareMap.sameFace_sB t) hfree (fun _ => id) (fun _ => False.elim) id
  -- the old crossing and those of the finger
  let f : (poked hcan).Dart → Capped C H := fun x => (g.symm.toEquiv x).1
  have hf : ∀ {x y}, f x = f y → AtCrossing x y := fun {x y} hxy => by
    have h₁ := (atCrossing_iff G').2 (Subtype.ext hxy)
    rcases h₁ with e | e | e | e
    · exact .inl (g.symm.toEquiv.injective e)
    · exact .inr (.inl (g.symm.toEquiv.injective (e.trans (g.symm.fA x))))
    · exact .inr (.inr (.inl (g.symm.toEquiv.injective (e.trans (g.symm.fB x)))))
    · exact .inr (.inr (.inr (g.symm.toEquiv.injective (e.trans
        ((congrArg (lineMap G').toMap.fA (g.symm.fB x)).trans (g.symm.fA _))))))
  have hmem : ∀ x, Tracking.pokeSide hcan (fun d =>
      ((show (stageSystem γ (fun l => φ ∘ b₀ l) w).Dart from d).1 : Capped C H) ∈
        range (φ ∘ b₀ i)) x → f x ∈ range (φ' ∘ b₀ i) ∩ circleSet (lowerCircle C H) :=
    fun x hx => ⟨hi _ ((g.toEquiv.apply_symm_apply x).symm ▸ hx),
      (alphaUnion_stageSystem w).subset (g.symm.toEquiv x).1.2.1⟩
  refine ⟨φ', hφ', h', (by norm_num : (2 : ℕ∞) < 3).trans_le ((encard_eq_three.2
    ⟨f (.inl t), f (.inr (0, false, false, false)), f (.inr (0, true, false, false)), fun e => ?_,
      fun e => ?_, fun e => ?_, rfl⟩).ge.trans (encard_le_encard ?_))⟩
  · rcases hf e with e | e | e | e <;> cases e
  · rcases hf e with e | e | e | e <;> cases e
  · rcases hf e with e | e | e | e <;> cases e
  · rintro _ (rfl | rfl | rfl)
    exacts [hmem _ hp, hmem _ hp, hmem _ hp]

end FurtherProofs.BorderedSlides

end
