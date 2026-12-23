/-
The first stage with a pocket.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.GateStages
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FullStages
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves

/-!
# The first stage with a pocket

A full stage has a square between two lower circles and a bigon beyond the second one, an α-circle
of the diagram.  The square misses the segment from the collar by assumption.  The bigon misses it
as well: otherwise the collar would be an edge of this face, but its corners are on the side of the
diagram.  So the full stage becomes a based one with a pocket.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_pocket`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ b : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H}

/-- The region of the end of the segment comes up to the collar. -/
theorem BorderedNice.IsBased.collar_mem_closure (h : IsBased γ w b₀ b ρ) {m : ℕ}
    {x : Fin m → Capped C H} {R : (stageSystem γ b x).Region}
    (hR : segPoint C H ρ ∈ (stageSystem γ b x).regionSet R) :
    collar C H 1 ∈ closure ((stageSystem γ b x).regionSet R) := by
  rw [← segPoint_half]
  refine closure_mono (subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
    ((continuousOn_segPoint C H h.radius_mem.2).mono Ioc_subset_Icc_self))
    (h.segment_subset_complement _) ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ hR) ?_
  refine ((continuousOn_segPoint C H h.radius_mem.2) _ ⟨le_rfl, h.radius_mem.1.le⟩).mono
    Ioc_subset_Icc_self |>.mem_closure_image ?_
  rw [closure_Ioc h.radius_mem.1.ne]
  exact ⟨le_rfl, h.radius_mem.1.le⟩

namespace BorderedSlides

/-- The α-circles of the diagram are on its side. -/
theorem range_alpha_subset_outer (j : Fin H.alphaCount) :
    range (lowerCircle C H (.inl (.inr j))) ⊆ outer C H := by
  rintro _ ⟨s, rfl⟩
  exact ⟨_, notMem_disc H (alpha_notMem H j s) (Metric.closedBall_subset_ball (by norm_num)), rfl⟩

/-- A face of a full stage whose corners are on the side of the diagram has no base point, also when
the stage is based. -/
theorem IsFull.stageBase_notMem (h : IsFull γ w b₀ b) (hb : IsBased γ w b₀ b ρ)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {u : (stageSystem γ b w).Dart}
    (hu : ∀ d, G.SameFace u d → (d.1 : Capped C H) ∈ outer C H) (l : Fin (n + 1)) :
    stageBase C H ρ w l ∉ (stageSystem γ b w).regionSet (dartRegion G.isTransverse u) := by
  obtain ⟨z, hz, hzR⟩ := mem_closure_iff.1 (mem_closure_regionSet_dartRegion G.isTransverse u) _
    (isOpen_outer C H) (hu u (Relation.EqvGen.refl u))
  have hout := regionSet_subset_outer h.isFreeSystem.isCapSystem hzR hz
  have hcap : ∀ l, w l ∉ (stageSystem γ b w).regionSet (dartRegion G.isTransverse u) := fun l hl =>
    (h.isCapBase.mem l).1 (.inl (hout hl))
  cases l using Fin.cases with
  | succ l => exact hcap l
  | zero =>
    intro hseg
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h.isFreeSystem.isCapSystem.range_collar_subset
      (mem_range_self (1 : Circle)))
    have hi : (stageSystem γ b w).circle false ((upperIndex C H).symm (.inl l)) = range (γ l) := by
      show range (upperFamily γ b _) = _
      rw [upperFamily, Equiv.apply_symm_apply]
      rfl
    obtain ⟨s, hs⟩ := (G.range_core false _).symm.subset (hi.symm ▸ hl)
    have hs' : s ∉ G.times false ((upperIndex C H).symm (.inl l)) := fun ht => by
      have ht' := (alphaUnion_stageSystem w).subset ht.1
      rw [show G.core false _ s = collar C H 1 from hs, ← segPoint_half] at ht'
      exact segPoint_notMem_lower C H ⟨le_rfl, by norm_num⟩ ht'
    obtain ⟨v, hv⟩ := G.exists_sideMem_of_mem_closure hs' (hs.symm ▸ hb.collar_mem_closure hseg)
    obtain ⟨d, ⟨-, x, σ, -, -, hx⟩, hd⟩ := G.exists_sameFace_onEdge (h.disc _ hcap) hs' hv
    exact Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer
      (mem_iUnion.2 ⟨l, hi.subset (hx.1 ▸ G.core_mem_circle false _ x)⟩) (hu d hd)

/-- **A full stage becomes a based one with a pocket** when it has a square between two lower
circles off the segment from the collar and a bigon beyond the second one. -/
theorem IsFull.exists_pocket (h : IsFull γ w b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {t : (stageSystem γ b w).Dart} {Q : Set (Capped C H)}
    (hQ : (stageSystem γ b w).regionSet (dartRegion G.isTransverse t) ⊆ Q) (ho : Q ⊆ outer C H)
    (hseg : ∀ ρ ∈ Ioo (1 / 2 : ℝ) 1, segPoint C H ρ ∉ Q)
    {x : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} {j : Fin H.alphaCount}
    (hx : (t.1 : Capped C H) ∈ range (lowerCircle C H x)) (hxj : x ≠ .inl (.inr j))
    (hy : ((G.toSquareMap.sB t).1 : Capped C H) ∈ range (lowerCircle C H (.inl (.inr j))))
    (hs : HasTip G.toSquareMap t) :
    ∃ ρ L t', IsPocket L t' ∧ IsSquareModelled γ w b₀ ρ Q x (.inl (.inr j)) L t' := by
  obtain ⟨ρ, hb, hp⟩ := h.exists_isBased
  let G₁ : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation :=
    ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
  let c := stageCurves G₁
  have hj : ∀ {d}, c.alpha d = .inl (.inr j) → (d.1 : Capped C H) ∈ outer C H :=
    fun hd => range_alpha_subset_outer j ((stageCurves_alpha_eq_iff G₁).1 hd)
  have hjt : c.alpha (G₁.toSquareMap.sB t) = .inl (.inr j) := (stageCurves_alpha_eq_iff G₁).2 hy
  refine ⟨ρ, lineMap G₁, t, ⟨⟨hs.square, hs.tip, hs.fB_ne⟩, ?_, ?_, {d | c.alpha d = .inl (.inr j)},
    ⟨fun {d} => iff_of_eq (congrArg (· = _) (c.alpha_sA d)),
      fun {d} => iff_of_eq (congrArg (· = _) (c.alpha_fA d)),
      fun {d} => iff_of_eq (congrArg (· = _) (c.alpha_fB d)), fun hd hf =>
        Set.disjoint_left.1 h.isFreeSystem.isCapSystem.disjoint_outer hf (hj hd)⟩, hjt, fun e =>
      hxj (((stageCurves_alpha_eq_iff G₁).2 hx).symm.trans e)⟩, b, hb, hp, G₁, .refl _, t, rfl, hQ,
    hx, hy⟩
  · rintro ⟨l, hl⟩
    cases l using Fin.cases with
    | zero => exact hseg ρ hb.radius_mem (hQ hl)
    | succ l => exact (h.isCapBase.mem l).1 (.inl (ho (hQ hl)))
  · rintro ⟨l, hl⟩
    set u := G₁.toSquareMap.fA (G₁.toSquareMap.sB t)
    have hu : c.alpha u = .inl (.inr j) := (c.alpha_fA _).trans hjt
    have hd : ∀ d, G.SameFace u d → d = u ∨ d = G₁.toSquareMap.sA u := fun d hd => by
      refine (CurveFrame.SameFace.mem_iff (F := G) (T := {d | d = u ∨ d = G₁.toSquareMap.sA u})
        ?_ hd).1 (.inl rfl)
      rintro (_ | _) _ (rfl | rfl)
      · exact .inr hs.tip
      · exact .inl (hs.tip ▸ G₁.toSquareMap.sB_sB u)
      · exact .inr rfl
      · exact .inl (G₁.toSquareMap.sA_sA u)
    refine h.stageBase_notMem hb G (fun d h' => hj ?_) l hl
    rcases hd d h' with rfl | rfl
    exacts [hu, (c.alpha_sA _).trans hu]

end BorderedSlides

end FurtherProofs
