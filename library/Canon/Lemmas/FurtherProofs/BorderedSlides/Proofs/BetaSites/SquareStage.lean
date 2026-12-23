/-
Fingers that make a square between two free circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.CornerStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Lengthen
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.ThreeCrossings

/-!
# The first square between two free circles

Let two free circles of a full stage be next to one component of the complement of the curves and of
the rim of a closed set between them.  A first finger of the second circle makes an alpha edge
between the circles in this set.  A second one, along this edge and the first circle, cuts off a
square.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_square`: the square.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.CurveSystem.CurveFrame
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {i j : Fin H.genus}
  {K T : Set (Capped C H)}

/-- **A square between two free circles.**  The circles are next to one component off the curves and
off the rim `T` of the closed set `K` between them, and the first circle has three crossings.  Then
fingers of the second circle lead to a full stage with a square between the circles, in the moved
set. -/
theorem IsFull.exists_square (h : IsFull γ w b₀ b) (hij : i ≠ j) (hT : IsClosed T)
    (hW : IsWider b i j (K \ T) K) (h3 : 2 < (range (b i) ∩ circleSet (lowerCircle C H)).encard)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) {z₀ : Capped C H}
    (hz₀ : z₀ ∈ K) (hroom : ∀ l, l = i ∨ l = j → ∃ l' u v, upperIndex C H l' = .inr l ∧
      u ∉ G.times false l' ∧ SideIn G T z₀ false l' u v) :
    ∃ φ : Capped C H → Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      (∀ l ≠ j, φ ∘ b l = b l) ∧ IsFull γ w b₀ (fun l => φ ∘ b l) ∧
      ∃ (G' : (stageSystem γ (fun l => φ ∘ b l) w).CurveFrame (cappedFrame C H).orientation)
        (x : (stageSystem γ (fun l => φ ∘ b l) w).Dart), (x.1 : Capped C H) ∈ range (φ ∘ b i) ∧
        ((G'.toSquareMap.sA x).1 : Capped C H) ∈ range (φ ∘ b j) ∧
        G'.toSquareMap.sB (G'.toSquareMap.sA x) = G'.toSquareMap.sA (G'.toSquareMap.sB x) ∧
        (stageSystem γ (fun l => φ ∘ b l) w).regionSet (dartRegion G'.isTransverse x) ⊆ φ '' K := by
  have hb := h.isFreeSystem
  set E := T ∪ (outer C H)ᶜ
  have hE : IsClosed E := hT.union (isOpen_outer C H).isClosed_compl
  have hcirc : ∀ l, l = i ∨ l = j → Disjoint E (range (b l)) := fun l hl => by
    rw [disjoint_union_left, disjoint_compl_left_iff_subset]
    refine ⟨disjoint_left.2 fun z hz hzl => (hW.circles_subset ?_).2 hz,
      range_subset_iff.2 (hb.mem_outer l)⟩
    rcases hl with rfl | rfl
    exacts [.inl hzl, .inr hzl]
  obtain ⟨T', -, hKT', hfr'⟩ := hW.exists_rim
  have hfr : frontier K ⊆ (stageSystem γ b w).betaUnion ∪ E := fun z hz => by
    rw [betaUnion_stageSystem]
    rcases hfr' hz with hz' | hz'
    · exact .inl (.inr (mem_iUnion.2 (hz'.elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩)))
    · exact .inr (.inl (by_contra fun h => Set.disjoint_left.1 hKT'
        (show z ∈ K \ T from ⟨hW.isClosed.frontier_subset hz, h⟩) hz'))
  -- the component is on the side of the diagram
  have hcomp : connectedComponentIn ((stageSystem γ b w).complement \ T) z₀ ⊆
      connectedComponentIn ((stageSystem γ b w).complement \ E) z₀ := fun z hz => by
    have hsub := connectedComponentIn_subset ((stageSystem γ b w).complement \ T) z₀
    have hz₀' := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
    have hR : z₀ ∈ (stageSystem γ b w).regionSet (ConnectedComponents.mk ⟨z₀, (hsub hz₀').1⟩) :=
      mem_regionSet.2 ⟨_, rfl⟩
    have hsub' : connectedComponentIn ((stageSystem γ b w).complement \ T) z₀ ⊆
        (stageSystem γ b w).complement \ E := fun y hy => by
      refine ⟨(hsub hy).1, fun hyE => hyE.elim (hsub hy).2 fun hyo => hyo ?_⟩
      exact regionSet_subset_outer hb.isCapSystem hR (hW.subset_outer hz₀)
        (subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
          (hsub.trans sdiff_subset) hz₀' hR hy)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz₀' hsub' hz
  have hside : ∀ l, l = i ∨ l = j → ∃ l' u v d, upperIndex C H l' = .inr l ∧
      G.OnEdge false l' u v d ∧ (d.1 : Capped C H) ∈ range (b l) ∧ SideIn G E z₀ false l' u v ∧
        CornerIn G E z₀ d := fun l hl => by
    obtain ⟨l', u, v, hl', hu, hs⟩ := hroom l hl
    obtain ⟨d, hd⟩ := G.exists_onEdge hu (hb.times_nonempty h.isCrossed G false l') v
    have hs' : SideIn G E z₀ false l' u v := hs.mono fun s hs => hcomp hs
    have hdl : (d.1 : Capped C H) ∈ range (b l) := by
      obtain ⟨-, x, σ, -, -, hdt⟩ := hd
      have := G.core_mem_circle false l' x
      change _ ∈ range (upperFamily γ b l') at this
      rw [upperFamily, hl'] at this
      exact hdt.1 ▸ this
    exact ⟨l', u, v, d, hl', hd, hdl, hs', hs'.cornerIn hE hd
      (Set.disjoint_right.1 (hcirc l hl) hdl)
      fun _ x _ h => Set.disjoint_right.1 (hcirc l hl) (core_mem_range hdl h x)⟩
  -- the first finger
  obtain ⟨-, -, -, d, -, -, hdi, -, hcd⟩ := hside i (.inl rfl)
  obtain ⟨j₁, u, v, t, hj₁, ht, -, hs, -⟩ := hside j (.inr rfl)
  obtain ⟨φ, hφ, hφE, hφl, h₁, G₁, x, hxd, hxj, hthree, hα⟩ :=
    h.exists_cornerFinger G hE subset_union_right (hcirc j (.inr rfl)) hW.isClosed hfr hz₀ hj₁ hs
      ht (Set.disjoint_right.1 (hcirc i (.inl rfl)) hdi) hcd
  have hφi : φ ∘ b i = b i := hφl i hij
  have hxi : (x.1 : Capped C H) ∈ range (φ ∘ b i) := by rwa [hφi, hxd]
  have h3₁ : 2 < (range (φ ∘ b i) ∩ circleSet (lowerCircle C H)).encard := by rwa [hφi]
  have hW₁ : IsWider (fun l => φ ∘ b l) i j (φ '' K \ T) (φ '' K) := by
    have := hW.image φ fun z hz => hφE z (.inr hz)
    rwa [image_sdiff φ.injective, show φ '' T = T from
      (image_congr fun z hz => hφE z (.inl hz)).trans (image_id _)] at this
  -- the second finger
  have hback : G₁.edgeStep false x ≠ (stageSystem γ (fun l => φ ∘ b l) w).flipDart true x :=
    fun e => by
      have e' : G₁.toSquareMap.sB (G₁.toSquareMap.fA x) = x :=
        (congrArg G₁.toSquareMap.sB e.symm).trans (G₁.toSquareMap.sB_sB x)
      exact turn_turn_ne (b := fun l => φ ∘ b l) G₁ h3₁ hxi (by rw [e', e'])
  have hmark : ¬ G₁.toSquareMap.marked x := fun ⟨l, hl⟩ => (h.isCapBase.mem l).1
    (.inl (regionSet_subset_outer_of_free (i := i) h₁.isFreeSystem G₁ hxi hl))
  obtain ⟨ψ, c, _, _, _, _, _, _, FF, P, hψ, h₂, hψl, hid, hrim, hf, hc1, hv₂, -, -, -, c₁, c₂, e₃,
    hsq⟩ := exists_cutSquare isStageClass_full (fun h => h.isCrossed) h₁ hij hW₁ G₁ hxi hxj
      (fun l u v h => ⟨(hα l u v h).1, fun hT => (hα l u v h).2 (.inl hT)⟩) hback
        (canPush_beyond (M := G₁.toSquareMap) hmark)
  refine ⟨ψ ∘ φ, hψ.comp hφ, fun l hl => (hψl l hl).trans (hφl l hl), h₂, FF.frame, FF.old x, c₁,
    c₂, e₃, ?_⟩
  have hold := EdgeIn.old (FF := FF) hf hc1 hv₂ hthree (K := φ '' K \ T)
    fun l u v h => ⟨(hα l u v h).1, fun hT => (hα l u v h).2 (.inl hT)⟩
  obtain ⟨T₁, -, hKT₁, hfr₁⟩ := hW₁.exists_rim
  have himg := EdgeIn.image (φ := ψ) (K := φ '' K)
    (E := frontier (φ '' K) \ (range (φ ∘ b i) ∪ range (φ ∘ b j))) (fun l u v h =>
      ⟨(hold l u v h).1, fun hz => Set.disjoint_left.1 hKT₁ (hold l u v h)
        ((hfr₁ hz.1).resolve_left hz.2)⟩) ?_ ?_
  · rw [image_comp]
    exact hsq fun l u v h => ⟨(himg l u v h).1, .inl (hold l u v h)⟩
  · rw [FF.coe_old]
    exact hid _ fun hs => by
      linarith [(c.alpha_iff _ hs).1 x.1.2.1, (c.beta_iff _ hs).1 x.1.2.2]
  · rw [← ψ.image_frontier, betaUnion_stageSystem]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzc : z ∈ range (φ ∘ b i) ∪ range (φ ∘ b j)
    · rcases hzc with ⟨s, rfl⟩ | ⟨s, rfl⟩
      exacts [.inl (.inr (mem_iUnion.2 ⟨i, s, rfl⟩)), .inl (.inr (mem_iUnion.2 ⟨j, s, rfl⟩))]
    · exact .inr ((hid z (hrim z ⟨hz, hzc⟩)).self_of_nhds.symm ▸ ⟨hz, hzc⟩)

end FurtherProofs.BorderedSlides

end
