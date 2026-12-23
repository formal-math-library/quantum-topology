/-
The stages with a pocket between two given lower circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.GateStages
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Nested
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves

/-!
# Stages with pockets

In a based stage with a pocket two fingers, one inside the other, make a pocket between the same
lower circles in the region of the old one.  So the pocket becomes a gate in this region.

## Main results

* `FurtherProofs.BorderedSlides.IsSquareModelled.double`: the two fingers.
* `FurtherProofs.BorderedSlides.isPocketClass`: the maps of stages are a class for the algorithm
  that makes a pocket a gate.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {Q : Set (Capped C H)}
  {x y : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} {L : LineMap} {t : L.toMap.Dart}

/-- The new darts of a finger lie on the lower circle that it crosses. -/
theorem stageCurves_alpha_new {b b' : Fin H.genus → Circle → Capped C H}
    {G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation}
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation}
    {i j : Fin (curveCount C H)} {u₁ u₂ : ℝ} {v v' : Bool}
    (FF : c.FingerFrame G (stageSystem γ b' w) i j u₁ u₂ v v') {a : (stageSystem γ b w).Dart}
    (ha : G.OnEdge true j u₂ v' a) (q : Bool × Bool × Bool) :
    (stageCurves FF.frame).alpha (FF.new q) = (stageCurves G).alpha a := by
  obtain ⟨-, s, σ, -, -, hd⟩ := ha
  refine congrArg (lowerIndex C H) ?_
  rw [hd.sideOf_eq, (FF.dartAt_alpha q.1 q.2.1 q.2.2).sideOf_eq]

/-- **Two fingers, one inside the other,** make a pocket between the same lower circles in the
region of the old one. -/
theorem IsSquareModelled.double (hL : IsSquareModelled γ w b₀ ρ Q x y L t) (hg : IsPocket L t)
    {s a : L.toMap.Dart} (h₁ : L.toMap.CanPush s fun _ : Fin 1 => a) {e : Bool}
    (h₂ : (poked h₁).CanPush (tipDart h₁ e false) fun _ : Fin 1 => .inl (L.toMap.sB t))
    (hsa : L.toMap.SameFace s a) (hat : a = L.toMap.fA t ∨ a = L.toMap.sA (L.toMap.fA t))
    (hd : (poked h₁).SameFace (tipDart h₁ e false) (.inl (L.toMap.sB t))) (free : ¬ L.fixedB s)
    (hs : s ∉ gate L.toMap t) (hs' : L.toMap.fB s ∉ gate L.toMap t) :
    IsSquareModelled γ w b₀ ρ Q x y ((L.poke h₁).poke h₂) (.inl (tipDart h₁ e true)) := by
  obtain ⟨b, hb, hp, G, g, d, rfl, hQ, hx, hy⟩ := hL
  obtain ⟨s, rfl⟩ := g.toEquiv.surjective s
  obtain ⟨a, rfl⟩ := g.toEquiv.surjective a
  obtain ⟨b₁, hb₁, hp₁, c, i, j, u₁, u₂, v, v', FF, g₁, hf, hst, hsa', ht, ha, h0, h1, hold,
    hnew⟩ := exists_stageFinger hb hp g h₁ hsa free
  obtain ⟨b₂, hb₂, hp₂, c', i', j', u₁', u₂', r, r', FF', g₂, hf', hst', -, ht', ha', h0', -, hold',
    hnew'⟩ := exists_stageFinger hb₁ hp₁ g₁ h₂ hd id
  have hback : ∀ z, g.symm.toEquiv (g.toEquiv z) = z := g.toEquiv.symm_apply_apply
  rw [hback] at hst hsa' ht ha
  rw [show g₁.symm.toEquiv (tipDart h₁ e false) = FF.new _ from
    g₁.toEquiv.symm_apply_eq.2 (hnew e true false).symm] at hst' ht'
  rw [show g₁.symm.toEquiv (.inl (L.toMap.sB (g.toEquiv d))) = FF.old (G.toSquareMap.sB d) from
    g₁.toEquiv.symm_apply_eq.2 ((hold _).trans (congrArg Sum.inl (g.sB d).symm)).symm] at ha'
  have hat₀ : a = G.toSquareMap.fA d ∨ a = G.toSquareMap.sA (G.toSquareMap.fA d) :=
    hat.imp (fun h => g.toEquiv.injective (h.trans (g.fA d))) fun h =>
      g.toEquiv.injective (h.trans ((congrArg L.toMap.sA (g.fA d)).trans (g.sA _)))
  have hreg : dartRegion G.isTransverse (G.toSquareMap.fA a) = dartRegion G.isTransverse d := by
    rcases hat₀ with rfl | rfl
    · rw [G.toSquareMap.fA_fA]
    · rw [← G.toSquareMap.sA_fA, G.toSquareMap.fA_fA]
      exact G.dartRegion_edgeStep true d
  have hlab : (stageCurves G).alpha a = (stageCurves G).alpha d := by
    rcases hat₀ with rfl | rfl
    · exact (stageCurves G).alpha_fA d
    · exact ((stageCurves G).alpha_sA _).trans ((stageCurves G).alpha_fA d)
  have hgate : ∀ {z}, g.toEquiv z ∉ gate L.toMap (g.toEquiv d) →
      dartRegion G.isTransverse (G.toSquareMap.fA a) ≠ dartRegion G.isTransverse z := fun hz h =>
    hz (mem_of_dartRegion_eq hp g (fun _ h => sA_mem_gate.2 h) (fun _ h => hg.sB_mem_gate.2 h)
      (.inl rfl) ((g.marked d).not.1 hg.not_marked) (h.symm.trans hreg))
  have hD := (hold' _).trans (congrArg Sum.inl (hnew e true true))
  refine ⟨b₂, hb₂, hp₂, FF'.frame, g₂, _, hD, ?_, ?_, ?_⟩
  · exact (regionSet_old_tip_subset hf FF h0 h1 ht ha hst hsa' (hgate hs)
      (hgate (g.fB s ▸ hs')) hf' FF' h0' ht' hst').trans (hreg ▸ hQ)
  · rw [FF'.coe_old, ← stageCurves_alpha_eq_iff FF.frame, stageCurves_alpha_new FF ha, hlab]
    exact (stageCurves_alpha_eq_iff G).2 hx
  · rw [show FF'.frame.toSquareMap.sB _ = FF'.new _ from g₂.toEquiv.injective
      ((g₂.sB _).symm.trans ((congrArg _ hD).trans
        ((sB_of_fingers h₁ h₂).trans (hnew' true false true).symm))),
      ← stageCurves_alpha_eq_iff FF'.frame, stageCurves_alpha_new FF' ha',
      stageCurves_alpha_eq_iff FF.frame, FF.coe_old]
    exact hy

/-- **The maps of stages with a pocket** in `Q` between two lower circles are a class for the
algorithm that makes it a gate. -/
theorem isPocketClass : IsPocketClass (IsSquareModelled γ w b₀ ρ Q x y) where
  isCoveredAcross hL := isFingerClass_isModelled.isCoveredAcross hL.isModelled
  fixedA hL := isFingerClass_isModelled.fixedA hL.isModelled
  fixedB_fB hL := isFingerClass_isModelled.fixedB_fB hL.isModelled
  double hL hg _ _ h₁ _ h₂ := hL.double hg h₁ h₂

end FurtherProofs.BorderedSlides
