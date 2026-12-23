/-
The stages with a gate between two given lower circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.LineMaps
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Algorithm
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.KeptRegions
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.StageFinger

/-!
# Stages with gates

In a based stage with a gate a finger off the gate keeps the region of its square.  So the algorithm
around a gate leads to a stage of bigons and squares with a gate whose square lies in a given set.

## Main definitions

* `FurtherProofs.BorderedSlides.IsSquareModelled`: the maps of stages with a face in a given set.

## Main results

* `FurtherProofs.BorderedSlides.isGateClass`: with gates these maps are a class for the algorithm
  around a gate.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ b : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H}

/-- The map of a polygonal based stage, up to renaming, with a dart on the lower circle `x` whose
beta edge leads to the lower circle `y` and whose region lies in `Q`. -/
def IsSquareModelled (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ : Fin H.genus → Circle → Capped C H) (ρ : ℝ) (Q : Set (Capped C H))
    (x y : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)) (L : LineMap)
    (t : L.toMap.Dart) : Prop :=
  ∃ b, IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ ∧
    ∃ (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
      (g : (lineMap G).Iso L) (d : (stageSystem γ b (stageBase C H ρ w)).Dart),
      g.toEquiv d = t ∧
      (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d) ⊆ Q ∧
      (d.1 : Capped C H) ∈ range (lowerCircle C H x) ∧
      ((G.toSquareMap.sB d).1 : Capped C H) ∈ range (lowerCircle C H y)

variable {L : LineMap} {t : L.toMap.Dart}

/-- The darts in the region of a dart of an unmarked face are in this face. -/
theorem mem_of_dartRegion_eq (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    (g : (lineMap G).Iso L) {X : Set L.toMap.Dart} (hsA : ∀ x ∈ X, L.toMap.sA x ∈ X)
    (hsB : ∀ x ∈ X, L.toMap.sB x ∈ X) {d d' : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hd : g.toEquiv d ∈ X) (hm : ¬ G.toSquareMap.marked d)
    (h : dartRegion G.isTransverse d' = dartRegion G.isTransverse d) : g.toEquiv d' ∈ X := by
  have hface : G.SameFace d d' := G.sameFace_of_isDisc (hp _ fun l hl => hm ⟨l, hl⟩) h
  refine (hface.mem_iff (T := {z | g.toEquiv z ∈ X}) fun a z hz => ?_).1 hd
  show g.toEquiv _ ∈ X
  cases a
  · exact mem_of_eq_of_mem (g.sB z).symm (hsB _ hz)
  · exact mem_of_eq_of_mem (g.sA z).symm (hsA _ hz)

variable {Q : Set (Capped C H)} {x y : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)}

/-- The maps of the stages. -/
theorem IsSquareModelled.isModelled (hL : IsSquareModelled γ w b₀ ρ Q x y L t) :
    IsModelled γ w b₀ ρ L :=
  let ⟨b, h, hp, G, g, _⟩ := hL
  ⟨b, h, hp, G, ⟨g⟩⟩

/-- **A finger off a gate** keeps the region of its square. -/
theorem IsSquareModelled.poke (hL : IsSquareModelled γ w b₀ ρ Q x y L t) (hg : IsGate L t)
    {s a : L.toMap.Dart} (h : hg.lines.toMap.CanPush s fun _ : Fin 1 => a)
    (hs : L.toMap.SameFace s a) (free : ¬ hg.lines.fixedB s) :
    IsSquareModelled γ w b₀ ρ Q x y (L.poke (hg.canPush h)) (.inl t) := by
  obtain ⟨b, hb, hp, G, g, d, rfl, hQ, hx, hy⟩ := hL
  obtain ⟨b', hb', hp', c, i, j, u₁, u₂, v, v', FF, g', hf, hst, hsa, ht, ha, h0, h1, hold, -⟩ :=
    exists_stageFinger hb hp g (hg.canPush h) hs fun e => free (.inl e)
  refine ⟨b', hb', hp', FF.frame, g', FF.old d, hold d,
    (regionSet_old_subset_of_disjoint hf FF ?_).trans hQ, (FF.coe_old d).symm ▸ hx, ?_⟩
  · refine Set.disjoint_left.2 fun z hzR hz => ?_
    have key : ∀ {d'}, dartRegion G.isTransverse d = dartRegion G.isTransverse d' →
        g.toEquiv d' ∈ gate L.toMap (g.toEquiv d) := fun h' =>
      mem_of_dartRegion_eq hp g (fun _ h => sA_mem_gate.2 h) (fun _ h => hg.sB_mem_gate.2 h)
        (.inl rfl) ((g.marked d).not.1 hg.not_marked) h'.symm
    have hs' : g.toEquiv (g.symm.toEquiv s) = s := g.toEquiv.apply_symm_apply s
    have ha' : g.toEquiv (g.symm.toEquiv a) = a := g.toEquiv.apply_symm_apply a
    rcases eq_dartRegion_of_mem_source h0 h1 ht ha hst hsa hz hzR with ⟨-, h' | h'⟩ | ⟨-, h'⟩
    · exact free (.inr (.inl (hs' ▸ key h')))
    · refine free (.inr (.inr ?_))
      rw [← hs', g.fB]
      exact key h'
    · refine h.not_marked_near 0 (hg.marked_or_mem ?_)
      rw [← ha', g.fA]
      exact key h'
  · have h2 : FF.frame.toSquareMap.sB (FF.old d) = FF.old (G.toSquareMap.sB d) := by
      refine g'.toEquiv.injective ((g'.sB _).symm.trans ?_)
      rw [hold, hold, hg.sB_inl h free (.inl rfl)]
      exact congrArg Sum.inl (g.sB d)
    rw [h2, FF.coe_old]
    exact hy

/-- **The maps of stages with a gate** whose square lies in `Q` are a class for the algorithm around
a gate. -/
theorem isGateClass : IsGateClass (IsModelled γ w b₀ ρ) fun L t =>
    IsGate L t ∧ IsSquareModelled γ w b₀ ρ Q x y L t where
  isFingerClass := isFingerClass_isModelled
  mem hL := hL.2.isModelled
  fixedB_fA := fun ⟨_, _, _, _, _, g, _⟩ z => by
    obtain ⟨d, rfl⟩ := g.toEquiv.surjective z
    rw [g.fA, g.fixedB, g.fixedB]
    exact Iff.rfl
  isGate hL := hL.1
  poke hL _ _ h hs free := ⟨hL.1.poke h free, hL.2.poke hL.1 h hs free⟩

end FurtherProofs.BorderedSlides
