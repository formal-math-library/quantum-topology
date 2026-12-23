/-
The based stages with a tracked strip are a class in which strips are lengthened.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.LineMaps
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Lengthen
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Sided
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TrackedStage

/-!
# Tracked strips of based stages

The maps of the based stages with a strip whose regions lie in a moved set are closed under fingers
of free edges and under lengthening the strip.

## Main results

* `FurtherProofs.BorderedSlides.isStripClass`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ} {ρ : ℝ}
  {w : Fin n → Capped C H} {b₀ : Fin H.genus → Circle → Capped C H}
  {K : Set (Capped C H)} {i j : Fin H.genus} {L : LineMap} {p pI pJ : L.toMap.Dart → Prop}

/-- The map of a tracked based stage is the map of a based stage. -/
theorem IsTrackedStage.isModelled (hL : IsTrackedStage γ (stageBase C H ρ w) b₀
    (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L p pI pJ) :
    IsModelled γ w b₀ ρ L :=
  let ⟨_, _, hb, G, g, _⟩ := hL
  ⟨_, hb.1, hb.2, G, ⟨g⟩⟩

/-- The two sides of the strip are on free circles. -/
theorem IsTrackedStage.not_fixedB (hL : IsTrackedStage γ (stageBase C H ρ w) b₀
    (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L p pI pJ) {x : L.toMap.Dart}
    (hx : pI x ∨ pJ x) : ¬ L.fixedB x := by
  obtain ⟨φ, -, hb, G, g, -, hI, hJ⟩ := hL
  obtain ⟨d, rfl⟩ := g.toEquiv.surjective x
  rw [g.fixedB]
  intro hd
  obtain ⟨l, hl⟩ := mem_iUnion.1 (show (d.1 : Capped C H) ∈ ⋃ l, range (γ l) from hd)
  exact hx.elim (fun h => Set.disjoint_left.1 (hb.1.isFreeSystem.disjoint_cap l i) hl (hI d h))
    fun h => Set.disjoint_left.1 (hb.1.isFreeSystem.disjoint_cap l j) hl (hJ d h)

/-- **The based stages with a tracked strip** are a class in which strips are lengthened. -/
theorem isStripClass (hρ : ρ < 1) (hij : i ≠ j) {𝒦 : Set (Set (Capped C H))}
    (hcl : ∀ K ∈ 𝒦, IsClosed K) (hwider : ∀ K ∈ 𝒦, ∃ K' ∈ 𝒦, IsWider b₀ i j K K') :
    IsStripClass fun L p pI pJ => ∃ K ∈ 𝒦, IsTrackedStage γ (stageBase C H ρ w) b₀
      (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L p pI pJ where
  isCovered_swap := fun ⟨_, _, hL⟩ => isFingerClass_isModelled.isCovered_swap hL.isModelled
  free := fun ⟨_, _, hL⟩ _ hx => hL.not_fixedB hx
  poke := fun ⟨K, hK, hL⟩ hst _ _ h hta free hbeyond => ⟨K, hK, hL.poke (isStageClass_based hρ)
    (hcl K hK) h hta free (fun hxy => (hst.inside_iff hxy).1) hst.not_marked hbeyond⟩
  lengthen := fun ⟨K, hK, hL⟩ hst _ h hA hx hB hI hJ =>
    let ⟨K', hK', hW⟩ := hwider K hK
    ⟨K', hK', hL.lengthen (isStageClass_based hρ) (fun h => h.1.isCrossed) (hcl K hK) hij hW
      (fun hxy => (hst.inside_iff hxy).1) hst.not_marked h hA hx hB hI hJ⟩

end FurtherProofs.BorderedSlides
