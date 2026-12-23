/-
Dots of towers on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableEmbeddings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LinkDots

/-!
# Dots on the towers of a cable

On the classes of labelled states the map of a dot between towers of a cable is that of a dot of the
diagram.

## Main results

* `FoamCat.TangleMarking.exists_isGeneratorMap_dot`: dots have maps.
* `FoamCat.CableComparison.stagesClass_dot`: on labelled states they are dots.
-/

open CategoryTheory BarNatan
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ}

/-- **Dots have maps** in every normalisation. -/
theorem TangleMarking.exists_isGeneratorMap_dot {u v : List Bool} {T : FramedTangle r u v}
    (M : TangleMarking T) {ν : Option (ℤ → ℤ × ℤ)} {m : Fin r → ℕ} {i : Fin r} {a : ℕ}
    (ha : a < m i) {t : Fin r → ℤ} (hX : towerAfter u.length (M.colourTower t m ν) = v.length)
    (hY : towerAfter u.length (M.colourTower (t - Pi.single i 2) m ν) = v.length) :
    ∃ f : towerObj k _ _ hX ⟶ towerObj k _ _ hY,
      M.IsGeneratorMap .dot t (t - Pi.single i 2) m m i a hX hY f := by
  obtain ⟨f, hf⟩ := M.exists_isDotMap (k := k) t (t - Pi.single i 2) m i ha (by simp)
    (fun j hj => by simp [hj]) (M.towerAfter_colourTower t m) (M.towerAfter_colourTower _ m)
  exact ⟨_, TangleMarking.IsGeneratorMap.headHom (g := .dot) rfl rfl hf⟩

variable {T : FramedTangle r [] []} {S : CableSetting T} {m : Fin r → ℕ} {i : Fin r}

/-- **The map of a dot on the towers** is that of a dot of the diagram. -/
theorem CableComparison.stagesClass_dot (C : FramedComparison k S m) {t t' : Fin r → ℤ} {f}
    (hf : S.marking.IsGeneratorMap .dot t t' m m i 0 (S.towerAfter_stages t m)
      (S.towerAfter_stages t' m) f) {q : MarkedPoint (S.framedCode m).toUnorientedDiagram}
    (hq : C.reading.LiesOn (cableLevel T.layers (segmentBase T.layers m) (S.marking.point i).1,
      S.marking.markedStrand m i 0) q) (p : ℤ × ℤ) (v) :
    C.stagesClass t' p ((tautologicalHomology k).map f p v) =
      pointClassMap k (mirrorDrawn (S.cable arePlaces_copyRadius)) q (C.stagesClass t p v) := by
  obtain ⟨F, rfl, h⟩ := C.dot hf
  refine (towerClass_comp (C.isStateComparison t) (C.isStateComparison t') F p v).trans ?_
  have h0 : stageOffset (S.stages t m) (junctionPosition (S.marking.point i).1) =
      cableLevel T.layers (segmentBase T.layers m) (S.marking.point i).1 :=
    S.marking.stageOffset_colourTower t m _ (S.marking.exists_point_strand i).1 (Nat.zero_le 1)
  have e : carryStates (C.isStateComparison t) (C.states t') F.f = pointDot k (S.framedCode m) q :=
    (C.isStateComparison t).hom_ext fun l v => by
      rw [carryStates_apply, h q (by rwa [h0])]
  simp only [e]
  rfl

end FoamCat

end
