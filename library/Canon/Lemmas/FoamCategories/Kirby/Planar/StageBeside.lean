/-
Canonical classes of a planar stage in a block with a layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStack
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftedBlock

/-!
# Canonical classes in blocks

When the middle and one outer stage of a block move to a planar word followed by crossings, maps
of the other outer stage are seen beside that planar word, as crossings have inverses for
stacking.  So canonical classes of the outer stages stay nonzero in a block without circles.

## Main results

* `FoamCat.bijective_whiskerRight`: whiskering with an invertible arrow on the right.
* `FoamCat.exists_pairCrossingIso`: two stages as a planar stage and crossings.
-/

open CategoryTheory Limits BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k]

/-- Whiskering on the right with an arrow that has an inverse for stacking is bijective. -/
theorem bijective_whiskerRight {a b c : ℕ} {P P' : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩}
    (C : (⟨b⟩ : TangleBicat k) ⟶ ⟨c⟩) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (TangleKom.stack C' C).1 (straightKom k b).1)
    (e' : HomotopyEquiv (TangleKom.stack C C').1 (straightKom k c).1) :
    Function.Bijective fun η : P ⟶ P' => η ▷ C := by
  have hmap : ∀ f : P.1 ⟶ P'.1, (toHtpy.map f : P ⟶ P') ▷ C =
      toHtpy.map (stackHom (𝟙 C.1) f) := fun f =>
    (congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)
  refine ⟨fun η η' hη => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := toHtpy.map_surjective η
    obtain ⟨f', rfl⟩ := toHtpy.map_surjective η'
    exact stackAbove_injective C C' e ((hmap f).symm.trans (hη.trans (hmap f')))
  · obtain ⟨f, hf, -⟩ := stackAbove_bijective (X := P) (X' := P') C C' e e' g
    exact ⟨toHtpy.map f, (hmap f).trans hf⟩

variable {n m e c : ℕ} {y z : TowerStage} {P C : List PlanarPiece}

/-- **Two stages whose word moves to a planar word and crossings.** -/
theorem exists_pairCrossingIso (hy : towerAfter m [y] = e) (hz : towerAfter e [z] = c)
    (hP : IsPlanarWord m c P) (hC : IsCrossingWord c C)
    (hm : WordMove m (y.word ++ z.word) (P ++ C)) :
    let d : ℤ := (wordCrossings (y.word ++ z.word) / 2 : ℕ)
    Nonempty (towerArrow k m [y] hy ≫ towerArrow k e [z] hz ≅
      towerArrow k m [(y.hShift + z.hShift + d, y.qShift + z.qShift + d, P)] hP.after ≫
        towerArrow k c [TowerStage.balanced C] hC.wordAfter_eq) := by
  intro d
  have h₁ : towerAfter m [y, z] = c := by rw [towerAfter_stage_cons, hy, hz]
  have h₂ : towerAfter m [(y.hShift + z.hShift + d, y.qShift + z.qShift + d, P),
      TowerStage.balanced C] = c := by
    rw [towerAfter_stage_cons]
    exact (congrArg (fun t => towerAfter t [TowerStage.balanced C]) hP.after).trans hC.wordAfter_eq
  rw [towerArrow_pair y z hy hz h₁,
    towerArrow_pair (y.hShift + z.hShift + d, y.qShift + z.qShift + d, P) (TowerStage.balanced C)
      hP.after hC.wordAfter_eq h₂]
  have hpar : wordCrossings (y.word ++ z.word) % 2 = wordCrossings C % 2 := by
    rw [wordCrossings_mod_two hm, wordCrossings_append, hP.crossings, Nat.zero_add]
  obtain ⟨i⟩ := nonempty_iso_stages (k := k) (S := [y, z])
    (S' := [(y.hShift + z.hShift + d, y.qShift + z.qShift + d, P), TowerStage.balanced C])
    (.of_wordMove (by simpa [stagesWord, TowerStage.balanced] using hm)) h₁ h₂
    (by
      have hP0 := hP.crossings
      simp only [stagesHShift, stagesWord, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, TowerStage.balanced,
        TowerStage.hShift, TowerStage.word, wordCrossings, List.map_append, List.sum_append,
        d] at hpar hP0 ⊢
      omega)
    (by
      simp only [stagesHShift, stagesQShift, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, TowerStage.balanced, TowerStage.hShift, TowerStage.qShift]
      omega)
  exact ⟨tangleKomIso i⟩

end FoamCat

end
