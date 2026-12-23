/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.FullyFaithfulMembers
import Canon.Lemmas.InfinityCat.CoherentFamilyPostcomposite
import Canon.Lemmas.InfinityCat.Proofs.MonicTransformation
import Canon.Lemmas.Supplements.PresentableMorita.Spans
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# Families of fully faithful functors are monic

In the coherent nerve of a simplicial category with Kan complexes as mapping objects the arrow of a
map is monic if composition with the map is an equivalence of mapping objects onto path components.
So a family of fully faithful functors is a monic arrow between families of infinity-categories.

## Main results

* `InfinityCat.isMonicArrow_nerveEdge`: monic arrows of a coherent nerve.
* `InfinityCat.CatInftyTimes.isMonicArrow_homOfMembers`: families of fully faithful functors.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve
  FurtherTheory.AnimatedEquivalence
open Supplements (IsComponentEquivalence)

namespace InfinityCat

/-- An equivalence onto path components lifts to one in a larger universe. -/
theorem isComponentEquivalence_uliftFunctor_map {X Y : SSet.{v}} {f : X ⟶ Y}
    (hf : IsComponentEquivalence f) : IsComponentEquivalence (SSet.uliftFunctor.{u, v}.map f) := by
  obtain ⟨V, w, j, rfl, hw, hj⟩ := hf
  exact ⟨_, _, _, (SSet.uliftFunctor.{u, v}.map_comp w j).symm,
    SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map hw,
    fun _ _ _ h => ULift.ext _ _ (hj.1 _ (congrArg ULift.down h)), fun s v ⟨t, ht⟩ =>
      have ⟨r, hr⟩ := hj.2 s.down v ⟨t.down, congrArg ULift.down ht⟩
      ⟨ULift.up r, ULift.ext _ _ hr⟩⟩

/-- **Monic arrows of a coherent nerve**: the arrow of a map is monic if composition with the map is
an equivalence of mapping objects onto path components. -/
theorem isMonicArrow_nerveEdge {C : Type u} [Category.{v} C] [SimplicialCategory C]
    [∀ X Y : C, KanComplex (sHom X Y)] {X Y : C} (f : X ⟶ Y)
    (hf : ∀ Z : C, IsComponentEquivalence (eHomWhiskerLeft SSet Z f)) :
    IsMonicArrow (CoherentNerve.nerveEdge f) := by
  intro b
  obtain ⟨Z, rfl⟩ : ∃ Z : C, b = CoherentNerve.vertexOf Z := ⟨_, eq_vertexOf_obj b⟩
  have (T : C) : KanComplex (liftedHom Z T) := (SSet.Ulift.kanComplex_iff _).2 inferInstance
  have (T : C) : KanComplex (SSet.mapSpace (SimplicialNerve C)
      (CoherentNerve.vertexOf Z) (CoherentNerve.vertexOf T)) :=
    underObjects.kanComplex_mapSpace _ _
  have hu (T : C) : InfinityFoundations.IsHomotopyEquivalence (mappingUnit Z T) :=
    isHomotopyEquivalence_of_isWeakEquivalence (isWeakEquivalence_mappingUnit Z T)
  obtain ⟨s, h₁, h₂⟩ := hu X
  refine ⟨s ≫ SSet.uliftFunctor.{u, v}.map (eHomWhiskerLeft SSet Z f) ≫ mappingUnit Z Y,
    fun K g => ?_, ?_⟩
  · have h : MapSpace.cls ((g ≫ s) ≫ mappingUnit Z X) = MapSpace.cls g := by
      have := MapSpace.comp_cls_eq ((MapSpace.nonempty_homotopy_iff _ _).1 h₂) g
      rwa [Category.comp_id, ← Category.assoc] at this
    refine Eq.trans ?_ ((cls_mappingUnit_comp_constCls (g ≫ s) f).symm.trans
      (congrArg (· ≫ constCls K (CoherentNerve.nerveEdge f)) h))
    simp only [Category.assoc]
  · exact ((isComponentEquivalence_of_isHomotopyEquivalence (hu Y)).comp_iff.2
      (isComponentEquivalence_uliftFunctor_map (hf Z))).comp_left
        (IsHomotopyEquivalence.isWeakEquivalence ⟨mappingUnit Z X, h₂, h₁⟩)

/-- **Families of fully faithful functors are monic**: composition with one is an equivalence onto
path components of the mapping spaces of families of infinity-categories. -/
theorem CatInftyTimes.isMonicArrow_homOfMembers {m : ℕ} {X Y : Fin m → CatObj.{u}}
    {j : ∀ i, (X i).carrier ⟶ (Y i).carrier} (hj : ∀ i, IsFullyFaithful (j i))
    {c d : CatInftyTimes.{u} _⦋0⦌} (e : Edge c d)
    (he : e.edge = (CoherentNerve.nerveEdge (CatFamily.homOfMembers j)).edge) : IsMonicArrow e := by
  let n := CoherentNerve.nerveEdge (CatFamily.homOfMembers j)
  obtain rfl : _ = c := n.src_eq.symm.trans ((congrArg _ he.symm).trans e.src_eq)
  obtain rfl : _ = d := n.tgt_eq.symm.trans ((congrArg _ he.symm).trans e.tgt_eq)
  obtain rfl : e = n := Edge.ext he
  exact isMonicArrow_nerveEdge _ fun Z =>
    CatFamily.isComponentEquivalence_eHomWhiskerLeft_homOfMembers Z hj

end InfinityCat
