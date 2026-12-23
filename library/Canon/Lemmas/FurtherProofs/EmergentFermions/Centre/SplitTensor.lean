/-
The monoidality cell of a composite half-braiding, read at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitIso
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidality

/-!
# Composite half-braidings at an object

At an object the monoidality cell of a composite of two half-braidings is the composite of theirs:
the reading of `tensorMonoidality` in `Reading/TensorMonoidality` is the isomorphism `splitIso`.

* `FurtherProofs.EmergentFermions.splitIso_tensorMonoidality`: this comparison.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- The reading of a middle factor is determined by that of the composite with trivial ends. -/
theorem core_readSplit_injective {o r : Q} {u : o ⟶ o} {H F : o ⟶ r} {v : r ⟶ r} {a : u ≅ 𝟙 o}
    {c : v ≅ 𝟙 r} {s s' : H ≅ F} (h : readComp a (readComp s c) = readComp a (readComp s' c)) :
    s = s' := by
  have h₁ := congrArg Iso.hom h
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, cancel_epi,
    whiskerLeft_comp, ← whisker_exchange] at h₁
  exact Iso.ext (by simpa [cancel_mono] using h₁)

variable {o p r : Q} {u : o ⟶ o} {H : o ⟶ r} {v : r ⟶ r} {F f f' : o ⟶ p}
  {w : p ⟶ p} {G g g' : p ⟶ r} {η : u ≫ H ≫ v ⟶ F ≫ w ≫ G} {a : u ≅ 𝟙 o} {c : v ≅ 𝟙 r}
  {d : w ≅ 𝟙 p} {eF : F ≅ f} {eG : G ≅ g}

/-- A cell that passes through two factors, read further along the factors. -/
theorem core_readSplit_trans {s : H ≅ f ≫ g}
    (h : Reads η (readComp a (readComp s c)) (readComp eF (readComp d eG)) (passTensorCell f g))
    (i : f ≅ f') (j : g ≅ g') :
    Reads η (readComp a (readComp (s ≪≫ readComp i j) c))
      (readComp (eF ≪≫ i) (readComp d (eG ≪≫ j))) (passTensorCell f' g') := by
  have e : Reads (passTensorCell f g)
      (readComp (Iso.refl _) (readComp (readComp i j) (Iso.refl _)))
      (readComp i (readComp (Iso.refl _) j)) (passTensorCell f' g') := by
    simp only [Reads, readComp, passTensorCell, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom]
    bicategory
  simpa only [Iso.trans_refl] using h.transComp₃ e

/-- The middle factor of a cell between threefold composites with identities, read further. -/
theorem core_readSplit_eq {i : f ≅ f'} {j : g ≅ g'} {s : H ≅ f ≫ g} {s' : H ≅ f' ≫ g'}
    (h : Reads η (readComp a (readComp s c)) (readComp eF (readComp d eG)) (passTensorCell f g))
    (h' : Reads η (readComp a (readComp s' c)) (readComp (eF ≪≫ i) (readComp d (eG ≪≫ j)))
      (passTensorCell f' g')) :
    s ≪≫ readComp i j = s' :=
  core_readSplit_injective (a := a) (c := c) (Iso.ext ((cancel_mono (passTensorCellIso f' g').hom).1
    ((core_readSplit_trans h i j).symm.trans h')))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A}

/-- The monoidality cell of a composite half-braiding at an object. -/
theorem splitIso_tensorMonoidality {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
    {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}
    (Rh : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (Rg : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator g X Y)
    (X Y : LinearModuleEnd k A) (m : M) :
    splitIso k A (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh Rg X Y) m ≪≫
        readComp (readTensorFamily k A h g X (Y.1.obj m))
          (X.1.toPseudofunctor.map₂Iso (readTensorFamily k A h g Y m)) =
      readTensorMonoidal k A h g X Y m (splitIso k A (Rh X Y) (b.1.obj m))
        (splitIso k A (Rg X Y) m) :=
  core_readSplit_eq (Q := M)
    (reads_splitIso k A (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh Rg X Y) m)
    (reads_tensorMonoidality k A h g X Y m Rh Rg (splitIso k A (Rh X Y) (b.1.obj m))
      (splitIso k A (Rg X Y) m) (reads_splitIso k A (Rh X Y) (b.1.obj m))
      (reads_splitIso k A (Rg X Y) m))

end FurtherProofs.EmergentFermions
