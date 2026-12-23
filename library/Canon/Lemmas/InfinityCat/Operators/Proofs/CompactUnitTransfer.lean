import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Compact generating units along monoidal equivalences

Let `f` be a symmetric monoidal functor whose functor of underlying infinity-categories is an
equivalence onto a stable category with compact generating unit.  Then the unit of the source is
compact in the triangulated homotopy category and detects zero objects there, and that category
is locally small if the one of the target is.

See more: Lurie, *Higher algebra*, Section 1.4.4.

## Main results

* `InfinityCat.Operators.exists_compact_detecting_unit`: the transfer.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory Functor.LaxMonoidal InfinityFoundations CategoryTheory.Triangulated

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C M : SymmetricMonoidalInfinityCategory.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj (underlyingSSet C)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet C))]
  [Preadditive (hoFunctor.obj (underlyingSSet C))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet C))]
  [HasShift (hoFunctor.obj (underlyingSSet M)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet M))]
  [Preadditive (hoFunctor.obj (underlyingSSet M))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet M)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet M))]

/-- **Compact generating units are carried back along monoidal equivalences.** -/
theorem exists_compact_detecting_unit {f : C.total ⟶ M.total}
    (hf : IsSymmetricMonoidalFunctor C M f) (hF : IsEquivalence (underlyingFunctor hf).hom)
    (φ : SuspensionIso (underlyingSSet C)
      (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
    (hdC : ∀ T : Triangle (hoFunctor.obj (underlyingSSet C)),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (ψ : SuspensionIso (underlyingSSet M)
      (shiftFunctor (hoFunctor.obj (underlyingSSet M)) (1 : ℤ)))
    (hdM : ∀ T : Triangle (hoFunctor.obj (underlyingSSet M)),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (hC : IsStableCategory (underlyingSSet C)) (hM : IsStableCategory (underlyingSSet M))
    (hco : SSet.IsCocomplete.{w} (underlyingSSet C))
    {z : (underlyingQCat M).obj _⦋0⦌} (hz : M.IsUnitObject z)
    (hzg : IsCompactGenerator.{w} z)
    [LocallySmall.{w} (hoFunctor.obj (underlyingSSet M))] :
    LocallySmall.{w} (hoFunctor.obj (underlyingSSet C)) ∧
      ∃ o : (underlyingQCat C).obj _⦋0⦌, C.IsUnitObject o ∧
        CompactThick.factorsFiniteSums.{w} (hoFunctor.obj (underlyingSSet C))
          (hoObj (X := underlyingSSet C) o) ∧
        ∀ X : hoFunctor.obj (underlyingSSet C),
          (∀ (n : ℤ) (g : (hoObj (X := underlyingSSet C) o)⟦n⟧ ⟶ X), g = 0) → IsZero X := by
  have := hC.quasicategory
  have := hM.quasicategory
  obtain ⟨o, ho⟩ := exists_unitObject C
  let G : hoFunctor.obj (underlyingSSet C) ⥤ hoFunctor.obj (underlyingSSet M) :=
    (hoFunctor.map (underlyingFunctor hf).hom).toFunctor
  have : G.IsEquivalence := isEquivalence_hoFunctor_map hF
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits
    hF.preservesSmallColimits hM.exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance) hdC hdM
  obtain ⟨i⟩ := nonempty_objColour_iso_unit ho
  obtain ⟨j⟩ := nonempty_objColour_iso_unit hz
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex C)
    (isOperatorCategory_homotopyIndex M) (ofSymMon hf)
  have : (underlyingToColours M).IsEquivalence := isEquivalence_underlyingToColours M
  let e : G.obj (hoObj (X := underlyingSSet C) o) ≅ hoObj (X := underlyingSSet M) z :=
    (underlyingToColours M).preimageIso
      ((underlyingToColoursIso hf).symm.app _ ≪≫ Φ.mapIso i ≪≫
        (Functor.Monoidal.εIso Φ).symm ≪≫ j.symm)
  let : Preadditive ((truncation 2).obj (underlyingSSet C)).HomotopyCategory :=
    ‹Preadditive (hoFunctor.obj (underlyingSSet C))›
  have : HasZeroObject ((truncation 2).obj (underlyingSSet C)).HomotopyCategory :=
    ‹HasZeroObject (hoFunctor.obj (underlyingSSet C))›
  refine ⟨⟨fun a b => small_map (Functor.FullyFaithful.ofFullyFaithful G).homEquiv⟩,
    o, ho, StableGeneration.factorsFiniteSums_of_isCardinalCompact hco
      ((hF.isCardinalCompact_iff _ o).1 (isCardinalCompact_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩
        hzg.1)), fun X hX => ?_⟩
  have h : IsZero (G.obj X) := isZero_of_isCompactGenerator hM hdM hzg fun n g => by
    obtain ⟨g', hg⟩ := G.map_surjective
      ((G.commShiftIso n).hom.app _ ≫ (shiftFunctor _ n).map e.hom ≫ g)
    rw [hX n g', G.map_zero] at hg
    rw [← cancel_epi ((shiftFunctor _ n).map e.hom), ← cancel_epi ((G.commShiftIso n).hom.app _),
      ← hg, comp_zero, comp_zero]
  exact (IsZero.iff_id_eq_zero X).2 (G.map_injective (h.eq_of_src _ _))

end Operators

end InfinityCat
