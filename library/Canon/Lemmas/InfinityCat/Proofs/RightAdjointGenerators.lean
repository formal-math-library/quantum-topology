import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Right adjoints out of compactly generated stable infinity-categories

A functor of stable infinity-categories that preserves small colimits has a right adjoint as soon
as its source is cocomplete, locally small and detected by a small family of compact objects, and
the maps out of the images of these objects form small sets: the target need not be locally
small.  Indeed the functor of homotopy categories has a right adjoint, by Brown representability,
and this suffices.  For sheaves this gives pushforward to an affine from a fibre product over
which only the maps out of the structure sheaf are known to be small.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `InfinityCat.exists_adjunction_of_generators`: the right adjoint.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory InfinityFoundations CategoryTheory.Triangulated

namespace InfinityCat

variable {C D : SSet.QCat.{u}}

variable [UnivLE.{w, u}] [HasShift (hoFunctor.obj C.obj) ℤ] [HasZeroObject (hoFunctor.obj C.obj)]
  [Preadditive (hoFunctor.obj C.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj C.obj)] [CategoryTheory.IsTriangulated (hoFunctor.obj C.obj)]
  [HasShift (hoFunctor.obj D.obj) ℤ] [HasZeroObject (hoFunctor.obj D.obj)]
  [Preadditive (hoFunctor.obj D.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj D.obj)]

/-- **A functor that preserves small colimits out of a compactly generated stable
infinity-category has a right adjoint** if the maps out of the images of the generators form
small sets. -/
theorem exists_adjunction_of_generators
    (φ : SuspensionIso C.obj (shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C.obj), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (ψ : SuspensionIso D.obj (shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)))
    (hdist' : ∀ T : Triangle (hoFunctor.obj D.obj), T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hcC : SSet.IsCocomplete.{w} C.obj) (hlC : HasSmallFillers.{w} C.obj) (F : C ⟶ D)
    (hF : SSet.PreservesSmallColimits.{w} F.hom) {ι : Type w} (s : ι → C.obj _⦋0⦌)
    (hs : ∀ i, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (s i))
    (hdet : ∀ X : hoFunctor.obj C.obj,
      (∀ (i : ι) (n : ℤ) (f : (hoObj (s i))⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hsmall : ∀ (i : ι) (d : D.obj _⦋0⦌),
      Small.{w} (hoObj (F.hom.app _ (s i)) ⟶ hoObj d)) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  obtain ⟨_, hTr⟩ := exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  have : HasCoproducts.{w} (hoFunctor.obj C.obj) := DiscreteDiagram.hasCoproducts hcC
  have : LocallySmall.{w} (hoFunctor.obj C.obj) := ⟨fun X Y => by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C.obj) X
    obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C.obj) Y
    exact hlC.small_hom a b⟩
  have : ∀ J : Type w,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F.hom).toFunctor :=
    DiscreteDiagram.preservesCoproducts F.hom hcC fun S _ =>
      hF' _ fun _ => small_map (β := S) (Equiv.refl _)
  let L := (hoFunctor.map F.hom).toFunctor
  have : ∀ (i : ι) (n : ℤ) (Y : hoFunctor.obj D.obj),
      Small.{w} (L.obj ((hoObj (s i))⟦n⟧) ⟶ Y) := fun i n Y => by
    obtain ⟨d, hd⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj D.obj)
      ((shiftFunctor (hoFunctor.obj D.obj) (-n)).obj Y)
    have : Small.{w} (L.obj (hoObj (s i)) ⟶ (shiftEquiv (hoFunctor.obj D.obj) n).inverse.obj Y) :=
      hd ▸ hsmall i d
    exact small_map ((((L.commShiftIso n).app (hoObj (s i))).homCongr (Iso.refl Y)).trans
      ((shiftEquiv (hoFunctor.obj D.obj) n).toAdjunction.homEquiv _ Y))
  have hL : L.IsLeftAdjoint :=
    isLeftAdjoint_of_compact_generators (F := L) (fun i => hoObj (s i))
      (fun i => @StableGeneration.factorsFiniteSums_of_isCardinalCompact C.obj _ _
        (inferInstanceAs (Preadditive (hoFunctor.obj C.obj)))
        (inferInstanceAs (HasZeroObject (hoFunctor.obj C.obj))) hcC _ (hs i)) hdet
  have : (Truncated.mapHomotopyCategory ((truncation 2).map F.hom)).IsLeftAdjoint := hL
  exact exists_adjunction_of_isLeftAdjoint F
    (fun n => hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance)
    fun n => hF' _ fun _ => inferInstance

end InfinityCat
