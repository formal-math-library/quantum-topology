import Canon.Lemmas.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.LanglandsSatake.Fibre.SourceChartConstant
import Canon.Lemmas.LanglandsSatake.Fibre.SupportFunctor

/-!
# The supported part of a holonomic complex is the sections with support

On holonomic complexes the sections with support on a closed set, with their inclusion, have the
universal property of the part supported off its complement, as the points decide.

## Main results

* `LanglandsSatake.nonempty_supportFunctor_iso`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

/-- **The part supported off the complement of a closed set is the sections with support on it**,
naturally in holonomic complexes. -/
theorem nonempty_supportFunctor_iso {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat)
    (D : Z.obj.left.Opens) (hD : D = E.compl) :
    Nonempty (supportFunctor I.operations D ⋙ (holonomicComplexes Z.obj).ι ≅
      (holonomicComplexes Z.obj).ι ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z.obj)) := by
  let Γ : Hol.{w} Z ⥤ Hol.{w} Z := (holonomicComplexes Z.obj).lift
    ((holonomicComplexes Z.obj).ι ⋙ derivedSupportedSections E (differentialOperatorSheaf Z.obj))
    fun N => (holSupportedSections E N).property
  let α : Γ ⟶ 𝟭 _ :=
    { app := fun N => holSupportedSectionsι E N
      naturality := fun M N g => (holonomicComplexes Z.obj).hom_ext
        ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).naturality g.hom) }
  have hα : ∀ N, IsSupportPart I.operations D (α.app N) := fun N =>
    isSupportPart_of_points P I _ (vanishesOn_holSupportedSections P I E D hD N) fun x hx =>
      isIso_holPull_map_supportedSectionsι P E N x (not_not.1 fun h => hx (by rw [hD]; exact h))
  let e : Γ ≅ supportFunctor I.operations D :=
    IsSupportPart.natIso (O := I.operations) α hα ≪≫ Functor.leftUnitor _
  exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ Iso.refl _⟩

end LanglandsSatake

end
