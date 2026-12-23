import Canon.Lemmas.LanglandsSatake.Exact.CostalkPoints

/-!
# Complexes without costalks outside an immersed subvariety

A holonomic complex with no costalks outside an immersed subvariety is the direct image of its
restriction to the subvariety.

## Main results

* `LanglandsSatake.nonempty_push_pull_iso_of_isImmersion`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry
open ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I

/-- A holonomic complex with no costalks outside an open is the direct image of its restriction. -/
theorem isIso_openAdjunction_unit_app {X : SmoothVariety k} (W : X.obj.left.Opens) (A : Hol.{w} X)
    (hA : ∀ x : point ⟶ X, pointImage x ∉ W → IsZero ((P.holPull x).obj A)) :
    IsIso ((P.holOpenAdjunction (openInclusion X W)).unit.app A) := by
  obtain ⟨C, g, h, hT⟩ :=
    distinguished_cocone_triangle ((P.holOpenAdjunction (openInclusion X W)).unit.app A)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_isZero_pull P fun x => ?_)
  refine Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hT) ?_
  by_cases hx : pointImage x ∈ W
  · exact isIso_pull_map_unit P W A x hx
  · exact ⟨0, (hA x hx).eq_of_src _ _,
      (isZero_pull_push_openInclusion P I W _ x hx).eq_of_src _ _⟩

/-- **A holonomic complex with no costalks outside an immersed subvariety** is the direct image of
its restriction. -/
theorem nonempty_push_pull_iso_of_isImmersion {S X : SmoothVariety k} (i : S ⟶ X)
    [IsImmersion (toSchemeHom i)] (A : Hol.{w} X)
    (hA : ∀ x : point ⟶ X, pointImage x ∉ Set.range (toSchemeHom i) →
      IsZero ((P.holPull x).obj A)) :
    Nonempty ((P.holPush i).obj ((P.holPull i).obj A) ≅ A) := by
  let V : X.obj.left.Opens := (toSchemeHom i).coborderRange
  let j := openInclusion X V
  let c : S ⟶ restrictOpen X V := ObjectProperty.homMk (Over.homMk (toSchemeHom i).liftCoborder
    ((Scheme.Hom.liftCoborder_ι_assoc (toSchemeHom i) X.obj.hom).trans (Over.w i.hom)))
  have hc : c ≫ j = i :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.Hom.liftCoborder_ι (toSchemeHom i)))
  have : IsClosedImmersion (toSchemeHom c) :=
    inferInstanceAs (IsClosedImmersion (toSchemeHom i).liftCoborder)
  have h₁ := isIso_openAdjunction_unit_app P I V A fun x hx => hA x fun hx' => hx (by
    obtain ⟨s, hs⟩ := hx'
    exact hs ▸ subset_coborder ⟨s, rfl⟩)
  obtain ⟨e₁⟩ := nonempty_push_pull_iso_of_support P I c ((P.holPull j).obj A) fun x hx => by
    obtain ⟨e⟩ := P.nonempty_holPullComp x j
    refine (hA (x ≫ j) fun hx' => hx ?_).of_iso (e.app A)
    obtain ⟨s, hs⟩ := hx'
    refine ⟨s, V.ι.isEmbedding.injective ?_⟩
    exact (congrArg (fun f => toSchemeHom f s) hc).trans hs
  obtain ⟨e₂⟩ := I.operations.nonempty_pullComp_eq c j hc
  obtain ⟨e₃⟩ := I.operations.nonempty_pushComp_eq c j hc
  exact ⟨(P.holPush i).mapIso (e₂.app A).symm ≪≫ (e₃.app _).symm ≪≫ (P.holPush j).mapIso e₁ ≪≫
    (asIso ((P.holOpenAdjunction j).unit.app A)).symm⟩

end LanglandsSatake

end
