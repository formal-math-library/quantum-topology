/-
The lowest cohomology of the direct image of a module of a fibre.
-/
import Canon.Lemmas.LanglandsSatake.Fibre.DegreeBounds
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Direct images of the modules of a fibre in a family

Let `f : X ⟶ Y` and `f₀ : X₀ ⟶ Y₀` be maps and `i' : X₀ ⟶ X`, `i : Y₀ ⟶ Y` closed immersions over
them, as the fibre of a family. For a holonomic module `K` on `X₀` the cohomology of
`f_* (i'_* K)` is `i_*` of that of `f₀_* K`. So the bounds and the lowest cohomology of a family
on the modules of a fibre are those of the fibre, whatever the relative dimensions.

## Main results

* `LanglandsSatake.nonempty_homology_directImage_closedImmersion_iso`
* `LanglandsSatake.nonempty_homology_directImage_fibre_iso`
* `LanglandsSatake.isGE_directImage_fibre`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Direct image along a closed immersion commutes with cohomology. -/
theorem nonempty_homology_directImage_closedImmersion_iso {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsClosedImmersion f.left]
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (b : ℤ) [K.IsLE b]
    (q : ℤ) :
    Nonempty ((homologyFunctor _ q).obj ((directImage f).obj K) ≅
      (pushforwardDModule f).obj ((homologyFunctor _ q).obj K)) := by
  have hf : Topology.IsClosedEmbedding f.left.base := f.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact ⟨(homologyFunctor _ q).mapIso ((directImageIsoEmbeddingImage f hf hflat).app
    ⟨K, ⟨b, inferInstance⟩⟩) ≪≫
      ((transferBimoduleLeft f).embeddingImage.mapDerivedHomologyIso q).app K⟩

variable [IsAlgClosed k] (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {X X₀ Y Y₀ : SmoothVariety k} (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀) (i' : X₀ ⟶ X) (i : Y₀ ⟶ Y)
  [IsClosedImmersion (toSchemeHom i')] [IsClosedImmersion (toSchemeHom i)]
  (hsq : i' ≫ f = f₀ ≫ i)

include I hsq in
/-- **The cohomology of a family on a module of a fibre** is the direct image of that of the
fibre. -/
theorem nonempty_homology_directImage_fibre_iso
    {K : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)} (hK : IsHolonomicDModule K)
    (q : ℤ) :
    haveI := X.property.1
    haveI := Y.property.1
    haveI := X₀.property.1
    haveI := Y₀.property.1
    Nonempty ((homologyFunctor _ q).obj ((directImage f.hom).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule i'.hom).obj K))) ≅
      (pushforwardDModule i.hom).obj ((homologyFunctor _ q).obj ((directImage f₀.hom).obj
        ((singleFunctor _ 0).obj K)))) := by
  have := X.property.1
  have := Y.property.1
  have := X₀.property.1
  have := Y₀.property.1
  have : IsClosedImmersion i'.hom.left := ‹IsClosedImmersion (toSchemeHom i')›
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso i'.hom K
  obtain ⟨c₁⟩ := I.nonempty_pushComp i' f
  obtain ⟨c₂⟩ := I.nonempty_pushComp f₀ i
  let H : Hol.{w} X₀ := ⟨(singleFunctor _ 0).obj K, holonomicComplexes_of_module hK⟩
  let e := (holonomicComplexes Y.obj).ι.mapIso
    ((c₁ ≪≫ eqToIso (congrArg P.holPush hsq) ≪≫ c₂.symm).app H)
  obtain ⟨⟨-, b, hb⟩, -⟩ := ((P.holPush f₀).obj H).property
  obtain ⟨t⟩ := nonempty_homology_directImage_closedImmersion_iso i.hom
    ((P.holPush f₀).obj H).obj b q
  exact ⟨(homologyFunctor _ q).mapIso ((directImage f.hom).mapIso s.symm ≪≫ e) ≪≫ t⟩

include I hsq in
/-- **The lower bound of a fibre** bounds the family on its modules. -/
theorem isGE_directImage_fibre
    {K : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)} (hK : IsHolonomicDModule K)
    (n : ℤ) :
    haveI := X.property.1
    haveI := Y.property.1
    haveI := X₀.property.1
    haveI := Y₀.property.1
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K)).IsGE n →
      ((directImage f.hom).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule i'.hom).obj K))).IsGE n := by
  have := X.property.1
  have := Y.property.1
  have := X₀.property.1
  have := Y₀.property.1
  intro h
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion i.hom
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage
    i.hom.left.isClosedEmbedding
  have : (pushforwardDModule i.hom).PreservesZeroMorphisms :=
    inferInstanceAs ((transferBimoduleLeft i.hom).embeddingImage).PreservesZeroMorphisms
  refine (isGE_iff _ _).2 fun q hq => ?_
  obtain ⟨t⟩ := nonempty_homology_directImage_fibre_iso P I f f₀ i' i hsq hK q
  exact ((pushforwardDModule i.hom).map_isZero (isZero_of_isGE _ n q hq)).of_iso t

end LanglandsSatake

end
