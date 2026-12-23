import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ClosedDiagonal
import Canon.Lemmas.FurtherNotions.DerivedSchemes.OpenSubscheme

/-!
# Open subschemes of an affine scheme are smooth and separated

The localisations of the ground ring are smooth over it and are affine charts of every locus of
algebras that contains all algebras over them, for example of the open subschemes of the spectrum.
The map from such a locus to the spectrum is a monomorphism, so its diagonal is an isomorphism.

## Main results

* `FurtherNotions.isAffineMorphismWith_of_isIso`: isomorphisms are affine.
* `FurtherNotions.isAffineMorphismWith_diagonal_of_mono`: monomorphisms are separated.
* `FurtherNotions.exists_smooth_chart`: the localisations are smooth charts.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry Opposite

noncomputable section

namespace FurtherNotions

/-- Isomorphisms are affine, with equivalences as base changes. -/
theorem isAffineMorphismWith_of_isIso {B X Y : SSet.{u}} [Quasicategory B] {q : Y ⟶ B}
    {S : Set (B _⦋1⦌)} (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)
    (hq : leftFibrations q) (f : X ⟶ Y) [IsIso f] : IsAffineMorphismWith q S f := by
  have hfq : leftFibrations (f ≫ q) := MorphismProperty.comp_mem
    leftHornInclusions.{u}.rlp f q (MorphismProperty.rlp_of_isIso _ _) hq
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations hfq
  refine isAffineMorphismWith_of_forall hcomp hinv hq hfq fun y => ?_
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hs := HomInitial.isStronglyInitial_identity y
  let v := (inv (pullback.fst τ f)).app _ (sliceIdentity y)
  have hv : (pullback.fst τ f).app _ v = sliceIdentity y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (pullback.fst τ f)) (op ⦋0⦌)) _
  refine ⟨_, τ, sliceIdentity y, v, (Edge.id (sliceIdentity y)).ofEq rfl hv.symm,
    altSlice.leftFibrations_forget _, hs, SSet.yonedaEquiv_const _,
    (isStronglyInitial_app_iff_of_isIso (pullback.fst τ f) v).1 (hv ▸ hs), ?_⟩
  exact hinv (((Edge.id (sliceIdentity y)).map τ).map q)
    (((isInvertibleEdge_id (sliceIdentity y)).map τ).map q)

variable {k : Type u} [CommRing k]

/-- A prestack whose points are some of the animated algebras has closed diagonal. -/
theorem isAffineMorphismWith_diagonal_of_mono (Y : Prestack k) [Mono Y.proj] :
    IsAffineMorphismWith
      ((fibreProduct Y.proj Y.proj).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ Y.proj)
      (surjections k) (diagonal Y.proj) := by
  have := animatedAlgebras.quasicategory k
  refine (isAffineMorphismWith_absoluteDiagonal_iff Y.property).2 ?_
  exact isAffineMorphismWith_of_isIso surjections_comp edge_mem_surjections_of_isInvertibleEdge
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ Y.property)
      Y.property) _

/-- **The localisation at an element is a smooth affine chart** of every locus of algebras that
contains the algebras in which the element is invertible. -/
theorem exists_smooth_chart [Algebra ℚ k] {P : CommAlgCat.{u} k → Prop}
    {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S} {f : k}
    (hf : ∀ R : CommAlgCat.{u} k, IsUnit (algebraMap k R f) → P R) :
    ∃ y : (algebraLocus P hP).points _⦋0⦌, (algebraLocus P hP).IsAffineOpenPoint y ∧
      animatedAlgebras.IsSmoothOverBase ((algebraLocus P hP).proj.app _ y) ∧
        ∀ x, IsUnit (algebraMap k
            (pointRing (animatedAlgebras.piZero k) (algebraLocus P hP).proj x) f) →
          Nonempty (SSet.Edge y x) := by
  let r (A : (animatedAlgebras k) _⦋0⦌) : pointRing (animatedAlgebras.piZero k) (𝟙 _) A :=
    algebraMap k _ f
  have hr : IsNaturalElement (animatedAlgebras.piZero k) (𝟙 _) r := fun e =>
    (pointMap (animatedAlgebras.piZero k) (𝟙 _) e).hom.commutes f
  obtain ⟨t, e, he, hu, hs⟩ := exists_smooth_localisation
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (animatedAlgebras.ofAlgebra k) (r _)
  have ht : t ∈ Set.univ ∩ unitLocus (animatedAlgebras.piZero k) (𝟙 _) r :=
    ⟨trivial, (congrArg IsUnit (hr e)).mp hu.1⟩
  have hid : leftFibrations (𝟙 (animatedAlgebras k)) := leftHornInclusions.rlp.id_mem _
  have h0 : IsLocalisationAt (animatedAlgebras.piZero k) e (r _) := ⟨he, hu.1, hu.2⟩
  have hinit := IsLocalisationAt.isStronglyInitial_push hid hr (P := Set.univ) (hx := trivial)
    (animatedAlgebras.isStronglyInitial_ofAlgebra.fullSubcomplex _) e h0 ht
  let C : Set ((algebraLocus P hP).points _⦋0⦌) := {x | IsUnit (algebraMap k
    (pointRing (animatedAlgebras.piZero k) (algebraLocus P hP).proj x) f)}
  have hC : IsZariskiOpen (animatedAlgebras.piZero k) (algebraLocus P hP).proj C :=
    (isZariskiOpen_openChart ⊤ f).preimage (animatedAlgebras.piZero k) (Prestack.Hom.points
      (algebraLocusMap hP range_comap_algebraMap_subset fun _ _ => Set.subset_univ _))
  obtain ⟨v, hvt, hv⟩ := isStronglyInitial_fullSubcomplex_of_subset (P := algebraLocusSet P)
    (fun A hA => hf _ hA.2) (R := C) (fun _ => (and_iff_right trivial).symm) hinit
  refine ⟨v.1, ⟨C, hC, v.2, hv⟩, ⟨e.ofEq rfl hvt.symm, hs⟩, fun x hx => ?_⟩
  obtain ⟨d⟩ := hv.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  exact ⟨d.map (InfinityCat.fullSubcomplex _ _).ι⟩

end FurtherNotions

end
