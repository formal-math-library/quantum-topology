import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.ComplementaryLemmas.ActionBar
import Canon.Lemmas.AdditionalLemmas.GlobalSections.StrictProducts
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CoproductPairing
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.SpacesTimes
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.FurtherNotions.MappingSpectrum.TensorAdjoint

/-!
# Products of left fibrations

The product of spaces is right adjoint to the diagonal, so a point of a product is a pair of points.
Hence the product of two left fibrations is classified by the product of their functors to spaces.

## Main results

* `InfinityCat.SpacesProduct.exists_adjunction_product`
* `InfinityFoundations.IsClassifiedBySpaces.tensorHom`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SimplicialCategory
  Opposite SSet CoherentNerve InfinityCat
open FurtherNotions (ObjectTuple)

noncomputable section

namespace InfinityCat.SpacesProduct

/-- The two members of a pair of spaces. -/
def members : SimplicialNerve (ObjectTuple 2 Kan.{w}) ⟶ kanComplexNerve.{w} ⊗ kanComplexNerve.{w} :=
  lift (mapOfEnriched (AdditionalLemmas.member 0)) (mapOfEnriched (AdditionalLemmas.member 1))

/-- The coherent nerve of pairs of spaces is the product of two coherent nerves. -/
instance isIso_members : IsIso members.{w} := by
  have hmap (X Y : ObjectTuple 2 Kan.{w}) (d) (f g : (sHom X Y).obj d) (h : ∀ i,
      ((AdditionalLemmas.member i).map X Y).app d f = ((AdditionalLemmas.member i).map X Y).app d g) :
      f = g := funext h
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun z => ?_⟩
  · exact comp_jointly_injective (G := AdditionalLemmas.member (m := 2) (C := Kan.{w}))
      (fun ⟨X⟩ ⟨Y⟩ h => congrArg ObjectTuple.mk (funext h)) hmap
      (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
  · obtain ⟨x, hx⟩ := exists_comp_eq_family (G := AdditionalLemmas.member (m := 2) (C := Kan.{w}))
      (fun Z => ⟨⟨Z⟩, fun _ => rfl⟩) hmap (fun X Y d w => ⟨w, fun _ => rfl⟩) ![z.1, z.2]
    exact ⟨x, Prod.ext (hx 0) (hx 1)⟩

/-- On pairs of spaces the product map is the product. -/
theorem members_comp_map : members.{w} ≫ map = mapOfEnriched SpaceFamily.product := by
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- The projections of a product of two spaces. -/
def proj (Y : ObjectTuple 2 Kan.{w}) (i : Fin 2) : tensor (Y.mem 0) (Y.mem 1) ⟶ Y.mem i :=
  match i with
  | 0 => ObjectProperty.homMk (fst _ _)
  | 1 => ObjectProperty.homMk (snd _ _)

/-- **The product of two spaces is right adjoint to the diagonal.** -/
theorem exists_adjunction_product :
    Nonempty (InfinityCat.Adjunction (C := qcat Kan.{w}) (D := qcat (ObjectTuple 2 Kan.{w}))
      (ObjectProperty.homMk (mapOfEnriched (AdditionalLemmas.diagonal 2 Kan.{w})))
      (ObjectProperty.homMk (mapOfEnriched SpaceFamily.product))) := by
  let ε (Y : ObjectTuple 2 Kan.{w}) :
      (AdditionalLemmas.diagonal 2 Kan.{w}).obj (SpaceFamily.product.obj Y) ⟶ Y :=
    fun i => homEquiv' _ _ (proj Y i)
  have hε (Y : ObjectTuple 2 Kan.{w}) (d) (i) : (show (ObjectTuple.homSpace _ Y).obj d from
      constSimplex (ε Y) d) i = constSimplex (proj Y i) d :=
    (AdditionalLemmas.constSimplex_tuple _ _ _).trans
      (congrArg (constSimplex · d) (Equiv.symm_apply_apply (homEquiv' _ _) (proj Y i)))
  have hv {X Y : ObjectTuple 2 Kan.{w}} (f : X ⟶ Y) : homEquiv' X Y f = f :=
    (SSet.unitHomEquiv (ObjectTuple.homSpace X Y)).apply_symm_apply f
  refine exists_adjunction _ _ diag (fun X Y d x => ?_) ε (fun X Y d x => funext fun i => ?_)
    (fun X => funext fun i => ?_) fun Y => ?_
  · refine Functor.functorHom_ext fun e f => ?_
    ext p
    rfl
  · refine (congrArg (fun y => sComp y _) (hε X d i)).trans (.trans ?_
      (congrArg (sComp _) (hε Y d i)).symm)
    refine Functor.functorHom_ext fun e f => ?_
    fin_cases i
    · ext p
      rfl
    · ext p
      rfl
  · have h : (CoherentNerve.underlying (AdditionalLemmas.diagonal 2 Kan.{w})).map (diag X) =
        fun _ => homEquiv' _ _ (diag X) :=
      (underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2 (hv _).symm)
    refine (congrArg (fun f => sComp (X := X) (Y := tensor X X) (Z := X) (f i)
      (ε ((AdditionalLemmas.diagonal 2 Kan.{w}).obj X) i)) h).trans ?_
    refine (homEquiv'_comp _ _).symm.trans ((congrArg _ ?_).trans (homEquiv'_id X))
    fin_cases i <;> rfl
  · have h : (CoherentNerve.underlying SpaceFamily.product.{w}).map (ε Y) =
        ObjectProperty.homMk ((proj Y 0).hom ⊗ₘ (proj Y 1).hom) :=
      (underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2
        ((congrArg ((SpaceFamily.product.{w}.map _ _).app _) (hv (ε Y))).trans rfl))
    exact (congrArg (diag _ ≫ ·) h).trans (hom_ext_app fun _ _ => rfl)

/-- The point is the universal point of a product of two spaces. -/
theorem exists_isStronglyInitial_classifiedFibration_map :
    ∃ v : (InfinityFoundations.classifiedFibration map.{w}) _⦋0⦌,
      (InfinityFoundations.classifiedFibration.proj map).app _ v =
        (kanComplexNerve.point, kanComplexNerve.point) ∧ IsStronglyInitial v := by
  obtain ⟨adj⟩ := exists_adjunction_product.{w}
  obtain ⟨e, -, he⟩ := adj.isUnitTransformation.2.2 kanComplexNerve.point
  have h := FurtherNotions.MappingSpectrum.exists_isStronglyInitial_of_isUniversalArrow
    (F := mapOfEnriched SpaceFamily.product) he
  rw [← members_comp_map] at h
  obtain ⟨v, hv, hv'⟩ := h
  let c := InfinityFoundations.classifiedFibration.baseChange members.{w} map
  have : IsIso c := by
    unfold c InfinityFoundations.classifiedFibration.baseChange
    apply pullback.map_isIso
  refine ⟨c.app _ v, ?_, (isStronglyInitial_app_iff_of_isIso c v).2 hv'⟩
  refine (congrArg (fun f => f.app _ v)
    (InfinityFoundations.classifiedFibration.baseChange_proj members.{w} map)).trans ?_
  exact congrArg (members.{w}.app _) hv

end InfinityCat.SpacesProduct

namespace InfinityFoundations

variable {B B' E E' : SSet.{w + 1}} [Quasicategory B] [Quasicategory B'] {p : E ⟶ B} {q : E' ⟶ B'}
  {F : B ⟶ kanComplexNerve.{w}} {G : B' ⟶ kanComplexNerve.{w}}

/-- **The product of two left fibrations is classified by the product of their functors.** -/
theorem IsClassifiedBySpaces.tensorHom (hF : IsClassifiedBySpaces p F)
    (hG : IsClassifiedBySpaces q G) :
    IsClassifiedBySpaces (p ⊗ₘ q) ((F ⊗ₘ G) ≫ SpacesProduct.map) := by
  have hπ : leftFibrations pointedSpacesProjection.{w} := altSlice.leftFibrations_forget _
  have hππ := leftFibrations_tensorHom hπ hπ
  obtain ⟨s, hs, hs'⟩ := DerivedGeometry.exists_slice_vertex kanComplexNerve.point.{w}
  obtain ⟨v, hv, hv'⟩ := SpacesProduct.exists_isStronglyInitial_classifiedFibration_map.{w}
  have h : IsClassifiedBySpaces (pointedSpacesProjection ⊗ₘ pointedSpacesProjection)
      SpacesProduct.map.{w} :=
    ⟨hππ, (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hππ
      (leftFibrations_classifiedFibration_proj _) (isStronglyInitial_pair hs hs)).2
        ⟨v, hv.trans (Prod.ext hs'.symm hs'.symm), hv'⟩⟩
  obtain ⟨hp, χ, hχ⟩ := hF
  obtain ⟨hq, ψ, hψ⟩ := hG
  obtain ⟨hr, ω, hω⟩ := h.comp (ComplementaryLemmas.isPullback_tensorHom
    (IsPullback.of_hasPullback F pointedSpacesProjection).flip
    (IsPullback.of_hasPullback G pointedSpacesProjection).flip)
  have hpq := leftFibrations_tensorHom hp hq
  have := hp.innerFibration
  have := hq.innerFibration
  have := (leftFibrations_classifiedFibration_proj F).innerFibration
  have := (leftFibrations_classifiedFibration_proj G).innerFibration
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration (classifiedFibration.proj F)
  have := quasicategory_of_innerFibration (classifiedFibration.proj G)
  exact ⟨hpq, _, ((LanglandsTheory.isEquivalence_tensorHom hχ.isEquivalence
    hψ.isEquivalence).isEquivalenceOver hpq.isCoCartesianFibration hr.isCoCartesianFibration
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ _ hχ.1 hψ.1))).trans_of_leftFibrations
        hpq (leftFibrations_classifiedFibration_proj _) hω⟩

end InfinityFoundations
