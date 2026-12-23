import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Models.TypeProducts
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.SpacesProduct
import Canon.Lemmas.InfinityCat.CartesianProduct.Proofs.Structure
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SpacesTimes.MemberProduct

/-!
# The product of spaces is a Cartesian structure

Spaces with their products are a symmetric monoidal infinity-category.  The map that takes a finite
family of spaces to its product is a Cartesian structure on it (Lurie, *Higher algebra*, 2.4.1.1).

## Main results

* `InfinityCat.SpacesTimes.isProductCone_memberProduct`: a family goes to the product of its
  members.
* `InfinityCat.SpacesTimes.isInvertibleEdge_memberProduct`: tensor products are products.
* `InfinityCat.SpacesTimes.isEquivalence_memberProduct`: the underlying infinity-category is that of
  spaces.
* `InfinityCat.SpacesTimes.isCartesianStructure_memberProduct`
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite SimplicialCategory Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

open CoherentNerve FurtherNotions ComplementaryLemmas

namespace SpaceFamily

/-- The product of a family of spaces, as a functor. -/
abbrev pi : SpaceFamily.{u} ⥤ Kan.{u} :=
  CoherentNerve.underlying memberProduct

/-- The product of a family of spaces is the product of its members. -/
theorem nonempty_isLimit_evalHom {n : ℕ} (T : ObjectTuple n Kan.{u}) :
    Nonempty (IsLimit (Fan.mk _ fun i => pi.map (evalHom i T))) :=
  ⟨Fan.IsLimit.mk _ (fun f => ObjectProperty.homMk (piSSetLift fun i =>
      (f.proj i).hom ≫ piSSetProj (0 : Fin 1)))
    (fun f i => ObjectProperty.hom_ext _ (piSSet_hom_ext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl))
    fun f g hg => ObjectProperty.hom_ext _ (piSSet_hom_ext fun i =>
      congrArg (fun h => h.hom ≫ piSSetProj (0 : Fin 1)) (hg i))⟩

/-- If a map collects all members in one, then this one is the product of the family. -/
theorem isIso_map_collect {X : SpaceFamily.{u}} {α : Fin X.obj.card → Option (Fin 1)}
    (hα : ∀ i, α i ≠ none) :
    IsIso (pi.map (ObjectProperty.homMk (X.obj.collect α) : X ⟶ X.collected α)) := by
  have h (i) : α i = some 0 := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hα i)
    exact hj.trans (congrArg some (Subsingleton.elim _ _))
  refine ⟨ObjectProperty.homMk (piSSetLift fun i => piSSetProj (0 : Fin 1) ≫ piSSetProj
    (X := fun i : {i // α i = some 0} => X.obj.member i.1) ⟨i, h i⟩),
    ObjectProperty.hom_ext _ (piSSet_hom_ext fun i => rfl),
    ObjectProperty.hom_ext _ (piSSet_hom_ext fun (j : Fin 1) => ?_)⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- A space goes to the product of the family with this one member. -/
abbrev single : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} :=
  (ObjectTuple.ofObject.comp SSet.{u} (fam 1)).comp SSet.{u} memberProduct

/-- A space is the product of the family with this one member. -/
def toSingle (X : Kan.{u}) : X ≅ single.obj X where
  hom := ObjectProperty.homMk (piSSetLift fun _ => 𝟙 X.obj)
  inv := ObjectProperty.homMk (piSSetProj (0 : Fin 1))
  inv_hom_id := ObjectProperty.hom_ext _ (piSSet_hom_ext fun (j : Fin 1) => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl)

theorem isNatural_toSingle : IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := single)
    fun X => (toSingle X).hom :=
  fun _ _ _ _ => rfl

end SpaceFamily

namespace SpacesTimes

open SpaceFamily

/-- The edge of a morphism of families. -/
abbrev edgeOf {X Y : SpaceFamily.{u}} (f : X ⟶ Y) :
    Edge (X := SpacesTimes.{u}) (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf Y) :=
  (nerve.edgeMk f).map (ofNerve SpaceFamily.{u})

theorem edgeOf_map_memberProduct {X Y : SpaceFamily.{u}} (f : X ⟶ Y) :
    (edgeOf f).map memberProduct = (nerve.edgeMk (pi.map f)).map (ofNerve Kan.{u}) :=
  Edge.ext ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (ofNerve_comp_mapOfEnriched SpaceFamily.memberProduct)).trans
      (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ f)))

/-- Strictly coCartesian morphisms of families have coCartesian edges. -/
theorem isCoCartesianEdge_edgeOf {X Y : SpaceFamily.{u}} {f : X ⟶ Y}
    (hf : IsStrictlyCoCartesian SpaceFamily.indexFunctor f) :
    IsCoCartesianEdge proj.{u} (edgeOf f).edge :=
  isCoCartesianEdge_ofNerve_app_mk₁ _ isConstantOnEdges_indexFunctor proj (fun _ _ => rfl) f hf

/-- A product of Kan complexes is a product in the infinity-category of spaces. -/
theorem isProductCone_ofNerve {ι : Type} [Finite ι] {X : Kan.{u}} {Y : ι → Kan.{u}}
    (p : ∀ i, X ⟶ Y i) (hp : IsLimit (Fan.mk X p)) :
    IsProductCone (edgeFan fun i => (nerve.edgeMk (p i)).map (ofNerve Kan.{u})) := by
  refine (isProductCone_mapCone_edgeFan_iff _ _).1
    (preservesProductCones_ofNerve _ _ _ (CartesianTypes.isProductCone_fan _ ?_))
  have h : (fun i => nerve.homEquiv (nerve.edgeMk (p i))) = p :=
    funext fun i => nerve.homEquiv_edgeMk (p i)
  exact h.symm ▸ hp

/-- A tuple of spaces goes to the product of its members. -/
theorem isProductCone_edgeOf_evalHom {n : ℕ} (T : ObjectTuple n Kan.{u}) :
    IsProductCone (edgeFan fun i => (edgeOf (evalHom i T)).map memberProduct.{u}) := by
  obtain ⟨h⟩ := nonempty_isLimit_evalHom T
  have e : (fun i => (edgeOf (evalHom i T)).map memberProduct.{u}) = fun i =>
      (nerve.edgeMk (pi.map (evalHom i T))).map (ofNerve Kan.{u}) :=
    funext fun i => edgeOf_map_memberProduct _
  have := isProductCone_ofNerve _ h
  exact e.symm ▸ this

/-- **A family of spaces goes to the product of its members.** -/
theorem isProductCone_memberProduct {n : ℕ} {x : SpacesTimes.{u} _⦋0⦌}
    {c : Fin n → SpacesTimes.{u} _⦋0⦌} (e : ∀ i, Edge x (c i)) (hx : proj.{u}.app _ x = NFin.pt n)
    (he : ∀ i, proj.{u}.app _ (e i).edge = (NFin.rho n i).edge)
    (hc : ∀ i, IsCoCartesianEdge proj.{u} (e i).edge) :
    IsProductCone (edgeFan fun i => (e i).map memberProduct.{u}) := by
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf x
  obtain ⟨T, rfl⟩ := tupled.exists_obj (m := n) (A := X) (congrArg nerveEquiv hx)
  choose _ s _ hs h using fun i =>
    (isCoCartesianEdge_edgeOf (tupled.isStrictlyCoCartesian_eval i T)).exists_comparison (hc i)
      ((toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor _).trans (he i).symm)
  let G := (hoFunctor.map memberProduct.{u}).toFunctor
  refine CartesianStructure.isProductCone_fan_of_iso (Iso.refl _)
    (fun i => G.mapIso (@asIso _ _ _ _ _ (h i))) (fun i => ?_) (isProductCone_edgeOf_evalHom T)
  exact (congrArg G.map (hs i).symm).trans ((G.map_comp _ _).trans (Category.id_comp _).symm)

/-- **The tensor product of a family of spaces goes to the product of the family.** -/
theorem isInvertibleEdge_memberProduct {n : ℕ} {α : FinPtd.of.{u + 1} n ⟶ FinPtd.of 1}
    (hα : ∀ i, α i ≠ none) {x y : SpacesTimes.{u} _⦋0⦌} (e : Edge x y)
    (he : proj.{u}.app _ e.edge = (nerve.edgeMk α).edge) (hc : IsCoCartesianEdge proj.{u} e.edge) :
    IsInvertibleEdge (e.map memberProduct.{u}) := by
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf x
  have h : NFin.pt.{u + 1} X.obj.card = NFin.pt n := (e.map proj.{u}).src_eq.symm.trans
    ((congrArg (NFin.{u + 1}.δ 1) he).trans (nerve.edgeMk α).src_eq)
  obtain rfl : X.obj.card = n := congrArg (fun z : NFin.{u + 1} _⦋0⦌ => (nerveEquiv z).card) h
  let f : X ⟶ X.collected α := ObjectProperty.homMk (X.obj.collect α)
  obtain ⟨-, s, -, hs, h'⟩ := (isCoCartesianEdge_edgeOf (f := f) (isStrictlyCoCartesian_homMk
    (X.obj.isStrictlyCoCartesian_collect α))).exists_comparison hc
      ((toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor _).trans he.symm)
  have hf : IsInvertibleEdge ((edgeOf f).map memberProduct.{u}) := by
    have := isIso_map_collect (X := X) hα
    exact edgeOf_map_memberProduct f ▸
      (isInvertibleEdge_edgeMk_of_isIso _).map (ofNerve Kan.{u})
  let G := (hoFunctor.map memberProduct.{u}).toFunctor
  have h₁ : IsIso (G.map (HomotopyCategory.homMk (edgeOf f).toTruncated)) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hf)
  have h₂ : IsIso (G.map (HomotopyCategory.homMk e.toTruncated)) :=
    (congrArg G.map hs.symm).trans (G.map_comp _ _) ▸ IsIso.comp_isIso' h₁
      (@Functor.map_isIso _ _ _ _ _ _ G _ h')
  exact (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 h₂)

/-- The product of a family with one member is naturally equivalent to this member. -/
theorem areNaturallyEquivalent_single :
    AreNaturallyEquivalent (𝟙 (SimplicialNerve Kan.{u})) (mapOfEnriched single.{u}) := by
  refine ⟨transformation _ isNatural_toSingle, (ι₀_comp_transformation _ _).trans mapOfEnriched_id,
    ι₁_comp_transformation _ _, fun S => ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_edgeMk_of_isIso
    (toSingle (S.obj ⟨⟨0⟩⟩)).hom).map (ofNerve Kan.{u}))
  refine (transformation_app_edge _ isNatural_toSingle S).symm.trans ?_
  rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, yonedaEquiv_lift_const_id]

/-- **On the underlying infinity-category the product is an equivalence to spaces.** -/
theorem isEquivalence_memberProduct :
    IsEquivalence ((underlying proj.{u}).ι ≫ memberProduct.{u}) := by
  have h : underlyingIso.{u}.hom ≫ (underlying proj.{u}).ι ≫ memberProduct.{u} =
      mapOfEnriched single :=
    (congrArg (· ≫ memberProduct.{u}) underlyingIso_hom_ι.{u}).trans (mapOfEnriched_comp _ _).symm
  exact (isEquivalence_of_isIso_map underlyingIso.{u}.hom).of_comp_left
    (h ▸ (isEquivalence_of_isIso_map (𝟙 _)).of_areNaturallyEquivalent areNaturallyEquivalent_single)

/-- **The product is a Cartesian structure on spaces with their products.** -/
theorem isCartesianStructure_memberProduct :
    IsCartesianStructure (proj.{u} ≫ nfinIso.hom) memberProduct.{u} :=
  isCartesianStructure_of_isSymmetricMonoidal isProductCone_memberProduct
    (fun _ hα e he hc => (isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_memberProduct hα (Edge.mk' e) he hc)) isEquivalence_memberProduct

end SpacesTimes

end InfinityCat

end
