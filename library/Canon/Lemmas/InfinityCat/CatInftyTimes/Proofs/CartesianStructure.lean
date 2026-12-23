import Canon.Lemmas.InfinityCat.CartesianProduct.Proofs.Structure
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.Products
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Underlying
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian

/-!
# The product of infinity-categories is a Cartesian structure

Infinity-categories with their products are a symmetric monoidal infinity-category.  The map that
takes a finite family of infinity-categories to its product is a Cartesian structure on it (Lurie,
*Higher algebra*, 2.4.1.1).

## Main results

* `InfinityCat.CatInftyTimes.isProductCone_product`: a family goes to the product of its members.
* `InfinityCat.CatInftyTimes.isInvertibleEdge_product`: tensor products are products.
* `InfinityCat.CatInftyTimes.isEquivalence_product`: the underlying infinity-category is that of
  infinity-categories.
* `InfinityCat.CatInftyTimes.isCartesianStructure_product`
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite SimplicialCategory Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

open CoherentNerve FurtherNotions ComplementaryLemmas

namespace CatFamily

/-- The product of a family of infinity-categories, as a functor. -/
abbrev pi : CatFamily.{u} ⥤ CatObj.{u} :=
  CoherentNerve.underlying product

/-- The product of a family of infinity-categories is the product of its members. -/
def isLimitEvalHom {n : ℕ} (T : ObjectTuple n CatObj.{u}) :
    IsLimit (Fan.mk (productObj (CartesianTuples.famObj T)).carrier
      fun i => pi.map (CartesianTuples.evalHom i T) : Fan fun i =>
        (productObj (CartesianTuples.famObj ((ObjectTuple.eval i).obj T))).carrier) :=
  Fan.IsLimit.mk _ (fun f => piSSetLift fun i => f.proj i ≫ piSSetProj (0 : Fin 1))
    (fun f i => piSSet_hom_ext fun (j : Fin 1) => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl)
    fun f g hg => piSSet_hom_ext fun i => congrArg (· ≫ piSSetProj (0 : Fin 1)) (hg i)

/-- If a map collects all members in one, then this one is the product of the family. -/
theorem isIso_map_collect {X : CatFamily.{u}} {α : Fin X.card → Option (Fin 1)}
    (hα : ∀ i, α i ≠ none) : IsIso (pi.map (X.collect α)) := by
  have h (i) : α i = some 0 := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hα i)
    exact hj.trans (congrArg some (Subsingleton.elim _ _))
  refine ⟨(piSSetLift fun i => piSSetProj (0 : Fin 1) ≫ piSSetProj
    (X := fun i : {i // α i = some 0} => X.member i.1) ⟨i, h i⟩ : piSSet _ ⟶ piSSet _),
    piSSet_hom_ext fun i => rfl, piSSet_hom_ext fun (j : Fin 1) => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

end CatFamily

namespace CatInftyTimes

open CatFamily

instance : Quasicategory CatInftyTimes.{u} :=
  inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{u}))

/-- The edge of a morphism of families. -/
abbrev edgeOf {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    Edge (X := CatInftyTimes.{u}) (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf Y) :=
  morphismEdge f

theorem edgeOf_map_product {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    (edgeOf f).map product = morphismEdge (pi.map f) :=
  Edge.ext ((congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (ofNerve_comp_mapOfEnriched CatFamily.product)).trans
      (congrArg ((ofNerve CatObj.{u}).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ f)))

/-- Strictly coCartesian morphisms of families have coCartesian edges. -/
theorem isCoCartesianEdge_edgeOf {X Y : CatFamily.{u}} {f : X ⟶ Y}
    (hf : IsStrictlyCoCartesian CatFamily.indexFunctor f) :
    IsCoCartesianEdge proj.{u} (edgeOf f).edge :=
  isCoCartesianEdge_ofNerve_app_mk₁ _ isConstantOnEdges_indexFunctor proj (fun _ _ => rfl) f hf

/-- A tuple of infinity-categories goes to the product of its members. -/
theorem isProductCone_edgeOf_evalHom {n : ℕ} (T : ObjectTuple n CatObj.{u}) :
    IsProductCone (edgeFan fun i => (edgeOf (CartesianTuples.evalHom i T)).map product.{u}) := by
  have e : (fun i => (edgeOf (CartesianTuples.evalHom i T)).map product.{u}) = fun i =>
      morphismEdge (pi.map (CartesianTuples.evalHom i T)) :=
    funext fun i => edgeOf_map_product _
  have := CatInfty.isProductCone_morphismEdge _ (isLimitEvalHom T)
  exact e.symm ▸ this

/-- **A family of infinity-categories goes to the product of its members.** -/
theorem isProductCone_product {n : ℕ} {x : CatInftyTimes.{u} _⦋0⦌}
    {c : Fin n → CatInftyTimes.{u} _⦋0⦌} (e : ∀ i, Edge x (c i)) (hx : proj.{u}.app _ x = NFin.pt n)
    (he : ∀ i, proj.{u}.app _ (e i).edge = (NFin.rho n i).edge)
    (hc : ∀ i, IsCoCartesianEdge proj.{u} (e i).edge) :
    IsProductCone (edgeFan fun i => (e i).map product.{u}) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf x
  obtain ⟨T, rfl⟩ := CartesianTuples.tupled.exists_obj (m := n) (A := X) (congrArg nerveEquiv hx)
  choose _ s _ hs h using fun i =>
    (isCoCartesianEdge_edgeOf (CartesianTuples.isStrictlyCoCartesian_evalHom i T)).exists_comparison
      (hc i) ((toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor _).trans (he i).symm)
  let G := (hoFunctor.map product.{u}).toFunctor
  refine CartesianStructure.isProductCone_fan_of_iso (Iso.refl _)
    (fun i => G.mapIso (@asIso _ _ _ _ _ (h i))) (fun i => ?_) (isProductCone_edgeOf_evalHom T)
  exact (congrArg G.map (hs i).symm).trans ((G.map_comp _ _).trans (Category.id_comp _).symm)

/-- **The tensor product of a family of infinity-categories goes to the product of the family.** -/
theorem isInvertibleEdge_product {n : ℕ} {α : FinPtd.of.{u + 1} n ⟶ FinPtd.of 1}
    (hα : ∀ i, α i ≠ none) {x y : CatInftyTimes.{u} _⦋0⦌} (e : Edge x y)
    (he : proj.{u}.app _ e.edge = (nerve.edgeMk α).edge) (hc : IsCoCartesianEdge proj.{u} e.edge) :
    IsInvertibleEdge (e.map product.{u}) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf x
  have h : NFin.pt.{u + 1} X.card = NFin.pt n := (e.map proj.{u}).src_eq.symm.trans
    ((congrArg (NFin.{u + 1}.δ 1) he).trans (nerve.edgeMk α).src_eq)
  obtain rfl : X.card = n := congrArg (fun z : NFin.{u + 1} _⦋0⦌ => (nerveEquiv z).card) h
  obtain ⟨-, s, -, hs, h'⟩ := (isCoCartesianEdge_edgeOf
    (X.isStrictlyCoCartesian_collect α)).exists_comparison hc
      ((toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor _).trans he.symm)
  have hf : IsInvertibleEdge ((edgeOf (X.collect α)).map product.{u}) := by
    have := isIso_map_collect (X := X) hα
    exact edgeOf_map_product (X.collect α) ▸
      (isInvertibleEdge_edgeMk_of_isIso _).map (ofNerve CatObj.{u})
  let G := (hoFunctor.map product.{u}).toFunctor
  have h₁ : IsIso (G.map (HomotopyCategory.homMk (edgeOf (X.collect α)).toTruncated)) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hf)
  have h₂ : IsIso (G.map (HomotopyCategory.homMk e.toTruncated)) :=
    (congrArg G.map hs.symm).trans (G.map_comp _ _) ▸ IsIso.comp_isIso' h₁
      (@Functor.map_isIso _ _ _ _ _ _ G _ h')
  exact (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 h₂)

/-- **On the underlying infinity-category the product is an equivalence to infinity-categories.** -/
theorem isEquivalence_product : IsEquivalence ((underlying proj.{u}).ι ≫ product.{u}) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  let f : CatInfty.{u} ⟶ (underlying proj.{u} : SSet.{u + 1}) :=
    Subcomplex.lift single range_single_le
  have : ∀ d, IsIso (f.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun _ _ h => single_app_injective d (congrArg Subtype.val h),
      fun S => (exists_single_eq S.2).imp fun _ h => Subtype.ext h⟩
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact (isEquivalence_of_isIso_map f).of_comp_left ((isEquivalence_of_isIso_map
    (𝟙 CatInfty.{u})).of_areNaturallyEquivalent areNaturallyEquivalent_single_product)

/-- **The product is a Cartesian structure on infinity-categories with their products.** -/
theorem isCartesianStructure_product :
    IsCartesianStructure (proj.{u} ≫ nfinIso.hom) product.{u} :=
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  isCartesianStructure_of_isSymmetricMonoidal isProductCone_product
    (fun _ hα e he hc => (isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_product hα (Edge.mk' e) he hc)) isEquivalence_product

end CatInftyTimes

end InfinityCat

end
