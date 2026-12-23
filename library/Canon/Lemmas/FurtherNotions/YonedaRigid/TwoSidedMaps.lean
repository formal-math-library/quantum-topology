import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.Lemmas.InfinityCat.CoherentMapsOut
import Canon.Lemmas.InfinityCat.CoherentNerveOp

/-!
# The maps between two simplices of a coherent nerve

In a simplicial category whose mapping objects are Kan complexes, a map `S' ⟶ S` and a map
`T ⟶ T'` compose with the maps `S ⟶ T` on both sides.  So the mapping objects form a simplicial
functor in two variables, contravariant in the first, and hence a map from the product of the
opposite of the coherent nerve with the coherent nerve to the coherent nerve of Kan complexes.

## Main definitions

* `FurtherNotions.YonedaRigid.twoSided f g`: composition on both sides.
* `FurtherNotions.YonedaRigid.homNerve C`: the map to the coherent nerve of Kan complexes.

See more: Lurie, *Higher topos theory*, Section 5.1.3.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace FurtherNotions.YonedaRigid

section TwoSided

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composition on both sides with simplices of maps, on the maps between two objects. -/
def twoSided {S S' T T' : C} {d : SimplexCategoryᵒᵖ} (f : (sHom S' S).obj d)
    (g : (sHom T T').obj d) : (sHom (sHom S T) (sHom S' T')).obj d where
  app c θ := ↾fun x => sComp ((sHom S' S).map θ f) (sComp x ((sHom T T').map θ g))
  naturality {c c'} φ θ := by
    ext x
    refine Eq.trans ?_ (sComp_map φ _ _).symm
    refine congrArg₂ sComp ((sHom S' S).map_comp_apply θ φ f) (Eq.trans ?_ (sComp_map φ x _).symm)
    exact congrArg (sComp _) ((sHom T T').map_comp_apply θ φ g)

/-- Composition on both sides commutes with the simplicial operators. -/
theorem twoSided_map {S S' T T' : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (f : (sHom S' S).obj d) (g : (sHom T T').obj d) :
    twoSided ((sHom S' S).map θ f) ((sHom T T').map θ g) =
      (sHom (sHom S T) (sHom S' T')).map θ (twoSided f g) := by
  refine Functor.functorHom_ext fun c φ => ?_
  ext x
  exact congrArg₂ sComp ((sHom S' S).map_comp_apply θ φ f).symm
    (congrArg (sComp x) ((sHom T T').map_comp_apply θ φ g).symm)

/-- Composition with the identities on both sides is the identity. -/
theorem twoSided_id (S T : C) (d : SimplexCategoryᵒᵖ) :
    twoSided (sId S d) (sId T d) = sId (sHom S T) d := by
  refine Functor.functorHom_ext fun c φ => ?_
  ext x
  have h : ∀ R : C, (sHom R R).map φ (sId R d) = sId R c := fun R =>
    (congrArg ((sHom R R).map φ) (constSimplex_id R _).symm).trans
      ((map_constSimplex (𝟙 R) φ).trans (constSimplex_id R c))
  change sComp ((sHom S S).map φ (sId S d)) (sComp x ((sHom T T).map φ (sId T d))) = x
  rw [h, h, sComp_id, sId_comp]

/-- Composition on both sides with composites is the composite. -/
theorem twoSided_comp {S S' S'' T T' T'' : C} {d : SimplexCategoryᵒᵖ} (f : (sHom S' S).obj d)
    (f' : (sHom S'' S').obj d) (g : (sHom T T').obj d) (g' : (sHom T' T'').obj d) :
    twoSided (sComp f' f) (sComp g g') =
      sComp (twoSided f g) (twoSided f' g') := by
  refine Functor.functorHom_ext fun c φ => ?_
  ext x
  change sComp ((sHom S'' S).map φ (sComp f' f)) (sComp x ((sHom T T'').map φ (sComp g g'))) =
    sComp ((sHom S'' S').map φ f') (sComp (sComp ((sHom S' S).map φ f)
      (sComp x ((sHom T T').map φ g))) ((sHom T' T'').map φ g'))
  rw [sComp_map, sComp_map, sComp_assoc, sComp_assoc, sComp_assoc]

end TwoSided

section Chains

variable {n : ℕ} {a b c : ULift.{v} (Fin n)} {d : SimplexCategoryᵒᵖ}

/-- A chain of paths, read between the reversed vertices. -/
def revChain (s : (Chains a b).obj d) : (Chains (revIdx b) (revIdx a)).obj d :=
  (nerveMap (revPath a b)).app d s

/-- The sets of the reversed chain are the images of its sets. -/
theorem revChain_obj (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((revChain s).obj i).I = revIdx '' (s.obj i).I :=
  rfl

/-- The identity chain, reversed. -/
theorem revChain_id (a : ULift.{v} (Fin n)) (d : SimplexCategoryᵒᵖ) :
    revChain (Chains.id a d) = Chains.id (revIdx a) d :=
  Chains.ext fun _ => Set.image_singleton

/-- A composite chain, reversed. -/
theorem revChain_comp (s : (Chains a b).obj d) (t : (Chains b c).obj d) :
    revChain (Chains.comp s t) = Chains.comp (revChain t) (revChain s) :=
  Chains.ext fun _ => (Set.image_union _ _ _).trans (Set.union_comm _ _)

end Chains

section HomNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] {n : ℕ}

/-- The maps between two objects, as a Kan complex. -/
abbrev homKan (S T : C) : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y :=
  ⟨sHom S T, inferInstance⟩

/-- The maps from the vertices of one simplex, counted from the other end, to those of another:
a coherent diagram of Kan complexes. -/
def homDiagram (σ τ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin n))) C) :
    Diagram fun a : ULift.{v} (Fin n) => homKan (σ.obj ⟨revIdx a⟩) (τ.obj ⟨a⟩) where
  app a b d s := twoSided ((σ.map ⟨revIdx b⟩ ⟨revIdx a⟩).app d (revChain s))
    ((τ.map ⟨a⟩ ⟨b⟩).app d s)
  app_map a b d d' θ s := by
    refine Eq.trans (congrArg₂ twoSided ?_ ?_) (twoSided_map θ _ _)
    · exact NatTrans.naturality_apply (σ.map ⟨revIdx b⟩ ⟨revIdx a⟩) θ (revChain s)
    · exact NatTrans.naturality_apply (τ.map ⟨a⟩ ⟨b⟩) θ s
  app_id a d := by
    refine Eq.trans (congrArg₂ twoSided ?_ (map_app_id τ a d)) (twoSided_id _ _ d)
    rw [revChain_id]
    exact map_app_id σ _ d
  app_comp a c b d s t := by
    refine Eq.trans (congrArg₂ twoSided ?_ (map_app_comp τ s t)) (twoSided_comp _ _ _ _)
    rw [revChain_comp]
    exact map_app_comp σ _ _

variable (C) in
/-- The maps between two objects, as a functor from the product of the opposite of the coherent
nerve with the coherent nerve to the coherent nerve of Kan complexes. -/
def homNerve : (SimplicialNerve C).op ⊗ SimplicialNerve C ⟶ infinityCategoryOfSpaces.{v} where
  app d := ↾fun z => (homDiagram (opObjEquiv z.1) z.2).toFunctor
  naturality d d' θ := by
    ext z
    let r := (SimplexCategory.rev.map θ.unop).toOrderHom.uliftMap
    let σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C :=
      opObjEquiv z.1
    let τ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C :=
      z.2
    have hv : ∀ a : ULift.{v} (Fin (d'.unop.len + 1)),
        revIdx (θ.unop.toOrderHom.uliftMap a) = r (revIdx a) := fun a =>
      ULift.ext _ _ (congrArg Fin.rev (congrArg θ.unop.toOrderHom (Fin.rev_rev _).symm))
    refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ e s => ?_
    refine congrArg (fun w : Σ X Y : C, (sHom X Y).obj e =>
      (⟨homKan w.2.1 (τ.obj ⟨θ.unop.toOrderHom.uliftMap a⟩),
        homKan w.1 (τ.obj ⟨θ.unop.toOrderHom.uliftMap b⟩), twoSided w.2.2
          ((τ.map _ _).app e (Chains.push θ.unop.toOrderHom.uliftMap s))⟩ :
        Σ X Y : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom X Y).obj e)) (map_app_sigma_congr σ
      (revChain (Chains.push θ.unop.toOrderHom.uliftMap s)) (Chains.push r (revChain s))
      (hv b).symm (hv a).symm fun i => ?_)
    change r '' (revIdx '' (s.obj i).I) = revIdx '' (θ.unop.toOrderHom.uliftMap '' (s.obj i).I)
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun t _ => (hv t).symm

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- Composition with the identity on the one side is composition on the other. -/
theorem twoSided_sId (V : C) {T T' : C} {d : SimplexCategoryᵒᵖ} (g : (sHom T T').obj d) :
    twoSided (sId V d) g = mapsOutMap V g := by
  refine Functor.functorHom_ext fun c φ => ?_
  ext x
  change sComp ((sHom V V).map φ (sId V d)) (sComp x ((sHom T T').map φ g)) = _
  rw [show (sHom V V).map φ (sId V d) = sId V c from
    (congrArg ((sHom V V).map φ) (constSimplex_id V _).symm).trans
      ((map_constSimplex (𝟙 V) φ).trans (constSimplex_id V c)), sId_comp]
  rfl

/-- With the first object fixed this is the nerve of the maps out of it. -/
theorem lift_const_homNerve (V : C) :
    CartesianMonoidalCategory.lift (SSet.const (opObjEquiv.symm (vertexOf V)))
        (𝟙 (SimplicialNerve C)) ≫ homNerve C = mapOfEnriched (mapsOutFunctor V) := by
  ext d τ
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ e s => ?_
  let τ' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C := τ
  refine Eq.trans (congrArg (fun w : Σ X Y : C, (sHom X Y).obj e =>
      (⟨homKan w.2.1 (τ'.obj ⟨a⟩), homKan w.1 (τ'.obj ⟨b⟩), twoSided w.2.2
          ((τ'.map ⟨a⟩ ⟨b⟩).app e s)⟩ :
        Σ X Y : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
          (sHom X Y).obj e)) (vertexOf_sigma V _ _ (Chains.push
          (SimplexCategory.rev.map (SimplexCategory.const d.unop ⦋0⦌ 0)).toOrderHom.uliftMap
          (revChain s)))) ?_
  exact congrArg (fun z : (sHom (homKan V (τ'.obj ⟨a⟩)) (homKan V (τ'.obj ⟨b⟩))).obj e =>
    (⟨homKan V (τ'.obj ⟨a⟩), homKan V (τ'.obj ⟨b⟩), z⟩ :
      Σ X Y : ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y,
        (sHom X Y).obj e)) (twoSided_sId V _)

end HomNerve

end FurtherNotions.YonedaRigid
