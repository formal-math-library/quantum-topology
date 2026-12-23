/-
Maps from the boundary of a representable multi-simplicial space as a limit.
-/
import Canon.AlgebraicTopology.Reedy.Latching
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.Links2.Reedy.MultiSimplex

/-!
# Maps from the boundary of a representable

The limit of an `N`-uple simplicial space `X` over the matching category of a multi-index `a` is the
space of the maps from the boundary of the representable `Δ[a₁] × ⋯ × Δ[a_N]` to `X`.

## Main definitions

* `Published2.Reedy.boundaryMaps X a`: the space of the maps from the boundary to `X`.
* `Published2.Reedy.restrictToBoundary X a`: the restriction of a point of the level `X_a`.
* `Published2.Reedy.boundaryCone X a`: the values of a map at the faces.

## Main result

* `Published2.Reedy.isLimitBoundaryCone`: the maps from the boundary are the limit over the matching
  category.
-/

universe u

open CategoryTheory Limits Opposite HigherCat HomotopicalAlgebra

noncomputable section

namespace Published2.Reedy

section MatchingCategory

variable {C : Type*} [Category C] {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative]
  [W₂.IsMultiplicative] {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- The map of an object of the matching category is not an identity. -/
theorem not_identities_hom {r : ReedyStructure W₁ W₂ α} {i : C} (f : r.MatchingCategory i) :
    ¬ MorphismProperty.identities C f.obj.hom.hom := by
  obtain ⟨⟨_, ⟨j⟩, ⟨g, hW⟩⟩, hg⟩ := f
  intro hid
  obtain ⟨_⟩ := hid
  exact hg ⟨_⟩

/-- A degree-lowering map that is not an identity, as an object of the matching category. -/
def matchingMk (r : ReedyStructure W₁ W₂ α) {i j : C} (g : i ⟶ j) (hg : W₁ g)
    (h : ¬ MorphismProperty.identities C g) : r.MatchingCategory i :=
  ⟨Under.mk (Y := (⟨j⟩ : WideSubcategory W₁)) ⟨g, hg⟩, fun hid => h (by
    have key : ∀ {k : WideSubcategory W₁} (u : (⟨i⟩ : WideSubcategory W₁) ⟶ k),
        MorphismProperty.identities _ u → MorphismProperty.identities C u.hom := by
      rintro _ _ ⟨_⟩
      exact ⟨_⟩
    exact key _ hid)⟩

/-- A commuting triangle of degree-lowering maps, as a morphism of the matching category. -/
def matchingHom {r : ReedyStructure W₁ W₂ α} {i : C} {f g : r.MatchingCategory i}
    (k : f.obj.right.obj ⟶ g.obj.right.obj) (hk : W₁ k)
    (h : f.obj.hom.hom ≫ k = g.obj.hom.hom) : f ⟶ g :=
  InducedCategory.homMk (Under.homMk ⟨k, hk⟩ (WideSubcategory.hom_ext _ h))

end MatchingCategory

variable {N : ℕ} (X : NUpleSimplicialSpace.{u} N) (a : Fin N → SimplexCategory)

/-- The simplicial set of the maps from the boundary of the representable `Δ[a₁] × ⋯ × Δ[a_N]` to
`X`.  A simplex of dimension `l` is a choice of an `l`-simplex of `X_m` for every multi-simplex
`m ⟶ a` of the boundary, compatible with the structure maps of `X`. -/
def boundaryMaps : SSet.{u} where
  obj l := (representableBoundaryPresheaf.{u} a).toFunctor ⟶ X ⋙ (evaluation _ _).obj l
  map g := TypeCat.ofHom fun φ => φ ≫ Functor.whiskerLeft X ((evaluation _ _).map g)

/-- The restriction of a simplex `x` of the level `X_a` to the boundary: it sends a multi-simplex
`f : m ⟶ a` of the boundary to the image of `x` under the structure map `X_a ⟶ X_m` along `f`. -/
def restrictToBoundary : X.obj (op a) ⟶ boundaryMaps X a where
  app l := TypeCat.ofHom fun x =>
    { app := fun m => TypeCat.ofHom fun f => (X.map f.1.down.op).app l x
      naturality := fun m m' g => by
        ext f
        change (X.map (g.unop ≫ f.1.down).op).app l x =
          (X.map g).app l ((X.map f.1.down.op).app l x)
        rw [op_comp, X.map_comp]
        rfl }
  naturality := fun l l' g => by
    ext x
    refine NatTrans.ext (funext fun m => ?_)
    ext f
    exact NatTrans.naturality_apply (X.map f.1.down.op) g x

/-- The value at a multi-simplex of the boundary. -/
def boundaryValue {m : (Fin N → SimplexCategory)ᵒᵖ}
    (f : (representableBoundaryPresheaf.{u} a).toFunctor.obj m) : boundaryMaps X a ⟶ X.obj m where
  app l := TypeCat.ofHom fun φ => φ.app m f

/-- The value at a restricted multi-simplex. -/
theorem boundaryValue_map {m m' : (Fin N → SimplexCategory)ᵒᵖ} (w : m ⟶ m')
    (f : (representableBoundaryPresheaf.{u} a).toFunctor.obj m) :
    boundaryValue X a ((representableBoundaryPresheaf.{u} a).toFunctor.map w f) =
      boundaryValue X a f ≫ X.map w := by
  ext l φ
  exact NatTrans.naturality_apply φ w f

variable {a} in
/-- The objects of the matching category are multi-simplices of the boundary. -/
def faceOfMatching (f : (multiSimplices N).op.MatchingCategory (op a)) :
    (representableBoundaryPresheaf.{u} a).toFunctor.obj f.obj.right.obj :=
  ⟨⟨f.obj.hom.hom.unop⟩, f.obj.right.obj.unop, 𝟙 _, f.obj.hom.hom.unop,
    (multiSimplices N).op.lt₁ f.obj.hom.hom f.obj.hom.property (not_identities_hom f),
    (Category.id_comp _).symm⟩

variable {a} in
/-- A morphism of the matching category restricts faces. -/
theorem map_faceOfMatching {f g : (multiSimplices N).op.MatchingCategory (op a)} (k : f ⟶ g) :
    (representableBoundaryPresheaf.{u} a).toFunctor.map k.hom.right.hom (faceOfMatching f) =
      faceOfMatching g :=
  Subtype.ext (congrArg (fun q => ULift.up (Quiver.Hom.unop q))
    (congrArg InducedWideCategory.Hom.hom (Under.w k.hom)))

/-- The values of a map from the boundary at the faces of a multi-index. -/
def boundaryCone : Cone ((multiSimplices N).op.matchingForget (op a) ⋙ X) where
  pt := boundaryMaps X a
  π :=
    { app := fun f => boundaryValue X a (faceOfMatching f)
      naturality := fun f g k => by
        ext l φ
        exact (congrArg (φ.app _) (map_faceOfMatching k).symm).trans
          (NatTrans.naturality_apply φ k.hom.right.hom (faceOfMatching f)) }

section Factorization

variable {a} {m : (Fin N → SimplexCategory)ᵒᵖ}
  (f : (representableBoundaryPresheaf.{u} a).toFunctor.obj m)

/-- The face through which a multi-simplex of the boundary factors. -/
def face : (fun i => image (f.1.down i)) ⟶ a := fun i => image.ι (f.1.down i)

/-- The family of surjections onto the face of a multi-simplex of the boundary. -/
def degeneracy : m.unop ⟶ fun i => image (f.1.down i) := fun i => factorThruImage (f.1.down i)

/-- A multi-simplex of the boundary factors through its face. -/
theorem degeneracy_face : degeneracy f ≫ face f = f.1.down :=
  funext fun i => image.fac (f.1.down i)

/-- The face of a multi-simplex of the boundary is a proper one. -/
theorem not_identities_face : ¬ MorphismProperty.identities _ (face f).op := by
  intro h
  obtain ⟨i, hi⟩ := (mem_representableBoundaryPresheaf_iff f.1).1 f.2
  have key : ∀ {b c : Fin N → SimplexCategory} (g : b ⟶ c),
      MorphismProperty.identities _ g → ∀ i, IsIso (g i) := by
    rintro _ _ _ ⟨_⟩ i
    exact inferInstanceAs (IsIso (𝟙 _))
  have hiso : IsIso (image.ι (f.1.down i)) :=
    key (face f) ((MorphismProperty.identities_op_iff _).1 h) i
  have hepi : Epi (f.1.down i) := by
    rw [← image.fac (f.1.down i)]
    exact epi_comp _ _
  exact hi (SimplexCategory.epi_iff_surjective.1 hepi)

/-- The face of a multi-simplex of the boundary, as an object of the matching category. -/
def faceObj : (multiSimplices N).op.MatchingCategory (op a) :=
  matchingMk _ (face f).op (fun i => inferInstanceAs (Mono (image.ι (f.1.down i))))
    (not_identities_face f)

variable {m' : (Fin N → SimplexCategory)ᵒᵖ} (u : m ⟶ m')

/-- The face of a restricted multi-simplex is a face of the face. -/
def faceRestrict :
    (fun i => image (((representableBoundaryPresheaf.{u} a).toFunctor.map u f).1.down i)) ⟶
      fun i => image (f.1.down i) :=
  fun i => image.preComp (u.unop i) (f.1.down i)

/-- The degeneracy of a restricted multi-simplex. -/
theorem degeneracy_faceRestrict :
    degeneracy ((representableBoundaryPresheaf.{u} a).toFunctor.map u f) ≫ faceRestrict f u =
      u.unop ≫ degeneracy f :=
  funext fun i => image.factorThruImage_preComp (u.unop i) (f.1.down i)

/-- The face of a restricted multi-simplex, in the matching category. -/
def faceObjRestrict :
    faceObj f ⟶ faceObj ((representableBoundaryPresheaf.{u} a).toFunctor.map u f) :=
  matchingHom (faceRestrict f u).op
    (fun i => inferInstanceAs (Mono (image.preComp (u.unop i) (f.1.down i))))
    (congrArg Quiver.Hom.op (funext fun i => image.preComp_ι (u.unop i) (f.1.down i)))

end Factorization

/-- Compatible values at the faces give a map from the boundary. -/
def boundaryLift (s : Cone ((multiSimplices N).op.matchingForget (op a) ⋙ X)) :
    s.pt ⟶ boundaryMaps X a where
  app l := TypeCat.ofHom fun x =>
    { app := fun m => TypeCat.ofHom fun f =>
        (X.map (degeneracy f).op).app l ((s.π.app (faceObj f)).app l x)
      naturality := fun m m' u => by
        ext f
        have h1 := congrArg (fun q => q.app l x) (s.w (faceObjRestrict f u))
        have h2 : X.map (faceRestrict f u).op ≫
            X.map (degeneracy ((representableBoundaryPresheaf.{u} a).toFunctor.map u f)).op =
              X.map (degeneracy f).op ≫ X.map u := by
          rw [← X.map_comp, ← op_comp, degeneracy_faceRestrict, op_comp, X.map_comp]
          rfl
        exact (congrArg ((X.map _).app l) h1.symm).trans
          (congrArg (fun q => q.app l ((s.π.app (faceObj f)).app l x)) h2) }
  naturality l l' g := by
    ext x
    refine NatTrans.ext (funext fun m => ?_)
    ext f
    exact NatTrans.naturality_apply (s.π.app (faceObj f) ≫ X.map (degeneracy f).op) g x

/-- A face that is given as an object of the matching category, and the face of this face. -/
def faceObjFace (f : (multiSimplices N).op.MatchingCategory (op a)) :
    faceObj (faceOfMatching.{u} f) ⟶ f :=
  matchingHom (degeneracy (faceOfMatching.{u} f)).op
    (fun i => by
      have h : Mono (f.obj.hom.hom.unop i) := f.obj.hom.property i
      have : Mono (factorThruImage (f.obj.hom.hom.unop i) ≫ image.ι (f.obj.hom.hom.unop i)) := by
        rwa [image.fac]
      exact mono_of_mono (factorThruImage (f.obj.hom.hom.unop i)) (image.ι _))
    (congrArg Quiver.Hom.op (degeneracy_face (faceOfMatching.{u} f)))

variable {a} in
/-- A multi-simplex of the boundary is degenerate over its face. -/
theorem map_degeneracy {m : (Fin N → SimplexCategory)ᵒᵖ}
    (f : (representableBoundaryPresheaf.{u} a).toFunctor.obj m) :
    (representableBoundaryPresheaf.{u} a).toFunctor.map (degeneracy f).op
      (faceOfMatching (faceObj f)) = f :=
  Subtype.ext (congrArg ULift.up (degeneracy_face f))

/-- **The maps from the boundary are the limit over the matching category.** -/
def isLimitBoundaryCone : IsLimit (boundaryCone X a) where
  lift := boundaryLift X a
  fac s f := s.w (faceObjFace a f)
  uniq s k hk := by
    ext l x
    refine NatTrans.ext (funext fun m => ?_)
    ext f
    have h1 := NatTrans.naturality_apply (k.app l x) (degeneracy f).op (faceOfMatching (faceObj f))
    rw [map_degeneracy] at h1
    exact h1.trans
      (congrArg (fun q => (X.map (degeneracy f).op).app l (q.app l x)) (hk (faceObj f)))

end Published2.Reedy
