/-
Sections of relative nerves as natural maps.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift

/-!
# Sections of relative nerves as natural maps

For a map `b : K ⟶ nerve I`, the simplices of `K` over an object `i` of `I` are the pairs of a
simplex of `K` and a morphism from the last object of its chain to `i`.  They form a functor of
`i`, and a map from `K` to the relative nerve of a diagram `F` over `b` is the same as a natural
transformation from this functor to `F`.  For `K` the nerve of `I` the functor sends `i` to the
nerve of the category over `i` (Lurie, *Higher topos theory*, §3.2.5).

## Main definitions and results

* `InfinityCat.RelativeNerve.overSimplices`: the functor of simplices over an object.
* `InfinityCat.RelativeNerve.sectionsEquiv`: maps over `b` as natural transformations.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat.Monadicity

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {K : SSet.{u}} (b : K ⟶ nerve I)

/-- A simplex of `K` with a morphism from the last object of its chain to `i`. -/
structure OverSimplex (i : I) (k : SimplexCategory) : Type u where
  /-- The simplex. -/
  simplex : K.obj (op k)
  /-- The morphism from the last object of the chain. -/
  hom : lastObj b simplex ⟶ i

variable {b}

theorem OverSimplex.ext {i : I} {k : SimplexCategory} {x y : OverSimplex b i k}
    (h : x.simplex = y.simplex)
    (h' : x.hom = eqToHom (congrArg (lastObj b) h) ≫ y.hom) : x = y := by
  obtain ⟨a, f⟩ := x
  obtain ⟨a', f'⟩ := y
  dsimp only at h
  subst h
  obtain rfl : f = f' := h'.trans (Category.id_comp _)
  rfl

/-- The face or degeneracy of a simplex over an object. -/
def OverSimplex.restrict {i : I} {k l : SimplexCategory} (x : OverSimplex b i k) (ψ : l ⟶ k) :
    OverSimplex b i l :=
  ⟨K.map ψ.op x.simplex, lastTransition b ψ x.simplex ≫ x.hom⟩

/-- The transition along an identity is an identification of last objects. -/
theorem lastTransition_id {k : SimplexCategory} (a : K.obj (op k)) :
    lastTransition b (𝟙 k) a =
      eqToHom (congrArg (lastObj b) (show K.map (𝟙 k).op a = a by rw [op_id, K.map_id]; rfl)) := by
  unfold lastTransition
  exact (congrArg (_ ≫ ·) ((chainAt b a).map_id _)).trans (Category.comp_id _)

/-- Restricting twice restricts along the composite. -/
theorem OverSimplex.restrict_restrict {i : I} {k l m : SimplexCategory} (x : OverSimplex b i k)
    (θ : l ⟶ k) (ψ : m ⟶ l) : (x.restrict θ).restrict ψ = x.restrict (ψ ≫ θ) := by
  refine OverSimplex.ext (show K.map ψ.op (K.map θ.op x.simplex) = K.map (ψ ≫ θ).op x.simplex by
    rw [op_comp, Functor.map_comp_apply]) ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.hom)
    (lastTransition_lastTransition b x.simplex ψ θ))).trans (Category.assoc _ _ _)

variable (b) in
/-- The simplices of `K` over an object, as a simplicial set. -/
def overObj (i : I) : SSet.{u} where
  obj k := OverSimplex b i k.unop
  map f := ↾fun x => x.restrict f.unop
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    refine OverSimplex.ext (show K.map (𝟙 k) x.simplex = x.simplex by rw [K.map_id]; rfl) ?_
    exact congrArg (· ≫ x.hom) (lastTransition_id x.simplex)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    (OverSimplex.restrict_restrict x f.unop g.unop).symm

variable (b) in
/-- The functor sending an object to the simplices of `K` over it. -/
def overSimplices : I ⥤ SSet.{u} where
  obj := overObj b
  map g :=
    { app := fun _ => ↾fun x => ⟨x.simplex, x.hom ≫ g⟩
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x => by
        change OverSimplex.mk (K.map f.unop.op x.simplex)
            ((lastTransition b f.unop x.simplex ≫ x.hom) ≫ g) =
          OverSimplex.mk (K.map f.unop.op x.simplex)
            (lastTransition b f.unop x.simplex ≫ x.hom ≫ g)
        rw [Category.assoc] }
  map_id i := by
    ext k x
    exact OverSimplex.ext rfl ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp f g := by
    ext k x
    change OverSimplex.mk x.simplex (x.hom ≫ f ≫ g) = OverSimplex.mk x.simplex ((x.hom ≫ f) ≫ g)
    rw [Category.assoc]

variable {F : I ⥤ SSet.{u}}

/-- The natural transformation that a family gives. -/
def natTransOfFamily (φ : Family b F) : overSimplices b ⟶ F where
  app i :=
    { app := fun k => ↾fun x => (F.map x.hom).app k (φ.val k.unop x.simplex)
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
        φ.map_val_natural f.unop x.simplex x.hom _ rfl }
  naturality i j g := by
    ext k x
    exact (map_map_apply F x.hom g _).symm

/-- The family that a natural transformation gives. -/
def familyOfNatTrans (α : overSimplices b ⟶ F) : Family b F where
  val k a := (α.app (lastObj b a)).app (op k) ⟨a, 𝟙 _⟩
  compat {k l} ψ a := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (α.app (lastObj b a)) ψ.op ⟨a, 𝟙 _⟩)
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (α.naturality (lastTransition b ψ a)) (op l)) ⟨K.map ψ.op a, 𝟙 _⟩).symm).trans ?_
    exact congrArg _ (show OverSimplex.mk (K.map ψ.op a) (𝟙 _ ≫ lastTransition b ψ a) =
        OverSimplex.mk (K.map ψ.op a) (lastTransition b ψ a ≫ 𝟙 _) by
      rw [Category.id_comp, Category.comp_id])

variable (b F) in
/-- Families over `b` are natural transformations out of the simplices over objects. -/
def familyEquiv : Family b F ≃ (overSimplices b ⟶ F) where
  toFun := natTransOfFamily
  invFun := familyOfNatTrans
  left_inv φ := Family.ext (funext fun k => funext fun a =>
    congrArg (fun g => g.app (op k) (φ.val k a)) (F.map_id _))
  right_inv α := by
    ext i k x
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (α.naturality x.hom) k) ⟨x.simplex, 𝟙 _⟩).symm).trans ?_
    exact congrArg _ (show OverSimplex.mk x.simplex (𝟙 _ ≫ x.hom) = x by rw [Category.id_comp]; rfl)

variable (b F) in
/-- **Maps into a relative nerve over `b` are natural transformations** out of the simplices over
objects. -/
def sectionsEquiv :
    { σ : K ⟶ relativeNerve F // σ ≫ Export.relativeNerve.proj F = b } ≃
      (overSimplices b ⟶ F) :=
  Equiv.trans
    { toFun := fun σ => Family.ofHom σ.1 σ.2
      invFun := fun φ => ⟨φ.toHom, φ.toHom_proj⟩
      left_inv := fun σ => Subtype.ext (Family.toHom_ofHom σ.1 σ.2)
      right_inv := fun φ => φ.ofHom_toHom }
    (familyEquiv b F)

/-- The natural transformation of a map, evaluated. -/
theorem sectionsEquiv_app (σ : { σ : K ⟶ relativeNerve F // σ ≫ Export.relativeNerve.proj F = b })
    {i : I} {k : SimplexCategory} (x : OverSimplex b i k) :
    ((sectionsEquiv b F σ).app i).app (op k) x =
      (F.map x.hom).app (op k) ((Family.ofHom σ.1 σ.2).val k x.simplex) :=
  rfl

/-- The equivalence commutes with maps of diagrams. -/
theorem sectionsEquiv_nerveMapNat {G : I ⥤ SSet.{u}} (α : F ⟶ G)
    (σ : { σ : K ⟶ relativeNerve F // σ ≫ Export.relativeNerve.proj F = b }) :
    sectionsEquiv b G ⟨σ.1 ≫ nerveMapNat α,
        (Category.assoc _ _ _).trans ((congrArg (σ.1 ≫ ·) (nerveMapNat_proj α)).trans σ.2)⟩ =
      sectionsEquiv b F σ ≫ α := by
  ext i k x
  exact (congrArg ((G.map x.hom).app k) (Family.ofHom_nerveMapNat α σ.1 σ.2 k.unop x.simplex)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality x.hom) k) _).symm

end

end InfinityCat.RelativeNerve
