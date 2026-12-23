/-
Homotopy coherent diagrams of diagrams of simplicial sets.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentLimits.CoherentLimit
import Canon.Published3.HomotopyCoherent.CoherentFunctor
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# Coherent functors to diagrams of simplicial sets

The coherent functors of the proofs have diagrams of simplicial sets on a category `I` as values,
and the chains of paths act on them.  They are the official homotopy coherent diagrams in the
simplicial category of the simplicial objects in the functors from `I` to sets: a map to a mapping
space there is an action.

## Main results

* `Published3.Links.CoherentFunctor.equiv`: the two notions agree.
* `Published3.Links.CoherentFunctor.equiv_restrict`: so do the restrictions along functors.
-/

open CategoryTheory Opposite MonoidalCategory SimplicialCategory

universe u v w w'

namespace Published3.Links.CoherentFunctor

open CobordismGeneral.CoherentLimits (Paths constChain mapChain)

/-- The paths between two elements of a finite linear order, in any universe. -/
abbrev liftedPaths {m : ℕ} (i j : Fin (m + 1)) : SSet.{w} :=
  thickeningPaths (ULift.up i) (ULift.up j)

/-- The simplices of the paths in a simplicial thickening are the chains of paths of the proofs. -/
def chainEquiv {m : ℕ} (i j : Fin (m + 1)) (q : SimplexCategoryᵒᵖ) :
    (liftedPaths.{w} i j).obj q ≃ (Fin (q.unop.len + 1) →o Paths.{0} i j) where
  toFun c :=
    let c : ComposableArrows (SimplicialThickening.Path (ULift.up i) (ULift.up j)) q.unop.len := c
    ⟨fun l => ⟨{x | ULift.up x ∈ (c.obj l).I}, (c.obj l).left, (c.obj l).right, fun _ hx =>
      ⟨(c.obj l).left_le _ hx, (c.obj l).le_right _ hx⟩⟩,
      fun _ _ h _ hx => (c.map (homOfLE h)).1.1.1 hx⟩
  invFun x :=
    { obj l := { I := {y | y.down ∈ (x l).1}
                 left := (x l).2.1
                 right := (x l).2.2.1
                 left_le := fun _ hy => ((x l).2.2.2 hy).1
                 le_right := fun _ hy => ((x l).2.2.2 hy).2 }
      map h := ⟨⟨⟨fun _ hy => x.monotone (leOfHom h) hy⟩⟩⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity of the thickening is the chain that stays at the path with one element. -/
theorem chainEquiv_eId {m : ℕ} (i : Fin (m + 1)) (q : SimplexCategoryᵒᵖ)
    (x : (𝟙_ SSet.{w}).obj q) : chainEquiv i i q ((eId SSet (SimplicialThickening.mk
      (ULift.up.{w} i))).app q x) = constChain (Paths.refl i) :=
  OrderHom.ext _ _ (funext fun _ => Paths.ext (Set.ext fun _ => ULift.ext_iff))

/-- The image of a chain of paths under a monotone map. -/
theorem chainEquiv_map {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (i j : Fin (m + 1))
    (q : SimplexCategoryᵒᵖ) (x : (liftedPaths.{w} i j).obj q) :
    chainEquiv (θ i) (θ j) q ((thickeningPaths.map θ.uliftMap (ULift.up i) (ULift.up j)).app q x) =
      mapChain θ (chainEquiv i j q x) := by
  refine OrderHom.ext _ _ (funext fun l => Paths.ext (Set.ext fun y => ?_))
  constructor
  · rintro ⟨z, hz, hy⟩
    exact ⟨z.down, hz, congrArg ULift.down hy⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z⟩, hz, rfl⟩

variable {P : Type u} [Category.{v} P] {I : Type w} [Category.{w'} I]

section Value

variable {A : SSet.{w}} {K L : SimplicialObject (I ⥤ Type)}

/-- A map to a mapping space of diagrams is determined by its values. -/
theorem hom_ext {f g : A ⟶ sHom K L}
    (h : ∀ q (x : A.obj q) q' (φ : q ⟶ q') (d : I) (a : (K.obj q').obj d),
      (Functor.HomObj.app (f.app q x) q' φ).app d a =
        (Functor.HomObj.app (g.app q x) q' φ).app d a) : f = g := by
  ext q x
  refine Functor.functorHom_ext fun q' φ => ?_
  ext d a
  exact h q x q' φ d a

/-- The action of the simplices of `A` that a map from `A` to a mapping space of diagrams gives. -/
def value (f : A ⟶ sHom K L) (q : SimplexCategoryᵒᵖ) (x : A.obj q) (d : I) (a : (K.obj q).obj d) :
    (L.obj q).obj d :=
  (Functor.HomObj.app (f.app q x) q (𝟙 q)).app d a

/-- The values at a restricted simplex. -/
theorem value_map (f : A ⟶ sHom K L) {q q' : SimplexCategoryᵒᵖ} (φ : q ⟶ q') (x : A.obj q) (d : I)
    (a : (K.obj q').obj d) :
    value f q' (A.map φ x) d a = (Functor.HomObj.app (f.app q x) q' φ).app d a := by
  have h := congrArg (fun y : (sHom K L).obj q' => Functor.HomObj.app y q' (𝟙 q'))
    (NatTrans.naturality_apply f φ x)
  refine (congrArg (fun g : K.obj q' ⟶ L.obj q' => g.app d a) h).trans ?_
  exact congrArg (fun g => (Functor.HomObj.app (f.app q x) q' g).app d a) (Category.comp_id φ)

/-- The action is compatible with the simplicial structure. -/
theorem value_naturality (f : A ⟶ sHom K L) {q q' : SimplexCategoryᵒᵖ} (φ : q ⟶ q') (x : A.obj q)
    (d : I) (a : (K.obj q).obj d) :
    value f q' (A.map φ x) d ((K.map φ).app d a) = (L.map φ).app d (value f q x d a) := by
  have h := congrArg (fun g => g.app d a) (Functor.HomObj.naturality (f.app q x) φ (𝟙 q))
  refine (value_map f φ x d _).trans (Eq.trans ?_ h)
  exact congrArg (fun g => (Functor.HomObj.app (f.app q x) q' g).app d ((K.map φ).app d a))
    (Category.id_comp φ).symm

/-- A map to a mapping space of diagrams is determined by the action. -/
theorem eq_of_value {f g : A ⟶ sHom K L} (h : ∀ q x d a, value f q x d a = value g q x d a) :
    f = g :=
  hom_ext fun q x q' φ d a => by rw [← value_map, ← value_map, h]

end Value

/-- The official diagram of a coherent functor of the proofs. -/
def toOfficial (D : CobordismGeneral.CoherentLimits.CoherentFunctor P I) :
    Published3.CoherentFunctor P (SimplicialObject (I ⥤ Type)) where
  obj p := (D.obj p).flip
  map c i j := (Functor.functorHomEquiv (D.obj (c.obj i.down)).flip (D.obj (c.obj j.down)).flip
    (thickeningPaths i j)).symm
      { app := fun q p =>
          { app := fun d => ↾fun a =>
              (D.act c i.down j.down d).app q (chainEquiv i.down j.down q p, a)
            naturality := fun d d' f => by
              ext a
              exact congrArg (fun g => g.app q (chainEquiv i.down j.down q p, a))
                (D.act_natural c i.down j.down f) }
        naturality := fun {q q'} f p => by
          ext d a
          exact ConcreteCategory.congr_hom ((D.act c i.down j.down d).naturality f)
            ((chainEquiv i.down j.down q p, a) : _ × _) }
  map_id c i := hom_ext fun q x q' f d a =>
    (congrArg (fun p => (D.act c i.down i.down d).app q' (p, a))
      (chainEquiv_eId i.down q' ((𝟙_ SSet).map f x))).trans (D.act_refl c i.down d q' a)
  map_comp c i j k := hom_ext fun q x q' f d a =>
    (D.act_comp c i.down j.down k.down d q'
      (chainEquiv i.down j.down q' ((thickeningPaths i j).map f x.1))
      (chainEquiv j.down k.down q' ((thickeningPaths j k).map f x.2)) a).symm
  map_reindex θ c i j := hom_ext fun q x q' f d a =>
    (D.act_map θ c i.down j.down d q' (chainEquiv i.down j.down q' ((thickeningPaths i j).map f x))
      a).trans (congrArg (fun p => (D.act c (θ i.down) (θ j.down) d).app q' (p, a))
        (chainEquiv_map θ i.down j.down q' _).symm)

/-- The coherent functor of the proofs that an official diagram gives. -/
def ofOfficial (F : Published3.CoherentFunctor P (SimplicialObject (I ⥤ Type))) :
    CobordismGeneral.CoherentLimits.CoherentFunctor P I where
  obj p := (F.obj p).flip
  act c i j d :=
    { app := fun q => ↾fun x => value (F.map c ⟨i⟩ ⟨j⟩) q ((chainEquiv i j q).symm x.1) d x.2
      naturality := fun q q' φ => by
        ext x
        exact value_naturality (F.map c ⟨i⟩ ⟨j⟩) φ ((chainEquiv i j q).symm x.1) d x.2 }
  act_natural c i j d d' f := by
    ext q x
    exact NatTrans.naturality_apply (Functor.HomObj.app
      ((F.map c ⟨i⟩ ⟨j⟩).app q ((chainEquiv i j q).symm x.1)) q (𝟙 q)) f x.2
  act_refl c i d q a :=
    (congrArg (fun y => value (F.map c ⟨i⟩ ⟨i⟩) q y d a)
      ((Equiv.symm_apply_eq _).2 (chainEquiv_eId i q PUnit.unit).symm)).trans
        (congrArg (fun g => value g q PUnit.unit d a) (F.map_id c ⟨i⟩))
  act_comp c i j l d q p p' a :=
    let x : (liftedPaths.{w} i j ⊗ liftedPaths.{w} j l : SSet.{w}).obj q :=
      ((chainEquiv i j q).symm p, (chainEquiv j l q).symm p')
    (congrArg (fun g => value g q x d a) (F.map_comp c ⟨i⟩ ⟨j⟩ ⟨l⟩)).symm
  act_map θ c i j d q p a :=
    (congrArg (fun g => value g q ((chainEquiv i j q).symm p) d a)
      (F.map_reindex θ c ⟨i⟩ ⟨j⟩)).trans
        (congrArg (fun y => value (F.map c ⟨θ i⟩ ⟨θ j⟩) q y d a)
          ((Equiv.eq_symm_apply _).2 ((chainEquiv_map θ i j q _).trans
            (congrArg _ ((chainEquiv.{w} i j q).apply_symm_apply p)))))

/-- **The coherent functors of the proofs** are the official homotopy coherent diagrams of
simplicial objects in the functors from `I` to sets. -/
def equiv : CobordismGeneral.CoherentLimits.CoherentFunctor P I ≃
    Published3.CoherentFunctor P (SimplicialObject (I ⥤ Type)) where
  toFun := toOfficial
  invFun := ofOfficial
  left_inv D := rfl
  right_inv F := by
    have h : @(toOfficial (ofOfficial F)).map = @F.map := by
      funext n c i j
      exact eq_of_value fun q x d a => congrArg (fun y => value (F.map c i j) q y d a)
        (ConcreteCategory.congr_hom ((thickeningPaths i j).map_id q) x)
    exact (Published3.CoherentFunctor.mk.injEq (toOfficial (ofOfficial F)).obj _ _ _ _ F.obj _
      F.map_id F.map_comp F.map_reindex).mpr ⟨rfl, heq_of_eq h⟩

/-- **The restrictions along a functor** agree. -/
theorem equiv_restrict {Q : Type*} [Category* Q]
    (D : CobordismGeneral.CoherentLimits.CoherentFunctor P I) (g : Q ⥤ P) :
    equiv (D.restrict g) = (equiv D).restrict g :=
  rfl

end Published3.Links.CoherentFunctor
