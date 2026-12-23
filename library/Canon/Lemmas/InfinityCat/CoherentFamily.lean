import Canon.Lemmas.InfinityCat.CoherentRelative
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Coherent families on a simplicial subset of a nerve

A map from a simplicial subset of the nerve of a category to a coherent nerve, once its objects
are fixed, is a family of values on the chains of paths in each chain, compatible with the
simplicial operators, identities, composition and maps of simplices.  In this form no equality of
objects has to be transported.

## Main definitions and results

* `CoherentNerve.Family A obj`, `CoherentNerve.Family.ofMap`, `CoherentNerve.Family.toMap`;
* `CoherentNerve.Family.toMap_eq`: a map is known by its values.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {Q : Type (max u v)} [Category.{max u v} Q]

/-- The monotone map of the vertices of a map of simplices. -/
abbrev vertexMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1)) :=
  f.toOrderHom.uliftMap

/-- Values on the chains of paths in the chains of a simplicial subset of a nerve, with given
objects. -/
structure Family (A : (nerve Q).Subcomplex) (obj : Q → C) where
  /-- The values. -/
  app : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i j : ULift.{v} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ),
    (Chains i j).obj d →
      (sHom (obj ((x.1 : ComposableArrows Q n).obj i.down))
        (obj ((x.1 : ComposableArrows Q n).obj j.down))).obj d
  /-- They commute with the simplicial operators. -/
  app_map : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i j : ULift.{v} (Fin (n + 1)))
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains i j).obj d),
    app x i j d' ((Chains i j).map θ s) = (sHom _ _).map θ (app x i j d s)
  /-- They send identities to identities. -/
  app_id : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i : ULift.{v} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ),
    app x i i d (Chains.id i d) = sId _ d
  /-- They respect composition. -/
  app_comp : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i e j : ULift.{v} (Fin (n + 1)))
    (d : SimplexCategoryᵒᵖ) (s : (Chains i e).obj d) (t : (Chains e j).obj d),
    app x i j d (Chains.comp s t) = sComp (app x i e d s) (app x e j d t)
  /-- They are natural in the chain. -/
  app_face : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : A.obj (op ⦋n⦌)) (i j : ULift.{v} (Fin (m + 1)))
    (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d),
    app x (vertexMap f i) (vertexMap f j) d (Chains.push (vertexMap f) s) =
      app ((A : SSet).map f.op x) i j d s

namespace Family

variable {A : (nerve Q).Subcomplex} {obj : Q → C}

/-- The coherent diagram of a family on one chain. -/
def diagram (F : Family A obj) {n : ℕ} (x : A.obj (op ⦋n⦌)) :
    Diagram fun i : ULift.{v} (Fin (n + 1)) => obj ((x.1 : ComposableArrows Q n).obj i.down) where
  app := F.app x
  app_map i j _ _ θ s := F.app_map x i j θ s
  app_id := F.app_id x
  app_comp := F.app_comp x

/-- The map to the coherent nerve given by a family. -/
noncomputable def toMap (F : Family A obj) : (A : SSet.{max u v}) ⟶ SimplicialNerve C where
  app d := ↾fun x => (F.diagram (n := d.unop.len) x).toFunctor
  naturality d d' θ := by
    ext x
    refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
    exact (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj e))
      (F.app_face θ.unop x i.as j.as e s)).symm

/-- The family of a map whose objects are the given ones. -/
noncomputable def ofMap (σ : (A : SSet.{max u v}) ⟶ SimplicialNerve C)
    (h : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i : ULift.{v} (Fin (n + 1))),
      (σ.app _ x).obj ⟨i⟩ = obj ((x.1 : ComposableArrows Q n).obj i.down)) : Family A obj where
  app x := (Diagram.ofFunctor (σ.app _ x) (h x)).app
  app_map x := (Diagram.ofFunctor (σ.app _ x) (h x)).app_map
  app_id x := (Diagram.ofFunctor (σ.app _ x) (h x)).app_id
  app_comp x := (Diagram.ofFunctor (σ.app _ x) (h x)).app_comp
  app_face {m n} f x i j d s := by
    refine sCast_eq_of_sigma_eq _ _ _ _ _ _ ?_
    exact (congrArg (fun S : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (m + 1)))) C =>
      (⟨S.obj ⟨i⟩, S.obj ⟨j⟩, (S.map ⟨i⟩ ⟨j⟩).app d s⟩ : Σ X Y : C, (sHom X Y).obj d))
      (NatTrans.naturality_apply σ f.op x)).symm

/-- A family with the values of a map gives that map. -/
theorem toMap_eq (F : Family A obj) (σ : (A : SSet.{max u v}) ⟶ SimplicialNerve C)
    (h : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i j : ULift.{v} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ)
      (s : (Chains i j).obj d), (⟨_, _, F.app x i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
        ⟨(σ.app _ x).obj ⟨i⟩, (σ.app _ x).obj ⟨j⟩, ((σ.app _ x).map ⟨i⟩ ⟨j⟩).app d s⟩) :
    F.toMap = σ := by
  ext d x
  exact enrichedFunctor_ext_of_sigma fun i j e s => h (n := d.unop.len) x i.as j.as e s

/-- The map of the family of a map is that map. -/
theorem toMap_ofMap (σ : (A : SSet.{max u v}) ⟶ SimplicialNerve C)
    (h : ∀ {n : ℕ} (x : A.obj (op ⦋n⦌)) (i : ULift.{v} (Fin (n + 1))),
      (σ.app _ x).obj ⟨i⟩ = obj ((x.1 : ComposableArrows Q n).obj i.down)) :
    (ofMap σ h).toMap = σ :=
  toMap_eq _ σ fun _ _ _ _ _ => mk_sCast _ _ _

end Family

end CoherentNerve
