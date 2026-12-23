import Canon.Lemmas.InfinityCat.LeftStraighten.PathValues
import Canon.Lemmas.InfinityCat.Straightening.Systems

/-!
# Simplices of the nerve of coCartesian fibrations as maps along paths

A simplicial functor from a thickened linear order to the simplicial sets over `S` assigns to a
chain of paths from `a` to `b` a function from the simplices of the object at `a` to those of the
object at `b`, naturally and compatibly with composition.  A simplex of the coherent nerve of
coCartesian fibrations over `S` is such a functor, and it is the simplex of a coCartesian system
with its objects exactly when the transports of the system along paths are its functions.

## Main definitions and results

* `InfinityCat.Straightening.overDiagram`: a simplex of the nerve as a functor to objects over `S`.
* `InfinityCat.Straightening.pathValue` with `hom_pathValue`, `pathValue_map`, `pathValue_id`,
  `pathValue_comp`.
* `InfinityCat.Straightening.toNerve_eq`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}}

section Value

variable {J : Type u} [LinearOrder J]
  (z : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Over S)) {a b c : J}
  {d d' : SimplexCategoryᵒᵖ}

/-- The function of a diagram over `S` along a chain of paths. -/
noncomputable def pathValue (s : (Chains a b).obj d) (x : (z.obj ⟨a⟩).left.obj d) :
    (z.obj ⟨b⟩).left.obj d :=
  (show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app d (𝟙 d) x

/-- The value of a diagram at an operator is the function along the restricted chain. -/
theorem app_eq_pathValue (s : (Chains a b).obj d) {m : SimplexCategoryᵒᵖ} (f : d ⟶ m)
    (x : (z.obj ⟨a⟩).left.obj m) :
    (show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
      (z.map ⟨a⟩ ⟨b⟩).app d s).1.app m f x = pathValue z ((Chains a b).map f s) x := by
  have h := NatTrans.naturality_apply (z.map ⟨a⟩ ⟨b⟩) f s
  refine Eq.trans ?_ (congrArg (fun v : (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj m =>
    v.1.app m (𝟙 m) x) h).symm
  change _ = (show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app m (f ≫ 𝟙 m) x
  rw [Category.comp_id]

/-- The functions of a diagram lie over the base. -/
theorem hom_pathValue (s : (Chains a b).obj d) (x : (z.obj ⟨a⟩).left.obj d) :
    (z.obj ⟨b⟩).hom.app d (pathValue z s x) = (z.obj ⟨a⟩).hom.app d x :=
  ConcreteCategory.congr_hom ((show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).2 d (𝟙 d)) x

/-- The functions of a diagram are natural. -/
theorem pathValue_map (θ : d ⟶ d') (s : (Chains a b).obj d) (x : (z.obj ⟨a⟩).left.obj d) :
    (z.obj ⟨b⟩).left.map θ (pathValue z s x) =
      pathValue z ((Chains a b).map θ s) ((z.obj ⟨a⟩).left.map θ x) := by
  rw [← app_eq_pathValue z s θ]
  have h := (show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.naturality θ (𝟙 d)
  refine (ConcreteCategory.congr_hom h x).symm.trans ?_
  change _ = (show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app d' θ ((z.obj ⟨a⟩).left.map θ x)
  refine congrArg (fun f => (show (SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩)).obj d from
    (z.map ⟨a⟩ ⟨b⟩).app d s).1.app d' f ((z.obj ⟨a⟩).left.map θ x)) ?_
  exact Category.id_comp θ

/-- The function along a constant chain is the identity. -/
theorem pathValue_id (a : J) (x : (z.obj ⟨a⟩).left.obj d) :
    pathValue z (Chains.id a d) x = x :=
  congrArg (fun φ : 𝟙_ SSet.{u} ⟶ SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨a⟩) =>
    (φ.app d PUnit.unit).1.app d (𝟙 d) x) (z.map_id ⟨a⟩)

/-- The function along a composite chain is the composite of the functions. -/
theorem pathValue_comp (s : (Chains a c).obj d) (t : (Chains c b).obj d)
    (x : (z.obj ⟨a⟩).left.obj d) :
    pathValue z (Chains.comp s t) x = pathValue z t (pathValue z s x) :=
  congrArg (fun φ : (Chains a c ⊗ Chains c b : SSet.{u}) ⟶
      SSet.overSHom (z.obj ⟨a⟩) (z.obj ⟨b⟩) =>
    (φ.app d ((s, t) : (Chains a c ⊗ Chains c b : SSet.{u}).obj d)).1.app d (𝟙 d) x)
    (z.map_comp ⟨a⟩ ⟨c⟩ ⟨b⟩)

end Value

variable {n : ℕ}

/-- A simplex of the nerve of coCartesian fibrations as a diagram over `S`. -/
noncomputable abbrev overDiagram (z : (coCartesianFibrationCategory S).obj (op ⦋n⦌)) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) (Over S) :=
  EnrichedFunctor.comp SSet z (coCartesianSubcategory S).inclusion

/-- The objects of a simplex of the nerve are coCartesian fibrations. -/
theorem isCoCartesianFibration_overDiagram (z : (coCartesianFibrationCategory S).obj (op ⦋n⦌))
    (a : ULift.{u} (Fin (n + 1))) : IsCoCartesianFibration ((overDiagram z).obj ⟨a⟩).hom :=
  let z' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (coCartesianSubcategory S).Obj := z
  let X : (coCartesianSubcategory S).Obj := z'.obj ⟨a⟩
  Subtype.property (p := fun X : Over S => IsCoCartesianFibration X.hom) X

/-- A coCartesian system whose transports along chains of paths are the functions of `z` has the
simplex `z`. -/
theorem toNerve_eq (z : (coCartesianFibrationCategory S).obj (op ⦋n⦌))
    {e : Family (S ⊗ Δ[n])} (σ : System e fun i => (overDiagram z).obj ⟨⟨i⟩⟩)
    (hq : IsCoCartesianSimplex ⦋n⦌ ⟨e, _, σ⟩)
    (h : ∀ (a b : ULift.{u} (Fin (n + 1))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
      (x : ((overDiagram z).obj ⟨a⟩).left.obj d), σ.along s x = pathValue (overDiagram z) s x) :
    toNerve hq = z := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine congrArg (fun v => (⟨EnrichedFunctor.obj z i, EnrichedFunctor.obj z j, v⟩ :
    Σ A B : (coCartesianSubcategory S).Obj,
      (coCartesianMappingSpace A.1 B.1 : SSet.{u}).obj d)) (Subtype.ext ?_)
  refine System.value_ext fun k f x => ?_
  exact (h i.as j.as k _ x).trans (app_eq_pathValue (overDiagram z) s f x).symm

end InfinityCat.Straightening
