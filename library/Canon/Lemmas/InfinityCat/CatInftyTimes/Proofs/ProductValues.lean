import Canon.Lemmas.InfinityCat.CatElements.ReachedElements
import Canon.Lemmas.InfinityCat.CatElements.JointEquivalenceMap
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure
import Canon.Lemmas.InfinityCat.CatInftyTimes.Raise

/-!
# The products of families of infinity-categories under coCartesian edges

Along the projections to its members a family of infinity-categories goes to their product.  Along
any coCartesian edge the functor of products reaches all objects if the first product has an object:
up to an equivalence it is the projection to the product of some of the members.

## Main results

* `InfinityCat.CatInftyTimes.isEquivalence_pi_functor_raise`
* `InfinityCat.CatInftyTimes.isReached_product`
-/

universe u

open CategoryTheory SSet Simplicial Opposite CoherentNerve Limits

noncomputable section

namespace InfinityCat

/-- The functor of the edge of a morphism of infinity-categories. -/
theorem CatInfty.functor_morphismEdge {X Y : CatObj.{u}} (g : X ⟶ Y) :
    (functor (morphismEdge g)).hom = g :=
  (Arrow.mk_inj (T := CatObj.{u}) X Y).1
    ((CatTransfer.arrowOfEdge_edge (morphismEdge g)).symm.trans (arrowOfEdge_ofNerve g))

/-- The functors of the projections of a product are jointly an equivalence. -/
theorem CatInfty.isEquivalence_pi_of_isProductCone {n : ℕ} {x : CatInfty.{u} _⦋0⦌}
    {y : Fin n → CatInfty.{u} _⦋0⦌} (e : ∀ i, Edge x (y i))
    (h : IsProductCone (ComplementaryLemmas.edgeFan e)) :
    IsEquivalence (Pi.lift fun i => (CatInfty.functor (e i)).hom) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  exact (CatInfty.isEquivalence_pi_lift_iff e).2 fun W =>
    ComplementaryLemmas.CartesianStructure.bijective_of_isProductCone h W

/-- The projection to the products of some of the members is onto if there is a family of
objects. -/
theorem CatFamily.surjective_pi_map_collect {X : CatFamily.{u}} {n : ℕ}
    (α : Fin X.card → Option (Fin n)) (v : (productObj X).carrier _⦋0⦌) :
    Function.Surjective ((pi.map (X.collect α)).app (op ⦋0⦌)) := fun z => by
  choose x hx using fun i : Fin X.card => show ∃ x : (X.member i).obj (op ⦋0⦌),
      ∀ j (h : α i = some j), z j ⟨i, h⟩ = x from by
    by_cases hi : ∃ j, α i = some j
    · obtain ⟨j, hj⟩ := hi
      exact ⟨z j ⟨i, hj⟩, fun k h => by
        obtain rfl : j = k := Option.some_injective _ (hj.symm.trans h)
        rfl⟩
    · exact ⟨v i, fun j h => (hi ⟨j, h⟩).elim⟩
  exact ⟨x, funext fun j => funext fun i => (hx i.1 j i.2).symm⟩

namespace CatInftyTimes

/-- **The functor of products under a coCartesian edge of families reaches all objects**, up to
isomorphism, if the first product has an object. -/
theorem isReached_product {x y : CatInftyTimes.{u} _⦋0⦌} {e : Edge x y}
    (he : IsCoCartesianEdge proj e.edge) (v : (CatInfty.obj (product.app _ x)).obj _⦋0⦌)
    (c : (CatInfty.obj (product.app _ y)).obj _⦋0⦌) : CatInfty.IsReached (e.map product) c := by
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf x
  obtain ⟨Y, rfl⟩ := exists_eq_vertexOf y
  obtain ⟨f, rfl⟩ := exists_morphismEdge_eq e
  obtain ⟨-, s, -, hs, h'⟩ := (isCoCartesianEdge_edgeOf
    (X.isStrictlyCoCartesian_collect f.1)).exists_comparison he
      ((toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor _).trans
        (toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor f).symm)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (edgeOf (X.collect f.1)) s (edgeOf f)).2 hs
  have h₀ : (CatInfty.functor ((edgeOf (X.collect f.1)).map product)).hom =
      CatFamily.pi.map (X.collect f.1) :=
    (congrArg (fun e => (CatInfty.functor e).hom) (edgeOf_map_product _)).trans
      (CatInfty.functor_morphismEdge _)
  have (z : CatInfty.{u} _⦋0⦌) : Quasicategory (CatInfty.obj z).obj := (CatInfty.obj z).property
  obtain ⟨b, hb⟩ := (CatTransfer.isEquivalence_functor
    (((isInvertibleEdge_iff_edge s).2 ((isInvertibleEdge_iff_isIso_homMk s).2 h')).map
      product)).exists_areIsoObjects c
  obtain ⟨a, rfl⟩ := (h₀ ▸ CatFamily.surjective_pi_map_collect f.1 v :
    Function.Surjective ((CatInfty.functor ((edgeOf (X.collect f.1)).map product)).hom.app _)) b
  exact ⟨a, ((CatInfty.nonempty_compStruct_iff.1 ⟨t.map product⟩).areIsoObjects a).trans hb⟩

/-- The index set of a family in the next universe. -/
theorem proj_app_raise {d : ℕ} (z : CatInftyTimes.{u} _⦋d⦌) :
    proj.app _ (raise.{u}.app (op ⦋d⦌) ⟨z⟩) = NFin.ofULift.app _ ⟨proj.app _ z⟩ := by
  have h := congr_app raise_comp_proj.{u} (op ⦋d⦌)
  have h' := ConcreteCategory.congr_hom h ⟨z⟩
  exact h'

/-- **A family of small infinity-categories goes to the product of its members.** -/
theorem isEquivalence_pi_functor_raise {n : ℕ} {x : CatInftyTimes.{u} _⦋0⦌}
    (hx : proj.app _ x = NFin.pt n) {y : Fin n → CatInftyTimes.{u} _⦋0⦌} (a : ∀ i, Edge x (y i))
    (ha : ∀ i, IsCoCartesianEdge proj (a i).edge)
    (hr : ∀ i, proj.app _ (a i).edge = (NFin.rho n i).edge) :
    IsEquivalence (Pi.lift fun i =>
      (CatInfty.functor (((Ulift.edgeUp (a i)).map raise.{u}).map product)).hom) :=
  CatInfty.isEquivalence_pi_of_isProductCone _ (isProductCone_product
    (fun i => (Ulift.edgeUp (a i)).map raise.{u})
    ((proj_app_raise x).trans ((congrArg (fun z => NFin.ofULift.app _ ⟨z⟩) hx).trans
      (ComposableArrows.ext₀ rfl)))
    (fun i => (proj_app_raise _).trans ((congrArg (fun z => NFin.ofULift.app _ ⟨z⟩) (hr i)).trans
      (NFin.rho_edge_ulift.{u + 2, u + 1} n i).symm))
    fun i => isCoCartesianEdge_raise (ha i))

end CatInftyTimes

end InfinityCat
