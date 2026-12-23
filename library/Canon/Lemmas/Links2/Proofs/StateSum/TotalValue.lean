import Canon.Lemmas.Links2.Proofs.StateSum.SimplicialInvariant
import Canon.Other.Proofs.Lemmas.StateSum.Multilinear
import Canon.Published2.StateSum.StateValue

/-!
# The value of a state on a labelled oriented singular manifold

For a finite semisimple spherical category `Canon.StateSum.totalValue` is the product of the values
of all tetrahedra of a labelled oriented singular manifold, for a morphism and a dual morphism on
each triangle.  It is the official value `Published2.StateSum.totalValue` of the state sum model of
the category, the dual morphisms acting on the states by the trace pairing.

## Main results

* `Published2.Links.StateSum.totalValue_eq`: the two values agree.
-/

universe w v u t

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex
open scoped TensorProduct

namespace Published2.Links.StateSum

/-- The preimage of a linear form under the product of two perfect trace pairings, tested with two
morphisms, gives the value of the form at these morphisms. -/
theorem dualDistrib_inverseOrZero {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {X Y Z W : C}
    (h : Function.Bijective (StateSum.tracePairing₂ tr X Y Z W))
    (φ : Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z))) (y : Y ⟶ X) (w : W ⟶ Z) :
    TensorProduct.dualDistrib k _ _ ((StateSum.tracePairing tr X Y).flip y ⊗ₜ[k]
      (StateSum.tracePairing tr Z W).flip w)
        (StateSum.inverseOrZero (StateSum.tracePairing₂ tr X Y Z W) φ) = φ (y ⊗ₜ[k] w) := by
  have key (z : (X ⟶ Y) ⊗[k] (Z ⟶ W)) :
      TensorProduct.dualDistrib k _ _ ((StateSum.tracePairing tr X Y).flip y ⊗ₜ[k]
        (StateSum.tracePairing tr Z W).flip w) z =
          StateSum.tracePairing₂ tr X Y Z W z (y ⊗ₜ[k] w) := by
    induction z with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, LinearMap.add_apply]
  rw [key, StateSum.inverseOrZero, dif_pos h]
  exact congrArg (fun ψ : Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z)) => ψ (y ⊗ₜ[k] w))
    ((LinearEquiv.ofBijective _ h).apply_symm_apply φ)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {V : Type t} [DecidableEq V] [Fintype V] [LT V] {T : Canon.OrientedSingularManifold V}

/-- **The values of a state agree.**  Let the edges of an oriented singular manifold be labelled by
members of a family `S` of objects, for instance the family of all objects, and the triangles by
states `s` and dual states `y`.  The value of the proofs is the official one, in which a dual state
acts on the states by the trace.  The relation `<` is the order of the simplices; it can be `T.rel`
itself. -/
theorem totalValue_eq [P : Canon.PivotalCategory C] [hC : Canon.IsFiniteSemisimpleSpherical k C]
    (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces) {J : Type*} (S : J → C)
    (ℓ : (complex T).OrdEdge → J)
    (s : haveI := isOrdered_complex hrel
      ∀ f : (complex T).OrdTriangle, S (ℓ f.edge1) ⟶ S (ℓ f.edge0) ⊗ S (ℓ f.edge2))
    (y : haveI := isOrdered_complex hrel
      ∀ f : (complex T).OrdTriangle, S (ℓ f.edge0) ⊗ S (ℓ f.edge2) ⟶ S (ℓ f.edge1)) :
    letI := TensorCat.pivotalEquiv C P
    haveI := (isFiniteSemisimpleSpherical_iff k C).2 hC |>.1.1
    haveI : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
    haveI := isOrdered_complex hrel
    Published2.StateSum.totalValue (StateSum.familyModel (StateSum.sphericalTrace k) S)
        (positiveOrderings T) ℓ s
        (fun f => (StateSum.tracePairing (StateSum.sphericalTrace k) _ _).flip (y f)) =
      Canon.StateSum.totalValue k T (fun e => S (ℓ (edgeEquiv hrel e)))
        (fun f => s (triangleEquiv hrel f)) (fun f => y (triangleEquiv hrel f)) := by
  classical
  let Q := TensorCat.pivotalEquiv C P
  have hA : IsAdditiveSpherical k C := (isFiniteSemisimpleSpherical_iff k C).2 hC |>.1.1
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
  have hord := isOrdered_complex hrel
  have hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X :=
    fun _ => rfl
  have hpair : ∀ X Y : C, Canon.StateSum.homTracePairing k X Y =
      StateSum.tracePairing (StateSum.sphericalTrace k) X Y := fun X Y =>
    LinearMap.ext₂ fun f g => StateSum.endScalar_catTrace_eq_sphericalTrace hp (f ≫ g)
  have hflip := fun X Y : C => Canon.StateSum.homTracePairing_flip_bijective k X Y
  have hkey (X Y : C) (x : X ⟶ Y) (j : Fin (Module.finrank k (X ⟶ Y))) :
      StateSum.tracePairing (StateSum.sphericalTrace k) X Y x
        (Canon.pairingDualBasis (Canon.StateSum.homTracePairing k X Y) (hflip X Y)
          (Module.finBasis k _) j) = (Module.finBasis k (X ⟶ Y)).repr x j := by
    rw [← hpair]
    exact Canon.pairing_dualBasis_eq_repr _ _ _ x j
  have hdual (X Y : C) : TensorNetwork.IsDualPair
      (StateSum.tracePairing (StateSum.sphericalTrace k) X Y) (Module.finBasis k (X ⟶ Y))
      (Canon.pairingDualBasis (Canon.StateSum.homTracePairing k X Y) (hflip X Y)
        (Module.finBasis k _)) := by
    rw [← hpair]
    exact Canon.isDualPair_pairingDualBasis _ _ _
  have hbij (X Y Z W : C) :
      Function.Bijective (StateSum.tracePairing₂ (StateSum.sphericalTrace k) X Y Z W) :=
    StateSum.tracePairing₂_bijective _ _ _ _ _ (hdual X Y) (hdual Z W) (hkey X Y) (hkey Z W)
  let _ : Fintype (complex T).OrdTetrahedron := Fintype.ofEquiv _ (tetrahedronEquiv hrel)
  unfold Published2.StateSum.totalValue Canon.StateSum.totalValue
  rw [finprod_eq_prod_of_fintype]
  refine ((tetrahedronEquiv hrel).prod_comp _).symm.trans (Finset.prod_congr rfl fun τ _ => ?_)
  have hfun : (tetrahedronEquiv hrel τ).toFun = τ.1 := funext fun i => by fin_cases i <;> rfl
  unfold Published2.StateSum.tetrahedronValue Canon.StateSum.tetrahedronValue
  by_cases h : T.sign τ = 1
  · rw [if_pos (hfun.symm ▸ (mem_positiveOrderings_iff τ).2 h), if_pos h]
    refine ((dualDistrib_inverseOrZero (hbij _ _ _ _) _ _ _).trans
      (StateSum.posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm
  · rw [if_neg (hfun.symm ▸ fun h' => h ((mem_positiveOrderings_iff τ).1 h')), if_neg h]
    refine ((dualDistrib_inverseOrZero (hbij _ _ _ _) _ _ _).trans
      (StateSum.negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).trans ?_
    exact (StateSum.endScalar_catTrace_eq_sphericalTrace hp _).symm

end Published2.Links.StateSum
