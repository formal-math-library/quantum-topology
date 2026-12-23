/-
The branch divisor under changes of the function and of the curve.
-/
import Canon.Lemmas.GromovWitten.BranchMap.SpecialPoints
import Canon.Lemmas.StableMappingClass.Moduli.Family.MatchedCharts
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Laws of the branch divisor

The branch values of a function move with its values, and the branch divisor is the same for
isomorphic curves.

## Main results

* `GromovWitten.branchDivisor_affine`: affine changes of the function.
* `GromovWitten.branchDivisor_comp`: isomorphisms of curves.
-/

open Set Filter Topology
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- The image of a sum of multisets, finite or not. -/
theorem map_finsum_multiset {α β : Type*} {ι : Sort*} (φ : α → β) (S : ι → Multiset α) :
    (∑ᶠ i, S i).map φ = ∑ᶠ i, (S i).map φ :=
  (Multiset.mapAddMonoidHom φ).map_finsum_of_preimage_zero (fun _ h => Multiset.map_eq_zero.1 h) S

/-- The derivative of a polynomial with scaled roots. -/
theorem derivative_scaleRoots (Q : Polynomial ℂ) (s : ℂ) :
    (Q.scaleRoots s).derivative = Q.derivative.scaleRoots s := by
  ext j
  rw [Polynomial.coeff_derivative, Polynomial.coeff_scaleRoots, Polynomial.coeff_scaleRoots,
    Polynomial.coeff_derivative, Polynomial.natDegree_derivative,
    show Q.natDegree - (j + 1) = Q.natDegree - 1 - j by omega]
  ring

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The order does not change when the function is multiplied by a number. -/
theorem order_const_mul {t : ℂ} (ht : t ≠ 0) (f : X → ℂ) (x : X) :
    RiemannSurface.order (fun y => t * f y) x = RiemannSurface.order f x :=
  meromorphicOrderAt_mul_of_ne_zero (g := fun _ => t) analyticAt_const ht

/-- The order of the increment under an affine change. -/
theorem order_sub_affine {t : ℂ} (ht : t ≠ 0) (c : ℂ) (f : X → ℂ) (x : X) :
    RiemannSurface.order (fun y => t * f y + c - (t * f x + c)) x =
      RiemannSurface.order (fun y => f y - f x) x := by
  rw [← order_const_mul ht fun y => f y - f x]
  exact congrArg (RiemannSurface.order · x) (funext fun y => by ring)

end Surface

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- The part of a component under an affine change of the values. -/
theorem componentBranch_affine {u u' : Fin n → ℂ} (hu : ∀ i, u' i = 0 ↔ u i = 0) {t : ℂ}
    (ht : t ≠ 0) (c : ℂ) (f : C.carrier → ℂ) (x : C.carrier) :
    componentBranch C u' (fun y => t * f y + c) x =
      (componentBranch C u f x).map fun b => t * b + c := by
  have hs : finiteSpecial C u' = finiteSpecial C u := by simp only [finiteSpecial, hu]
  have hw : ∀ y, branchWeight C u' (fun y => t * f y + c) y = branchWeight C u f y := fun y => by
    unfold branchWeight
    rw [hs, ramification, order_sub_affine ht, ramification]
  unfold componentBranch
  rw [order_sub_affine ht]
  split_ifs with h
  · simp
  · simp only [map_finsum_multiset, Multiset.map_replicate, hw]

/-- **Affine changes**: when a function is multiplied by `t ≠ 0` and moved by `c`, and the
polynomials are scaled accordingly, so are the branch values. -/
theorem branchDivisor_affine {Q : Fin n → Polynomial ℂ} {u u' : Fin n → ℂ}
    (hu : ∀ i, u' i = 0 ↔ u i = 0) {t : ℂ} (ht : t ≠ 0) {s : Fin n → ℂ}
    (hs : ∀ i, s i ≠ 0 ∧ s i ^ (Q i).natDegree = t) (c : ℂ) (f : C.carrier → ℂ) :
    branchDivisor C (fun i => (Q i).scaleRoots (s i)) u' (fun y => t * f y + c) =
      (branchDivisor C Q u f).map fun b => t * b + c := by
  simp only [branchDivisor, componentBranch_affine hu ht, Multiset.map_add, map_finsum_multiset,
    hu]
  congr 1
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_cons, derivative_scaleRoots,
    Polynomial.roots_scaleRoots _ (hs i).1.isUnit, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun w _ => ?_)
  simp only [Function.comp_apply, Polynomial.scaleRoots_eval_mul, (hs i).2]
  ring

/-- The branch divisor sees of the numbers `u i` only which of them vanish. -/
theorem branchDivisor_congr (Q : Fin n → Polynomial ℂ)
    {u u' : Fin n → ℂ} (hu : ∀ i, u' i = 0 ↔ u i = 0) (f : C.carrier → ℂ) :
    branchDivisor C Q u' f = branchDivisor C Q u f := by
  have h := branchDivisor_affine (C := C) (Q := Q) hu one_ne_zero (s := 1)
    (fun i => ⟨one_ne_zero, one_pow _⟩) 0 f
  simpa using h

/-- The part of a component does not depend on its point. -/
theorem HasMarkPoles.componentBranch_eq {μ : Fin n → ℕ} {u : Fin n → ℂ} {f : C.carrier → ℂ}
    (hf : HasMarkPoles C μ u f) {x y : C.carrier} (hy : y ∈ connectedComponent x) :
    componentBranch C u f y = componentBranch C u f x := by
  have hK := connectedComponent_eq hy
  unfold componentBranch
  rw [← hK]
  by_cases h : RiemannSurface.order (fun z => f z - f x) x = ⊤
  · have := apply_eq_of_order_eq_top hf.mdifferentiableAt_of_notMem hf.order_neg h hy
    rw [if_pos h, if_pos this.2.2, this.2.1]
  · rw [if_neg h, if_neg (order_sub_ne_top_of_mem hf.mdifferentiableAt_of_notMem hf.order_neg h hy)]

variable {e : RiemannSurface.Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
  {u u' : Fin n → ℂ} (hu : ∀ i, u' i = 0 ↔ u i = 0)
include he hu

open scoped Classical in
/-- The part of a component under an isomorphism. -/
theorem componentBranch_comp (f : D.carrier → ℂ) (x : C.carrier) :
    componentBranch C u (fun y => f (e.toEquiv y)) x = componentBranch D u' f (e.toEquiv x) := by
  have hs : ∀ y, e.toEquiv y ∈ finiteSpecial D u' ↔ y ∈ finiteSpecial C u := fun y => by
    simp only [finiteSpecial, mem_union, he.mem_branchSet_iff, mem_image, mem_ofPred_eq, hu, he.2,
      e.toEquiv.injective.eq_iff]
  have hord : ∀ y, RiemannSurface.order (fun z => f (e.toEquiv z) - f (e.toEquiv y)) y =
      RiemannSurface.order (fun z => f z - f (e.toEquiv y)) (e.toEquiv y) := fun y =>
    order_comp_biholomorph e (fun z => f z - f (e.toEquiv y)) y
  have hw : ∀ y, branchWeight C u (fun y => f (e.toEquiv y)) y =
      branchWeight D u' f (e.toEquiv y) := fun y => by
    refine congrArg₂ (· + ·) ?_ (if_congr (hs y).symm rfl rfl)
    rw [ramification, hord, ramification]
  have hemb : IsOpenEmbedding e.toEquiv := (biholHomeomorph e).isOpenEmbedding
  have himage : e.toEquiv '' connectedComponent x = connectedComponent (e.toEquiv x) :=
    image_connectedComponent_eq hemb (by simp) x
  have hgenus : Surface.genus (connectedComponent (e.toEquiv x)) =
      Surface.genus (connectedComponent x) := by
    rw [← himage]
    exact genus_eq_of_homeomorph (hemb.isEmbedding.homeomorphImage _).symm
  have hcard : ((range D.mark ∪ D.branchSet) ∩ connectedComponent (e.toEquiv x)).ncard =
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard := by
    rw [← himage, ← ncard_image_of_injective _ e.toEquiv.injective]
    congr 1
    ext y
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
    simp only [mem_inter_iff, mem_union, e.toEquiv.injective.mem_set_image, he.mem_branchSet_iff,
      mem_range, he.2, e.toEquiv.injective.eq_iff]
  unfold componentBranch
  rw [hord, hgenus, hcard]
  split_ifs
  · rfl
  · rw [← himage, finsum_mem_image e.toEquiv.injective.injOn]
    simp only [hw]

/-- **The branch divisor under an isomorphism of curves.** -/
theorem branchDivisor_comp (Q : Fin n → Polynomial ℂ) {μ : Fin n → ℕ} {f : D.carrier → ℂ}
    (hf : HasMarkPoles D μ u' f) :
    branchDivisor C Q u (fun y => f (e.toEquiv y)) = branchDivisor D Q u' f := by
  simp only [branchDivisor, componentBranch_comp he hu, ← he.2, hu]
  congr 1
  set σ := (biholHomeomorph e).continuous.connectedComponentsMap
  have hσ : Function.Bijective σ :=
    (biholHomeomorph e).isQuotientMap.isCoinducing.connectedComponentsMap_bijective fun y => by
      rw [← (biholHomeomorph e).image_symm, image_singleton]
      exact isConnected_singleton
  rw [← finsum_comp σ hσ]
  refine finsum_congr fun K => hf.componentBranch_eq ?_
  rw [← ConnectedComponents.coe_eq_coe', HasMarkPoles.mk_componentPoint]
  exact congrArg σ (HasMarkPoles.mk_componentPoint K)

end GromovWitten
