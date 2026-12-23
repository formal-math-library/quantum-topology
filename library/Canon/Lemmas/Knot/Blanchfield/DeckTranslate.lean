/-
Laurent polynomials act on the classes of cycles through the translated chains.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Translated chains and the action of the Laurent polynomials

For a homeomorphism `t` of `E` a Laurent polynomial acts on chains by translates and on
`H₁(E; ℤ)` through `t`.  Translation commutes with boundaries and is compatible with classes.

## Main results

* `Knot.singularChainBoundary_polynomialTranslate`: translation commutes with boundaries.
* `Knot.smul_cycleClass_eq`: `f • [z] = [f z]`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial

noncomputable section

variable {E : Type} [TopologicalSpace E]

namespace Homeomorph

/-- The automorphisms of homology induced by homeomorphisms compose as they do. -/
theorem homologyAut_mul (t s : E ≃ₜ E) : homologyAut (t * s) = homologyAut t * homologyAut s := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  let F := (singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  change (F.map (TopCat.ofHom ((t * s : E ≃ₜ E) : C(E, E)))).hom x =
    (F.map (TopCat.ofHom (t : C(E, E)))).hom ((F.map (TopCat.ofHom (s : C(E, E)))).hom x)
  exact congrArg (fun h => ModuleCat.Hom.hom h x)
    (F.map_comp (TopCat.ofHom (s : C(E, E))) (TopCat.ofHom (t : C(E, E))))

/-- A power of the variable acts as the map induced by the power of the homeomorphism. -/
theorem T_smul (t : E ≃ₜ E) (k : ℤ) (x : homologyModule t) :
    (LaurentPolynomial.T k : ℤ[T;T⁻¹]) • x =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((t ^ k : E ≃ₜ E) : C(E, E)))).hom x := by
  show (AddMonoidAlgebra.lift ℤ (Module.End ℤ ((singularChainComplexB ℤ E).homology 1)) ℤ
    ((Units.coeHom _).comp (zpowersHom _ (homologyAut t)))) (AddMonoidAlgebra.single k 1) x = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  simp only [MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply, toAdd_ofAdd]
  exact (congrArg
    (fun u : (Module.End ℤ ((singularChainComplexB ℤ E).homology 1))ˣ => u.val x)
    (map_zpow (MonoidHom.mk' homologyAut homologyAut_mul) t k)).symm

end Homeomorph

namespace Knot

/-- Translation is additive in the polynomial. -/
theorem polynomialTranslate_add (t : E ≃ₜ E) {n : ℕ} (f g : ℤ[T;T⁻¹]) (β : singularChain E n) :
    polynomialTranslate t (f + g) β = polynomialTranslate t f β + polynomialTranslate t g β :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _

/-- The translate by one monomial. -/
theorem polynomialTranslate_C_mul_T (t : E ≃ₜ E) {n : ℕ} (m k : ℤ) (β : singularChain E n) :
    polynomialTranslate t (C m * T k) β = m • Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom ((t ^ k : E ≃ₜ E) : C(E, E)))).app (op ⦋n⦌)) β := by
  rw [← single_eq_C_mul_T]
  exact Finsupp.sum_single_index (zero_smul ℤ _)

/-- Translation commutes with boundaries. -/
theorem singularChainBoundary_polynomialTranslate (t : E ≃ₜ E) {n : ℕ} (f : ℤ[T;T⁻¹])
    (β : singularChain E (n + 1)) :
    singularChainBoundary E (n + 1) (polynomialTranslate t f β) =
      polynomialTranslate t f (singularChainBoundary E (n + 1) β) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [polynomialTranslate_add, map_add, hf, hg, polynomialTranslate_add]
  | C_mul_T k m =>
    rw [polynomialTranslate_C_mul_T, polynomialTranslate_C_mul_T, map_zsmul]
    congr 1
    apply (singularChainLinearEquivFinsupp ℤ E n).symm.injective
    rw [← Finsupp.lmapDomain_apply ℤ ℤ, ← Finsupp.lmapDomain_apply ℤ ℤ,
      singularChainLinearEquivFinsupp_symm_singularChainBoundary,
      singularChainLinearEquivFinsupp_symm_lmapDomain]
    refine Eq.trans ?_ (singularChainLinearEquivFinsupp_symm_lmapDomain _ n _).symm
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((singularChainMap ℤ ((t ^ k : E ≃ₜ E) : C(E, E))).comm (n + 1) n)) _

/-- A cycle in the finitely supported chains is a cycle of the complex. -/
theorem isCycle_of_boundary_eq_zero {n : ℕ} {z : singularChain E (n + 1)}
    (hz : singularChainBoundary E (n + 1) z = 0) :
    IsCycle ℤ (singularChainComplexB ℤ E) (n + 1)
      ((singularChainLinearEquivFinsupp ℤ E (n + 1)).symm z) := by
  rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary, hz,
    map_zero]

/-- The translated chain represents the multiple of the class. -/
theorem smul_cycleClass_eq (t : E ≃ₜ E) (f : ℤ[T;T⁻¹]) {z : singularChain E 1}
    (hz : singularChainBoundary E 1 z = 0) (x : t.homologyModule)
    (hx : x = cycleClass ℤ (singularChainComplexB ℤ E) 1
      ((singularChainLinearEquivFinsupp ℤ E 1).symm z)) :
    f • x = cycleClass ℤ (singularChainComplexB ℤ E) 1
      ((singularChainLinearEquivFinsupp ℤ E 1).symm (polynomialTranslate t f z)) := by
  have hcyc : ∀ g : ℤ[T;T⁻¹], IsCycle ℤ (singularChainComplexB ℤ E) 1
      ((singularChainLinearEquivFinsupp ℤ E 1).symm (polynomialTranslate t g z)) := fun g =>
    isCycle_of_boundary_eq_zero (by
      rw [singularChainBoundary_polynomialTranslate, hz]
      simp [polynomialTranslate])
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [add_smul, hf, hg, polynomialTranslate_add, map_add]
    exact (cycleClass_add ℤ 1 _ _ (hcyc f) (hcyc g)).symm
  | C_mul_T k m =>
    have h1 : (C m : ℤ[T;T⁻¹]) = (m : ℤ[T;T⁻¹]) := map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) m
    let φ := singularChainMap ℤ ((t ^ k : E ≃ₜ E) : C(E, E))
    let y := (singularChainLinearEquivFinsupp ℤ E 1).symm z
    have hy : IsCycle ℤ (singularChainComplexB ℤ E) 1 y := isCycle_of_boundary_eq_zero hz
    rw [mul_smul, h1, Int.cast_smul_eq_zsmul, Homeomorph.T_smul, hx, ← h1,
      polynomialTranslate_C_mul_T, map_zsmul, ← Finsupp.lmapDomain_apply ℤ ℤ,
      singularChainLinearEquivFinsupp_symm_lmapDomain]
    refine (congrArg (fun v : t.homologyModule => m • v) (homologyMap_cycleClass ℤ φ 1 y hy)).trans
      ((int_smul_eq_zsmul _ m _).symm.trans
        ((cycleClass_smul ℤ 1 m _ (isCycle_map ℤ φ 1 y hy)).symm.trans
          (congrArg (cycleClass ℤ (singularChainComplexB ℤ E) 1) (int_smul_eq_zsmul _ m _))))

end Knot
