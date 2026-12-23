/-
Coactions on algebras of functions from actions of the points of a group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentCoaction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.BalancedFunctions

/-!
# Coactions from actions of points

The points of a smooth group `G` act on an algebra `M` by automorphisms.  On a stable subalgebra all
of whose elements have algebraic orbit maps this is the action of the points for a coaction, and
the infinitesimal action is the derivative at the unit.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_coaction`: the coaction.
* `FurtherTheory.GinzburgKazhdan.apply_formAction_toForm`: the infinitesimal action.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra RightComodule TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- The infinitesimal action is the derivative of the action of the points at the unit. -/
theorem apply_formAction_toForm {M : Type} [AddCommGroup M] [Module ℂ M]
    (P : RightComodule ℂ G.functions M) (χ : M →ₗ[ℂ] ℂ) (ξ : G.LieAlg) (m : M) :
    χ (P.formAction (PointDerivation.toForm ℂ G.functions ξ) m) =
      unitDerivative ξ fun g ↦ χ (P.formAction g.ofConv.toLinearMap m) := by
  have h : ∀ φ : G.functions →ₗ[ℂ] ℂ, χ (P.formAction φ m) =
      φ (TensorProduct.lid ℂ _ (χ.rTensor G.functions (P.coact m))) := fun φ ↦ by
    rw [formAction_apply]
    induction P.coact m using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul n f => simp [mul_comm]
  rw [h, unitDerivative_eq fun g ↦ h g.ofConv.toLinearMap]

variable {M : Type} [CommRing M] [Algebra ℂ M]

/-- An action of the points on a subalgebra whose elements have algebraic orbit maps comes from a
coaction. -/
theorem exists_coaction (N : Subalgebra ℂ M) (t : PointGroup G → M →ₐ[ℂ] M)
    (hone : t 1 = AlgHom.id ℂ M) (hmul : ∀ g h, (t g).comp (t h) = t (g * h))
    (hN : ∀ g, ∀ F ∈ N, t g F ∈ N)
    (halg : ∀ F ∈ N, ∃ u : M ⊗[ℂ] G.functions, ∀ g, evalPoint M g.ofConv u = t g F) :
    ∃ P : RightComodule ℂ G.functions N, P.IsAlgebraCoaction ∧
      ∀ (g : PointGroup G) F, (P.formAction g.ofConv.toLinearMap F : M) = t g F := by
  have hex : ∀ F : N, ∃ u : N ⊗[ℂ] G.functions, ∀ g : PointGroup G,
      (evalPoint N g.ofConv u : M) = t g F := fun F ↦ by
    obtain ⟨u, hu⟩ := halg F F.2
    obtain ⟨v, rfl⟩ := mem_range_rTensor_of_forall_point (N := Subalgebra.toSubmodule N) (z := u)
      fun g ↦ by
        rw [← evalPoint_apply, hu (toConv g)]
        exact hN _ F F.2
    refine ⟨v, fun g ↦ ?_⟩
    rw [← hu, evalPoint_apply, evalPoint_apply, rid_lTensor_rTensor]
    rfl
  choose ρ hρ using hex
  have hext : ∀ {u v : N ⊗[ℂ] G.functions}, (∀ g : PointGroup G,
      (evalPoint N g.ofConv u : M) = evalPoint N g.ofConv v) → u = v := fun h ↦
    evalPoint_ext fun g ↦ Subtype.ext (h (toConv g))
  let σ : N →ₐ[ℂ] N ⊗[ℂ] G.functions :=
    { toFun := ρ
      map_one' := hext fun g ↦ by rw [hρ, map_one]; simp
      map_mul' := fun F F' ↦ hext fun g ↦ by rw [hρ, map_mul]; simp [hρ]
      map_zero' := hext fun g ↦ by rw [hρ, map_zero]; simp
      map_add' := fun F F' ↦ hext fun g ↦ by rw [hρ, map_add]; simp [hρ]
      commutes' := fun r ↦ hext fun g ↦ by rw [hρ, AlgHom.commutes]; simp }
  have hσ : ∀ (g : PointGroup G) F, (TensorProduct.rid ℂ N
      (g.ofConv.toLinearMap.lTensor N (σ F)) : M) = t g F := fun g F ↦ by
    rw [← evalPoint_apply]
    exact hρ F g
  refine ⟨ofAlgHom σ (coassoc_of_forall_point fun g g' F ↦ Subtype.ext ?_)
    (LinearMap.ext fun F ↦ Subtype.ext ?_), isAlgebraCoaction_ofAlgHom _ _, hσ⟩
  · rw [hσ (toConv g), hσ (toConv g'), hσ, ← hmul]
    rfl
  · refine (hσ 1 F).trans ?_
    rw [hone]
    rfl

end FurtherTheory.GinzburgKazhdan
