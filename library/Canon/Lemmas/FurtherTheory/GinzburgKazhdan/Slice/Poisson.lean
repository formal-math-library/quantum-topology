/-
The Poisson algebra of functions on the bundle over a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Poisson.Coaction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Bundle
import Canon.Lemmas.Poisson.DerivationFamily

/-!
# The Poisson bracket on `G × S`

The bracket, the moment map and the left translations of the bundle over a Kostant slice `S`, as
operations on the functions on `G × S`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.bundle`: the Hamiltonian algebra of the bundle.
* `FurtherTheory.GinzburgKazhdan.bundlePoisson`, `FurtherTheory.GinzburgKazhdan.bundleMoment`,
  `FurtherTheory.GinzburgKazhdan.bundleAct`: the bracket, the moment map and the translations.

## Main results

* `FurtherTheory.GinzburgKazhdan.bundlePoisson_linear`: the Hamiltonian fields of the elements of
  the Lie algebra.
* `FurtherTheory.GinzburgKazhdan.bundlePoisson_baseFunction`: the bracket of functions on the group.
* `FurtherTheory.GinzburgKazhdan.bundlePoisson_bundleMoment`: the Hamiltonian fields of the moment
  map.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)

/-- The Hamiltonian algebra of the bundle over a Kostant slice. -/
def bundle : HamiltonianAlgebra fun _ : Unit ↦ G :=
  (exists_bundle hehf).choose

/-- The elements of this algebra as functions on `G × S`. -/
def bundleEquiv : (bundle hehf).carrier ≃ₐ[ℂ] bundleFunctions (kostantSlice hehf) :=
  (exists_bundle hehf).choose_spec.choose

/-- The algebra is that of the slice. -/
theorem isSliceBundle_bundle :
    HamiltonianAlgebra.IsSliceBundle (kostantSlice hehf) (bundle hehf) :=
  (exists_bundle hehf).choose_spec.choose_spec.1

/-- The Poisson bracket on the functions on `G × S`. -/
def bundlePoisson : PoissonAlgebra ℂ (bundleFunctions (kostantSlice hehf)) :=
  (bundle hehf).poisson.transport (bundleEquiv hehf)

/-- The moment map on the functions on `G × S`. -/
def bundleMoment : G.LieAlg →ₗ[ℂ] bundleFunctions (kostantSlice hehf) :=
  (bundleEquiv hehf).toLinearMap ∘ₗ ((bundle hehf).action ()).comoment

/-- The values of the moment map. -/
theorem bundleMoment_apply (ξ : G.LieAlg) (y : PointGroup G × kostantSlice hehf) :
    (bundleMoment hehf ξ).1 y = y.2.1 (PointDerivation.adjoint (pointInv y.1.ofConv) ξ) :=
  (exists_bundle hehf).choose_spec.choose_spec.2.2.1 ξ y.1 y.2

/-- The left translations of the functions on `G × S`. -/
def bundleAct (h : PointGroup G) :
    bundleFunctions (kostantSlice hehf) →ₐ[ℂ] bundleFunctions (kostantSlice hehf) :=
  (bundleEquiv hehf).toAlgHom.comp
    ((((bundle hehf).action ()).act h.ofConv).comp (bundleEquiv hehf).symm.toAlgHom)

/-- The values of a left translate. -/
theorem bundleAct_apply (h : PointGroup G) (F : bundleFunctions (kostantSlice hehf))
    (y : PointGroup G × kostantSlice hehf) :
    (bundleAct hehf h F).1 y = F.1 (h⁻¹ * y.1, y.2) := by
  refine ((exists_bundle hehf).choose_spec.choose_spec.2.1 h _ y.1 y.2).trans ?_
  change ((bundleEquiv hehf) ((bundleEquiv hehf).symm F)).1 _ = _
  rw [AlgEquiv.apply_symm_apply]

/-- The left translations as actions. -/
theorem bundleAct_bundleEquiv (h : PointGroup G) (F : (bundle hehf).carrier) :
    bundleAct hehf h (bundleEquiv hehf F) =
      bundleEquiv hehf (((bundle hehf).action ()).act h.ofConv F) := by
  change bundleEquiv hehf (((bundle hehf).action ()).act h.ofConv
    ((bundleEquiv hehf).symm (bundleEquiv hehf F))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The bracket of two functions. -/
theorem bundlePoisson_bundleEquiv (F F' : (bundle hehf).carrier) :
    (bundlePoisson hehf).bracket (bundleEquiv hehf F) (bundleEquiv hehf F') =
      bundleEquiv hehf ((bundle hehf).poisson.bracket F F') :=
  PoissonAlgebra.transport_bracket_apply _ _ _ _

/-- The left translations preserve the bracket. -/
theorem bundlePoisson_bundleAct (h : PointGroup G) (F F' : bundleFunctions (kostantSlice hehf)) :
    (bundlePoisson hehf).bracket (bundleAct hehf h F) (bundleAct hehf h F') =
      bundleAct hehf h ((bundlePoisson hehf).bracket F F') := by
  obtain ⟨F, rfl⟩ := (bundleEquiv hehf).surjective F
  obtain ⟨F', rfl⟩ := (bundleEquiv hehf).surjective F'
  rw [bundleAct_bundleEquiv, bundleAct_bundleEquiv, bundlePoisson_bundleEquiv,
    bundlePoisson_bundleEquiv, bundleAct_bundleEquiv, HamiltonianAction.act_bracket_apply]

/-- The Hamiltonian field of an element `ξ` of the Lie algebra. -/
theorem bundlePoisson_linear {ξ x u : G.LieAlg} {s : kostantSlice hehf} (hξ : ξ = x + ⁅f, u⁆)
    (hx : ∀ y, s.1 ⁅x, y⁆ = 0) (F : bundleFunctions (kostantSlice hehf)) (g : PointGroup G) :
    ((bundlePoisson hehf).bracket (bundleMap _ (fibreFunction ξ)) F).1 (g, s) =
      -unitDerivative x fun h ↦ F.1 (g * h, s) := by
  obtain ⟨F, rfl⟩ := (bundleEquiv hehf).surjective F
  rw [← (bundleEquiv hehf).apply_symm_apply (bundleMap _ (fibreFunction ξ)),
    bundlePoisson_bundleEquiv]
  exact (exists_bundle hehf).choose_spec.choose_spec.2.2.2.1 ξ x u s hξ hx F g

/-- The bracket of two functions on the group. -/
theorem bundlePoisson_baseFunction {φ : G.functions} {g : PointGroup G} {s : kostantSlice hehf}
    {u : G.LieAlg}
    (hu : ∀ w, s.1 ⁅⁅f, u⁆, ⁅f, w⁆⁆ = unitDerivative ⁅f, w⁆ fun h ↦ (g * h).ofConv φ)
    (φ' : G.functions) :
    ((bundlePoisson hehf).bracket (bundleMap _ (baseFunction φ))
      (bundleMap _ (baseFunction φ'))).1 (g, s) =
        -unitDerivative ⁅f, u⁆ fun h ↦ (g * h).ofConv φ' := by
  rw [← (bundleEquiv hehf).apply_symm_apply (bundleMap _ (baseFunction φ)),
    ← (bundleEquiv hehf).apply_symm_apply (bundleMap _ (baseFunction φ')),
    bundlePoisson_bundleEquiv]
  exact (exists_bundle hehf).choose_spec.choose_spec.2.2.2.2 φ φ' g s u hu

/-- The moment map is a homomorphism of Lie algebras. -/
theorem bundleMoment_lie (ξ η : G.LieAlg) : bundleMoment hehf ⁅ξ, η⁆ =
    (bundlePoisson hehf).bracket (bundleMoment hehf ξ) (bundleMoment hehf η) :=
  (congrArg (bundleEquiv hehf) (((bundle hehf).action ()).comoment_lie ξ η)).trans
    (bundlePoisson_bundleEquiv hehf _ _).symm

/-- The moment map is equivariant. -/
theorem bundleAct_bundleMoment (h : PointGroup G) (ξ : G.LieAlg) :
    bundleAct hehf h (bundleMoment hehf ξ) =
      bundleMoment hehf (PointDerivation.adjoint h.ofConv ξ) :=
  (bundleAct_bundleEquiv hehf h _).trans
    (congrArg (bundleEquiv hehf) (HamiltonianAction.act_comoment_adjoint _ _ _))

/-- The moment map generates the left translations. -/
theorem bundlePoisson_bundleMoment (ξ : G.LieAlg) (F : bundleFunctions (kostantSlice hehf))
    (y : PointGroup G × kostantSlice hehf) :
    ((bundlePoisson hehf).bracket (bundleMoment hehf ξ) F).1 y =
      unitDerivative ξ fun h ↦ F.1 (h⁻¹ * y.1, y.2) := by
  obtain ⟨F, rfl⟩ := (bundleEquiv hehf).surjective F
  let χ : (bundle hehf).carrier →ₗ[ℂ] ℂ := (LinearMap.proj y).comp
    ((bundleFunctions (kostantSlice hehf)).val.toLinearMap.comp (bundleEquiv hehf).toLinearMap)
  refine (congrArg (fun F ↦ F.1 y) (bundlePoisson_bundleEquiv hehf _ _)).trans
    ((congrArg χ (((bundle hehf).action ()).bracket_comoment ξ F)).trans
      ((apply_formAction_toForm _ χ ξ F).trans (congrArg _ (funext fun h ↦ ?_))))
  rw [← bundleAct_apply, bundleAct_bundleEquiv, HamiltonianAction.act_apply]
  rfl

end FurtherTheory.GinzburgKazhdan
