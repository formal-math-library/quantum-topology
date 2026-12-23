/-
Open and closed algebras as theories of boundary conditions.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal
import Canon.Lemmas.FurtherNotions.OpenClosed.MaximalBoundary

/-!
# The boundary conditions of an open and closed algebra

An open and closed algebra (`OpenClosedAlgebra`) consists of spaces `O a b` of open strings with
products, traces and transition maps. With `O a b` as the morphisms from `a` to `b` its boundary
conditions are a linear category (`FurtherNotions.Conditions`), and the algebra is a theory on it
(`FurtherNotions.conditionsTheory`).
-/

open CategoryTheory OpenClosed Module

universe u v w

noncomputable section

namespace FurtherNotions

variable {k : Type w} [Field k] {C : CommFrobeniusAlgebra.{w, u} k} {B₀ : Type v}
  (𝒯 : OpenClosedAlgebra.{u} k C B₀)

/-- The boundary conditions of an open and closed algebra, with `O a b` as the morphisms from `a` to
`b`. -/
@[nolint unusedArguments]
def Conditions (_ : OpenClosedAlgebra.{u} k C B₀) : Type v := B₀

/-- Composition is the product of open strings. -/
instance : Category.{u} (Conditions 𝒯) where
  Hom a b := 𝒯.A.O a b
  id a := 𝒯.A.one a
  comp {a b c} f g := 𝒯.A.mul a b c f g
  id_comp f := 𝒯.A.one_mul _ _ f
  comp_id f := 𝒯.A.mul_one _ _ f
  assoc f g h := 𝒯.A.mul_assoc _ _ _ _ f g h

/-- The product is additive in both factors. -/
instance : Preadditive (Conditions 𝒯) where
  homGroup a b := 𝒯.A.addCommGroup a b
  add_comp (a b c : B₀) f f' g := LinearMap.map_add₂ (𝒯.A.mul a b c) f f' g
  comp_add (a b c : B₀) f g g' := (𝒯.A.mul a b c f).map_add g g'

/-- The product is linear in both factors. -/
instance : Linear k (Conditions 𝒯) where
  homModule a b := 𝒯.A.module a b
  smul_comp (a b c : B₀) r f g := LinearMap.map_smul₂ (𝒯.A.mul a b c) r f g
  comp_smul (a b c : B₀) f r g := (𝒯.A.mul a b c f).map_smul r g

/-- The spaces of open strings are finite-dimensional. -/
theorem finite_openStates (a b : B₀) : FiniteDimensional k (𝒯.A.O a b) :=
  have := 𝒯.perfect.isPerfPair a b
  have : IsReflexive k (𝒯.A.O a b) := .of_isPerfPair (𝒯.A.pairing a b)
  inferInstance

/-- An open string whose products with all strings back have trace zero is zero. -/
theorem eq_zero_of_trace (a b : B₀) (ψ : 𝒯.A.O a b)
    (h : ∀ φ : 𝒯.A.O b a, 𝒯.A.trace a (𝒯.A.mul a b a ψ φ) = 0) : ψ = 0 :=
  (𝒯.perfect.isPerfPair a b).bijective_left.1
    ((LinearMap.ext h).trans (map_zero (𝒯.A.pairing a b)).symm)

/-- The trace of `η ↦ ψ η χ` in terms of the closed strings of `ψ` and `χ`. -/
theorem trace_comp_comp (a b : Conditions 𝒯) (ψ : a ⟶ a) (χ : b ⟶ b) :
    LinearMap.trace k (a ⟶ b) (Linear.leftComp k b ψ ∘ₗ Linear.rightComp k a χ) =
      C.form (𝒯.T.openToClosed b χ * 𝒯.T.openToClosed a ψ) := by
  have h : Linear.leftComp k b ψ ∘ₗ Linear.rightComp k a χ =
      Linear.rightComp k a χ ∘ₗ Linear.leftComp k b ψ :=
    LinearMap.ext fun η => (Category.assoc ψ η χ).symm
  rw [h, mul_comm]
  exact (𝒯.cardy b a χ ψ).trans ((𝒯.perfect.symm a a _ _).trans (𝒯.T.adjoint a ψ _).symm)

/-- An open and closed algebra as a theory on its boundary conditions. -/
def conditionsTheory : BoundaryTheory C (Conditions 𝒯) :=
  let ι (a : Conditions 𝒯) : C →ₐ[k] End a :=
    AlgHom.ofLinearMap (𝒯.T.closedToOpen a) (𝒯.T.map_one a)
      fun c d => (congrArg (𝒯.T.closedToOpen a) (mul_comm c d)).trans (𝒯.T.map_mul a d c)
  { finite := finite_openStates 𝒯
    boundaryTrace := 𝒯.A.trace
    boundaryTrace_comm := 𝒯.perfect.symm
    nondegenerate := eq_zero_of_trace 𝒯
    toEnd := ι
    central := 𝒯.T.central
    adjoint := 𝒯.T.openToClosed
    adjoint_spec := 𝒯.T.adjoint
    cardy := BoundaryMaximal.cardy_of_trace (B' := Conditions 𝒯) 𝒯.A.trace 𝒯.perfect.symm
      (eq_zero_of_trace 𝒯) ι 𝒯.T.openToClosed 𝒯.T.adjoint (trace_comp_comp 𝒯) }

section Functor

variable {B : Type*} [Category* B] [Preadditive B] [Linear k B] {B' : Type*} [Category* B']
  [Preadditive B'] [Linear k B'] (T : BoundaryTheory C B) (T' : BoundaryTheory C B') {F : B ⥤ B'}
  [F.Full] (hF : ∀ (a : B) (f : a ⟶ a), T'.boundaryTrace (F.obj a) (F.map f) = T.boundaryTrace a f)

include hF in
/-- A full functor that preserves the traces is additive. -/
theorem additive_of_boundaryTrace : F.Additive where
  map_add {a b f g} := sub_eq_zero.1 <| T'.nondegenerate _ _ _ fun φ => by
    obtain ⟨φ, rfl⟩ := F.map_surjective φ
    simp only [Preadditive.sub_comp, Preadditive.add_comp, map_sub, map_add, ← F.map_comp, hF,
      sub_self]

include hF in
/-- A full functor that preserves the traces is linear. -/
theorem linear_of_boundaryTrace : F.Linear k where
  map_smul {a b} f r := sub_eq_zero.1 <| T'.nondegenerate _ _ _ fun φ => by
    obtain ⟨φ, rfl⟩ := F.map_surjective φ
    simp only [Preadditive.sub_comp, Linear.smul_comp, map_sub, map_smul, ← F.map_comp, hF,
      sub_self]

end Functor

end FurtherNotions
