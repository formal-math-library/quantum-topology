/-
The Poisson bracket of balanced functions.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Poisson.Diagonal

/-!
# The Poisson bracket of balanced functions

The balanced functions on `G^α × S` are the coisotropic reduction of the functions on `(G × S)^α`.
Their bracket is a sum over the factors: with the dependence on `S` counted in one factor `a`, each
factor contributes the bracket of `G × S` of the functions of this factor.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.balancedPoisson hehf α`: the bracket.
* `FurtherTheory.GinzburgKazhdan.legFunction a c g s F`: the balanced function `F` as a function of
  the factor `c`.

## Main results

* `FurtherTheory.GinzburgKazhdan.balancedPoisson_apply`: the values of the bracket.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f) {α : Type} [DecidableEq α]

/-- The balanced function `F` near the point `(g, s)` as a function of the factor `c`, the
dependence on the slice being counted in the factor `a`. -/
def legFunction (a c : α) (g : α → PointGroup G) (s : kostantSlice hehf) :
    balancedFunctions (kostantSlice hehf) α →ₐ[ℂ] bundleFunctions (kostantSlice hehf) :=
  (restrictFactor _ (diagonalPoint g s) c).comp ((diagonalLift _ a).comp
    (Subalgebra.inclusion fun _ hF ↦ hF.1))

/-- In the factor `a` the function depends on the slice. -/
theorem legFunction_self (a : α) (g : α → PointGroup G) (s : kostantSlice hehf)
    (F : balancedFunctions (kostantSlice hehf) α) (y : PointGroup G × kostantSlice hehf) :
    (legFunction hehf a a g s F).1 y = F.1 (Function.update g a y.1) y.2 := by
  change F.1 (fun b ↦ (Function.update (diagonalPoint g s) a y b).1)
    (Function.update (diagonalPoint g s) a y a).2 = _
  rw [Function.update_self]
  refine congrFun (congrArg F.1 (funext fun b ↦ ?_)) _
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h, diagonalPoint]

/-- In the other factors the function does not depend on the slice. -/
theorem legFunction_of_ne {a c : α} (hc : c ≠ a) (g : α → PointGroup G) (s : kostantSlice hehf)
    (F : balancedFunctions (kostantSlice hehf) α) (y : PointGroup G × kostantSlice hehf) :
    (legFunction hehf a c g s F).1 y = F.1 (Function.update g c y.1) s := by
  change F.1 (fun b ↦ (Function.update (diagonalPoint g s) c y b).1)
    (Function.update (diagonalPoint g s) c y a).2 = _
  rw [Function.update_of_ne hc.symm]
  refine congrFun (congrArg F.1 (funext fun b ↦ ?_)) _
  rcases eq_or_ne b c with rfl | h
  · simp
  · simp [h, diagonalPoint]

variable [Fintype α]

/-- The restriction of functions with tangent Hamiltonian fields to balanced functions. -/
def balancedRestrict : tangentFunctions hehf α →ₐ[ℂ] balancedFunctions (kostantSlice hehf) α :=
  (((regularFunctions (kostantSlice hehf) α).val.comp (diagonalRestrict _ α)).comp
    (tangentFunctions hehf α).val).codRestrict _
      fun F ↦ diagonalRestrict_mem_balancedFunctions hehf F.2

/-- The extension of a balanced function. -/
def balancedLift (a : α) (F : balancedFunctions (kostantSlice hehf) α) :
    tangentFunctions hehf α :=
  ⟨diagonalLift _ a ⟨F, F.2.1⟩, diagonalLift_mem_tangent hehf a F.2⟩

/-- The bracket of functions with tangent Hamiltonian fields has a tangent Hamiltonian field. -/
theorem bracket_mem_tangentFunctions {F F' : powerFunctions α (bundleFunctions (kostantSlice hehf))}
    (hF : F ∈ tangentFunctions hehf α) (hF' : F' ∈ tangentFunctions hehf α) :
    (bundlePowerPoisson hehf α).bracket F F' ∈ tangentFunctions hehf α := fun i hi ↦ by
  rw [show (bundlePowerPoisson hehf α).bracket ((bundlePowerPoisson hehf α).bracket F F') i =
    (bundlePowerPoisson hehf α).bracket F ((bundlePowerPoisson hehf α).bracket F' i) -
      (bundlePowerPoisson hehf α).bracket F' ((bundlePowerPoisson hehf α).bracket F i) by
    rw [(bundlePowerPoisson hehf α).jacobi F F' i, add_sub_cancel_right]]
  exact sub_mem (hF _ (hF' i hi)) (hF' _ (hF i hi))

variable [Nonempty α]

/-- The bracket of balanced functions exists. -/
theorem exists_balancedPoisson :
    ∃ Q : PoissonAlgebra ℂ (balancedFunctions (kostantSlice hehf) α),
      ∀ F F' : tangentFunctions hehf α,
        Q.bracket (balancedRestrict hehf F) (balancedRestrict hehf F') =
          balancedRestrict hehf ⟨(bundlePowerPoisson hehf α).bracket F F',
            bracket_mem_tangentFunctions hehf F.2 F'.2⟩ :=
  (bundlePowerPoisson hehf α).exists_mapOfSurjective (tangentFunctions hehf α)
    (fun _ ha _ hb ↦ bracket_mem_tangentFunctions hehf ha hb) (balancedRestrict hehf)
    (fun F ↦ ⟨balancedLift hehf (Classical.arbitrary α) F, rfl⟩) fun F F' hF' ↦ by
      have h₀ : (diagonalRestrict _ α F'.1).1 = 0 := congrArg Subtype.val hF'
      have h₁ : (diagonalRestrict _ α ((bundlePowerPoisson hehf α).bracket F F')).1 = 0 :=
        congrArg Subtype.val (RingHom.mem_ker.1 (F.2 F' (RingHom.mem_ker.2 (Subtype.ext h₀))))
      exact Subtype.ext h₁

variable (α) in
/-- The Poisson bracket of balanced functions. -/
def balancedPoisson : PoissonAlgebra ℂ (balancedFunctions (kostantSlice hehf) α) :=
  (exists_balancedPoisson hehf).choose

/-- The values of the bracket, with the dependence on the slice counted in any factor `a`. -/
theorem balancedPoisson_apply (a : α) (F F' : balancedFunctions (kostantSlice hehf) α)
    (g : α → PointGroup G) (s : kostantSlice hehf) :
    ((balancedPoisson hehf α).bracket F F').1 g s = ∑ c, ((bundlePoisson hehf).bracket
      (legFunction hehf a c g s F) (legFunction hehf a c g s F')).1 (g c, s) := by
  have h := (exists_balancedPoisson hehf).choose_spec (balancedLift hehf a F)
    (balancedLift hehf a F')
  exact (congrFun (congrFun (congrArg Subtype.val h) g) s).trans (powerPoisson_apply _ _ _ _ _)

end FurtherTheory.GinzburgKazhdan
