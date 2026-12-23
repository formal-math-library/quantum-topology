/-
Relabelling the factors of the algebras of Ginzburg and Kazhdan.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Algebra

/-!
# Symmetry of the algebras of Ginzburg and Kazhdan

A bijection of the factors carries balanced functions to balanced functions and respects the
brackets, the actions and the moment maps.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.relabel ε`: the relabelling of balanced functions.

## Main results

* `FurtherTheory.GinzburgKazhdan.isIsomorphicAlong_balancedAlgebra`: relabelled algebras are
  isomorphic.
* `FurtherTheory.GinzburgKazhdan.isSymmetric_balancedAlgebra`: the symmetry.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α β : Type}

variable (S) in
/-- The relabelling of functions along a bijection of the factors. -/
def relabelFunctions (ε : α ≃ β) :
    ((α → PointGroup G) → S → ℂ) →ₐ[ℂ] ((β → PointGroup G) → S → ℂ) :=
  AlgHom.pi fun g ↦ Pi.evalAlgHom ℂ (fun _ ↦ S → ℂ) (g ∘ ε)

/-- The values of a relabelled function. -/
theorem relabelFunctions_apply (ε : α ≃ β) (F : (α → PointGroup G) → S → ℂ)
    (g : β → PointGroup G) (s : S) : relabelFunctions S ε F g s = F (g ∘ ε) s :=
  rfl

variable [DecidableEq α] [DecidableEq β]

/-- A translation of a factor, relabelled. -/
theorem mulSingle_comp_equiv (ε : α ≃ β) (a : α) (k : PointGroup G) :
    (Pi.mulSingle (ε a) k : β → PointGroup G) ∘ ε = Pi.mulSingle a k := by
  rw [Pi.mulSingle_comp_equiv, ε.symm_apply_apply]

variable [Algebra.Smooth ℂ G.functions]

/-- Relabelled balanced functions are balanced. -/
theorem relabelFunctions_mem (ε : α ≃ β) {F : (α → PointGroup G) → S → ℂ}
    (hF : F ∈ balancedFunctions S α) : relabelFunctions S ε F ∈ balancedFunctions S β := by
  refine ⟨?_, fun s x hx g b c ↦ ?_⟩
  · suffices regularFunctions S α ≤ (regularFunctions S β).comap (relabelFunctions S ε) from
      this hF.1
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨a, f⟩, rfl⟩ | ⟨ξ, rfl⟩)
    · exact leg_mem_regularFunctions (ε a) f
    · exact linear_mem_regularFunctions ξ
  · have key : ∀ a, legDerivative x (ε a) (relabelFunctions S ε F) g s =
        legDerivative x a F (g ∘ ε) s := fun a ↦ congrArg (unitDerivative x) (funext fun k ↦ by
      rw [relabelFunctions_apply, Pi.mul_comp, mulSingle_comp_equiv])
    obtain ⟨b, rfl⟩ := ε.surjective b
    obtain ⟨c, rfl⟩ := ε.surjective c
    rw [key, key, hF.2 s x hx]

variable (S) in
/-- The relabelling of balanced functions along a bijection of the factors. -/
def relabel (ε : α ≃ β) : balancedFunctions S α ≃ₐ[ℂ] balancedFunctions S β :=
  AlgEquiv.ofAlgHom
    (((relabelFunctions S ε).comp (balancedFunctions S α).val).codRestrict _
      fun F ↦ relabelFunctions_mem ε F.2)
    (((relabelFunctions S ε.symm).comp (balancedFunctions S β).val).codRestrict _
      fun F ↦ relabelFunctions_mem ε.symm F.2)
    (AlgHom.ext fun F ↦ Subtype.ext (funext fun g ↦ congrArg F.1 (by
      rw [Function.comp_assoc, ε.self_comp_symm, Function.comp_id])))
    (AlgHom.ext fun F ↦ Subtype.ext (funext fun g ↦ congrArg F.1 (by
      rw [Function.comp_assoc, ε.symm_comp_self, Function.comp_id])))

/-- The values of a relabelled balanced function. -/
theorem relabel_apply (ε : α ≃ β) (F : balancedFunctions S α) (g : β → PointGroup G) (s : S) :
    (relabel S ε F).1 g s = F.1 (g ∘ ε) s :=
  rfl

variable [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)
  [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

/-- Relabelling respects the brackets. -/
theorem relabel_bracket (ε : α ≃ β) (F F' : balancedFunctions (kostantSlice hehf) α) :
    relabel _ ε ((balancedPoisson hehf α).bracket F F') =
      (balancedPoisson hehf β).bracket (relabel _ ε F) (relabel _ ε F') := by
  refine Subtype.ext (funext fun g ↦ funext fun s ↦ ?_)
  let a := Classical.arbitrary α
  rw [relabel_apply, balancedPoisson_apply hehf a, balancedPoisson_apply hehf (ε a)]
  have key : ∀ c F, legFunction hehf (ε a) (ε c) g s (relabel _ ε F) =
      legFunction hehf a c (g ∘ ε) s F := fun c F ↦ Subtype.ext (funext fun y ↦ by
    rcases eq_or_ne c a with rfl | hc
    · rw [legFunction_self, legFunction_self, relabel_apply,
        Function.update_comp_eq_of_injective _ ε.injective]
    · rw [legFunction_of_ne hehf hc, legFunction_of_ne hehf (ε.injective.ne hc), relabel_apply,
        Function.update_comp_eq_of_injective _ ε.injective])
  exact Fintype.sum_equiv ε _ _ fun c ↦ by rw [key, key]; rfl

/-- Relabelling respects the actions. -/
theorem relabel_act (ε : α ≃ β) (a : α) (k : G.Point)
    (F : balancedFunctions (kostantSlice hehf) α) :
    relabel _ ε ((legAction hehf a).act k F) = (legAction hehf (ε a)).act k (relabel _ ε F) := by
  refine Subtype.ext (funext fun g ↦ funext fun s ↦ ?_)
  refine (congrFun (congrFun (legAction_act hehf a (toConv k) F) (g ∘ ε)) s).trans (Eq.trans ?_
    (congrFun (congrFun (legAction_act hehf (ε a) (toConv k) _) g) s).symm)
  rw [legTranslate_apply, legTranslate_apply, relabel_apply, Pi.mul_comp, mulSingle_comp_equiv]

/-- Relabelling respects the moment maps. -/
theorem relabel_comoment (ε : α ≃ β) (a : α) (ξ : G.LieAlg) :
    relabel _ ε ((legAction hehf a).comoment ξ) = (legAction hehf (ε a)).comoment ξ := rfl

/-- The algebras of two sets of factors are isomorphic along a bijection. -/
theorem isIsomorphicAlong_balancedAlgebra (ε : α ≃ β) :
    (balancedAlgebra hehf α).IsIsomorphicAlong (balancedAlgebra hehf β) ε := by
  unfold HamiltonianAlgebra.IsIsomorphicAlong
  exact HamiltonianAlgebra.isomorphic_iff.2 ⟨relabel _ ε, relabel_bracket hehf ε,
    relabel_act hehf ε, relabel_comoment hehf ε⟩

variable (α) in
/-- The algebras are symmetric in the factors. -/
theorem isSymmetric_balancedAlgebra : (balancedAlgebra hehf α).IsSymmetric :=
  ⟨{ toFun := relabel _, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
    relabel_bracket hehf, relabel_act hehf, relabel_comoment hehf⟩

end FurtherTheory.GinzburgKazhdan
