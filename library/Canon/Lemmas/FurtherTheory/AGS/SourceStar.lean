import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.FurtherTheory.AGS.InheritedStar
import Canon.Lemmas.FurtherTheory.AGS.SymmetryStar

/-!
# The moduli algebra inherits the `*` of Alekseev and Schomerus

The projection onto the moduli algebra respects the `*` that its source puts on the semidirect
product of the graph algebra with the symmetry.

## Main results

* `FurtherTheory.AGS.exists_star_of_isModuliProjection`: the projection onto the moduli algebra
  carries the `*` of the source to a `*` of the moduli algebra.
-/

universe w u v v' u'

open TensorProduct Hopf CategoryTheory MonoidalCategory BraidedCategory TensorCat
open _root_.AGS
open Functor.LaxMonoidal (ε)

namespace FurtherTheory.AGS

variable {H : Type w} [Ring H] [HopfAlgebra ℂ H] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An invariant element is determined by its vector. -/
theorem value_injective (ω : C ⥤ FDRep ℂ H) [ω.Monoidal] [ω.Faithful] {A : C} :
    Function.Injective fun x : 𝟙_ C ⟶ A => value ω x := fun x x' h => by
  have h₁ : ε ω ≫ ω.map x = ε ω ≫ ω.map x' :=
    FDRep.hom_ext (LinearMap.ext_ring h)
  exact ω.map_injective ((cancel_epi (ε ω)).1 h₁)

variable [StarRing H] [StarModule ℂ H] {S : Type*} [Ring S] [Algebra ℂ S] [StarRing S]
  [StarModule ℂ S] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] {k : Type*} [RCLike k]
  [Linear k C] [Linear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The moduli algebra inherits the `*` of Alekseev and Schomerus.**  Over the representations of
a symmetry, if the invariant elements `x` and `x'` are adjoint to each other in the semidirect
product of the graph algebra with the symmetry, then so are their images in the moduli algebra. -/
theorem exists_star_of_isModuliProjection {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ}
    {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸}
    (h : DefectTQFT.AGS.IsModuliProjection k θ F g K π) [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryBraidedFusion C] (ω : C ⥤ FDRep ℂ H) [ω.Monoidal] [ω.IsEquivalence] :
    ∃ θ' : 𝟭 C ≅ 𝟭 C, θ' ≪≫ θ' = θ.symm ∧ ∃ (_ : StarRing 𝔸) (_ : StarModule k 𝔸),
      ∀ R κ B (i : H →ₐ[ℂ] S) j, IsStarFibre ω R κ θ' B → IsSourceStar ω R κ θ' B F g m i j →
        Function.Injective j → ∀ x x', j (value ω x') = star (j (value ω x)) →
          π x' = star (π x) := by
  obtain ⟨hθ, -, θ', M, hθ', -, -, I, J, hstar⟩ := h
  refine ⟨θ', hθ', I, J, fun R κ B i j hB hS hj x x' hx => ?_⟩
  obtain ⟨s, hs⟩ := exists_isGraphStar_iff (κ := θ') (by rw [hθ']; exact hθ) F g m
  have hs' : IsGraphStar θ' F g m s := (hs s).2 rfl
  rw [star_value_eq hB hS hs'] at hx
  rw [value_injective ω (hj hx), hstar s hs']

end FurtherTheory.AGS
