/-
Monoidal products of two objects exist.
-/
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.TensorCat.TC.Presentation

/-!
# Monoidal products exist

In a symmetric monoidal complete n-fold Segal space any two objects have a monoidal product.

* `FurtherProofs.exists_isTensorObj`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

namespace FurtherProofs

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Two objects of a symmetric monoidal complete n-fold Segal space have a monoidal product. -/
theorem exists_isTensorObj (hA : IsSymmetricMonoidal A)
    (hc : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (x y : (A.obj (1 : ℕ)).Obj) :
    ∃ z, IsTensorObj A x y z := by
  let F : Fin 2 → SSet.{u} := fun _ => (A.obj (1 : ℕ)).obj (op (zeroIndex n))
  let φ : Δ[0] ⟶ ∏ᶜ F := Limits.Pi.lift fun β => SSet.yonedaEquiv.symm (![x, y] β)
  obtain ⟨c, hc'⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 2 (op (zeroIndex n)))).2
    (SSet.π₀.mk (SSet.yonedaEquiv φ))
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  have key : ∀ β : Fin 2, IsEquivalentObj (A.obj (1 : ℕ))
      (objMap (A.map (SegalGamma.segalMorphism 2 β)) p) (![x, y] β) := fun β => by
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 ?_
    have h := congrArg (SSet.mapπ₀ (Limits.Pi.π F β)) hc'
    rwa [← SSet.mapπ₀_comp_apply, Limits.Pi.lift_π, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      ← SSet.yonedaEquiv_comp, Limits.Pi.lift_π, Equiv.apply_symm_apply] at h
  exact ⟨objMap (A.map foldMorphism) p, p, key 0, key 1, .refl _ _⟩

end FurtherProofs
