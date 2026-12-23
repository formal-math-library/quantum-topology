import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Path components of a finite product of simplicial sets

A vertex of a product of simplicial sets is determined by its components, and two vertices of
a finite product lie in one path component as soon as their components do: the components are
changed one at a time, along the map that inserts a vertex of one factor into a given vertex
of the product.

## Main statements

* `HigherCat.pi_vertex_eq_of_forall_π`: vertices of a product with the same components are equal.
* `HigherCat.π₀_mk_eq_of_forall_pi_π`: vertices of a finite product whose components lie in the same
  path components lie in one path component.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- Two vertices of a product of simplicial sets with the same components are equal. -/
theorem pi_vertex_eq_of_forall_π {ι : Type} {F : ι → SSet.{u}} {x y : (∏ᶜ F) _⦋0⦌}
    (h : ∀ γ, (Pi.π F γ).app (op ⦋0⦌) x = (Pi.π F γ).app (op ⦋0⦌) y) : x = y := by
  apply (SSet.yonedaEquiv (X := ∏ᶜ F)).symm.injective
  apply Limits.Pi.hom_ext
  intro γ
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact h γ

/-- Two vertices of a finite product of simplicial sets lie in one path component as soon as
their components do. -/
theorem π₀_mk_eq_of_forall_pi_π {ι : Type} [Finite ι] {F : ι → SSet.{u}} {a b : (∏ᶜ F) _⦋0⦌}
    (h : ∀ β, SSet.π₀.mk ((Pi.π F β).app (op ⦋0⦌) a) = SSet.π₀.mk ((Pi.π F β).app (op ⦋0⦌) b)) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  classical
  have key : ∀ (s : Finset ι) (a b : (∏ᶜ F) _⦋0⦌),
      (∀ β ∈ s, SSet.π₀.mk ((Pi.π F β).app (op ⦋0⦌) a) =
        SSet.π₀.mk ((Pi.π F β).app (op ⦋0⦌) b)) →
      (∀ β, β ∉ s → (Pi.π F β).app (op ⦋0⦌) a = (Pi.π F β).app (op ⦋0⦌) b) →
      SSet.π₀.mk a = SSet.π₀.mk b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a b _ h₂
      rw [pi_vertex_eq_of_forall_π fun γ => h₂ γ (Finset.notMem_empty γ)]
    | insert β s hβ ih =>
      intro a b h₁ h₂
      let ins : F β ⟶ ∏ᶜ F := Pi.lift fun γ =>
        if hγ : β = γ then eqToHom (congrArg F hγ) else SSet.const ((Pi.π F γ).app (op ⦋0⦌) a)
      have hins : ∀ (c : (F β) _⦋0⦌) (γ : ι), (Pi.π F γ).app (op ⦋0⦌) (ins.app (op ⦋0⦌) c) =
          if hγ : β = γ then (eqToHom (congrArg F hγ)).app (op ⦋0⦌) c
          else (Pi.π F γ).app (op ⦋0⦌) a := by
        intro c γ
        have : (ins ≫ Pi.π F γ).app (op ⦋0⦌) c = (Pi.π F γ).app (op ⦋0⦌) (ins.app (op ⦋0⦌) c) :=
          rfl
        rw [← this, Pi.lift_π]
        split_ifs with hγ
        · rfl
        · simp
      have e₁ := congrArg (SSet.mapπ₀ ins) (h₁ β (Finset.mem_insert_self β s))
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₁
      have ha : ins.app (op ⦋0⦌) ((Pi.π F β).app (op ⦋0⦌) a) = a := by
        apply pi_vertex_eq_of_forall_π
        intro γ
        rw [hins]
        split_ifs with hγ
        · subst hγ
          rfl
        · rfl
      rw [ha] at e₁
      refine e₁.trans (ih _ b (fun γ hγ => ?_) fun γ hγ => ?_)
      · rw [hins, dif_neg (fun h : β = γ => hβ (h ▸ hγ))]
        exact h₁ γ (Finset.mem_insert_of_mem hγ)
      · rw [hins]
        split_ifs with hβγ
        · subst hβγ
          rfl
        · exact h₂ γ fun h => (Finset.mem_insert.1 h).elim (fun h => hβγ h.symm) hγ
  cases nonempty_fintype ι
  exact key Finset.univ a b (fun β _ => h β) fun β hβ => (hβ (Finset.mem_univ β)).elim

end HigherCat
