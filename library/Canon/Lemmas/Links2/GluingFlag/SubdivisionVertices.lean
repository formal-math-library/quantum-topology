/-
The vertices of the barycentric subdivision of a gluing of tetrahedra.
-/
import Canon.Published2.GluingFlag.Subdivision

/-!
# Vertices of the barycentric subdivision of a gluing

The vertex `j` of a small tetrahedron depends only on the cell of dimension `j` of its flag.
-/

namespace Published2.GluingFlag

universe u

open Equiv

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- Two vertices of small tetrahedra are the same point of the barycentric subdivision exactly when
they have the same number `j` and their flags lie in the same cell of dimension `j`. -/
theorem subdivision_vertex_eq_iff {F F' : Flag τ} {j j' : Fin 4} :
    (barycentricSubdivision g).vertex F j = (barycentricSubdivision g).vertex F' j' ↔
      (⟨j, Cell.mk g {j}ᶜ F⟩ : Σ j, Cell g {j}ᶜ) = ⟨j', Cell.mk g {j'}ᶜ F'⟩ := by
  constructor
  · intro h
    rw [← swap_apply_left 0 j, ← swap_apply_left 0 j'] at h ⊢
    refine eq_of_mk_eq (g := barycentricSubdivision g)
      (f := fun Φ => (⟨Φ.2 0, Cell.mk g {Φ.2 0}ᶜ Φ.1⟩ : Σ j, Cell g {j}ᶜ)) (fun i hi Φ => ?_)
      (vertex_eq_iff (F := (F, swap 0 j)) (F' := (F', swap 0 j')).1 h)
    by_cases h3 : i = 3
    · subst h3
      exact congrArg (Sigma.mk (Φ.2 0))
        (Cell.mk_adjacent (Φ.2.injective.ne (by decide : (3 : Fin 4) ≠ 0)) Φ.1)
    · have : ∀ i : Fin 4, i ≠ 3 → i ≠ 0 → swap i (i + 1) 0 = 0 := by decide
      rw [adjacent_of_ne h3]
      exact congrArg (fun k => (⟨k, Cell.mk g {k}ᶜ Φ.1⟩ : Σ j, Cell g {j}ᶜ))
        (congrArg Φ.2 (this i h3 hi))
  · intro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    refine eq_of_mk_eq (f := fun F => (barycentricSubdivision g).vertex F j) (fun i hi F => ?_)
      (eq_of_heq h)
    exact vertex_partner (g := barycentricSubdivision g) F (Ne.symm hi)

end Published2.GluingFlag
