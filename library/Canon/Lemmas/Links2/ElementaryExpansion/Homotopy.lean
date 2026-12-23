/-
An elementary expansion is homotopy equivalent to the given chain complex.
-/
import Canon.Published2.ElementaryExpansion
import Mathlib.Algebra.Homology.Homotopy

/-!
# Elementary expansions up to homotopy

The new pairs of basis elements of an elementary expansion span a contractible chain complex, so the
projection to the given chain complex is a homotopy equivalence.

## Main definitions

* `Published2.ElementaryExpansion.homotopyEquiv`: the homotopy equivalence.
-/

open CategoryTheory

noncomputable section

namespace Published2.ElementaryExpansion

universe u

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (r : ℕ →₀ ℕ)

/-- The differential of the expansion. -/
theorem expand_d (m : ℕ) :
    (expand C r).d (m + 1) m = ModuleCat.ofHom ((C.d (m + 1) m).hom.prodMap
      (LinearMap.inr R (Fin (upper r m) → R) (Fin (r m) → R) ∘ₗ
        LinearMap.fst R (Fin (upper r (m + 1)) → R) (Fin (r (m + 1)) → R))) :=
  ChainComplex.of_d (fun m => ModuleCat.of R (C.X m × (Fin (upper r m) → R) × (Fin (r m) → R)))
    (fun m => ModuleCat.ofHom ((C.d (m + 1) m).hom.prodMap
      (LinearMap.inr R (Fin (upper r m) → R) (Fin (r m) → R) ∘ₗ
        LinearMap.fst R (Fin (upper r (m + 1)) → R) (Fin (r (m + 1)) → R)))) m

/-- The inclusion of a chain complex in its elementary expansion. -/
def inclusion : C ⟶ expand C r where
  f m := ModuleCat.ofHom (LinearMap.inl R (C.X m) ((Fin (upper r m) → R) × (Fin (r m) → R)))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [expand_d]
    rfl

/-- The projection of an elementary expansion to the chain complex. -/
def projection : expand C r ⟶ C where
  f m := ModuleCat.ofHom (LinearMap.fst R (C.X m) ((Fin (upper r m) → R) × (Fin (r m) → R)))
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [expand_d]
    rfl

/-- The homotopy `(x, a, b) ↦ (0, b, 0)`, which takes each lower element to its upper element. -/
def contraction (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (expand C r).X i ⟶ (expand C r).X j :=
  match j, h with
  | _, rfl => ModuleCat.ofHom (LinearMap.inr R (C.X (i + 1)) ((Fin (r i) → R) × _) ∘ₗ
      LinearMap.inl R _ _ ∘ₗ LinearMap.snd R (Fin (upper r i) → R) _ ∘ₗ LinearMap.snd R (C.X i) _)

/-- The new pairs split off up to homotopy. -/
theorem id_expand_eq : 𝟙 (expand C r) =
    Homotopy.nullHomotopicMap' (contraction C r) + projection C r ≫ inclusion C r := by
  ext m : 1
  cases m with
  | zero =>
    rw [HomologicalComplex.add_f_apply, Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl) (by simp), expand_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext ?_ (Prod.ext ?_ ?_))
    · show x.1 = (C.d 1 0).hom 0 + x.1
      rw [map_zero (C.d 1 0).hom, zero_add]
    · exact Subsingleton.elim _ _
    · exact (add_zero x.2.2).symm
  | succ m =>
    rw [HomologicalComplex.add_f_apply, Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl)
      (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl), expand_d, expand_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext ?_ (Prod.ext ?_ ?_))
    · show x.1 = 0 + (C.d (m + 2) (m + 1)).hom 0 + x.1
      rw [map_zero, zero_add, zero_add]
    · show x.2.1 = x.2.1 + 0 + 0
      rw [add_zero, add_zero]
    · show x.2.2 = 0 + x.2.2 + 0
      rw [add_zero, zero_add]

/-- The projection of an elementary expansion to the given chain complex is a homotopy
equivalence. -/
def homotopyEquiv : HomotopyEquiv (expand C r) C where
  hom := projection C r
  inv := inclusion C r
  homotopyHomInvId := ((Homotopy.ofEq (id_expand_eq C r)).trans
    (((Homotopy.nullHomotopy' _).add (.refl _)).trans (.ofEq (zero_add _)))).symm
  homotopyInvHomId := .ofEq rfl

end Published2.ElementaryExpansion
