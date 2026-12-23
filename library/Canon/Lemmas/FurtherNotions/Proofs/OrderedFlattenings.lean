/-
Strong flattenings of ideal triangulations whose tetrahedra have ordered vertices.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Renumbering
import Canon.Models.FurtherNotions.StrongPotentials

/-!
# Strong flattenings of ordered gluings

Let the vertices of the tetrahedra of an oriented ideal triangulation have orders that agree on the
faces.  The strong flattenings of the triangulation, whose tetrahedra are numbered by the
orientation, and those of the ordered complex, whose tetrahedra are numbered by these orders,
correspond to each other.

## Main results

* `FurtherNotions.exists_equiv_isStrongFlattening`: the two kinds of strong flattenings.
-/

open TuraevViro TuraevViro.GluedTetrahedra FlattenedBloch FurtherTheory

namespace FurtherNotions

/-- A numbering of the vertices of a tetrahedron permutes the pairs of opposite edges. -/
theorem exists_perm_pairIndex (τ : Equiv.Perm (Fin 4)) : ∃ σ : Equiv.Perm (Fin 3),
    Equiv.Perm.sign σ = -Equiv.Perm.sign τ ∧
      ∀ a b, a ≠ b → pairIndex (τ a) (τ b) = σ (edgePair a b) := by
  revert τ
  decide +kernel

/-- **Strong flattenings of ordered gluings.**  Let `T` be the ordered gluing `K` with the numbers
`τ t` for the vertices of the tetrahedron `e t`.  Each family of flattenings of the tetrahedra of
`K` is one of those of `T` with the same log-parameters at the same edges, up to the signs of the
numberings, and the one is a strong flattening of `K` exactly when the other is one of `T`. -/
theorem exists_equiv_isStrongFlattening {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
    (hT : T.IsOrientedIdeal) {K : OrderedGluing} {e : T.Tet ≃ Fin K.numTet}
    {τ : T.Tet → Equiv.Perm (Fin 4)} (h : IsNumbering T K e τ) :
    ∃ Φ : (Fin K.numTet → Flattening) ≃ (T.Tet → Flattening),
      (∀ F t a b, a ≠ b → (Φ F t).logParam (pairIndex (τ t a) (τ t b)) =
        -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b) ∧
      ∀ F, IsStrongFlattening T (fun t => (Φ F t).z.1) (Φ F) ↔
        FlattenedBloch.IsStrongFlattening K (fun k => -(Equiv.Perm.sign (τ (e.symm k)) : ℤ)) F := by
  choose σ hσ hp using fun t => exists_perm_pairIndex (τ t)
  choose φ hφ using fun t => FlattenedBlochGroup.exists_equiv_logParam (σ t)
  have hw (F : Fin K.numTet → Flattening) (t a b) (hab : a ≠ b) :
      (φ t (F (e t))).logParam (pairIndex (τ t a) (τ t b)) =
        -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b := by
    rw [hp t a b hab, (hφ t _ _).1, hσ, Flattening.edgeParam]
    push_cast
    rfl
  exact ⟨(e.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight φ), hw, fun F =>
    isStrongFlattening_iff_ordered hT h (hw F) fun t a b hab => by
      rw [hp t a b hab]
      exact (hφ t _ _).2⟩

end FurtherNotions
