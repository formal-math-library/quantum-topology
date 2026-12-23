/-
The filtered tilde complex of a reflected diagram is the dual complex.
-/
import Canon.Lemmas.GridConcordance.Mirror.RectReflect
import Canon.Lemmas.GridConcordance.Mirror.TildeComplex

/-!
# The tilde complex of a reflected diagram

If `G'` is `G` with the columns in opposite order, the coefficient of the tilde differential of
`G'` from the reflection of `y` to the reflection of `x` is that of `G` from `x` to `y`.  Together
with the change of the gradings (`GridConcordance.maslov_reflectState`,
`GridConcordance.totalAlexander_reflectState`) this says that the filtered tilde complex of `G'`
is the dual of that of `G`, shifted by `-(n - 1)` in both gradings.
-/

namespace GridConcordance

open Grid Finset

variable {m : ℕ} {G G' : Diagram (m + 1)}

/-- The reflection carries the rectangles without `O` of `G` to those of the reflected diagram. -/
theorem tildeCond_reflectRect (hO : G'.O = G.O * Fin.revPerm) (r : EmptyRectB (m + 1)) :
    TildeCond G' (reflectRect r) ↔ TildeCond G r := by
  refine Fin.revPerm.forall_congr_left.trans (forall_congr' fun i => ?_)
  rw [Fin.revPerm_symm, Fin.revPerm_apply, reflectRect_chain_mark hO]

/-- **The tilde differential of the reflected diagram is the transpose.** -/
theorem tildeDifferential_reflect (hO : G'.O = G.O * Fin.revPerm)
    (x y : Equiv.Perm (Fin (m + 1))) :
    tildeDifferential G' (Finsupp.single (reflectState m y) 1) (reflectState m x) =
      tildeDifferential G (Finsupp.single x 1) y := by
  rw [tildeDifferential_single_apply, tildeDifferential_single_apply]
  refine congrArg Nat.cast (Finset.card_equiv (reflectRectEquiv m).symm fun r => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change r.src = _ ∧ r.tgt = _ ∧ _ ↔
    (reflectRect r).src = x ∧ (reflectRect r).tgt = y ∧ TildeCond G (reflectRect r)
  rw [show TildeCond G' r ↔ TildeCond G (reflectRect r) by
    conv_lhs => rw [← reflectRect_reflectRect r]
    exact tildeCond_reflectRect hO _]
  rw [← (reflectState m).symm_apply_eq, ← (reflectState m).symm_apply_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩

end GridConcordance
