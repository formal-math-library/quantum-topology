/-
Positive numberings across lune and bubble moves.
-/
import Canon.Lemmas.SpineCalculus.HMoves.Positivity
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.PillowVertices

/-!
# Positive numberings across a pillow

A positive numbering of the old triangulation is continued to a positive numbering of the new
one that is the same on the kept tetrahedra. The parity of a naming of the vertices of a
tetrahedron, relative to a positive numbering, changes at every gluing that carries the names, so
the two new tetrahedra have their names with opposite parities.

## Main results

* `SpineCalculus.exists_isPositiveNumbering_of_crushesTo`: the continued numbering.
* `SpineCalculus.sign_numbering_gluingPerm`: the parity changes at every gluing.
* `SpineCalculus.LuneHMove.sign_numbering_pillow_succ`,
  `SpineCalculus.BubbleHMove.sign_numbering_pillow_succ`: the parities in the new tetrahedra.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {T T' : GluedTetrahedra M}

/-- A naming of the vertices carried across a gluing changes its parity. -/
theorem sign_numbering_gluingPerm (hT : T.IsQuasiRegular) {π : T.Tet → Perm (Fin 4)}
    (hπ : T.IsPositiveNumbering o π) (t : T.Tet) (a : Fin 4) (μ : Perm (Fin 4)) :
    Perm.sign (π (T.neighbourSide t a).1) * Perm.sign (T.gluingPerm t a * μ) =
      -(Perm.sign (π t) * Perm.sign μ) := by
  have h := sign_sideGluing_eq_neg_one hT hπ (t, a)
  rw [← gluingPerm_eq_sideGluing, ← neighbourSide_eq_otherSide, map_mul, map_mul,
    Perm.sign_symm] at h
  have key : ∀ a b c d : ℤˣ, a * b * c = -1 → a * (b * d) = -(c * d) := by decide
  rw [map_mul]
  exact key _ _ _ _ h

/-- A positive numbering is continued across a crushing: some positive numbering of the new
triangulation is the same on the kept tetrahedra. -/
theorem exists_isPositiveNumbering_of_crushesTo {keep : T.Tet → T'.Tet}
    (h : CrushesTo T' T keep) (hkeep : Function.Injective keep) (hT : T.IsQuasiRegular)
    (hT' : T'.IsQuasiRegular) {π : T.Tet → Perm (Fin 4)} (hπ : T.IsPositiveNumbering o π) :
    ∃ π', T'.IsPositiveNumbering o π' ∧ ∀ t, π' (keep t) = π t := by
  classical
  obtain ⟨π₀, hπ₀⟩ := exists_isPositiveNumbering (o := o) hT'
  let π' := Function.extend keep π π₀
  have he : ∀ t, π' (keep t) = π t := fun t => hkeep.extend_apply π π₀ t
  refine ⟨π', ?_, he⟩
  have hs : ∀ t', Perm.sign (π₀ t') = Perm.sign (π' t') := fun t' => by
    by_cases hr : ∃ t, keep t = t'
    · obtain ⟨t, rfl⟩ := hr
      rw [he, h.sign_numbering_keep hT hT' hπ hπ₀]
    · rw [show π' t' = π₀ t' from Function.extend_apply' _ _ _ hr]
  convert isPositiveNumbering_mul hT' hπ₀ (fun t' => (π₀ t')⁻¹ * π' t') fun t' => by
    rw [map_mul, map_inv, hs, inv_mul_cancel] using 1
  funext t'
  rw [mul_inv_cancel_left]

variable {L L' : Set M} {H : HTriangulation M L} {H' : HTriangulation M L'}
  {π : H.tri.Tet → Perm (Fin 4)} {π' : H'.tri.Tet → Perm (Fin 4)}

namespace LuneHMove

variable (m : LuneHMove H H')

/-- The two new tetrahedra of a lune have the named vertices with opposite parities. -/
theorem sign_numbering_pillow_succ (hπ' : H'.tri.IsPositiveNumbering o π') (p : Fin 2) :
    Perm.sign (π' (m.pillow (p + 1))) * Perm.sign (m.label (p + 1)) =
      -(Perm.sign (π' (m.pillow p)) * Perm.sign (m.label p)) := by
  obtain ⟨h1, h2⟩ := m.toZeroTwoMove.glue_pillow_inner p 0 (Or.inl rfl)
  have h := sign_numbering_gluingPerm H'.quasiRegular hπ' (m.pillow p) (m.label p 0) (m.label p)
  rwa [h1, h2, inv_mul_cancel_right] at h

end LuneHMove

namespace BubbleHMove

variable (m : BubbleHMove H H')

/-- The two new tetrahedra of a bubble have the named vertices with opposite parities. -/
theorem sign_numbering_pillow_succ (hπ' : H'.tri.IsPositiveNumbering o π') (p : Fin 2) :
    Perm.sign (π' (m.pillow (p + 1))) * Perm.sign (m.label (p + 1)) =
      -(Perm.sign (π' (m.pillow p)) * Perm.sign (m.label p)) := by
  obtain ⟨h1, h2⟩ := glue_bubble_inner m.toBubbleMove p (o := 0) (by decide)
  have h := sign_numbering_gluingPerm H'.quasiRegular hπ' (m.pillow p) (m.label p 0) (m.label p)
  rwa [h1, h2, inv_mul_cancel_right] at h

end BubbleHMove

end SpineCalculus

end
