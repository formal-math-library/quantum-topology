/-
The tube of a relabelled and reoriented link is zero-framed if the tube of the link is.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.ClaspCurve

/-!
# The framing of a relabelled tube

A tube `T` of a link gives the tube `T.relabel e ε` of the link whose components are relabelled
by `e` and reversed according to `ε`: the same solid tori, with a half-turn of the coordinates
on the reversed components.  The parallels of the new tube are those of `T`, run backwards on
the reversed components, so the new tube is zero-framed if `T` is.

## Main results

* `Knot.Tube.IsZeroFramed.relabel`: the tube `T.relabel e ε` is zero-framed if `T` is.
-/

open scoped Manifold
open Real

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A component of a link whose components are relabelled and reversed has the same image as
the component of the link that it comes from. -/
theorem range_reorient_sublink (L : Link (𝓡 3) M n) (e : Fin m ↪ Fin n) (ε : Fin m → Bool)
    (j : Fin m) : Set.range ((L.sublink e).reorient ε j) = Set.range (L (e j)) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Link.flip (ε j) t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Link.flip (ε j) t, by rw [Link.reorient_apply, Link.flip_flip, Link.sublink_apply]⟩

/-- The tube of a link whose components are relabelled and reversed (`Knot.Tube.relabel`) is
zero-framed if the tube of the link is: its parallels are the parallels of the tube, run
backwards on the reversed components. -/
theorem IsZeroFramed.relabel {T : Tube L} (hT : T.IsZeroFramed) (e : Fin m ↪ Fin n)
    (ε : Fin m → Bool) : (T.relabel e ε).IsZeroFramed := by
  intro j
  have hS : (Set.range (L (e j)))ᶜ = (Set.range ((L.sublink e).reorient ε j))ᶜ := by
    rw [range_reorient_sublink]
  cases hε : ε j
  · rw [(T.relabel e ε).parallelHomology_eq_one_iff j hS (T.parallelLoop (e j)) fun s => ?_]
    · exact hT (e j)
    · show T (e j) (2 * π * s, 1) = T (e j) (flipCLE (ε j) (2 * π * s, 1))
      rw [hε]
      rfl
  · rw [(T.relabel e ε).parallelHomology_eq_one_iff j hS (T.parallelLoop (e j)).symm fun s => ?_]
    · rw [Path.Homotopic.Quotient.mk_symm]
      show Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.parallelLoop (e j))))⁻¹ = 1
      rw [map_inv, inv_eq_one]
      exact hT (e j)
    · show T (e j) (2 * π * ((unitInterval.symm s : unitInterval) : ℝ), 1) =
        T (e j) (flipCLE (ε j) (2 * π * s, 1))
      rw [hε, flipCLE_true, map_one, unitInterval.coe_symm_eq, ← T.periodic (e j) (-(2 * π * s))]
      congr 2
      ring

end Tube

end Knot
