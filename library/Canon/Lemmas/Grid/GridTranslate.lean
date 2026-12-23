/-
Grid position after a translation of the picture of a grid diagram.
-/
import Canon.Grid.Link
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Translate

/-!
# Translating the picture of a grid diagram

The place of the picture of a grid diagram in `ℝ³` does not matter for the link that the diagram
presents: a translation of `ℝ³` does not change the isotopy class of a link.

## Main results

* `Grid.Diagram.isGridCurve_add_single_iff`: the translate of a curve by `a` along the first
  coordinate is in grid position exactly when the curve satisfies the clauses of grid position
  with the vertical lines through the points `x + a = j + 1/2`; the other clauses are the same.
* `Grid.Diagram.presentsAt_iff_exists_translate`, `Grid.Diagram.presents_iff_exists_translate`:
  a link of the 3-sphere has the grid presentation `G` exactly when it is isotopic to a link of
  `ℝ³` whose translate by a fixed vector `v` is in grid position.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

variable {n l : ℕ}

/-- The translate of a curve `c` by `a` along the first coordinate is in grid position for `G`
exactly when `c` satisfies the clauses of `Grid.Diagram.IsGridCurve` with the vertical lines moved
by `-a`: the first coordinate of `c` on the part number `2q` is the number `x` with
`x + a = j + 1/2`, where `j` is the `q`-th column after `i`, and the other three clauses, on the
second and third coordinates and on the two derivatives, are unchanged. -/
theorem isGridCurve_add_single_iff (G : Diagram n) (i : Fin n)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    G.IsGridCurve i (fun s => c s + EuclideanSpace.single 0 a) ↔
      ∀ q : ℤ,
        (∀ s ∈ Set.Icc (2 * q * (Real.pi / Function.minimalPeriod G.next i))
            ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)),
          c s 0 + a = ((G.next ^ q) i : ℕ) + 1 / 2) ∧
        (∀ s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
            ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)),
          0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
              deriv (fun t => c t 1) s ∧ 0 < c s 2) ∧
        (∀ s ∈ Set.Icc ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
            ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)),
          c s 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2) ∧
        (∀ s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
            ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)),
          0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
              deriv (fun t => c t 0) s ∧ c s 2 < 0) := by
  have h0 : ∀ s, (c s + EuclideanSpace.single (0 : Fin 3) a) 0 = c s 0 + a := fun s => by simp
  have h1 : ∀ s, (c s + EuclideanSpace.single (0 : Fin 3) a) 1 = c s 1 := fun s => by simp
  have h2 : ∀ s, (c s + EuclideanSpace.single (0 : Fin 3) a) 2 = c s 2 := fun s => by simp
  have d0 : ∀ s, deriv (fun t => c t 0 + a) s = deriv (fun t => c t 0) s := fun s =>
    deriv_add_const a
  unfold IsGridCurve
  simp only [h0, h1, h2, d0]

/-- Moving a link of `ℝ³` by `-v` and then by `v` gives the link back. -/
theorem translate_neg_translate (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (v : EuclideanSpace ℝ (Fin 3)) : (L.translate (-v)).translate v = L :=
  Knot.Link.ext fun i t => by simp

/-- The place of the picture does not matter: a link of the 3-sphere has the grid presentation
`G` at the marked columns exactly when it is isotopic to a link of `ℝ³` whose translate by the
vector `v` is in grid position for `G` through the marked columns. -/
theorem presentsAt_iff_exists_translate {G : Diagram n} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (v : EuclideanSpace ℝ (Fin 3)) :
    G.PresentsAt marked K ↔ ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      G.IsGridLink (L.translate v) marked ∧ L.toSphere.IsotopicB K := by
  constructor
  · rintro ⟨L, hL, hK⟩
    refine ⟨L.translate (-v), ?_, (L.translate_isotopic (-v)).toSphere.trans hK⟩
    rwa [translate_neg_translate]
  · rintro ⟨L, hL, hK⟩
    exact ⟨L.translate v, hL, (L.translate_isotopic v).toSphere.trans hK⟩

/-- The place of the picture does not matter: a link of the 3-sphere has the grid presentation
`G` exactly when it is isotopic to a link of `ℝ³` whose translate by the vector `v` is in grid
position for `G`. -/
theorem presents_iff_exists_translate {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (v : EuclideanSpace ℝ (Fin 3)) :
    G.Presents K ↔
      ∃ (start : Fin l → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
        G.IsGridLink (L.translate v) start ∧ L.toSphere.IsotopicB K :=
  exists_congr fun _ => presentsAt_iff_exists_translate v

end Diagram

end Grid
