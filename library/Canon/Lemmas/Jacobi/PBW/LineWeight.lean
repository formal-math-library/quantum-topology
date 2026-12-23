import Canon.Lemmas.Jacobi.PBW.Telescope
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.AdjacentLegsChords

/-!
# A weight system on the diagrams on a directed line

Closing the line to a circle turns a relation between diagrams on a directed line into a
relation between diagrams on a circle, so a linear map on the space of diagrams on a circle
gives a linear map on the formal combinations of diagrams on a line that vanishes on all the
relations between them. This file does so for the weight system of the cross product, with
values in the multiples of the strut in the space `B` of Chinese characters.

## Main definitions

* `Jacobi.lineWeight k m`: the map on the combinations of the diagrams with at most `m` external
  vertices that sends a diagram `D` to the weight of its closure times the strut.

## Main statements

* `Jacobi.lineWeight_eq_zero_of_mem_relators`: the map vanishes on the relations between
  diagrams on a directed line.
* `Jacobi.lineWeight_fuseAt_one_parallelChords`: on two chords side by side with the ends at
  the two middle places merged, the value is six times the strut.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Finsupp SmallDiagram

variable (k : Type*) [Field k]

/-- A relation between diagrams on a directed line is a relation between the diagrams on the
circle to which the line closes. -/
theorem mk_circle_eq_zero_of_mem_relators_interval (x : TangleDiagram Unit →₀ k)
    (hr : x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval)) :
    TangleSpace.mk k (fun _ : Unit => SiteKind.circle) x = 0 := by
  rcases hr with (((⟨D, E, hDE, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hg, hvw, rfl⟩) |
    ⟨D, s, l₁, l₂, p, q, hpq, -, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, -⟩
  · obtain ⟨f, g, hfg, hlegs⟩ := hDE
    refine mk_eq_zero_of_mem
      (Or.inl (Or.inl (Or.inl (Or.inl ⟨D, E, ⟨f, g, hfg, fun s => ?_⟩, rfl⟩))))
    have h1 : E.legs s = (D.legs s).map g := hlegs s
    change (E.legs s).IsRotated ((D.legs s).map g)
    rw [h1]
  · exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩))))
  · exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inr ⟨D, v, w, hg, hvw, rfl⟩)))
  · exact mk_eq_zero_of_mem (Or.inl (Or.inr ⟨D, s, l₁, l₂, p, q, hpq, Or.inr rfl, hl, rfl⟩))
  · cases hs

/-- The linear map that sends a diagram with at most `m` external vertices on a directed line to
the strut, multiplied by the weight of the diagram on the circle to which the line closes, for
the weight system of the cross product. -/
def lineWeight (m : ℕ) : formalLegsLE k m →ₗ[k] OpenSpace k :=
  ((LinearMap.toSpanSingleton k (OpenSpace k)
    (of k (fun _ : Unit => SiteKind.asterisk) strut)).comp
      ((so3Closed k).comp (TangleSpace.mk k (fun _ : Unit => SiteKind.circle)))).domRestrict
    (formalLegsLE k m)

/-- The value of the map on a diagram. -/
theorem lineWeight_single {m : ℕ} (D : TangleDiagram Unit)
    (h : single D (1 : k) ∈ formalLegsLE k m) :
    lineWeight k m ⟨single D 1, h⟩ =
      so3Closed k (of k (fun _ : Unit => SiteKind.circle) D) •
        of k (fun _ : Unit => SiteKind.asterisk) strut :=
  rfl

/-- The map vanishes on the relations between diagrams on a directed line. -/
theorem lineWeight_eq_zero_of_mem_relators {m : ℕ} (x : TangleDiagram Unit →₀ k)
    (hx : x ∈ formalLegsLE k m)
    (hr : x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval)) :
    lineWeight k m ⟨x, hx⟩ = 0 := by
  change so3Closed k (TangleSpace.mk k (fun _ : Unit => SiteKind.circle) x) •
    of k (fun _ : Unit => SiteKind.asterisk) strut = 0
  rw [mk_circle_eq_zero_of_mem_relators_interval k x hr, map_zero, zero_smul]

/-- On two chords side by side with the ends at the two middle places merged, the value is six
times the strut: the weights of two chords side by side and of two crossing chords are `12` and
`6`. -/
theorem lineWeight_fuseAt_one_parallelChords
    (h : single (parallelChords.fuseAt 1) (1 : k) ∈ formalLegsLE k 3) :
    lineWeight k 3 ⟨single (parallelChords.fuseAt 1) 1, h⟩ =
      (6 : k) • of k (fun _ : Unit => SiteKind.asterisk) strut := by
  rw [lineWeight_single, of_fuseAt (Or.inr rfl) parallelChords (by decide),
    of_swapAt_one_parallelChords, map_sub, so3Closed_parallelChords, so3Closed_crossedChords]
  norm_num

end Jacobi

end
