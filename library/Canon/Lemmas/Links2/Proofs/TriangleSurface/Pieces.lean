/-
The triangles with a given label are those of a full subcomplex.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Pieces
import Canon.Published2.InducedSubcomplex

/-!
# Triangles with labelled vertices

The proofs take from a finite set of triangles with labelled vertices the triangles all of whose
vertices carry one given label.  These are the triangles of the full subcomplex on the vertices with
this label.

## Main results

* `Published2.Links.TriangleSurface.mem_piece_iff`: the triangles agree.
* `Published2.Links.TriangleSurface.complex_piece`: when each triangle carries one label, the two
  complexes agree.
-/

open Finset

namespace Published2.Links.TriangleSurface

variable {α ι : Type*} [DecidableEq ι] {T : Finset (Finset α)}

/-- For every finite set `T` of triangles, every labelling `f` of the vertices and every label `r`,
the members of `Canon.TriangleSurface.piece T f r` are the triangles of the full subcomplex on the
vertices with the label `r`. -/
theorem mem_piece_iff (hT : ∀ t ∈ T, t.card = 3) (f : α → ι) (r : ι) (t : Finset α) :
    t ∈ Canon.TriangleSurface.piece T f r ↔
      t ∈ inducedSubcomplex (complex T) (f ⁻¹' {r}) ∧ t.card = 3 := by
  rw [Canon.TriangleSurface.piece, mem_filter]
  change _ ↔ (t ∈ complex T ∧ _) ∧ _
  constructor
  · rintro ⟨ht, hr⟩
    exact ⟨⟨(mem_complex_iff_mem hT three_ne_zero (hT t ht)).2 ht, hr⟩, hT t ht⟩
  · rintro ⟨⟨ht, hr⟩, h3⟩
    exact ⟨(mem_complex_iff_mem hT three_ne_zero h3).1 ht, hr⟩

/-- When the vertices of each triangle carry one label, the triangles with the label `r` generate
the full subcomplex on the vertices with the label `r`. -/
theorem complex_piece {f : α → ι} (hf : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, f v = f w) (r : ι) :
    complex (Canon.TriangleSurface.piece T f r) = inducedSubcomplex (complex T) (f ⁻¹' {r}) := by
  refine SetLike.ext fun s => ?_
  change (_ ∧ _) ↔ (_ ∧ _) ∧ _
  rw [and_assoc]
  refine and_congr_right fun ⟨v, hv⟩ => ?_
  constructor
  · rintro ⟨t, ht, hst⟩
    obtain ⟨ht, hr⟩ := mem_filter.1 ht
    exact ⟨⟨t, ht, hst⟩, fun w hw => hr w (hst hw)⟩
  · rintro ⟨⟨t, ht, hst⟩, hr⟩
    exact ⟨t, mem_filter.2 ⟨ht, fun w hw => (hf t ht w hw v (hst hv)).trans (hr hv)⟩, hst⟩

end Published2.Links.TriangleSurface
