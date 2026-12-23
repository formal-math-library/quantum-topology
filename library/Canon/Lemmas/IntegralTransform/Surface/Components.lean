import Canon.Lemmas.IntegralTransform.Surface.Families

/-!
# Pieces of disjoint unions

The pieces of two disjoint sets of entries of a tuple of bordisms are disjoint and open in the
piece of their union: each entry is closed in the family of boxes of the tuple.

## Main results

* `IntegralTransform.Surface.piece_union_entries`
* `IntegralTransform.Surface.isOpen_piece_preimage_union`
-/

open HigherBord Set

noncomputable section

namespace IntegralTransform.Surface

variable {n m l : ℕ} {K : Fin 1 → ℕ}

/-- The piece of a union of sets of entries is the union of the pieces. -/
theorem piece_union_entries (p : StablePBordTuple n 1 m K l) (S S' : Set (Fin m))
    (i j : Fin (K 0 + 1)) : piece p (S ∪ S') i j = piece p S i j ∪ piece p S' i j := by
  rw [piece, piece, piece, biUnion_union, union_inter_distrib_right]

/-- A point of the closure of a piece that lies over the intervals of the piece is in it. -/
theorem mem_piece_of_mem_closure (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i j : Fin (K 0 + 1)} (h : i ≤ j) {x : TotalInf 1 l} (hx : x ∈ closure (piece p S i j))
    (hbox : x.2 ∈ slab (p.1.1 0) i j) : x ∈ piece p S i j := by
  refine ⟨?_, hbox⟩
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  have hS : (⋃ β ∈ S, p.1.2 β) = ⋃ β : S, p.1.2 β := biUnion_eq_iUnion _ _
  have hx' : x ∈ closure (⋃ β : S, p.1.2 β) := hS ▸ closure_mono inter_subset_left hx
  rw [closure_iUnion_of_finite, mem_iUnion] at hx'
  obtain ⟨β, hβ⟩ := hx'
  refine mem_biUnion β.2 ?_
  obtain ⟨ρ, hI, hM⟩ := hr β.1
  rw [← hM] at hβ ⊢
  -- the coordinates beyond `r` vanish on the closure of the image
  have hclosed : IsClosed {y : TotalInf 1 l | (restrictInf r y).toInf = y} :=
    isClosed_eq (continuous_toInf.comp continuous_restrictInf) continuous_id
  have hxr : (restrictInf r x).toInf = x :=
    closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact congrArg _ (restrictInf_toInf y)) hclosed hβ
  have hres : restrictInf r x ∈ closure ρ.M := by
    have h₁ := image_closure_subset_closure_image (continuous_restrictInf (r := r))
      (s := Total.toInf '' ρ.M) ⟨x, hβ, rfl⟩
    rwa [image_image, funext restrictInf_toInf, image_id'] at h₁
  refine ⟨restrictInf r x, ρ.isClosed _ hres ?_, hxr⟩
  rw [hI]
  intro a
  obtain rfl : a = 0 := Subsingleton.elim _ _
  exact ⟨((p.1.1 0).a_mono _ _ (Fin.zero_le i) _).trans_lt hbox.1,
    hbox.2.trans_le ((p.1.1 0).b_mono _ _ (Fin.le_last j) _)⟩

/-- The pieces of disjoint sets of entries are open in the piece of their union. -/
theorem isOpen_piece_preimage_union (p : StablePBordTuple n 1 m K l) {S S' : Set (Fin m)}
    (hS : Disjoint S S') {i j : Fin (K 0 + 1)} (h : i ≤ j) :
    IsOpen (Subtype.val ⁻¹' piece p S i j : Set ↥(piece p S i j ∪ piece p S' i j)) := by
  have e : (Subtype.val ⁻¹' piece p S i j : Set ↥(piece p S i j ∪ piece p S' i j)) =
      (Subtype.val ⁻¹' closure (piece p S' i j))ᶜ := by
    ext x
    refine ⟨fun hx hx' => ?_, fun hx => x.2.resolve_right fun h' => hx (subset_closure h')⟩
    exact (disjoint_piece p hS i j i j).ne_of_mem hx
      (mem_piece_of_mem_closure p S' h hx' hx.2) rfl
  rw [e]
  exact ((isClosed_closure.preimage continuous_subtype_val)).isOpen_compl

end IntegralTransform.Surface
