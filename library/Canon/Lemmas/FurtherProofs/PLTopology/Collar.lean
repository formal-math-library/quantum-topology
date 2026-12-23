import Canon.Lemmas.FurtherProofs.PLTopology.CollarEmbedding
import Canon.Lemmas.FurtherProofs.PLTopology.Lens

/-!
# Collars

Pushing a compact piecewise-linear manifold inwards along finitely many lenses, one after the other,
one obtains an embedding of the manifold in itself whose complement is a collar of the boundary.

## Main definitions

* `PLTopology.HalfBicollar.stack l`: pushing a manifold inwards along the half bicollars of a list.

## Main results

* `PLTopology.exists_isFull_stack_lens`: lenses stack up to a collar of positive height.
-/

open Set PLBlob

noncomputable section

namespace PLTopology

variable {k : ℕ} {V : Manifold (k + 1)}

namespace HalfBicollar

/-- Pushing the manifold `V` inwards along the half bicollars of a list, the last one first. -/
def stack : List (HalfBicollar V) → CollarEmbedding V V
  | [] => .refl V
  | H :: l => (stack l).trans H.collarEmbedding

theorem stack_top : ∀ (l : List (HalfBicollar V)) (b : V.boundary), (stack l).top b = b
  | [], _ => rfl
  | _ :: l, b => stack_top l b

theorem level_stack_cons (H : HalfBicollar V) (l : List (HalfBicollar V)) (b : V.boundary) :
    (stack (H :: l)).level (V.incl b) =
      (stack l).level (V.incl b) + H.collarEmbedding.level (V.incl b) :=
  congrArg (fun v ↦ (stack l).level v + H.collarEmbedding.level (V.incl b))
    (H.collarEmbedding.proj_top b)

/-- The collar is positive over the interior of the seams. -/
theorem isFull_stack {l : List (HalfBicollar V)}
    (h : ∀ b, ∃ H ∈ l, ∃ y, H.base y = b ∧ 0 < H.height y) : (stack l).IsFull := by
  intro b
  rw [stack_top]
  obtain ⟨H, hH, y, rfl, hy⟩ := h b
  clear h
  induction l with
  | nil => simp at hH
  | cons H' l ih =>
    rw [level_stack_cons]
    rcases List.mem_cons.1 hH with rfl | hH
    · rw [H.collarEmbedding_level_base]
      exact add_pos_of_nonneg_of_pos ((stack l).level_nonneg _) hy
    · exact add_pos_of_pos_of_nonneg (ih hH) (H'.collarEmbedding.level_nonneg _)

end HalfBicollar

/-- The boundary points under a lens. -/
theorem exists_base_lens_eq (C : BoundaryChart V) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {b : V.boundary} (hb : C.radius (V.incl b) < c) :
    ∃ y, (C.lens hc hc1).base y = b ∧ 0 < (C.lens hc hc1).height y := by
  obtain ⟨u, hu⟩ := C.mem_range_of_radius_ne (hb.trans hc1).ne
  rw [← hu, C.radius_apply] at hb
  have h0 : u.1 0 = 0 := (C.toFun_mem_rim_iff (hb.trans hc1)).1 (hu ▸ ⟨b, rfl⟩)
  have hs : ‖side u.1‖ < c := (norm_side_le u.1).trans_lt hb
  let d : (C.lens hc hc1).body := ⟨u.1, h0.ge, by rw [h0, add_zero]; exact hs.le⟩
  have hd : (C.lens hc hc1).foot ((C.lens hc hc1).proj d) = d := HalfBicollar.ext
    (HalfBicollar.proj_foot _ _) ((HalfBicollar.level_foot _ _).trans h0.symm)
  refine ⟨(C.lens hc hc1).proj d, V.incl_injective ?_, sub_pos.2 hs⟩
  rw [HalfBicollar.incl_base, hd, ← hu]
  rfl

/-- **Collars.** Every compact piecewise-linear manifold is pushed off its boundary by finitely many
lenses.  Each of their radii may be chosen outside of a given set. -/
theorem exists_isFull_stack_lens (V : Manifold (k + 1)) (T : BoundaryChart V → Set ℝ)
    (hT : ∀ C, ∃ c ∉ T C, 0 < c ∧ c < 1) :
    ∃ l : List (HalfBicollar V), (∀ H ∈ l, ∃ C, ∃ c ∉ T C, ∃ (hc : 0 < c) (hc1 : c < 1),
      H = C.lens hc hc1) ∧ (HalfBicollar.stack l).IsFull := by
  choose c hcT hc hc1 using hT
  choose C hC using fun b : V.boundary ↦ exists_boundaryChart (V := V) (z := V.incl b) ⟨b, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : V.boundary ↦ {b' | (C b).radius (V.incl b') < c (C b)})
    (fun b ↦ isOpen_lt ((C b).continuous_radius.comp V.isPL_incl.continuous) continuous_const)
    fun b _ ↦ mem_iUnion.2 ⟨b, (hC b).trans_lt (hc _)⟩
  refine ⟨t.toList.map fun b ↦ (C b).lens (hc (C b)) (hc1 (C b)), fun H hH ↦ ?_,
    HalfBicollar.isFull_stack fun b ↦ ?_⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hH
    exact ⟨C b, c (C b), hcT _, hc _, hc1 _, rfl⟩
  · obtain ⟨b', hb', hb⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    obtain ⟨y, hy, hy'⟩ := exists_base_lens_eq (C b') (hc _) (hc1 _) hb
    exact ⟨_, List.mem_map.2 ⟨b', Finset.mem_toList.2 hb', rfl⟩, y, hy, hy'⟩

end PLTopology

end
