/-
The collars of a piece with standard walls.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Fans

/-!
# The collars of standard walls

The piece with standard walls has the collars of the webs: over a segment in the disc those of
the foam, over a segment that leaves the disc the fans of the outer layers.

## Main results

* `FloerLinks.TangleMaps.WallFrame.exists_lower_fan`: the collar below.
* `FloerLinks.TangleMaps.WallFrame.exists_upper_fan`: the collar above.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

/-- The sides of the rim of the layer below are those of the collar fan. -/
theorem exists_lower_side (P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) (a b : ℝ × ℝ) :
    (∀ j, ∃ s ∈ wallSides P ε ε' a b 0, wallTriangle ε ε' a b 0 s = collarFan b a 0 ε j) ∧
      ∀ s ∈ wallSides P ε ε' a b 0, ∃ j, wallTriangle ε ε' a b 0 s = collarFan b a 0 ε j := by
  refine ⟨fun j => ?_, fun s hs => ?_⟩
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · exact ⟨((b, 0), (a, 0)), Or.inl (Or.inl (Or.inl rfl)),
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
    · exact ⟨((a, 0), (a, ε)), Or.inl (Or.inr ⟨(0, ε), rfl, rfl⟩),
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
    · exact ⟨((a, ε), (b, ε)), Or.inl (Or.inl (Or.inr rfl)),
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
    · exact ⟨((b, ε), (b, 0)), Or.inr ⟨(0, ε), rfl, rfl⟩,
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
  · rcases hs with (((rfl | rfl) | ⟨z, rfl, rfl⟩) | ⟨z, rfl, rfl⟩)
    exacts [⟨0, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩,
      ⟨2, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩,
      ⟨1, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩,
      ⟨3, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩]

/-- The sides of the rim of the layer above are those of the collar fan. -/
theorem exists_upper_side (P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) (a b : ℝ × ℝ) :
    (∀ j, ∃ s ∈ wallSides P ε ε' a b 2,
        wallTriangle ε ε' a b 2 s = collarFan a b 1 (1 - ε') j) ∧
      ∀ s ∈ wallSides P ε ε' a b 2,
        ∃ j, wallTriangle ε ε' a b 2 s = collarFan a b 1 (1 - ε') j := by
  refine ⟨fun j => ?_, fun s hs => ?_⟩
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · exact ⟨((a, 1), (b, 1)), Or.inl (Or.inl (Or.inr rfl)),
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
    · exact ⟨((b, 1), (b, 1 - ε')), Or.inr ⟨(1 - ε', 1), rfl, rfl⟩,
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
    · exact ⟨((b, 1 - ε'), (a, 1 - ε')), Or.inl (Or.inl (Or.inl rfl)),
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
    · exact ⟨((a, 1 - ε'), (a, 1)), Or.inl (Or.inr ⟨(1 - ε', 1), rfl, rfl⟩),
        by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩
  · rcases hs with (((rfl | rfl) | ⟨z, rfl, rfl⟩) | ⟨z, rfl, rfl⟩)
    exacts [⟨2, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩,
      ⟨0, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩,
      ⟨3, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩,
      ⟨1, by simp [wallTriangle, layerCentre, wallLevel, collarFan, add_comm]⟩]

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- **The collar below.** -/
theorem exists_lower_fan :
    ∃ fan : Fin Γ.numEdges × Fin 4 → Fin (fanSize U W ε ε'),
      (∀ e j, fanLabel U W ε ε' (fan (e, j)) = Γ.thickness e ∧
        ∃ r, ∀ k, fanVertex U W ε ε' (fan (e, j)) (k + r) =
          collarFan (Γ.head e) (Γ.tail e) 0 ε j k) ∧
      ∀ t k, (fanVertex U W ε ε' t k).2 = 0 → t ∈ range fan := by
  classical
  obtain ⟨f, hf, hcov⟩ := h.lower
  have hloc : ∀ e j, ¬ (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → IsLocal U W (f (e, j)) := by
    intro e j hin i
    rw [not_or, not_not, not_not] at hin
    obtain ⟨r, hr⟩ := (hf e j).2
    rw [← sub_add_cancel i r, hr]
    exact h.strict.convex.segment_subset hin.2 hin.1 (collarFan_mem_segment _ _ _ _ _ _)
  choose s hs hst using fun e j =>
    (exists_lower_side (ε := ε) (ε' := ε') (localPieces U W) (Γ.tail e) (Γ.head e)).1 j
  let idx : Fin Γ.numEdges × Fin 4 → FanIndex U W ε ε' := fun x =>
    if he : Γ.tail x.1 ∉ U ∨ Γ.head x.1 ∉ U then
      .inr ⟨(⟨x.1, he⟩, 0), ⟨s x.1 x.2, hs x.1 x.2⟩⟩
    else .inl ⟨f x, hloc x.1 x.2 he⟩
  refine ⟨fun x => fanIndex U W ε ε' (idx x), fun e j => ?_, fun t k hk => ?_⟩
  · rw [fanLabel_index, fanVertex_index]
    by_cases he : Γ.tail e ∉ U ∨ Γ.head e ∉ U
    · simp only [idx, dif_pos he, Sum.elim_inr, cellVertex, hst]
      exact ⟨trivial, 0, fun k => by rw [add_zero]⟩
    · simp only [idx, dif_neg he, Sum.elim_inl]
      exact ⟨(hf e j).1, (hf e j).2⟩
  · rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at hk <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hk
    · obtain ⟨⟨e, j⟩, he⟩ := hcov u.1 k hk
      have hin : ¬ (Γ.tail e ∉ U ∨ Γ.head e ∉ U) := fun hout => by
        obtain ⟨r, hr⟩ := (hf e j).2
        have hmem : ∀ m, (collarFan (Γ.head e) (Γ.tail e) 0 ε j m).1 ∈ U := fun m => by
          rw [← hr m, he]; exact u.2 _
        have hseg : ∀ m, (collarFan (Γ.head e) (Γ.tail e) 0 ε j m).1 ∈
            segment ℝ (Γ.tail e) (Γ.head e) := fun m => by
          rw [segment_symm]; exact collarFan_mem_segment _ _ _ _ _ _
        have heq := eq_of_mem_outer h.strict h.rim hout (hseg 0) (hmem 0) (hseg 2) (hmem 2)
        obtain ⟨hmid, hend⟩ := collarFan_middle_end (Γ.head e) (Γ.tail e) 0 ε j
        obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
        rw [hmid, add_comm (Γ.head e)] at heq
        rcases hend with e' | e' <;> rw [e'] at heq
        exacts [g₂ heq.symm, g₁ heq.symm]
      refine ⟨(e, j), congrArg (fanIndex U W ε ε') ?_⟩
      simp only [idx, dif_neg hin]
      exact congrArg Sum.inl (Subtype.ext he)
    · obtain ⟨⟨e, l⟩, σ, hσ⟩ := c
      have hz := (h.cell_mem_box ⟨(e, l), σ, hσ⟩ (subset_convexHull ℝ _ (mem_range_self k))).2
      dsimp only at hz
      rw [hk] at hz
      obtain rfl : l = 0 := by
        by_contra hl
        have h₁ : wallLevel ε ε' (0 : Fin 3).succ ≤ wallLevel ε ε' l.castSucc :=
          h.wallLevel_mono (Fin.pos_iff_ne_zero.2 hl)
        have h₂ := hz.1
        have h₃ : (0 : ℝ) < ε := h.pos
        change ε ≤ _ at h₁
        linarith
      obtain ⟨j, hj⟩ := (exists_lower_side (localPieces U W) (Γ.tail e.1) (Γ.head e.1)).2 σ hσ
      refine ⟨(e.1, j), congrArg (fanIndex U W ε ε') ?_⟩
      simp only [idx, dif_pos e.2]
      have heq : range (cellVertex U W ε ε' ⟨(e, 0), s e.1 j, hs e.1 j⟩) =
          range (cellVertex U W ε ε' ⟨(e, 0), σ, hσ⟩) := by
        simp only [cellVertex, hst, hj]
      exact congrArg Sum.inr (h.cell_eq_of_range heq)

/-- **The collar above.** -/
theorem exists_upper_fan :
    ∃ fan : Fin Γ'.numEdges × Fin 4 → Fin (fanSize U W ε ε'),
      (∀ e j, fanLabel U W ε ε' (fan (e, j)) = Γ'.thickness e ∧
        ∃ r, ∀ k, fanVertex U W ε ε' (fan (e, j)) (k + r) =
          collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε') j k) ∧
      ∀ t k, (fanVertex U W ε ε' t k).2 = 1 → t ∈ range fan := by
  classical
  obtain ⟨f, hf, hcov⟩ := h.upper
  have hloc : ∀ e j, ¬ (Γ'.tail e ∉ U ∨ Γ'.head e ∉ U) → IsLocal U W (f (e, j)) := by
    intro e j hin i
    rw [not_or, not_not, not_not] at hin
    obtain ⟨r, hr⟩ := (hf e j).2
    rw [← sub_add_cancel i r, hr]
    exact h.strict.convex.segment_subset hin.1 hin.2 (collarFan_mem_segment _ _ _ _ _ _)
  have hlow : ∀ e : Fin Γ'.numEdges, Γ'.tail e ∉ U ∨ Γ'.head e ∉ U →
      ∃ e₀ : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U},
        Γ.tail e₀.1 = Γ'.tail e ∧ Γ.head e₀.1 = Γ'.head e := fun e he => by
    obtain ⟨e₀, he₀, eq⟩ : (Γ'.tail e, Γ'.head e) ∈ outerSegments U Γ := h.outer ▸ ⟨e, he, rfl⟩
    exact ⟨⟨e₀, he₀⟩, (congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm⟩
  choose low hlt hlh using hlow
  choose s hs hst using fun e j =>
    (exists_upper_side (ε := ε) (ε' := ε') (localPieces U W) (Γ.tail e) (Γ.head e)).1 j
  let idx : Fin Γ'.numEdges × Fin 4 → FanIndex U W ε ε' := fun x =>
    if he : Γ'.tail x.1 ∉ U ∨ Γ'.head x.1 ∉ U then
      .inr ⟨(low x.1 he, 2), ⟨s (low x.1 he).1 x.2, hs _ x.2⟩⟩
    else .inl ⟨f x, hloc x.1 x.2 he⟩
  refine ⟨fun x => fanIndex U W ε ε' (idx x), fun e j => ?_, fun t k hk => ?_⟩
  · rw [fanLabel_index, fanVertex_index]
    by_cases he : Γ'.tail e ∉ U ∨ Γ'.head e ∉ U
    · simp only [idx, dif_pos he, Sum.elim_inr, cellVertex]
      rw [hst, hlt, hlh]
      exact ⟨(h.thickness_eq (low e he).2 (hlt e he).symm (hlh e he).symm).symm, 0,
        fun k => by rw [add_zero]⟩
    · simp only [idx, dif_neg he, Sum.elim_inl]
      exact ⟨(hf e j).1, (hf e j).2⟩
  · rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at hk <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hk
    · obtain ⟨⟨e, j⟩, he⟩ := hcov u.1 k hk
      have hin : ¬ (Γ'.tail e ∉ U ∨ Γ'.head e ∉ U) := fun hout => by
        obtain ⟨r, hr⟩ := (hf e j).2
        have hmem : ∀ m, (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε') j m).1 ∈ U := fun m => by
          rw [← hr m, he]; exact u.2 _
        have hseg : ∀ m, (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 - ε') j m).1 ∈
            segment ℝ (Γ'.tail e) (Γ'.head e) := fun m => collarFan_mem_segment _ _ _ _ _ _
        have heq := eq_of_mem_outer h.strict h.rimTop hout (hseg 0) (hmem 0) (hseg 2) (hmem 2)
        obtain ⟨hmid, hend⟩ := collarFan_middle_end (Γ'.tail e) (Γ'.head e) 1 (1 - ε') j
        obtain ⟨g₁, g₂⟩ := Γ'.segmentMiddle_ne e
        rw [hmid] at heq
        rcases hend with e' | e' <;> rw [e'] at heq
        exacts [g₁ heq.symm, g₂ heq.symm]
      refine ⟨(e, j), congrArg (fanIndex U W ε ε') ?_⟩
      simp only [idx, dif_neg hin]
      exact congrArg Sum.inl (Subtype.ext he)
    · obtain ⟨⟨e, l⟩, σ, hσ⟩ := c
      have hz := (h.cell_mem_box ⟨(e, l), σ, hσ⟩ (subset_convexHull ℝ _ (mem_range_self k))).2
      dsimp only at hz
      rw [hk] at hz
      obtain rfl : l = 2 := by
        by_contra hl
        have h₁ : wallLevel ε ε' l.succ ≤ wallLevel ε ε' (2 : Fin 3).castSucc :=
          h.wallLevel_mono (by omega)
        have h₂ := hz.2
        have h₃ : (0 : ℝ) < ε' := h.posTop
        change _ ≤ 1 - ε' at h₁
        linarith
      obtain ⟨j, hj⟩ := (exists_upper_side (localPieces U W) (Γ.tail e.1) (Γ.head e.1)).2 σ hσ
      obtain ⟨e₁, ht₁, hh₁⟩ := h.exists_top e.2
      have he₁ : Γ'.tail e₁ ∉ U ∨ Γ'.head e₁ ∉ U := by rw [ht₁, hh₁]; exact e.2
      have hlow₁ : low e₁ he₁ = e := Subtype.ext (Γ.eq_of_ends (by rw [hlt, hlh, ht₁, hh₁]))
      refine ⟨(e₁, j), congrArg (fanIndex U W ε ε') ?_⟩
      simp only [idx, dif_pos he₁]
      refine congrArg Sum.inr (h.cell_eq_of_range ?_)
      simp only [cellVertex]
      rw [hst, hj, hlow₁]

end WallFrame

end FloerLinks.TangleMaps

end
