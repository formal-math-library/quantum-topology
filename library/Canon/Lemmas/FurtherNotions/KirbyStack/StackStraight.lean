/-
Bands that stand on legs are straight at the unit spheres of the feet, also in a stack.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.GermFamily
import Canon.Lemmas.FurtherNotions.KirbyStack.Moves
import Canon.Lemmas.FurtherNotions.KirbyStack.RowFrames
import Canon.Lemmas.FurtherNotions.KirbyStack.RowRays
import Canon.Lemmas.Skein.Transparency.ThinClause

/-!
# Bands that stand on legs are straight

The feet of a relative handlebody in standard form stand in two rows, and those of a stack of two in
three rows.  Near each row the cores of the bands follow its legs, so the bands are straight.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.isStraight`
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.isStraight_stack`
-/

open Set Function Skein EuclideanSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {r m : ℕ} {k : ℕ → ℕ} {z : ℝ} {p : Space}

/-- A raised point of the legs of a row lies on the legs of the raised row. -/
theorem raise_mem_rowLegs {z' : ℝ} (hp : p ∈ rowLegs r m k z) :
    raise z' p ∈ rowLegs r m k (z + z') := by
  obtain ⟨q, hq, rfl⟩ | ⟨h1, i, hi, h2⟩ := hp
  · rw [raise_raise]
    exact Or.inl (mem_image_of_mem _ hq)
  · refine Or.inr ⟨?_, i, hi, ?_⟩
    · rw [raise_apply_two]
      linarith
    · rwa [raise_apply_zero, raise_apply_one, raise_apply_two, add_sub_add_right_eq_sub]

/-- A raised handle of a row is a handle of the raised row. -/
theorem raise_mem_rowFeet {φ : AttachingMap} (hφ : φ ∈ rowFeet r m z) (z' : ℝ) :
    (fun e v => raise z' (φ e v)) ∈ rowFeet r m (z + z') := by
  obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := hφ
  · exact Or.inl ⟨i, hi, raise_standardFoot z' i z⟩
  · exact Or.inr ⟨i, hi, by rw [raise_standardFoot, add_right_comm]⟩

namespace OneHandlebody

variable {s t u m' n n' : ℕ} {k' : ℕ → ℕ} {w w' : ℝ} {V : OneHandlebody s t}
  {V' : OneHandlebody t u} {b : Fin n → ℝ × ℝ → V.region.Front}
  {b' : Fin n' → ℝ × ℝ → V'.region.Front} {τ ν : Space}

/-- Near the floor the cores follow the legs of the row of feet there. -/
theorem HasLegs.mem_rowLegs_floor (h : V.HasLegs m k w b) (hf : V.region.IsFrame id b p τ ν)
    (hp : p 2 ≤ 1) : p ∈ rowLegs s m k 0 ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y := by
  have h4 := h.four_le_height
  obtain ⟨-, h1, h2⟩ | ⟨h1, -⟩ | ⟨-, -, -, h1, -⟩ := h.followsLegs.of_isFrame p τ ν hf
  · refine ⟨Or.inl ?_, h2⟩
    rwa [raise_zero, image_id, show p = !₂[p 0, p 1, min (p 2) 1] by
      ext j
      fin_cases j <;> simp [hp]]
  · linarith
  · linarith

/-- Near the ceiling the cores follow the legs of the row of feet there. -/
theorem HasLegs.mem_rowLegs_ceiling (h : V.HasLegs m k w b) (hf : V.region.IsFrame id b p τ ν)
    (hp : V.height - 1 ≤ p 2) (m' : ℕ) (k' : ℕ → ℕ) :
    p ∈ rowLegs t m' k' V.height ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y := by
  have h4 := h.four_le_height
  obtain ⟨h1, -⟩ | ⟨-, h1, h2⟩ | ⟨-, -, -, -, h1⟩ := h.followsLegs.of_isFrame p τ ν hf
  · linarith
  · refine ⟨Or.inr ?_, h2⟩
    rwa [show p = !₂[p 0, p 1, max (p 2) (V.height - 1)] by
      ext j
      fin_cases j <;> simp [hp]]
  · linarith

/-- **Bands that stand on legs are straight.** -/
theorem HasLegs.isStraight (h : V.HasLegs m k w b) : V.IsStraight (cutRadius fun _ => 1) b where
  isBandGerm := h.isBandGerm
  isCut := isCut_cutRadius fun _ _ => ⟨by norm_num, by norm_num⟩
  exists_radial := by
    refine ⟨1, one_pos, fun φ hφ e v τ ν hv hf => ?_⟩
    rw [cutRadius_one, abs_lt] at hv
    obtain h1 | h1 := h.region_feet.le hφ
    · exact hf.isRadial_of_row h.isBandGerm (fun p τ ν hf hp => h.mem_rowLegs_floor hf
        (by linarith [(abs_le.1 hp).2])) hφ h1 (by linarith)
    · exact hf.isRadial_of_row h.isBandGerm (fun p τ ν hf hp => h.mem_rowLegs_ceiling hf
        (by linarith [(abs_le.1 hp).1]) 0 k) hφ (Or.inl h1) (by linarith)

/-- Stacked bands that stand on legs are a band germ. -/
theorem HasLegs.isBandGerm_stack (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b') :
    IsBandGerm (𝓡 3) (stackBands b b') := by
  have hE := V.isEmbedding_id V'
  have hE' := V.isEmbedding_raise V'
  exact (KirbyIsotopy.isBandGerm_image h.isBandGerm hE.contMDiff_map hE.injective_map
    hE.injective_mfderiv_map).append (KirbyIsotopy.isBandGerm_image h'.isBandGerm
      hE'.contMDiff_map hE'.injective_map hE'.injective_mfderiv_map) fun i j s s' e =>
        disjoint_left.1 (V.disjoint_range_map V') (mem_range_self _) ⟨_, e.symm⟩

/-- The cores of stacked bands follow the legs of three rows. -/
theorem HasLegs.mem_rowLegs_stack (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b')
    (hp : (V.stack V').region.IsFrame id (stackBands b b') p τ ν) :
    (|p 2 - 0| ≤ 1 → p ∈ rowLegs s m k 0 ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y) ∧
    (|p 2 - V.height| ≤ 1 → p ∈ rowLegs t m' k' V.height ∧
      ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y) ∧
    (|p 2 - (V'.height + V.height)| ≤ 1 → p ∈ rowLegs u 0 k (V'.height + V.height) ∧
      ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y) := by
  have h1 := h.four_le_height
  have h2 := h'.four_le_height
  simp only [abs_le]
  obtain hf | ⟨q, rfl, hf⟩ := (isFrame_append b b').1 hp
  · have h4 := V.mem_region_carrier.1 hf.mem_outside.1
    exact ⟨fun hp => h.mem_rowLegs_floor hf (by linarith), fun hp => h.mem_rowLegs_ceiling hf
      (by linarith) m' k', fun hp => by linarith⟩
  · have h4 := V'.mem_region_carrier.1 hf.mem_outside.1
    rw [raise_apply_two]
    refine ⟨fun hp => by linarith, fun hp => ?_, fun hp => ?_⟩
    · have h5 := h'.mem_rowLegs_floor hf (by linarith)
      exact ⟨by simpa using raise_mem_rowLegs (z' := V.height) h5.1, h5.2⟩
    · have h5 := h'.mem_rowLegs_ceiling hf (by linarith) 0 k
      exact ⟨raise_mem_rowLegs h5.1, h5.2⟩

/-- **Stacked bands that stand on legs are straight.** -/
theorem HasLegs.isStraight_stack (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b') :
    (V.stack V').IsStraight (cutRadius fun _ => 1) (stackBands b b') := by
  have h3 := h.isBandGerm_stack h'
  have key := fun p τ ν => h.mem_rowLegs_stack h' (p := p) (τ := τ) (ν := ν)
  refine ⟨h3, isCut_cutRadius fun _ _ => ⟨by norm_num, by norm_num⟩, 1, one_pos,
    fun φ hφ e v τ ν hv hf => ?_⟩
  rw [cutRadius_one, abs_lt] at hv
  have hφ' : φ ∈ rowFeet s m 0 ∨ φ ∈ rowFeet t m' V.height ∨
      φ ∈ rowFeet u 0 (V'.height + V.height) := by
    rw [stack_region_feet] at hφ
    obtain hφ | ⟨φ, hφ, rfl⟩ := hφ
    · exact (h.region_feet.le hφ).imp_right fun h => Or.inl (Or.inl h)
    · have h4 := (h'.region_feet.le hφ).imp (raise_mem_rowFeet · V.height)
        fun h => raise_mem_rowFeet (m := 0) (Or.inl h) V.height
      rw [zero_add] at h4
      exact Or.inr h4
  obtain hφ' | hφ' | hφ' := hφ'
  · exact hf.isRadial_of_row h3 (fun p τ ν hf => (key p τ ν hf).1) hφ hφ' (by linarith)
  · exact hf.isRadial_of_row h3 (fun p τ ν hf => (key p τ ν hf).2.1) hφ hφ' (by linarith)
  · exact hf.isRadial_of_row h3 (fun p τ ν hf => (key p τ ν hf).2.2) hφ hφ' (by linarith)

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
