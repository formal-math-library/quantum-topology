/-
The connected sum with a thickened torus is a Hausdorff space.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Gluing

/-!
# The connected sum is a Hausdorff space

Points of the ball that run to its boundary run to the centre of the other ball when the ball is
turned inside out.  As the centres are taken out, limits in the connected sum are unique.
-/

open Filter Set Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

theorem tendsto_evert_cocompact : Tendsto evert (cocompact (ℂ × ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm (fun x => ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ × ℝ)))
  rcases eq_or_ne x 0 with rfl | hx
  · simp [evert]
  have h1 : ‖x‖ ^ 2 ≤ Complex.normSq x.1 + x.2 ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    rcases max_cases ‖x.1‖ ‖x.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [Prod.norm_def, h]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have h2 := norm_pos_iff.2 hx
  rw [evert, norm_smul, norm_inv, Real.norm_of_nonneg (normSq_add_sq_pos hx).le,
    show ‖((star x.1, x.2) : ℂ × ℝ)‖ = ‖x‖ by rw [Prod.norm_def, Prod.norm_def, norm_star],
    Function.comp_apply, inv_mul_le_iff₀ (normSq_add_sq_pos hx), ← div_eq_mul_inv, le_div_iff₀ h2]
  rwa [← sq]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {b : ℂ × ℝ → Y}

/-- The connected sum with a thickened torus is a Hausdorff space. -/
theorem TorusSum.t2Space (hb : IsOpenEmbedding b) : T2Space (TorusSum b) := by
  obtain ⟨h1, h2, h3⟩ := facts hb
  have key : ∀ y q, inl b y ≠ inr b q → ∃ V W, IsOpen V ∧ IsOpen W ∧ inl b y ∈ V ∧ inr b q ∈ W ∧
      Disjoint V W := fun y q hyq => by
    suffices H : ∃ V W, IsOpen V ∧ IsOpen W ∧ y ∈ V ∧ q ∈ W ∧
        ∀ x, seamFst hb.injective x ∈ V → seamSnd x ∉ W by
      obtain ⟨V, W, hV, hW, hy, hq, hVW⟩ := H
      refine ⟨_, _, h1.isOpenMap _ hV, h2.isOpenMap _ hW, mem_image_of_mem _ hy,
        mem_image_of_mem _ hq,
        disjoint_left.2 ?_⟩
      rintro _ ⟨y', hy', rfl⟩ ⟨q', hq', h⟩
      obtain ⟨x, rfl, rfl⟩ := (h3 y' q').1 h.symm
      exact hVW x hy' hq'
    obtain ⟨W, W₀, hW, hW₀, hq, hq₀, hd⟩ := t2_separation q.2
    obtain ⟨K, hK, hKW⟩ := mem_cocompact.1 (tendsto_evert_cocompact.eventually
      (isOpenEmbedding_torusBall.continuous.continuousAt (hW₀.mem_nhds hq₀)))
    by_cases hy : y.1 ∈ b '' K
    · obtain ⟨x, -, hx⟩ := hy
      have hx0 : x ≠ 0 := fun h => y.2 (hx.symm.trans (congrArg b h))
      obtain rfl : seamFst hb.injective ⟨x, hx0⟩ = y := Subtype.ext hx
      have hne : seamSnd ⟨x, hx0⟩ ≠ q := fun h => hyq ((h3 _ _).2 ⟨_, rfl, h.symm⟩)
      obtain ⟨V', W', hV', hW', hx', hq', hd'⟩ := t2_separation hne
      refine ⟨_, W', (isOpenEmbedding_seamFst hb).isOpenMap _
        (hV'.preimage isOpenEmbedding_seamSnd.continuous), hW', mem_image_of_mem _ hx', hq', ?_⟩
      rintro x₁ ⟨x₂, hx₂, h⟩ hx₁
      obtain rfl := (isOpenEmbedding_seamFst hb).injective h
      exact disjoint_left.1 hd' hx₂ hx₁
    · exact ⟨Subtype.val ⁻¹' (b '' K)ᶜ, Subtype.val ⁻¹' W,
        (hK.image hb.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val,
        hW.preimage continuous_subtype_val, hy, hq, fun x hx hx' =>
        disjoint_left.1 hd hx' (hKW fun hxK => hx (mem_image_of_mem b hxK))⟩
  refine ⟨?_⟩
  rintro ⟨y | q⟩ ⟨y' | q'⟩ hne
  · exact separated_by_isOpenEmbedding h1 (ne_of_apply_ne (inl b) hne)
  · exact key y q' hne
  · obtain ⟨V, W, hV, hW, hy, hq, hd⟩ := key y' q hne.symm
    exact ⟨W, V, hW, hV, hq, hy, hd.symm⟩
  · exact separated_by_isOpenEmbedding h2 (ne_of_apply_ne (inr b) hne)

end FurtherTheory.LagrangianFloer

end
