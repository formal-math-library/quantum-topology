/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.FixedFrame

/-!
# Sections over a point

Over a base with one point the value at a frame identifies the algebra of sections isometrically
with the compact operators, and the translations with the conjugations by the representation of
the extension of the frame: the algebra is that of the compact operators with a projective
action.

## Main results

* `KTheory.CompactOperatorBundle.frameEval`: the value at a frame.
* `KTheory.CompactOperatorBundle.exists_frameEval_eq`: every compact operator is a value.
* `KTheory.CompactOperatorBundle.frameEval_sectionsAction`: the translations are conjugations.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (p : P)

/-- The value of the sections at a frame. -/
def frameEval : τ.Sections →ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun f := f p
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The value at a frame is the value. -/
@[simp]
theorem frameEval_apply (f : τ.Sections) : τ.frameEval p f = f p := rfl

/-- The values are compact operators. -/
theorem isCompactOperator_frameEval (f : τ.Sections) : IsCompactOperator (τ.frameEval p f) :=
  f.isSection.2.1 p

/-- Over one point the norm of a section is that of its value at a frame. -/
theorem norm_frameEval [Subsingleton X] (f : τ.Sections) : ‖τ.frameEval p f‖ = ‖f‖ :=
  le_antisymm (f.norm_apply_le p) ((Sections.norm_le (norm_nonneg _)).2 fun q =>
    (norm_eq_of_proj_eq f.isSection.2.2.1 (Subsingleton.elim (τ.proj p) (τ.proj q))).le)

/-- Over one point a section is determined by its value at a frame. -/
theorem injective_frameEval [Subsingleton X] : Function.Injective (τ.frameEval p) :=
  fun f f' h => sub_eq_zero.1 (norm_eq_zero.1 (by
    rw [← τ.norm_frameEval p, map_sub, h, sub_self, norm_zero]))

/-- **Over one point every compact operator is the value of a section.** -/
theorem exists_frameEval_eq [Subsingleton X] {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    ∃ f, τ.frameEval p f = T := by
  obtain ⟨φ, hφ⟩ := τ.exists_homeomorph_fibre (τ.proj p)
  set ψ : Frame H := φ ⟨p, rfl⟩ with hψ
  have hS : IsCompactOperator (ψ.inverse T) := ψ.isCompactOperator_inverse hT
  have hm : ∀ q, q ∈ τ.proj ⁻¹' {τ.proj p} := fun q => Subsingleton.elim (τ.proj q) _
  have hs : τ.IsSection fun q => (φ ⟨q, hm q⟩).1 (ψ.inverse T) :=
    ⟨(Frame.continuous_apply hS).comp (φ.continuous.comp (continuous_id.subtype_mk _)),
      fun q => Frame.isCompactOperator _ hS, fun q u =>
        (congrArg (fun χ : Frame H => χ.1 (ψ.inverse T)) (hφ ⟨q, hm q⟩ u)).trans
          (Frame.act_apply _ _ _),
      fun ε _ => ⟨Set.univ, Set.subsingleton_univ.isCompact,
        fun q hq => absurd (Set.mem_univ _) hq⟩⟩
  exact ⟨Sections.mk _ hs, ψ.apply_inverse T⟩

/-- **The translations are conjugations by the representation of the extension.** -/
theorem frameEval_sectionsAction [IsTopologicalGroup G] [CompactSpace G]
    (e : τ.FrameExtension p) (f : τ.Sections) :
    τ.frameEval p (τ.sectionsAction.toFun (τ.frameHom p e) f) =
      τ.frameRep p e * τ.frameEval p f * star (τ.frameRep p e) := by
  show f ((τ.frameHom p e)⁻¹ • p) = _
  rw [← map_inv, τ.frameHom_smul, f.isSection.2.2.1, ← frameRep_apply, frameRep_inv, star_star]
  rfl

end KTheory.CompactOperatorBundle
