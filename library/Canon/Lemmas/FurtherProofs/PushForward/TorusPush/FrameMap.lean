/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SpaceAction
import Canon.Lemmas.KTheory.Sections.Norm
import Canon.Lemmas.KTheory.TwistingLifts

/-!
# Sections from fields of compact operators along frames

Frames of a twisting over an open embedding turn a field of compact operators that vanishes at
infinity into a section, with the field as its values at the frames, and zero elsewhere.  So maps of
an algebra to such fields are maps to the sections.

## Main definitions

* `KTheory.CompactOperatorBundle.alongFrames`: the map to the sections of a map to the fields.

## Main results

* `KTheory.CompactOperatorBundle.isEquivariant_alongFrames`: equivariant maps.
* `KTheory.CompactOperatorBundle.continuous_alongFrames`: families of maps.
-/

noncomputable section

open Filter Topology
open scoped ZeroAtInfty

namespace KTheory

section Conjugation

variable {Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugation by a unitary operator keeps the norm. -/
theorem norm_star_mul_mul (u : unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    ‖Star.star (u : H →L[ℂ] H) * T * (u : H →L[ℂ] H)‖ = ‖T‖ :=
  (Frame.one.act u).norm_apply T

/-- Conjugation of compact operators by a strongly continuous family is continuous in norm. -/
theorem IsStrongOn.continuousOn_conj [TopologicalSpace Y] {u : Y → unitary (H →L[ℂ] H)} {s : Set Y}
    (hu : IsStrongOn u s) {T : Y → H →L[ℂ] H} (hT : ContinuousOn T s)
    (hc : ∀ y, IsCompactOperator (T y)) :
    ContinuousOn (fun y => Star.star (u y : H →L[ℂ] H) * T y * (u y : H →L[ℂ] H)) s := by
  have h := Frame.continuousOn_act_of_strong hu (continuousOn_const (c := Frame.one))
  rw [continuousOn_iff_continuous_domRestrict] at h hT ⊢
  exact Frame.continuous_apply_comp h hT fun y => hc y

end Conjugation

namespace CompactOperatorBundle

variable {G Z H P Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  {J : Ω → Z} {E : Ω → P}

/-- A section is determined by its values at frames over an embedding and elsewhere. -/
theorem Sections.ext_frames (hp : ∀ q, τ.proj (E q) = J q) {s t : τ.Sections}
    (h : ∀ q, s (E q) = t (E q)) (h₀ : ∀ p, τ.proj p ∉ Set.range J → s p = t p) : s = t := by
  refine Sections.ext fun p => ?_
  by_cases hm : τ.proj p ∈ Set.range J
  · obtain ⟨q, hq⟩ := hm
    obtain ⟨u, rfl⟩ := τ.exists_act_eq (E q) p ((hp q).trans hq)
    rw [s.isSection.2.2.1, t.isSection.2.2.1, h]
  · exact h₀ p hm

variable [TopologicalSpace Ω] [T2Space Z] (hJ : IsOpenEmbedding J) (hE : Continuous E)
  (hp : ∀ q, τ.proj (E q) = J q)

include hJ hE hp in
/-- **A field of compact operators along frames is a section.** -/
theorem exists_section_frames (b : C₀(Ω, H →L[ℂ] H)) (hb : ∀ q, IsCompactOperator (b q)) :
    ∃ s : τ.Sections, (∀ q, s (E q) = b q) ∧ ∀ p, τ.proj p ∉ Set.range J → s p = 0 := by
  classical
  have hu : ∀ p, τ.proj p ∈ Set.range J → ∃ q u, τ.act (E q) u = p := fun p ⟨q, hq⟩ =>
    ⟨q, τ.exists_act_eq (E q) p ((hp q).trans hq)⟩
  choose q u hu using hu
  let f : P → H →L[ℂ] H := fun p => if h : τ.proj p ∈ Set.range J then
    star (u p h : H →L[ℂ] H) * b (q p h) * (u p h : H →L[ℂ] H) else 0
  have hmem : ∀ r v, τ.proj (τ.act (E r) v) = J r := fun r v => (τ.proj_act _ _).trans (hp r)
  have hf : ∀ r v, f (τ.act (E r) v) = star (v : H →L[ℂ] H) * b r * (v : H →L[ℂ] H) := fun r v => by
    have hm : τ.proj (τ.act (E r) v) ∈ Set.range J := ⟨r, (hmem r v).symm⟩
    have h := hu _ hm
    have hq : q _ hm = r := hJ.injective ((hmem _ _).symm.trans ((congrArg _ h).trans (hmem r v)))
    rw [hq] at h
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff _ _ _).1 h
    exact (dif_pos hm).trans ((star_mul_mul_eq_of_eq_smul hz _).trans (by rw [hq]))
  have hf₀ : ∀ p, τ.proj p ∉ Set.range J → f p = 0 := fun p h => dif_neg h
  have hnorm : ∀ (C : Set Ω) (ε : ℝ), 0 < ε → (∀ q ∉ C, ‖b q‖ < ε) → ∀ p, τ.proj p ∉ J '' C →
      ‖f p‖ < ε := fun C ε hε hC p hpC => by
    by_cases hm : τ.proj p ∈ Set.range J
    · rw [← hu p hm] at hpC ⊢
      rw [hf, norm_star_mul_mul]
      exact hC _ fun h => hpC ⟨_, h, (hmem _ _).symm⟩
    · rwa [hf₀ p hm, norm_zero]
  have hcomp : ∀ ε : ℝ, 0 < ε → ∃ C : Set Ω, IsCompact C ∧ ∀ q ∉ C, ‖b q‖ < ε := fun ε hε => by
    obtain ⟨C, hC, h⟩ := mem_cocompact.1 ((tendsto_zero_iff_norm_tendsto_zero.1
      b.zero_at_infty').eventually (gt_mem_nhds hε))
    exact ⟨C, hC, fun q hq => h hq⟩
  refine ⟨Sections.mk f ⟨continuous_iff_continuousAt.2 fun p₀ => ?_, fun p => ?_, fun p v => ?_,
    fun ε hε => ?_⟩, fun r => ?_, hf₀⟩
  · by_cases hm : τ.proj p₀ ∈ Set.range J
    · -- over the embedding the frames are moved to `p` by a strongly continuous family
      let O : Set P := τ.proj ⁻¹' Set.range J
      have hO : IsOpen O := hJ.isOpen_range.preimage τ.continuous_proj
      let r : P → Ω := fun p => if h : τ.proj p ∈ Set.range J then q p h else q p₀ hm
      have hr : ∀ p ∈ O, J (r p) = τ.proj p := fun p h => by
        rw [show r p = q p h from dif_pos h, ← hmem _ (u p h), hu]
      have hrc : ContinuousOn r O := hJ.isInducing.continuousOn_iff.2
        (τ.continuous_proj.continuousOn.congr hr)
      obtain ⟨O', hO', hp₀, hsub, w, hw, hwp⟩ := τ.exists_act_lift_near hO continuousOn_id
        (hE.comp_continuousOn hrc) (fun p h => (hr p h).symm.trans (hp _).symm) hm
      refine ((hw.continuousOn_conj (b.continuous.comp_continuousOn (hrc.mono hsub))
        fun p => hb _).congr fun p h => ?_).continuousAt (hO'.mem_nhds hp₀)
      exact (congrArg f (hwp p h)).symm.trans (hf _ _)
    · rw [ContinuousAt, hf₀ p₀ hm, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨C, hC, h⟩ := hcomp ε hε
      have hcl : IsClosed (J '' C) := (hC.image hJ.continuous).isClosed
      filter_upwards [(hcl.isOpen_compl.preimage τ.continuous_proj).mem_nhds
        (fun h => hm (Set.image_subset_range _ _ h) : τ.proj p₀ ∉ J '' C)] with p hpC
      simpa using hnorm C ε hε h p hpC
  · by_cases hm : τ.proj p ∈ Set.range J
    · rw [← hu p hm, hf]
      exact (Frame.one.act (u p hm)).isCompactOperator (hb _)
    · rw [hf₀ p hm]
      exact isCompactOperator_zero
  · by_cases hm : τ.proj p ∈ Set.range J
    · rw [← hu p hm, τ.act_mul, hf, hf]
      simp [mul_assoc]
    · rw [hf₀ p hm, hf₀ _ (by rwa [τ.proj_act]), mul_zero, zero_mul]
  · obtain ⟨C, hC, h⟩ := hcomp ε hε
    exact ⟨J '' C, hC.image hJ.continuous, hnorm C ε hε h⟩
  · have h := hf r 1
    rw [τ.act_one] at h
    exact h.trans (by simp)

/-- The section of a field of compact operators along frames. -/
def sectionAlong (b : C₀(Ω, H →L[ℂ] H)) (hb : ∀ q, IsCompactOperator (b q)) : τ.Sections :=
  (exists_section_frames hJ hE hp b hb).choose

/-- The values at the frames of the section of a field. -/
@[simp]
theorem sectionAlong_frame (b : C₀(Ω, H →L[ℂ] H)) (hb : ∀ q, IsCompactOperator (b q)) (q : Ω) :
    sectionAlong hJ hE hp b hb (E q) = b q :=
  (exists_section_frames hJ hE hp b hb).choose_spec.1 q

/-- The section of a field is zero elsewhere. -/
theorem sectionAlong_eq_zero (b : C₀(Ω, H →L[ℂ] H)) (hb : ∀ q, IsCompactOperator (b q)) {p : P}
    (h : τ.proj p ∉ Set.range J) : sectionAlong hJ hE hp b hb p = 0 :=
  (exists_section_frames hJ hE hp b hb).choose_spec.2 p h

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] (Ψ : A →ₙₐ[ℂ] C₀(Ω, H →L[ℂ] H))
  (hΨ : ∀ a q, IsCompactOperator (Ψ a q))

/-- **The map to the sections of a map to the fields** of compact operators along frames. -/
def alongFrames : A →ₙₐ[ℂ] τ.Sections where
  toFun a := sectionAlong hJ hE hp (Ψ a) (hΨ a)
  map_smul' c a := Sections.ext_frames hp (fun q => by simp) fun p hm => by
    simp [sectionAlong_eq_zero _ _ _ _ _ hm]
  map_zero' := Sections.ext_frames hp (fun q => by simp) fun p hm => by
    simp [sectionAlong_eq_zero _ _ _ _ _ hm]
  map_add' a b := Sections.ext_frames hp (fun q => by simp) fun p hm => by
    simp [sectionAlong_eq_zero _ _ _ _ _ hm]
  map_mul' a b := Sections.ext_frames hp (fun q => by simp) fun p hm => by
    simp [sectionAlong_eq_zero _ _ _ _ _ hm]

/-- The values at the frames. -/
@[simp]
theorem alongFrames_frame (a : A) (q : Ω) : alongFrames hJ hE hp Ψ hΨ a (E q) = Ψ a q :=
  (exists_section_frames hJ hE hp (Ψ a) (hΨ a)).choose_spec.1 q

/-- The values at moved frames. -/
theorem alongFrames_act (a : A) (q : Ω) (u : unitary (H →L[ℂ] H)) :
    alongFrames hJ hE hp Ψ hΨ a (τ.act (E q) u) =
      star (u : H →L[ℂ] H) * Ψ a q * (u : H →L[ℂ] H) := by
  rw [(alongFrames hJ hE hp Ψ hΨ a).isSection.2.2.1, alongFrames_frame]

/-- The values elsewhere. -/
theorem alongFrames_eq_zero (a : A) {p : P} (h : τ.proj p ∉ Set.range J) :
    alongFrames hJ hE hp Ψ hΨ a p = 0 :=
  sectionAlong_eq_zero hJ hE hp (Ψ a) (hΨ a) h

/-- The maps of a continuous family of maps to the fields are a continuous family. -/
theorem continuous_alongFrames {X : Type*} [TopologicalSpace X] (Ψ : X → A →ₙₐ[ℂ] C₀(Ω, H →L[ℂ] H))
    (hΨ : ∀ t a q, IsCompactOperator (Ψ t a q)) {a : A} (h : Continuous fun t => Ψ t a) :
    Continuous fun t => alongFrames hJ hE hp (Ψ t) (hΨ t) a := by
  refine continuous_iff_continuousAt.2 fun t₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
    (tendsto_iff_dist_tendsto_zero.1 (h.tendsto t₀))
  refine (Sections.norm_le dist_nonneg).2 fun p => ?_
  by_cases hm : τ.proj p ∈ Set.range J
  · obtain ⟨q, hq⟩ := hm
    obtain ⟨u, rfl⟩ := τ.exists_act_eq (E q) p ((hp q).trans hq)
    rw [Sections.sub_apply, alongFrames_act, alongFrames_act, ← sub_mul, ← mul_sub,
      norm_star_mul_mul, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := (Ψ t a).toBCF) (g := (Ψ t₀ a).toBCF) q
  · rw [Sections.sub_apply, alongFrames_eq_zero _ _ _ _ _ _ hm, alongFrames_eq_zero _ _ _ _ _ _ hm,
      sub_zero, norm_zero]
    exact dist_nonneg

/-- **Equivariant maps to the fields** give equivariant maps to the sections, if the group moves the
frames by one family of operators. -/
theorem isEquivariant_alongFrames [IsTopologicalGroup G] [CompactSpace G] [MulAction G Ω]
    {α : AlgAction G A} {π : G → unitary (H →L[ℂ] H)}
    (hJg : ∀ (g : G) q, J (g • q) = g • J q)
    (hEg : ∀ (g : G) q, g • E q = τ.act (E (g • q)) (π g))
    (h : ∀ g a q, Ψ (α.toFun g a) (g • q) = (π g : H →L[ℂ] H) * Ψ a q * star (π g : H →L[ℂ] H)) :
    α.IsEquivariant τ.sectionsAction (alongFrames hJ hE hp Ψ hΨ) := fun g a => by
  refine Sections.ext_frames hp (fun q => ?_) fun p hm => ?_
  · obtain ⟨q, rfl⟩ := MulAction.surjective g q
    have hq : g⁻¹ • E (g • q) = τ.act (E q) (star (π g)) := by
      rw [inv_smul_eq_iff, τ.smul_act, hEg, τ.act_mul, Unitary.mul_star_self, τ.act_one]
    rw [alongFrames_frame, h]
    refine Eq.trans ?_ (congrArg (alongFrames hJ hE hp Ψ hΨ a) hq).symm
    rw [alongFrames_act]
    simp
  · rw [alongFrames_eq_zero _ _ _ _ _ _ hm]
    refine (alongFrames_eq_zero hJ hE hp Ψ hΨ a fun ⟨q, hq⟩ => hm ⟨g • q, ?_⟩).symm
    rw [hJg, hq, τ.proj_smul, smul_inv_smul]

end CompactOperatorBundle

end KTheory

end
