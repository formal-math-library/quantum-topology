/-
Segments of capping operators with one boundary condition.
-/
import Canon.Lemmas.KnotContact.OrientedSigns
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SurjectiveSegment

/-!
# Segments of capping operators

Two capping operators of a chord with the same boundary condition differ in a compact part of the
half plane.  The operators between them need not be onto, but one change in a compact part of the
open half plane makes all of them onto together, and it can be switched on at either end.

## Main results

* `KnotContact.DiscProblem.IsSolvedBy.surjective`: regular problems in weighted spaces.
* `KnotContact.CappingOperator.exists_common_change`
-/

open MeasureTheory Set
open scoped ContDiff
open KnotContact.Gluing (endWeight isWeight_endWeight)
open ScaledHalfPlane (area scale)

noncomputable section

namespace KnotContact

/-- The operator of a regular problem without added unknowns is onto in the weighted spaces. -/
theorem DiscProblem.IsSolvedBy.surjective {P : DiscProblem} {X : Finset ℂ} {w : ℂ → ℝ} {m : ℤ}
    (S : P.IsSolvedBy X w m) (hX : P.IsMarkedBy X)
    (h : ∀ f ∈ discTargets P.puncture, ∃ v ∈ P.sections, P.operator v = f) :
    Function.Surjective (P.weightedOperator X w) := fun y => by
  obtain ⟨ξ₀, g, hg, hy⟩ := S.exists_openTests hX y
  obtain ⟨v, hv, hvg⟩ := h g (openTests_le_discTargetSpace _ hg)
  obtain ⟨ξ, hξ⟩ := S.exists_section_of_openTests hX hv (p := 0) hg (by simpa using hvg)
  refine ⟨ξ₀ + ξ, ?_⟩
  rw [map_add]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (P.weightedOperator X w ξ₀) (P.weightedOperator X w ξ),
    S.operator_ae_eq hX hξ, hy] with z e₁ e₂ e₃
  rw [e₁, Pi.add_apply, e₂, hvg, e₃]

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

/-- **One change for a segment of capping operators.** -/
theorem CappingOperator.exists_common_change (h : HasMorseChords K) (C C₁ : CappingOperator J c)
    (hF : C₁.frame = C.frame) :
    ∃ b : ℂ → Vec →L[ℝ] Vec, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ {z | 0 < z.im} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ C₂ : CappingOperator J c, C₂.frame = C.frame ∧
          C₂.potential = fun z => (1 - t) • C₁.potential z + t • C.potential z + b z) ∧
        (∃ C₂ : CappingOperator J c, C₂.frame = C.frame ∧
          C₂.potential = fun z => C₁.potential z + t • b z) ∧
        ∃ C₂ : CappingOperator J c, C₂.frame = C.frame ∧
          C₂.potential = fun z => C.potential z + t • b z := by
  obtain ⟨Q, hQ⟩ := C.exists_isPositive
  have hcap := hQ.isCap h
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ upperHalf, R ≤ ‖z‖ → C₁.potential z = C.potential z := by
    obtain ⟨R₀, -, -, h0⟩ := C.static
    obtain ⟨R₁, -, -, h1⟩ := C₁.static
    exact ⟨max R₀ R₁, fun z hz hzR => ContinuousLinearMap.ext fun v =>
      (h1 z hz ((le_max_right _ _).trans hzR) v).trans
        (h0 z hz ((le_max_left _ _).trans hzR) v).symm⟩
  let P (B : ℂ → Vec →L[ℝ] Vec) : DiscProblem :=
    ⟨0, Fin.elim0, C.frame, B, radialVector J c, 0, Fin.elim0⟩
  have hind (B' : ℂ → Vec →L[ℝ] Vec) (R' : ℝ) (hB' : ContDiffOn ℝ ∞ B' upperHalf)
      (hR' : ∀ z ∈ upperHalf, R' ≤ ‖z‖ → B' z = C.potential z) :
      (P B').HasIndex (c.degree + 2 : ℕ) := by
    obtain ⟨k, hk, hg⟩ := hcap.exists_hasIndex (E := ⟨C.frame, B', 0, Fin.elim0, 0, Fin.elim0⟩)
      ⟨C.contDiff_frame, C.totallyReal, hB', R', fun _ _ => rfl, hR'⟩ fun j => j.elim0
    have h1 : k = (c.degree + 2 : ℕ) := (hg.1 ⟨fun _ => .id ℂ Vec, contDiffOn_const,
      fun _ _ => Function.bijective_id, ⟨0, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩).trans
        (add_zero _)
    exact h1 ▸ hk
  have hm (B : ℂ → Vec →L[ℝ] Vec) : (P B).IsMarkedBy noMarking := isMarkedBy_noMarking _ B _
  -- a weight that serves for all operators
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_weight_of_hasIndex C.contDiffOn_potential hind
  obtain ⟨δ₂, hδ₂, h₂⟩ := (hind C.potential 0 C.contDiffOn_potential
    fun _ _ _ => rfl).exists_isSolvedBy (hm _)
  obtain ⟨δ₃, hδ₃, h₃⟩ := (hind C₁.potential R C₁.contDiffOn_potential hR).exists_isSolvedBy (hm _)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  simp only [lt_min_iff] at hδ'
  replace h₁ := h₁ δ ⟨hδ, hδ'.1⟩
  obtain ⟨A, hw⟩ := isWeight_endWeight isMarking_noMarking δ 0
  have hop (B' : ℂ → Vec →L[ℝ] Vec) (R' : ℝ) (hB' : ContDiffOn ℝ ∞ B' upperHalf)
      (hR' : ∀ z ∈ upperHalf, R' ≤ ‖z‖ → B' z = C.potential z) (hs : Function.Surjective
        (ScaledHalfPlane.operator noMarking (endWeight noMarking δ 0)
          (fun s => (C.frame s).range) B')) :
      ∃ C₂ : CappingOperator J c, C₂.frame = C.frame ∧ C₂.potential = B' := by
    obtain ⟨f, -, hf⟩ := (h₁ B' R' hB' hR').2.2.2 hs
    obtain ⟨R₀, h2, h3, h4⟩ := C.static
    obtain ⟨C₂, hQ₂, e⟩ := FramedCapping.exists_framed_eq (J := J) (c := c)
      ⟨C.frame, B', _, C.contDiff_frame, C.lagrangian, hB', C.cylindrical,
        ⟨max R₀ R', fun s hs => h2 s ((le_max_left _ _).trans hs),
          fun s hs => h3 s (hs.trans (neg_le_neg (le_max_left _ _))), fun z hz hzR v =>
            (DFunLike.congr_fun (hR' z hz ((le_max_right _ _).trans hzR)) v).trans
              (h4 z hz ((le_max_left _ _).trans hzR) v)⟩, hf⟩
    exact ⟨C₂, congrArg FramedCapping.frame e, congrArg FramedCapping.potential e⟩
  obtain ⟨⟨M₀, hM₀⟩, -⟩ := h₁ C.potential 0 C.contDiffOn_potential fun _ _ _ => rfl
  obtain ⟨⟨M₁, hM₁⟩, -⟩ := h₁ C₁.potential R C₁.contDiffOn_potential hR
  have hsm {b : ℂ → Vec →L[ℝ] Vec} (hb : ContDiff ℝ ∞ b) (t : ℝ) :
      ContDiffOn ℝ ∞ ((1 - t) • C₁.potential + t • C.potential + b) upperHalf :=
    ((C₁.contDiffOn_potential.const_smul (1 - t)).add
      (C.contDiffOn_potential.const_smul t)).add hb.contDiffOn
  have hfar {b : ℂ → Vec →L[ℝ] Vec} (hb : HasCompactSupport b) :
      ∃ R', R ≤ R' ∧ ∀ z, R' ≤ ‖z‖ → b z = 0 := by
    obtain ⟨R₁, h1⟩ := hb.isCompact.isBounded.subset_ball 0
    exact ⟨max R R₁, le_max_left _ _, fun z hz => image_eq_zero_of_notMem_tsupport fun hz' =>
      (mem_ball_zero_iff.1 (h1 hz')).not_ge ((le_max_right _ _).trans hz)⟩
  have hseg {b : ℂ → Vec →L[ℝ] Vec} {R' : ℝ} (hR₁ : R ≤ R') (hb : ∀ z, R' ≤ ‖z‖ → b z = 0) (t : ℝ)
      (z : ℂ) (hz : z ∈ upperHalf) (hzR : R' ≤ ‖z‖) :
      ((1 - t) • C₁.potential + t • C.potential + b) z = C.potential z := by
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hb z hzR,
      hR z hz (hR₁.trans hzR)]
    module
  obtain ⟨b, hb, hbc, hbs, hbt⟩ := ScaledHalfPlane.exists_common_change isMarking_noMarking hw
    (F := fun s => (C.frame s).range) (B₀ := C₁.potential) (B₁ := C.potential) (M := max M₀ M₁)
    (sdiff_noMarking.symm ▸ C₁.contDiffOn_potential)
    (sdiff_noMarking.symm ▸ C.contDiffOn_potential)
    (fun z hz => (hM₁ z hz).trans (le_max_right _ _))
    (fun z hz => (hM₀ z hz).trans (le_max_left _ _))
    (fun t _ b hb hbc _ => by
      obtain ⟨R', hR₁, hb0⟩ := hfar hbc
      obtain ⟨-, h1, h2, -⟩ := h₁ _ R' (hsm hb t) (hseg hR₁ hb0 t)
      exact ⟨h1, h2 ▸ by exact_mod_cast Nat.le_add_left 1 (c.degree + 1)⟩)
    ((h₃ δ ⟨hδ, hδ'.2.2⟩).surjective (hm _) fun f hf => by
      obtain ⟨v, hv, e⟩ := C₁.surjective f hf
      exact ⟨v, show v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) C.frame (radialVector J c) from
        hF ▸ hv, e⟩)
    ((h₂ δ ⟨hδ, hδ'.2.1⟩).surjective (hm _) C.surjective)
  obtain ⟨R', hR₁, hb0⟩ := hfar hbc
  refine ⟨b, hb, hbc, hbs, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hbt t ht
  have hbt0 (z : ℂ) (hz : R' ≤ ‖z‖) : (t • b) z = 0 := by
    rw [Pi.smul_apply, hb0 z hz]
    exact ContinuousLinearMap.ext fun _ => smul_zero t
  refine ⟨hop _ R' (hsm hb t) (hseg hR₁ hb0 t) h1,
    hop (C₁.potential + t • b) R' (C₁.contDiffOn_potential.add (hb.const_smul t).contDiffOn)
      (fun z hz hzR => ?_) h2,
    hop (C.potential + t • b) R' (C.contDiffOn_potential.add (hb.const_smul t).contDiffOn)
      (fun z hz hzR => ?_) h3⟩
  · rw [Pi.add_apply, hbt0 z hzR, add_zero, hR z hz (hR₁.trans hzR)]
  · rw [Pi.add_apply, hbt0 z hzR, add_zero]

end KnotContact

end
