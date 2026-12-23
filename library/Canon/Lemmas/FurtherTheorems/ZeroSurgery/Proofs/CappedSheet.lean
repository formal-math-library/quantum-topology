/-
The one child of a connected sheet and the children of its cap in a filling.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FilledChildren

/-!
# The child of a sheet and that of its cap

A connected sheet with a class that is not zero has one child, up to the choice of its functions.
It is moved and capped over the handles of a filling.  For a small width the capped sheet has a
child if the sheet has, and each of its children fills that of the sheet.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_cappedSheet`
-/

noncomputable section

open Set Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ε : ℝ}

/-- **The capped sheet.**  A connected sheet with a class that is not zero is moved and capped in a
filling so that the children of the capped sheet fill those of the sheet, and each of these is
filled. -/
theorem exists_cappedSheet (hQ : IsFilling ι γ P Q) (hφ : P.IsSheet φ) (hb : P.HasBandRim φ)
    (hS : IsPreconnected (P.sheet φ)) (hn : ¬ IsNullSheet P φ) (hε : P.IsAdmissibleWidth φ ε) :
    ∃ (P₁ : Piece N) (φ₁ : N → ℂ) (Q₁ : Piece M) (χ : M → ℂ) (δ : ℝ),
      P.IsMovedSheet φ P₁ φ₁ ∧ IsStraightCap ι γ P₁ φ₁ Q₁ χ ∧ Q.HasSameSets Q₁ ∧
      Q₁.IsAdmissibleWidth χ δ ∧
      (∀ Q', Q₁.IsChildOfWidth χ δ Q' →
        ∃ (P' : Piece N) (ι' : N → M), P.IsChildOfWidth φ ε P' ∧ IsFilling ι' γ P' Q') ∧
      ∀ P', P.IsChildOfWidth φ ε P' →
        ∃ (Q' : Piece M) (ι' : N → M), Q₁.IsChildOfWidth χ δ Q' ∧ IsFilling ι' γ P' Q' := by
  obtain ⟨φ₁, -, e, τ, θ, ρ, hρ, hmoved, -, -, -, hch, hconst, hdisj, hcov, hpar⟩ :=
    hQ.exists_levelSheet hφ hb
  obtain ⟨P₁, Q₁, χ, hsets, -, hcap, hside, hsign⟩ :=
    hQ.exists_straightCap hmoved.isSheet hρ hch hconst hdisj hcov hpar
  have hm : P.IsMovedSheet φ P₁ φ₁ := hmoved.trans (.of_path hsets (.const hmoved.isSheet)
    (F := 0) continuousOn_const fun x _ => by simp)
  obtain ⟨ε₁, hε₁, hchild⟩ := hcap.exists_children
  -- a width for which the capped sheet has a child if the sheet has
  obtain ⟨δ, hδ, hne⟩ : ∃ δ ∈ Ioc 0 ε₁, ∀ P', P.IsChildOfWidth φ ε P' →
      ∃ Q', Q₁.IsChildOfWidth χ δ Q' := by
    by_cases hex : ∃ P', P.IsChildOfWidth φ ε P'
    swap
    · exact ⟨ε₁, ⟨hε₁.1, le_rfl⟩, fun P' hP' => (hex ⟨P', hP'⟩).elim⟩
    obtain ⟨P', hP'⟩ := hex
    obtain ⟨x, hx⟩ := P'.isConnected.nonempty
    obtain ⟨hx0, hxs⟩ := hP'.side_subset hx
    obtain ⟨f, hf, hfs⟩ := hm.exists_motion
    obtain ⟨y, rfl⟩ := f.surjective x
    have hy : 0 < P₁.height y := (hsets.height_pos_iff y).2 ((hf.height_pos_iff y).1 hx0)
    have hy1 : χ (ι y) ≠ 1 := fun h =>
      hxs (hfs.ge ⟨hy.le, (hcap.apply_image y hy.le).symm.trans h⟩)
    have hδ : min ε₁ (cutGauge χ (ι y) * Q₁.height (ι y)) ∈ Ioc 0 ε₁ :=
      ⟨lt_min hε₁.1 (mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 hy1))
        (hcap.isFilling.height_pos_image hy)), min_le_left _ _⟩
    obtain ⟨Q', hQ', -⟩ := hcap.isSheet.exists_isChildOfWidth (hε₁.mono hδ)
      (sub_nonneg.2 (min_le_right _ _))
    exact ⟨_, hδ, fun _ _ => ⟨Q', hQ'⟩⟩
  have hfill : ∀ Q', Q₁.IsChildOfWidth χ δ Q' →
      ∃ (P' : Piece N) (ι' : N → M), P.IsChildOfWidth φ ε P' ∧ IsFilling ι' γ P' Q' :=
    fun Q' hQ' => by
      obtain ⟨R, hR, hRQ⟩ := hchild δ hδ Q' hQ'
      obtain ⟨d, P', hP', hd⟩ := hm.exists_child R ⟨δ, hR⟩ ε hε
      exact ⟨P', ι ∘ d, hP', (hRQ.comap d).hasSameSets hd⟩
  refine ⟨P₁, φ₁, Q₁, χ, δ, hm, hcap, .of_side_eq hside hsign
    (hcap.isFilling.filled.trans hQ.filled.symm), hε₁.mono hδ, hfill, fun P' hP' => ?_⟩
  obtain ⟨Q', hQ'⟩ := hne P' hP'
  obtain ⟨P'', ι', hP'', hι'⟩ := hfill Q' hQ'
  obtain ⟨x, hx⟩ := P''.isConnected.nonempty
  exact ⟨Q', ι', hQ', hι'.hasSameSets (hasSameSets_of_meet hP'' hP' hx
    ((hP'.side_eq_cut hφ hS hn).ge (hP''.cutHeight_nonneg hx)))⟩

end FurtherTheorems.ZeroSurgery

end
