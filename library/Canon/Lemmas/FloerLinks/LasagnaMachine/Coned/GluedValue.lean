/-
The lasagna machine without quantum degrees: values of glued coned systems
(Coned, GluedValue).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Block
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.BlockBase
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Coned.GluedValue

/-!
# Without quantum degrees: values of glued coned systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Coned.GluedValue`,
whose other lemmas are used as they are.

## Main definitions and results

* `IsGlued.value_eq_outer`
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.IsGlued

namespace FloerLinks.LasagnaMachine.IsGlued

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {X : ConedSurface P (ι₁ ⊕ ι₂)}
  {Y : ConedSurface P (Option ι₂)} {Z : ConedSurface P ι₁} {b δ : P → ℝ} (h : IsGlued X Y Z b δ)

include h

variable [FiniteDimensional ℝ P]

/-- **The value of a glued surface.**  The inner value is the class at the cone point of the
block. -/
theorem value_eq_outer {p : P} {τ : ℝ} {aZ : ι₁ → ℝ} {aY : Option ι₂ → ℝ}
    (H : h.GoodHeights p τ aZ aY) (hτ : (Y.centre none p).2 + b p * (1 + δ p) ≤ τ) {k : Type}
    [Field k] {A : SpaceTheory k} (B : BallProduct A) {d₁ : ι₁ → ℤ} {dY : Option ι₂ → ℤ}
    (vX : ∀ q, A.space (X.toCapped.sectLink (H.mem_whole q))
      (Sum.elim d₁ (fun i => dY (some i)) q))
    (vY : ∀ q, A.space (Y.toCapped.sectLink (H.mem_outer q)) (dY q))
    (vZ : ∀ j, A.space (h.innerSystem.sectLink (H.mem_inner j)) (d₁ j))
    (hvl : ∀ j, vX (.inl j) =
      A.relabel (X.toCapped.sect_regular' (.inl j) _ (H.mem_whole (.inl j)))
        (h.sectLink_inl (H.mem_whole (.inl j)) (H.mem_inner j))
        (X.toCapped.isLevelLink_sectLink (H.mem_whole (.inl j))) _ (vZ j))
    (hvr : ∀ i, vX (.inr i) =
      A.relabel (X.toCapped.sect_regular' (.inr i) _ (H.mem_whole (.inr i)))
        (h.sectLink_inr (H.mem_whole (.inr i)) (H.mem_outer (some i)))
        (X.toCapped.isLevelLink_sectLink (H.mem_whole (.inr i))) _ (vY (some i)))
    {r : ι₁ ⊕ ι₂ → ℕ} {rY : Option ι₂ → ℕ} {rZ : ι₁ → ℕ}
    (hr : Function.Injective r) (hrY : Function.Injective rY) (hrZ : Function.Injective rZ)
    (hrl : ∀ j j', r (.inl j) < r (.inl j') ↔ rZ j < rZ j')
    (hrr : ∀ i i', r (.inr i) < r (.inr i') ↔ rY (some i) < rY (some i'))
    (hrm : ∀ j i, r (.inl j) < r (.inr i) ↔ rY none < rY (some i))
    (hX : X.toCapped.IsLevel ∅ (p, τ)) (hY : Y.toCapped.IsLevel ∅ (p, τ)) {m : ℤ}
    (eX : ∑ q, Sum.elim d₁ (fun i => dY (some i)) q = m) (eY : ∑ q, dY q = m)
    (eZ : ∑ j, d₁ j = dY none)
    (hκ : vY none = A.relabel (Y.toCapped.sect_regular' none _ (H.mem_outer none))
      (h.sectLink_none H.top (H.mem_outer none) (H.isLevel_inner h))
      (Y.toCapped.isLevelLink_sectLink (H.mem_outer none)) _
      (CappedSystem.value h.innerSystem B H.mem_inner (H.isLevel_inner h) rZ eZ vZ)) :
    CappedSystem.value X.toCapped B H.mem_whole hX r eX vX =
      A.relabel hX.isRegular (h.topLink hτ hX hY) (X.toCapped.isLevelLink_link hX) m
        (CappedSystem.value Y.toCapped B H.mem_outer hY rY eY vY) := by
  obtain ⟨b₀, hb₀, hgb, hbZ⟩ := H.bottom
  have hblock := h.isBlock hb₀.1 hb₀.2 H.top.1 H.top.2
  have hbs : b₀ ≤ aY none := hb₀.2.le.trans (by
    have := (H.mem_outer none).1
    exact this.le)
  exact CappedSystem.IsBlock.value_eq_outer hblock B H.mem_whole H.mem_outer H.mem_inner vX vY vZ
      rfl hvl hvr hr hrY hrZ
    hrl hrr hrm H.good hgb hbs hbZ H.le_top H.ball_subset
    (fun i hlo hhi => h.disjoint_closedBall (H.mem_outer (some i))
      ⟨hb₀.1.trans_le hlo, hhi.trans_lt H.top.2⟩)
    (H.top.2.le.trans hτ) H.le_finish hX hY (H.isLevel_inner h) eX eY eZ hκ

end FloerLinks.LasagnaMachine.IsGlued

end
