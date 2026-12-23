/-
Operators over a line whose terms move, and are then turned by isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryCouplings

/-!
# Terms that move and are then turned

The terms of an operator over a line move along a path. Then they are turned by isometries of the
values. If the operator was coupled to another one after the first path, the couplings are turned,
too.

## Main result

* `FurtherProofs.InstantonKnot.IsUnitaryPath.exists_isMovedLine`: **both paths together** lead to
  the limits of the turned coupled operators.
-/

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {γ c : unitInterval → ℝ →ᵇ H₂ →L[ℝ] H₂}
  {g₀ g₁ : unitInterval → (H₂ →L[ℝ] H₂) × (H₂ →L[ℝ] H₂)}

/-- **The terms move along `b`, with the limits `p` and `q`, and then they are turned** by the
isometries `γ`. The couplings `N` and `N'` with the limits `s` and `t` are turned at the end. -/
theorem IsUnitaryPath.exists_isMovedLine (h : IsUnitaryPath R₂ γ c g₀ g₁) {s t : CoupledEnd H₁ H₂}
    {b₀ b₁ : ℝ →ᵇ H₂ →L[ℝ] H₂} (b : Path b₀ b₁) {p₀ q₀ : H₂ →L[ℝ] H₂} (p : Path p₀ s.β₂)
    (q : Path q₀ t.β₂) (hb : ∀ z, Tendsto (b z) atBot (𝓝 (p z)) ∧ Tendsto (b z) atTop (𝓝 (q z)))
    {n : ℕ} {w : Fin n → SquarePaths H₂}
    (hi : ∀ z, (greenOperator R₂ (.const ℝ (p z))).IsInvertible ∧
      (greenOperator R₂ (.const ℝ (q z))).IsInvertible ∧ (clockPath R₂ w (b z)).IsInvertible)
    {w' : unitInterval → Fin n → SquarePaths H₂}
    (hw : ∀ r i, fibreMul volume 2 (γ r) (w' r i) = w i) {a : ℝ →ᵇ H₁ →L[ℝ] H₁}
    {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} (hN : ∀ κ, coupledOperator R₁ R₂ N N' a b₁ κ ∈
      greenHull 1 (greenSum R₁ (adjoint R₂)) (s.path κ 1) (t.path κ 1)) :
    ∃ (p' : Path s.β₂ (s.turned (g₀ 1)).β₂) (q' : Path t.β₂ (t.turned (g₁ 1)).β₂)
      (b' : unitInterval → ℝ →ᵇ H₂ →L[ℝ] H₂) (W : unitInterval → Fin n → SquarePaths H₂),
      (∀ z, p' z = unitaryLimit (g₀ z) s.β₂) ∧ (∀ z, q' z = unitaryLimit (g₁ z) t.β₂) ∧
      IsMovedLine 1 R₂ ⟨s.turned (g₀ 1), p₀, p.trans p'⟩ ⟨t.turned (g₁ 1), q₀, q.trans q'⟩ b' W ∧
      (∀ z, (greenOperator R₂ (.const ℝ (p.trans p' z))).IsInvertible ∧
        (greenOperator R₂ (.const ℝ (q.trans q' z))).IsInvertible) ∧
      (b' 0 = b₀ ∧ b' 1 = unitaryTerm (γ 1) (c 1) b₁ ∧ W 0 = w ∧ W 1 = w' 1) ∧
      ∀ κ, coupledOperator R₁ R₂ (fibreMul volume 2 (adjointTerm (γ 1)) ∘L N)
          (fibreMul volume 2 (adjointTerm (γ 1)) ∘L N') a (b' 1) κ ∈
        greenHull 1 (greenSum R₁ (adjoint R₂)) ((s.turned (g₀ 1)).path κ 1)
          ((t.turned (g₁ 1)).path κ 1) := by
  have hb1 := hb 1
  have hi1 := hi 1
  rw [b.target, p.target, q.target] at hb1 hi1
  obtain ⟨⟨c1, c2, c3⟩, ⟨e1, e2, e3⟩, h1⟩ := h.isPath_unitaryTerm hb1.1 hb1.2 hi1.1 hi1.2.1
  have h2 : w' 0 = w := by
    funext i
    rw [← hw 0 i, h.isTurnPath.apply_zero]
    exact (Lp.ext ((FloerAnalysis.coeFn_fibreMul _ _).mono fun _ h => h)).symm
  let p' : Path s.β₂ (s.turned (g₀ 1)).β₂ := ⟨⟨_, c2⟩, e2, rfl⟩
  let q' : Path t.β₂ (t.turned (g₁ 1)).β₂ := ⟨⟨_, c3⟩, e3, rfl⟩
  let b' : Path b₁ (unitaryTerm (γ 1) (c 1) b₁) := ⟨⟨_, c1⟩, e1, rfl⟩
  let v : Path w (w' 1) :=
    ⟨⟨_, continuous_pi fun i => h.continuous_of_fibreMul_eq fun r => hw r i⟩, h2, rfl⟩
  have h3 (z : unitInterval) : ∃ r, (b.trans b' z = b r ∧ p.trans p' z = p r ∧ q.trans q' z = q r ∧
      (Path.refl w).trans v z = w) ∨ (b.trans b' z = b' r ∧ p.trans p' z = p' r ∧
        q.trans q' z = q' r ∧ (Path.refl w).trans v z = v r) := by
    simp only [Path.trans_apply]
    split_ifs
    exacts [⟨_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl, rfl, rfl⟩⟩]
  have h4 (z : unitInterval) : (Tendsto (b.trans b' z) atBot (𝓝 (p.trans p' z)) ∧
      Tendsto (b.trans b' z) atTop (𝓝 (q.trans q' z))) ∧
      ((greenOperator R₂ (.const ℝ (p.trans p' z))).IsInvertible ∧
        (greenOperator R₂ (.const ℝ (q.trans q' z))).IsInvertible) ∧
        (clockPath R₂ ((Path.refl w).trans v z) (b.trans b' z)).IsInvertible := by
    obtain ⟨r, ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩⟩ := h3 z <;> rw [e1, e2, e3, e4]
    · exact ⟨hb r, ⟨(hi r).1, (hi r).2.1⟩, (hi r).2.2⟩
    · exact ⟨(h1 r).1, (h1 r).2,
        (h.isTurnPath.isTurn r).isInvertible_borderedBy (h.norm_apply r) (hw r) hi1.2.2⟩
  refine ⟨p', q', b.trans b', (Path.refl w).trans v, fun _ => rfl, fun _ => rfl,
    { continuous := (b.trans b').continuous
      continuous_row := ((Path.refl w).trans v).continuous
      tendsto_atBot := fun z => by simpa only [one_mul] using (h4 z).1.1
      tendsto_atTop := fun z => by simpa only [one_mul] using (h4 z).1.2
      isInvertible := fun z => (h4 z).2.2 }, fun z => (h4 z).2.1,
    ⟨Path.source _, Path.target _, Path.source _, Path.target _⟩, fun κ => ?_⟩
  rw [Path.target]
  exact h.coupledOperator_mem_greenHull (hN κ) 1

end FurtherProofs.InstantonKnot
