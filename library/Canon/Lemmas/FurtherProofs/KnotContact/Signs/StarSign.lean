/-
The signs of framed problems, and of problems with pieces put in at their punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlaceRule
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RulesDetermine

/-!
# The sign of a star

A framed problem has exactly one sign, and when problems are put in at its punctures, the sign of
the result is the product of the signs of all parts.

## Main results

* `KnotContact.DiscProblem.existsUnique_hasSign`: the sign exists and is unique.
* `KnotContact.DiscProblem.HasSign.filled`: the sign of a star.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {s : EndProblem → ℤˣ}

/-- Framed problems with one value of the sign have this sign at all small scales. -/
theorem exists_forall_filled_hasSign {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : EndRealisation top P.radial W E) (htop : top.IsFramed P.radial)
    (hsR : ∀ (A : EndProblem) (σ : ℤˣ), A.IsComparable top P.radial →
      A.HasSign top P.radial σ → s A = σ) {Z : Fin P.arity → EndProblem} {σ : ℤˣ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.filled top Q Z ε).IsComparable top P.radial ∧
      s (P.filled top Q Z ε) = σ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, (P.filled top Q Z ε).HasSign top P.radial σ := by
  obtain ⟨ε₀, hε₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨τ, hτ, -⟩ := (h hε).1.existsUnique_hasSign R htop
  rwa [← (h hε).2, hsR _ τ (h hε).1 hτ]

/-- **Framed problems have exactly one sign.** -/
theorem existsUnique_hasSign (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (hn : n + ∑ i, (C i).index = P.unknowns + top.index) : ∃! σ : ℤˣ, P.HasSign top C Q σ := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  obtain ⟨s, hs, hsR⟩ := exists_isSignRule_hasSign R htop.isFramed
  obtain ⟨σ, hσ⟩ := exists_filled_eq hs hP htop hC hends hQ hn fun i =>
    (hC i).isFramed.isComparable
  refine ⟨σ, (hasSign_iff_filled Q σ).2
    (exists_forall_filled_hasSign R htop.isFramed hsR hσ), fun τ hτ => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := (hasSign_iff_filled Q τ).1 hτ
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (hσ.and (Ioo_mem_nhdsGT hε₀)).exists
  exact (hsR _ τ h1 (h ε h3)).symm.trans h2

/-- **The sign of a star** is the product of those of its parts. -/
theorem HasSign.filled (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    {σ : ℤˣ} (h : P.HasSign top C Q σ) {Z : Fin P.arity → EndProblem}
    {τ : Fin P.arity → ℤˣ} (hZ : ∀ i, (Z i).IsComparable (C i) (r i) ∧ Even (Z i).unknowns ∧
      (Z i).HasSign (C i) (r i) (τ i)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, (P.filled top Q Z ε).HasSign top P.radial (σ * ∏ i, τ i) := by
  have hn := h.add_eq hP htop hC hends hQ
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  obtain ⟨s, hs, hsR⟩ := exists_isSignRule_hasSign R htop.isFramed
  let Z₀ (i : Fin P.arity) : EndProblem := (C i).toProblem
  have hT (T : Finset (Fin P.arity)) (i) : (T.piecewise Z Z₀ i).IsComparable (C i) (r i) := by
    by_cases hi : i ∈ T
    · simpa [hi] using (hZ i).1
    · simpa [hi] using (hC i).isFramed.isComparable
  -- the pieces are put in one after the other
  let f (A : Fin P.arity → EndProblem) : ℤˣ := limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    s (P.filled top Q A ε)
  have key (T : Finset (Fin P.arity)) : f (T.piecewise Z Z₀) = σ * ∏ i ∈ T, τ i := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨σ', h₁⟩ := exists_filled_eq hs hP htop hC hends hQ hn (hT ∅)
      obtain ⟨ε₀, hε₀, h₀⟩ := (hasSign_iff_filled Q σ).1 h
      obtain ⟨ε, ⟨h₂, h₃⟩, h₄⟩ := (h₁.and (Ioo_mem_nhdsGT hε₀)).exists
      rw [Finset.piecewise_empty] at h₁ h₂ h₃ ⊢
      rw [Finset.prod_empty, mul_one, ← hsR _ σ h₂ (h₀ ε h₄), h₃]
      exact limUnder_eq_of_eventually (h₁.mono fun _ h => h.2)
    | insert a T ha ih =>
      obtain ⟨W', E', _, _, _, _, _, _, ⟨R'⟩⟩ := (hC a).exists_realisation
      have h₁ := (isSignRule_filled R hs hsR hP htop hC hends hQ hn (hT T) a).eq_mul R'
        (hC a).isFramed (hZ a).1 (hZ a).2.1 (hZ a).2.2
      rw [← Finset.piecewise_insert] at h₁
      have h₂ : Function.update (T.piecewise Z Z₀) a (C a).toProblem = T.piecewise Z Z₀ :=
        Function.update_eq_self_iff.2 (by simp [ha, Z₀])
      rw [h₂] at h₁
      rw [Finset.prod_insert ha, mul_left_comm, ← ih]
      exact h₁
  obtain ⟨σ', h₁⟩ := exists_filled_eq hs hP htop hC hends hQ hn fun i => (hZ i).1
  have h₂ : f Z = σ' := limUnder_eq_of_eventually (h₁.mono fun _ h => h.2)
  rw [← key Finset.univ, Finset.piecewise_univ, h₂]
  exact exists_forall_filled_hasSign R htop.isFramed hsR h₁

end DiscProblem

end KnotContact

end
