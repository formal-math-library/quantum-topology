/-
Signs of discs for the capping operators of Ekholm, Etnyre, Ng and Sullivan.
-/
import Canon.Lemmas.KnotContact.OrientedSigns
import Canon.Lemmas.KnotContact.SourceCapping.ClosedDisc
import Canon.Lemmas.KnotContact.SourceCapping.Corresponding

/-!
# Signs of discs for the capping operators of the source

A disc that is closed up by the capping operators of the source has the sign that it has for the
`CappingOperator`s with the same orientations.

## Main results

* `KnotContact.ConeDisc.hasSourceSign_iff`
* `KnotContact.ConeDisc.hasSign_iff_of_corresponds`: the sign does not depend on the operators.
-/

open Filter Supplements Set Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- **Discs closed up by the operators of the source** have the same signs as for the capping
operators that correspond to them. -/
theorem ConeDisc.hasSourceSign_iff (hl : IsLifted J) (h : HasMorseChords K)
    {S : ∀ c : ReebChord K, SourceCapping (c.cappingEnds J)}
    {C : ∀ c : ReebChord K, CappingOperator J c}
    (hC : ∀ c, (S c).Corresponds (C c)) (D : ConeDisc K J) (σ : ℤˣ) :
    D.HasSourceSign S σ ↔ D.HasSign C σ := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  choose P hP using fun c => (C c).exists_isPositive
  have hS (c : ReebChord K) := (S c).isComparable_cappingOperator hl h (C c) (P c)
  obtain ⟨⟨k, h1⟩, h2, h3⟩ := D.hasIndex_and_hasEnds h fun c => (C c).framed (hP c)
  set A := (S D.positive).completed
  set T := (knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)
  -- the disc with the operators of the source, closed up
  have key {C₁ : EndOperator} (hC₁ : IsPositiveCapping J D.positive C₁) : ∃ κ : ℤˣ,
      HasCanonicalSign J D.positive C₁ A.toEndOperator A.image κ ∧
        ∀ (Q : Fin 3 → (ℂ → Vec) → ℝ) (σ : ℤˣ), T.IsFramedBy Q →
          T.HasSign ((C D.positive).framed (hP D.positive)).toEndOperator
            (fun i => ((C (D.negative i)).framed (hP (D.negative i))).toEndOperator) Q σ →
          ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
            let E := T.filled A.toEndOperator Q (fun i => (S (D.negative i)).completed) ε
            HasCanonicalSign J D.positive C₁ E.toEndOperator E.image (κ * σ) := by
    obtain ⟨κ, hκ⟩ := exists_hasCanonicalSign hp
      (isCapping_toEndOperator hp.notMem ((C D.positive).framed (hP D.positive))) hC₁
    refine ⟨κ, mul_one κ ▸ hκ A.toEndOperator A.image 1 (S _).even_completed (hS _)
      (hC _ _ (hP _)), fun Q σ hQ hσ => ?_⟩
    have hover := (hS D.positive).isOver
    obtain ⟨ε₀, hε₀, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hσ.eventually_filled h1
      (h2 D.positive) (fun i => h2 (D.negative i)) h3 hQ (top' := A.toEndOperator)
      ⟨hover.1, hover.2, hover.3, hover.4⟩ (Z := fun i => (S (D.negative i)).completed)
      (τ := fun _ => 1) fun i => ⟨hS _, (S _).even_completed, hC _ _ (hP _)⟩)
    refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
    intro E
    have h5 : Even E.unknowns := Even.add ⟨D.arity, mul_two _⟩
      (Finset.even_sum _ fun i _ => (S (D.negative i)).even_completed)
    have h6 := (h4 hε).2
    rw [Finset.prod_const_one, mul_one] at h6
    exact hκ E.toEndOperator E.image σ h5 (h4 hε).1 h6
  refine ⟨fun hσ => (hasSign_iff_framed h hP).2 ⟨hσ.1, fun Q hQ => ?_⟩, fun hσ =>
    ⟨hσ.1, hσ.2.1, fun Q hQ C₁ hC₁ => ?_⟩⟩
  · obtain ⟨-, ⟨C₁, hC₁⟩, h4⟩ := hσ
    obtain ⟨κ, h5, h6⟩ := key hC₁
    obtain ⟨τ, h7, ε₁, hε₁, h8⟩ := h4 Q hQ C₁ hC₁
    obtain rfl := h5.unique h7
    have hn : 3 + ∑ i, ((D.negative i).degree + 2) = D.arity * 2 + (D.positive.degree + 2) := by
      have h9 (c : ReebChord K) :
          (S c).completed.equations = (S c).completed.unknowns + (c.degree + 2) :=
        ((h2 c).exists_isGauge_iff (hS c).isOver (hS c).isFramed).1 (hS c).exists_gauge
      obtain ⟨ε, hε⟩ := nonempty_Ioo.2 hε₁
      have e1 : C₁.index + A.equations = A.unknowns + 4 := h7.index_add
      have e2 : C₁.index + (3 + ∑ i, (S (D.negative i)).completed.equations) =
        D.arity * 2 + ∑ i, (S (D.negative i)).completed.unknowns + 4 := (h8 ε hε).index_add
      have e3 : A.equations = A.unknowns + (D.positive.degree + 2) := h9 _
      have e4 : ∑ _i : Fin D.arity, 2 = D.arity * 2 := by simp
      simp only [h9, Finset.sum_add_distrib] at e2 ⊢
      omega
    obtain ⟨σ', hσ', -⟩ := DiscProblem.existsUnique_hasSign h1 (h2 D.positive)
      (fun i => h2 (D.negative i)) h3 hQ.2.1 hn
    obtain ⟨ε₂, hε₂, h9⟩ := h6 Q σ' hQ.2.1 hσ'
    obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
    have h10 := (h8 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).unique
      (h9 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩)
    rwa [mul_left_cancel h10]
  · obtain ⟨κ, h5, h6⟩ := key hC₁
    exact ⟨κ, h5, h6 Q σ hQ.2.1 (((hasSign_iff_framed h hP).1 hσ).2 Q hQ)⟩

/-- **Discs have the same signs** for all capping operators that correspond to those of the
source. -/
theorem ConeDisc.hasSign_iff_of_corresponds (hl : IsLifted J) (h : HasMorseChords K)
    {S : ∀ c : ReebChord K, SourceCapping (c.cappingEnds J)}
    {C C' : ∀ c : ReebChord K, CappingOperator J c}
    (hC : ∀ c, (S c).Corresponds (C c)) (hC' : ∀ c, (S c).Corresponds (C' c)) (D : ConeDisc K J)
    (σ : ℤˣ) : D.HasSign C σ ↔ D.HasSign C' σ :=
  (D.hasSourceSign_iff hl h hC σ).symm.trans (D.hasSourceSign_iff hl h hC' σ)

end KnotContact

end
