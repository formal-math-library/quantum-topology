/-
Pieces are retracted to a half of a twisted space in them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# Retractions to halves

A piece contains a half.  The half up to a time on its neck stays as it is, and everything else is
moved to the next part of the neck.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsRetraction`

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isRetraction`: it does not matter how far the rest
  is moved out on the neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P : Piece (Fin 2 → ℤˣ) pairTwist}

/-- The piece `P` is mapped to the half `R` in it: the part of the half before the time `a` is
fixed, and the rest goes to the neck between the times `a` and `b`. -/
structure IsRetraction (R : TwistedHalf f A c) (τ : R.toPiece → P) (a b : ℝ) (ρ : P → R.toPiece) :
    Prop where
  contMDiff : ContMDiff (𝓡 4) (𝓡 4) ∞ ρ
  map_smul (g : Fin 2 → ℤˣ) (p : P) : ρ (g • p) = g • ρ p
  apply_eq (x : R.toPiece) : R.neckTime x ≤ a → ρ (τ x) = x
  lt_neckTime (p : P) : p ∉ τ '' {x | R.neckTime x ≤ a} → a < R.neckTime (ρ p)
  neckTime_lt (p : P) : R.neckTime (ρ p) < b

variable {R : TwistedHalf f A c} {τ : R.toPiece → P} {a b : ℝ} {ρ : P → R.toPiece}

/-- The neck after the time `a` is squeezed to the times between `a` and `b`. -/
private theorem exists_squeeze (R : TwistedHalf f A c) (ha : 0 < a) (hab : a < b) :
    ∃ g : R.toPiece → R.toPiece, ContMDiff (𝓡 4) (𝓡 4) ∞ g ∧
      (∀ (k : Fin 2 → ℤˣ) x, g (k • x) = k • g x) ∧ (∀ x, R.neckTime x ≤ a → g x = x) ∧
        (∀ x, a < R.neckTime x → a < R.neckTime (g x)) ∧ ∀ x, R.neckTime (g x) < b := by
  have hR := R.isProductEnd
  have hc := R.isNeckTimeFunction.contMDiff
  let χ (t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))
  let φ (t : ℝ) : ℝ := t + χ t * ((a + b) / 2 - t)
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id))
  have hφa {t : ℝ} (ht : t ≤ a) : φ t = t := by
    have h1 : χ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp only [φ, h1, zero_mul, add_zero]
  have hφb {t : ℝ} (ht : a < t) : φ t ∈ Ioo a b := by
    have h1 := Real.smoothTransition.nonneg ((t - a) / (b - a))
    have h2 := Real.smoothTransition.le_one ((t - a) / (b - a))
    rcases lt_or_ge t b with h3 | h3
    · constructor <;> (show _ < _; simp only [φ, χ]; nlinarith)
    · have h4 : χ t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).2 (by linarith))
      simp only [φ, h4, one_mul, add_sub_cancel]
      exact ⟨by linarith, by linarith⟩
  let g (x : R.toPiece) : R.toPiece :=
    if R.neckTime x ≤ a then x else R.neck (φ (R.neckTime x), (R.neck.symm x).2)
  have hga {x : R.toPiece} (hx : R.neckTime x ≤ a) : g x = x := if_pos hx
  have hgb {x : R.toPiece} (hx : 0 < R.neckTime x) :
      g x = R.neck (φ (R.neckTime x), (R.neck.symm x).2) := by
    rcases le_or_gt (R.neckTime x) a with h1 | h1
    · rw [hga h1, hφa h1, ← hR.fst_symm hx, Prod.mk.eta, R.neck.right_inv (hR.target_eq ▸ hx)]
    · exact if_neg h1.not_ge
  have hgt {x : R.toPiece} (hx : a < R.neckTime x) : R.neckTime (g x) = φ (R.neckTime x) := by
    rw [hgb (ha.trans hx), hR.height _ (ha.trans (hφb hx).1)]
  refine ⟨g, fun x => ?_, fun k x => ?_, fun x => hga, fun x hx => ?_, fun x => ?_⟩
  · rcases lt_or_ge (R.neckTime x) a with h1 | h1
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hc.continuous continuous_const).mem_nhds h1] with y hy
      exact hga (le_of_lt hy)
    · have h2 : 0 < R.neckTime x := ha.trans_le h1
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem
        ((isOpen_lt continuous_const hc.continuous).mem_nhds h2) fun y => hgb)
      have h3 := hR.contMDiffOn_symm.contMDiffAt
        (R.neck.open_target.mem_nhds (hR.target_eq.superset h2))
      refine (hR.contMDiffAt (p := (φ (R.neckTime x), (R.neck.symm x).2)) ?_).comp x
        ((hφ.contMDiff.comp hc).contMDiffAt.prodMk h3.snd)
      rcases h1.eq_or_lt with h4 | h4
      · rw [← h4, hφa le_rfl]
        exact ha
      · exact ha.trans (hφb h4).1
  · have h1 := R.isNeckTimeFunction.smul k x
    rcases le_or_gt (R.neckTime x) a with h2 | h2
    · rw [hga h2, hga (h1.trans_le h2)]
    · have h3 := ha.trans h2
      rw [hgb h3, hgb (h3.trans_eq h1.symm), h1, (hR.symm_smul k h3).1]
      exact hR.smul k _ _ (ha.trans (hφb h2).1)
  · rw [hgt hx]
    exact (hφb hx).1
  · rcases le_or_gt (R.neckTime x) a with h1 | h1
    · rw [hga h1]
      exact h1.trans_lt hab
    · rw [hgt h1]
      exact (hφb h1).2

/-- The rest can be moved back on the neck. -/
theorem exists_isRetraction (ha : 0 < a) (hab : a < b) (hρ : ContMDiff (𝓡 4) (𝓡 4) ∞ ρ)
    (hg : ∀ (g : Fin 2 → ℤˣ) p, ρ (g • p) = g • ρ p)
    (h1 : ∀ x, R.neckTime x ≤ a → ρ (τ x) = x)
    (h2 : ∀ p, p ∉ τ '' {x | R.neckTime x ≤ a} → a < R.neckTime (ρ p)) :
    ∃ ρ', R.IsRetraction τ a b ρ' := by
  obtain ⟨g, hg0, hg1, hg2, hg3, hg4⟩ := exists_squeeze R ha hab
  exact ⟨g ∘ ρ, hg0.comp hρ, fun k p => (congrArg g (hg k p)).trans (hg1 k _),
    fun x hx => (congrArg g (h1 x hx)).trans (hg2 x hx), fun p hp => hg3 _ (h2 p hp),
    fun p => hg4 _⟩

end FurtherProofs.PropertyP.TwistedHalf
