/-
Signs of operators with different zero order terms in the normal directions.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.QuarterTurn
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TriangularTerms

/-!
# Signs and the zero order terms in the normal directions

Let an operator on the strip be triangular for a decomposition of the fibre.  In the normal
directions let it be a quarter turn up to terms that are orthogonal for the sum of squares.  Then it
is injective there.  So these terms may be deformed, and the sign of a border does not change.

## Main results

* `SeidelSmith.IsStraightPair.sign_liftBorder_eq`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d n m : ℕ} {e : FibreSplitting d n m} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

/-- **The sign of a border does not change with the zero order terms in the normal directions.** -/
theorem IsStraightPair.sign_liftBorder_eq (h : IsStraightPair (d := m) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) (complexStructurePath (d := m) X))
    (hJ : IsTamedPath Tα Tβ J) (hJ𝒥 : J ∈ 𝒥) (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ x.1 y} {r r' : StripRep m X} (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : r'.map = r.map) (hf : r'.frame = r.frame) (hg : r'.coframe = r.coframe)
    (hA : ∀ p ∈ HeegaardFloer.strip, lead r J p = blockMap e (A p) (Gauge.mulI n))
    (hB : ∀ p ∈ HeegaardFloer.strip,
      r.potential p = blockMap e (B p) (diagI fun _ => -(Real.pi / 2)))
    (hB₁ : ∀ p ∈ HeegaardFloer.strip, ∀ v, r'.potential p (e.inl v) = e.inl (B p v))
    (hB₂ : ∀ p ∈ HeegaardFloer.strip, ∀ w : Fin n → ℂ,
      ∑ i, w i * e.snd (r'.potential p (e.inr w)) i =
        -(Real.pi / 2) * Complex.I * ∑ i, w i ^ 2) {b : StripBorder d}
    (hb : b.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d)) :
    (liftBorder e b).IsFraming (r'.operator J) (stripSections m) (stripTargets m) (stripForms m) ∧
      o.sign φ J r' (liftBorder e b) = o.sign φ J r (liftBorder e b) := by
  have hgen : IsGeneric fun _ : Fin n => -(Real.pi / 2) := fun _ k hk => by
    have h1 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 0 := by
      push_cast
      linear_combination -2 * hk
    rw [mul_eq_zero, or_iff_left Real.pi_ne_zero, Int.cast_eq_zero] at h1
    omega
  have h4 : ∀ (w : Fin n → ℂ) i, diagI (fun _ : Fin n => -(Real.pi / 2)) w i =
      -(Real.pi / 2) * Complex.I * w i := fun w i => by simp [diagI, CR.diagTerm_apply]
  have key : ∀ (τ : ℝ), ∀ p ∈ HeegaardFloer.strip, ∀ w : Fin n → ℂ,
      ∑ i, w i * ((1 - τ) • diagI (fun _ : Fin n => -(Real.pi / 2)) +
        τ • e.snd.comp ((r'.potential p).comp e.inr)) w i =
          -(Real.pi / 2) * Complex.I * ∑ i, w i ^ 2 := fun τ p hp w => by
    have h5 : ∑ i, w i * (-(Real.pi / 2) * Complex.I * w i) =
        -(Real.pi / 2) * Complex.I * ∑ i, w i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h6 : ∀ i, w i * ((1 - τ) • diagI (fun _ : Fin n => -(Real.pi / 2)) +
        τ • e.snd.comp ((r'.potential p).comp e.inr)) w i =
        (1 - τ) • (w i * (-(Real.pi / 2) * Complex.I * w i)) +
          τ • (w i * e.snd (r'.potential p (e.inr w)) i) := fun i => by
      have h7 : ((1 - τ) • diagI (fun _ : Fin n => -(Real.pi / 2)) +
          τ • e.snd.comp ((r'.potential p).comp e.inr)) w i =
            (1 - τ) • diagI (fun _ : Fin n => -(Real.pi / 2)) w i +
              τ • e.snd (r'.potential p (e.inr w)) i := rfl
      rw [h7, h4, mul_add, mul_smul_comm, mul_smul_comm]
    rw [Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, h5, hB₂ p hp w]
    module
  refine h.sign_liftBorder_eq_of_injective hI hJ hJ𝒥 o hr hr' hm hf hg hA hgen hB hB₁
    (fun τ _ ξ hξ h0 => eq_zero_of_quarterTurn (B := fun p =>
      (1 - τ) • diagI (fun _ : Fin n => -(Real.pi / 2)) +
        τ • e.snd.comp ((r'.potential p).comp e.inr)) ?_ (key τ) hξ h0) hb
  exact contDiffOn_const.add ((contDiffOn_const.clm_comp
    (hr'.2.2.2.1.clm_comp contDiffOn_const)).const_smul τ)

end SeidelSmith
