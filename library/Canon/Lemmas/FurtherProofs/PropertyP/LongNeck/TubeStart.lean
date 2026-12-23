/-
Start terms on tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SlicedTerms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes

/-!
# Start terms on tubes

A tube is a half whose slices are two copies of a three-manifold.  If the terms of the connections
on the two copies are `T` and `-T`, then the term of the half is the term `T`, multiplied by a
function of the time which falls from `1` to `-1`.

## Main results

* `FurtherProofs.PropertyP.isTurn_startCut`: the function of the time.
* `FurtherProofs.PropertyP.Perturbation.IsProductTerm.toFun_eq_toFun`: terms with equal values.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.isProductTerm`: the term of a tube.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The function of the time on a tube. -/
theorem isTurn_startCut : IsTurn fun t => startCut (-t - 4) - startCut (t - 4) where
  contDiff := (contDiff_startCut.comp (contDiff_neg.sub contDiff_const)).sub
    (contDiff_startCut.comp (contDiff_id.sub contDiff_const))
  antitone s t h := sub_le_sub (monotone_startCut (by linarith)) (monotone_startCut (by linarith))
  eq_one {t} ht := by
    rw [startCut_eq_one (t := -t - 4) (by linarith), startCut_eq_zero (by linarith), sub_zero]
  eq_zero {t} ht := by
    have := abs_le.1 ht
    rw [startCut_eq_zero (t := -t - 4) (by linarith), startCut_eq_zero (by linarith), sub_zero]
  eq_neg_one {t} ht := by
    rw [startCut_eq_zero (t := -t - 4) (by linarith), startCut_eq_one (by linarith), zero_sub]

/-- **Terms of the slices with the same values** give perturbations with the same values. -/
theorem Perturbation.IsProductTerm.toFun_eq_toFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] {G : Type*} [Group G] [MulAction G M]
    [MulAction G N] {q : G → ℍ[ℝ]} {e : Fin 4 → (x : M) → TangentSpace I x}
    {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ} {τ : M → ℝ}
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
    {P Q : Perturbation (I := I) e q} {S T : SliceTerm hf q} {ρ σ : ℝ → ℝ}
    (hP : P.IsProductTerm S R j ρ) (hQ : Q.IsProductTerm T R j σ)
    (h : IsProductPart G f e univ τ R j)
    (hST : ∀ t D i y, ρ t • S.toFun D i y = σ t • T.toFun D i y) {D : Fin 4 → M → ℍ[ℝ]}
    (hD : IsConnection I q D) : P.toFun D = Q.toFun D := by
  funext k x
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y)
    (w := fun k => P.toFun D k x - Q.toFun D k x) fun i => ?_) k)
  have h1 := hP.toFun_eq (τ x) i y hD
  have h2 := hQ.toFun_eq (τ x) i y hD
  rw [hy] at h1 h2
  simp only [smul_sub, Finset.sum_sub_distrib, h1, h2, hST, sub_self]

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece}

namespace TwistedHalf.IsTube

variable (h : R.IsTube f A c φ τ j)
include h

/-- The points of the two ends. -/
private theorem neck_later {t : ℝ} (ht : 0 < t) (s : ℤˣ) (y : M) :
    (R.later 0).neck (t, φ s y) = j (-((s : ℤ) : ℝ) * (t + 4), y) := by
  rw [later_neck, h.neck_eq s _ y (by rw [NNReal.coe_zero]; linarith), NNReal.coe_zero]
  congr 3
  ring

variable (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
include hB

/-- A form which is given on the two ends. -/
private theorem sum_selfDualTurn_eq {W : Fin 3 → R.toPiece → ℍ[ℝ]} {Z : ℝ → Fin 3 → M → ℍ[ℝ]}
    {U : ℝ → Fin 3 → N → ℍ[ℝ]}
    (h0 : ∀ k x, (R.later 0).neckTime x ≤ 0 → W k x = 0) (h1 : ∀ t i y, 0 < t →
      ∑ k, selfDualTurn (B y) i k • W k ((R.later 0).neck (t, y)) = startCut t • U t i y)
    (h2 : ∀ t (s : ℤˣ) i y, 0 < t →
      U t i (φ s y) = ((s : ℤ) : ℝ) • Z (-((s : ℤ) : ℝ) * (t + 4)) i y)
    (t : ℝ) (i : Fin 3) (y : M) : ∑ k, selfDualTurn (A y) i k • W k (j (t, y)) =
      (startCut (-t - 4) - startCut (t - 4)) • Z t i y := by
  have h3 : ∀ (s : ℤˣ), selfDualTurn (B (φ s y)) = selfDualTurn (A y) := fun s => by
    rw [hB]
    ext i k
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [selfDualTurn, minor]
  have h4 : ∀ (s : ℤˣ), 4 < -((s : ℤ) : ℝ) * t → ∑ k, selfDualTurn (A y) i k • W k (j (t, y)) =
      (startCut (-((s : ℤ) : ℝ) * t - 4) * ((s : ℤ) : ℝ)) • Z t i y := fun s hs => by
    have h4 : -((s : ℤ) : ℝ) * (-((s : ℤ) : ℝ) * t - 4 + 4) = t := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    have h5 := h1 (-((s : ℤ) : ℝ) * t - 4) i (φ s y) (by linarith)
    rwa [h3, h.neck_later (by linarith), h4, h2 _ s i y (by linarith), h4, smul_smul] at h5
  rcases lt_or_ge 4 |t| with ht | ht
  · rcases lt_abs.1 ht with ht | ht
    · rw [h4 (-1) (by simpa using ht), startCut_eq_zero (t := -t - 4) (by linarith)]
      simp
    · rw [h4 1 (by simpa using ht), startCut_eq_zero (t := t - 4) (by linarith)]
      simp
  · have h5 := abs_le.1 ht
    have h6 : (R.later 0).neckTime (j (t, y)) ≤ 0 := by
      show lateTime (R.neckTime (j (t, y)) - (0 : ℝ≥0)) ≤ 0
      rw [h.neckTime_eq, h.isProductPart.height (t, y) (mem_univ _), NNReal.coe_zero, sub_zero]
      refine not_lt.1 fun h6 => ?_
      have h7 := lateTime_pos_iff.1 h6
      rw [lineEndTime_eq (lineEndTime_pos_iff.1 (two_pos.trans h7)).le] at h7
      linarith
    rw [startCut_eq_zero (by linarith), startCut_eq_zero (by linarith), sub_zero, zero_smul]
    exact Finset.sum_eq_zero fun k _ => by rw [h0 k _ h6, smul_zero]

/-- The forms on the slices of the two ends. -/
private theorem sliceForm_later (D : Fin 4 → R.toPiece → ℍ[ℝ]) {t : ℝ} (ht : 0 < t) (s : ℤˣ) :
    (fun i y => -((s : ℤ) : ℝ) • sliceForm B (R.later 0).neck D t i (φ s y)) =
      sliceForm A j D (-((s : ℤ) : ℝ) * (t + 4)) := by
  funext i y
  have h1 : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self s
  simp only [sliceForm, productForm, h.neck_later ht, hB, Matrix.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum, neg_smul, smul_neg, neg_neg]
  simp only [smul_smul, ← mul_assoc, h1, one_mul]

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hg : IsLocalFrameOn J E' ∞ g univ}
  {S : SliceTerm hg pairTwist} {T : SliceTerm hf pairTwist} {V : Set N}
  {P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} (hP : (R.later 0).IsStartTerm S V P)
include hP

/-- **The term of a tube** is a term of the slices, multiplied by a function of the time. -/
theorem isProductTerm (hS : ∀ D (s : ℤˣ) i y, S.toFun D i (φ s y) =
      ((s : ℤ) : ℝ) • T.toFun (fun i y => -((s : ℤ) : ℝ) • D i (φ s y)) i y)
    (hS' : ∀ D d (s : ℤˣ) i y, S.deriv D d i (φ s y) = ((s : ℤ) : ℝ) • T.deriv
      (fun i y => -((s : ℤ) : ℝ) • D i (φ s y)) (fun i y => -((s : ℤ) : ℝ) • d i (φ s y)) i y) :
    P.IsProductTerm T A j fun t => startCut (-t - 4) - startCut (t - 4) := by
  refine ⟨fun {D} t i y hD => h.sum_selfDualTurn_eq hB (W := P.toFun D)
    (Z := fun t => T.toFun (sliceForm A j D t))
    (U := fun t => S.toFun (sliceForm B (R.later 0).neck D t)) (fun k x hx => ?_)
    (fun t i y ht => ?_) (fun t s i y ht => ?_) t i y, fun {D d} t i y hD hd =>
      h.sum_selfDualTurn_eq hB (W := P.deriv D d)
        (Z := fun t => T.deriv (sliceForm A j D t) (sliceForm A j d t)) (U := fun t =>
          S.deriv (sliceForm B (R.later 0).neck D t) (sliceForm B (R.later 0).neck d t))
        (fun k x hx => ?_) (fun t i y ht => ?_) (fun t s i y ht => ?_) t i y⟩
  · refine P.eq_zero k fun h0 => ?_
    rw [hP.support_eq] at h0
    exact h0 fun h1 => absurd hx (by linarith)
  · exact hP.isEndTerm.toFun_eq i y hD ht
  · rw [hS, h.sliceForm_later hB D ht]
  · exact Perturbation.deriv_eq_zero_of_majorant hD hd (hP.majorant_eq_zero _ x hx) k
  · exact hP.isEndTerm.deriv_eq i y hD hd ht
  · rw [hS', h.sliceForm_later hB D ht, h.sliceForm_later hB d ht]

end TwistedHalf.IsTube

end FurtherProofs.PropertyP
