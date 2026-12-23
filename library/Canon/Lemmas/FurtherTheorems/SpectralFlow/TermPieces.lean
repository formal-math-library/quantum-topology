/-
The pieces of the averaged evolution of one term and their bound.
-/
import Canon.Lemmas.LatticeDynamics.LocalPiece
import Canon.Lemmas.FurtherTheorems.SpectralFlow.Thickening

/-!
# Pieces of the averaged evolution of a term

Let a finite-volume Hamiltonian have a Lieb–Robinson bound between a set `Y` and the sites farther
than `n` from it that is exponential in `n`. Then the evolution of an observable of `Y`, averaged in
time against a weight `W`, is the sum over `n` of pieces on the thickenings of `Y`, small where the
tail of `W` beyond a time proportional to `n` is small.

* `FurtherTheorems.SpectralFlow.termPiece`: the pieces.
* `FurtherTheorems.SpectralFlow.norm_termPiece_le`: their bound, independent of the volume.
-/

open Finset MeasureTheory Real LatticeDynamics

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V) {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P)

/-- The piece of radius `n` of the evolution of `a` under `H`, averaged against `W`, for an
observable `a` of the set `Y` in the volume `Λ`. -/
noncomputable def termPiece (W : ℝ → ℝ) (Λ : Finset V) (H : A) (Y : Finset V) (a : A) (n : ℕ) : A :=
  hP.localPiece Λ (thicken G Y) (smearedEvolution W H a) n

variable {hP} {W : ℝ → ℝ} {Λ : Finset V} {H : A} {Y : Finset V} {a : A}

/-- The pieces of a self-adjoint observable are self-adjoint. -/
theorem isSelfAdjoint_termPiece (hH : IsSelfAdjoint H) (ha : IsSelfAdjoint a) (n : ℕ) :
    IsSelfAdjoint (termPiece G hP W Λ H Y a n) :=
  hP.isSelfAdjoint_localPiece (isSelfAdjoint_smearedEvolution W hH ha) n

/-- The pieces sum to the averaged evolution once the thickening covers the volume. -/
theorem sum_termPiece {N : ℕ} (hN : Λ ⊆ thicken G Y N) :
    ∑ n ∈ range (N + 1), termPiece G hP W Λ H Y a n = smearedEvolution W H a :=
  hP.sum_localPiece_eq_self hN

/-- The tail of the weight beyond `r n` and an exponential: the decay of the pieces. -/
noncomputable def tailBound (W : ℝ → ℝ) (r κ : ℝ) (n : ℕ) : ℝ :=
  (∫ t in {t | r * n < |t|}, |W t|) + exp (-(κ / 2 * n))

/-- The decay of the pieces is nonnegative. -/
theorem tailBound_nonneg (W : ℝ → ℝ) (r κ : ℝ) (n : ℕ) : 0 ≤ tailBound W r κ n :=
  add_nonneg (integral_nonneg fun _ => abs_nonneg _) (exp_pos _).le

/-- The decay of the pieces decreases with the radius. -/
theorem tailBound_antitone (hW : Integrable W) {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) :
    Antitone (tailBound W r κ) := fun m n hmn => by
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  refine add_le_add (setIntegral_mono_set hW.abs.integrableOn (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun t (ht : _ < |t|) => lt_of_le_of_lt ?_ ht)) (exp_le_exp.2 ?_)
  · exact mul_le_mul_of_nonneg_left hmn' hr
  · exact neg_le_neg (mul_le_mul_of_nonneg_left hmn' (div_nonneg hκ two_pos.le))

/-- The factor of the bound of the piece of radius `n`: the integral of `|W|` for `n = 0`, and
otherwise a multiple of the tail of `W` and of an exponential. -/
noncomputable def pieceDecay (W : ℝ → ℝ) (r κ c : ℝ) : ℕ → ℝ
  | 0 => ∫ t, |W t|
  | n + 1 => (4 + 2 * c * ∫ t, |W t|) * tailBound W r κ n

/-- The factor of the bound is nonnegative. -/
theorem pieceDecay_nonneg (W : ℝ → ℝ) (r κ : ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ pieceDecay W r κ c n := by
  have hL : 0 ≤ ∫ t, |W t| := integral_nonneg fun _ => abs_nonneg _
  cases n with
  | zero => exact hL
  | succ n => exact mul_nonneg (by positivity) (tailBound_nonneg W r κ n)

/-- **The bound of the pieces.** If the evolution of `a` obeys a Lieb–Robinson bound of velocity
`v / κ` outside the thickenings, the pieces decay with the tail of `W` beyond `κ n / (2 v)`. -/
theorem norm_termPiece_le (hW : Integrable W) (hH : IsSelfAdjoint H) {c v κ : ℝ} (hc : 0 ≤ c)
    (hv : 0 < v) (hκ : 0 ≤ κ) (h : ∀ (n : ℕ), ∀ u ∈ unitary A, u ∈ P (Λ \ thicken G Y n) → ∀ t,
      ‖heisenberg H t a * u - u * heisenberg H t a‖ ≤
        c * (Y.card * ‖a‖) * exp (v * |t| - κ * n)) (n : ℕ) :
    ‖termPiece G hP W Λ H Y a n‖ ≤
      max 1 (Y.card : ℝ) * ‖a‖ * pieceDecay W (κ / (2 * v)) κ c n := by
  set L := ∫ t, |W t| with hL
  have hL0 : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hm : (1 : ℝ) ≤ max 1 (Y.card : ℝ) := le_max_left _ _
  have hYm : (Y.card : ℝ) ≤ max 1 (Y.card : ℝ) := le_max_right _ _
  cases n with
  | zero =>
    refine (hP.norm_localPiece_zero_le.trans (norm_smearedEvolution_le hW hH a)).trans ?_
    rw [pieceDecay, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg a) hm) hL0
  | succ n =>
    set φ : ℕ → ℝ := fun m =>
      (2 * ‖a‖ + c * (Y.card * ‖a‖) * L) * tailBound W (κ / (2 * v)) κ m with hφ
    have hcomm : ∀ m, ∀ u ∈ unitary A, u ∈ P (Λ \ thicken G Y m) →
        ‖smearedEvolution W H a * u - u * smearedEvolution W H a‖ ≤ φ m := by
      intro m u hu huP
      have h1 : ∀ t, ‖heisenberg H t a * u - u * heisenberg H t a‖ ≤
          c * (Y.card * ‖a‖) * exp (-(κ * m)) * exp (v * |t|) := fun t => by
        refine (h m u hu huP t).trans_eq ?_
        rw [sub_eq_add_neg, exp_add]
        ring
      refine (norm_commutator_smearedEvolution_le hW hH (by positivity) hv.le
        (norm_le_one_of_mem_unitary hu) h1 (κ / (2 * v) * m)).trans ?_
      have h2 : exp (-(κ * m)) * exp (v * (κ / (2 * v) * m)) = exp (-(κ / 2 * m)) := by
        rw [← exp_add]
        congr 1
        field_simp
        ring
      have ht : 0 ≤ ∫ t in {t | κ / (2 * v) * m < |t|}, |W t| :=
        integral_nonneg fun _ => abs_nonneg _
      rw [mul_assoc _ (exp (-(κ * m))), h2, ← hL]
      simp only [hφ, tailBound, add_mul, mul_add]
      have h3 : 0 ≤ 2 * ‖a‖ * exp (-(κ / 2 * m)) := by positivity
      have h4 : 0 ≤ c * (Y.card * ‖a‖) * L * ∫ t in {t | κ / (2 * v) * m < |t|}, |W t| := by
        positivity
      linarith
    have hanti : φ (n + 1) ≤ φ n := mul_le_mul_of_nonneg_left
      (tailBound_antitone hW (by positivity) hκ n.le_succ) (by positivity)
    refine (hP.norm_localPiece_succ_le fun m _ _ => hcomm m).trans ?_
    refine (add_le_add_right hanti (φ n)).trans ?_
    have hcoef : 2 * (2 * ‖a‖ + c * (Y.card * ‖a‖) * L) ≤
        max 1 (Y.card : ℝ) * ‖a‖ * (4 + 2 * c * L) := by
      have h5 := mul_le_mul_of_nonneg_right hm (norm_nonneg a)
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYm (norm_nonneg a))
        (mul_nonneg hc hL0)
      linarith
    calc φ n + φ n = 2 * (2 * ‖a‖ + c * (Y.card * ‖a‖) * L) * tailBound W (κ / (2 * v)) κ n := by
          simp only [hφ]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcoef (tailBound_nonneg _ _ _ n)).trans_eq
          (by rw [pieceDecay, mul_assoc, mul_assoc, mul_assoc])

end FurtherTheorems.SpectralFlow
