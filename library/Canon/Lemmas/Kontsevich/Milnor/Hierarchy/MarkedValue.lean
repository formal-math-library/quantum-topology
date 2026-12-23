/-
The Kontsevich integral with marks is a marked integral.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigList
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MarkedMove
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MarkedTip
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MarkedValueEnds
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MarkedZero
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MoveCollapse
import Canon.Lemmas.Kontsevich.Milnor.TruncBounded

/-!
# The Kontsevich integral with marks is a marked integral

For a string picture with the properties `StringPicture.IsCutOff`, the Kontsevich integral with
marks `StringPicture.markedValue` has the five properties of `StringPicture.IsMarkedIntegral`:
its values for marks at the top ends of the strings and for one mark at the bottom end of a
string, the freedom to put a mark at a critical point on either of its two edges, the
independence of the heights of the marks when there is no chord, and the hierarchy for the move
of a mark down its edge (`StringPicture.IsCutOff.isMarkedIntegral_markedValue`).

Hence, for the picture of a Morse string link cut off near the ends of its edges and a solution
of its Wirtinger–KZ system, the relation between the Kontsevich integral of the cut-off picture
and the series of the solution at the bottom end of a string holds modulo the diagrams with a
cycle or a component with two legs on the extra strand
(`StringPicture.IsMorseLike.kzRelation_trunc_mem_starPart`).
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m n : ℕ} {N : StringPicture m}

open Classical in
/-- The hierarchy of the Kontsevich integral with marks, for a family of marks: when the mark
`a` moves down its edge `e` from the height `t` to the height `t'`, the integral with `d + 1`
chords changes by `-(2πi)⁻¹` times the integral over the heights `s` between `t'` and `t` of the
sum over the other edges `f` at the height `s` of the sign of `f` times the form of `(e, f)`
times the difference of the integrals with `d` chords, the mark `a` at the height `s` and a new
mark on `f` at the height `s`, just after and just before the mark `a`. -/
theorem IsCutOff.markedFn_succ_sub (hN : N.IsCutOff) {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ) (d : ℕ) (μ : Fin n → Fin N.c × ℝ)
    (a : Fin n) (e : Fin N.c) {t' t : ℝ} (ht' : t' ∈ Icc (N.lo e) (N.hi e))
    (ht : t ∈ Icc (N.lo e) (N.hi e)) (htt : t' ≤ t) :
    N.markedFn ℓ (d + 1) (Function.update μ a (e, t')) -
        N.markedFn ℓ (d + 1) (Function.update μ a (e, t)) =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ s in t'..t, ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f s then
          N.dir f * N.form (e, f) s *
            (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
              N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))))
        else 0 := by
  rw [N.markedFn_succ_sub_eq_sum hN (fun x hx => LinearMap.mem_ker.1 (hℓ hx)) μ a e htt,
    pow_succ', mul_assoc, sum_integral_moveKernel hN ℓ μ a e ht' ht htt
      fun q w' => N.integrable_moveKernel hN ℓ μ a e t' t q w',
    mul_neg, neg_mul]

open Classical in
/-- The hierarchy of the Kontsevich integral with marks, for a list of marks: the move of one
mark down its edge. -/
theorem IsCutOff.markedValue_succ_sub (hN : N.IsCutOff)
    {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ} (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ)
    (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ)) (e : Fin N.c) {t' t : ℝ}
    (ht' : t' ∈ Icc (N.lo e) (N.hi e)) (ht : t ∈ Icc (N.lo e) (N.hi e)) (htt : t' ≤ t) :
    N.markedValue ℓ (d + 1) (μ₁ ++ (e, t') :: μ₂) - N.markedValue ℓ (d + 1) (μ₁ ++ (e, t) :: μ₂) =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ s in t'..t, ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f s then
          N.dir f * N.form (e, f) s * (N.markedValue ℓ d (μ₁ ++ (e, s) :: (f, s) :: μ₂) -
            N.markedValue ℓ d (μ₁ ++ (f, s) :: (e, s) :: μ₂))
        else 0 := by
  have h := hN.markedFn_succ_sub hℓ d (μ₁ ++ (e, t) :: μ₂).get ⟨μ₁.length, by simp⟩ e ht' ht htt
  simp only [N.markedFn_update_get ℓ μ₁ μ₂ (e, t),
    N.markedFn_insertNth_succ_update_get ℓ μ₁ μ₂ (e, t),
    N.markedFn_insertNth_castSucc_update_get ℓ μ₁ μ₂ (e, t)] at h
  exact h

/-- The Kontsevich integral with marks of a string picture with the properties
`StringPicture.IsCutOff` is a marked integral of the picture. -/
theorem IsCutOff.isMarkedIntegral_markedValue (hN : N.IsCutOff) :
    N.IsMarkedIntegral N.markedValue where
  top := fun L _ d _ hμ => N.markedValue_of_isTopMark hN.strand_mono hN.first L d hμ
  bot := fun L _ d _ he => N.markedValue_of_bot hN.strand_mono hN.last L d he
  tip := fun L hL d μ₁ μ₂ _ hq _ _ => hN.markedValue_tip L hL d μ₁ μ₂ hq
  move_zero := fun _ hL μ₁ μ₂ e _ _ t _ t' _ => N.markedValue_zero_height hL μ₁ μ₂ e t t'
  move_succ := fun _ hL d μ₁ μ₂ e _ _ _ ht' _ ht htt =>
    hN.markedValue_succ_sub hL d μ₁ μ₂ e ht' ht htt

variable {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-- The Kontsevich integral with marks of the picture of a Morse string link with different end
points of the strings, cut off at a small distance `η > 0` from the ends of its edges, is a
marked integral of the cut-off picture. -/
theorem IsMorseLike.isMarkedIntegral_trunc (hM : M.IsMorseLike h p) (hp : Function.Injective p)
    {η : ℝ} (hη0 : 0 < η) (hη : ∀ e, 2 * η ≤ M.hi e - M.lo e) :
    (M.trunc η).IsMarkedIntegral (M.trunc η).markedValue :=
  (hM.isCutOff_trunc hp hη0 hη).isMarkedIntegral_markedValue

/-- For the picture of a Morse string link with different end points of the strings, cut off at
a small distance `η > 0` from the ends of its edges, and a solution `Θ` of the Wirtinger–KZ
system of the cut-off picture: for the last edge `e` of a string, the relation `kzRelation`
between the parts of the Kontsevich integral of the cut-off picture and the series of `Θ` at the
bottom end of the string holds modulo the diagrams with a cycle or a connected component with
two legs on `*`. -/
theorem IsMorseLike.kzRelation_trunc_mem_starPart (hM : M.IsMorseLike h p)
    (hp : Function.Injective p) {η : ℝ} (hη0 : 0 < η) (hη : ∀ e, 2 * η ≤ M.hi e - M.lo e)
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} (hΘ : (M.trunc η).IsWirtingerKZ Θ) (d : ℕ)
    {e : Fin M.c} (he : ¬ M.IsTip e) :
    kzRelation (M.strand e) d (M.trunc η).term (Θ e (M.lo e + η)) ∈ starPart ℂ (starKinds m) :=
  IsMarkedIntegral.kzRelation_trunc_mem_starPart hM hη
    (fun e f _ => hM.integrable_form_trunc hp hη0 (e, f))
    (hM.isMarkedIntegral_trunc hp hη0 hη) hΘ d he

end StringPicture

end Milnor

end Kontsevich

end
