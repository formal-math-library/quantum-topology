/-
The normalisation at the maxima keeps group-like series of diagrams on strands.
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.Jacobi.SplitSumUnion
import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.Wheels.Unknot

/-!
# Group-like series of diagrams on strands and connected sums

Splitting a connected sum in two gives the connected sums of the parts.  So the action of a series
of chord diagrams on a circle whose coproduct is its square, on one strand, keeps the series of
diagrams on strands that splitting takes to their square.  The factors by which the Kontsevich
integral is corrected at the maxima of the height are such series.

## Main results

* `FurtherTheory.StringLinkIntegral.splitMap_connSum`: splitting a connected sum.
* `FurtherTheory.StringLinkIntegral.stringLinkIntegral_mem_groupLikeSeries`: the integral is
  group-like if it is before the correction.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Finset GradedCompletion Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.Strands
open Kontsevich Kontsevich.stringLinkIntegral

/-- **Splitting a connected sum** gives the connected sums of the parts. -/
theorem splitMap_connSum {S : Type} [DecidableEq S] {κ : S → SiteKind}
    (hno : ∀ s, κ s ≠ SiteKind.circledAsterisk) (i : S)
    (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle) (a : ClosedSpace ℂ)
    (y : TangleSpace ℂ κ) :
    splitMap hno (TensorProduct.mk ℂ _ _) (connSum ℂ κ i hi a y) =
      TensorProduct.map₂ (connSum ℂ κ i hi) (connSum ℂ κ i hi)
        (splitMap circle_ne_circledAsterisk (TensorProduct.mk ℂ _ _) a)
        (splitMap hno (TensorProduct.mk ℂ _ _) y) := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      rw [connSum_of_of, splitMap_of, splitMap_of, splitMap_of, splitSum_unionAt]
      simp only [splitSum, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he, TensorProduct.mk_apply,
            TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.map₂_apply_tmul,
            TensorProduct.map_tmul, connSum_of_of, connSum_of_of]
        · rw [dif_neg fun h => he h.2, dif_neg he, map_zero]
      · rw [dif_neg fun h => hc h.1, dif_neg hc, map_zero, LinearMap.zero_apply]
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

variable {m : ℕ}

/-- A series of diagrams on strands that splitting takes to its square keeps this property under
the action of a series of chord diagrams whose coproduct is its square. -/
theorem splitTensor_joinAt (i : Fin m) {x : ChordDiagram.Space.Completed ℂ 1}
    (hx : ChordDiagram.Space.Completed.IsComulSquare x) {y : ℕ → StrandSpace ℂ (Fin m)}
    (hy : ∀ d, splitTensor ℂ (Fin m) (y d) = ∑ p ∈ antidiagonal d, y p.1 ⊗ₜ y p.2) (d : ℕ) :
    splitTensor ℂ (Fin m) (joinAt i x y d) =
      ∑ p ∈ antidiagonal d, joinAt i x y p.1 ⊗ₜ joinAt i x y p.2 := by
  have hsplit : ∀ e, splitMap circle_ne_circledAsterisk (TensorProduct.mk ℂ _ _)
      (ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1)) = ∑ p ∈ antidiagonal e,
      ofChordSpace ℂ (x p.1 : ChordDiagram.Space ℂ 1) ⊗ₜ
        ofChordSpace ℂ (x p.2 : ChordDiagram.Space ℂ 1) := fun e => by
    rw [splitMap_ofChordSpace, hx e, map_sum, map_sum]
    simp
  have hy' : ∀ d, splitMap (fun _ e => by cases e) (TensorProduct.mk ℂ _ _) (y d) =
      ∑ p ∈ antidiagonal d, y p.1 ⊗ₜ y p.2 := hy
  simp only [joinAt, splitTensor, map_sum, splitMap_connSum, hsplit, hy', LinearMap.sum_apply,
    TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => ⟨(s.2.2.1 + s.2.1.1, s.2.2.2 + s.2.1.2),
      ⟨(s.2.2.2, s.2.1.2), (s.2.2.1, s.2.1.1)⟩⟩)
    (fun t => ⟨(t.2.2.1 + t.2.1.1, t.2.2.2 + t.2.1.2),
      ⟨(t.2.2.2, t.2.1.2), (t.2.2.1, t.2.1.1)⟩⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, hbc, hde⟩ := h
    subst hbc hde
    rfl
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, hbc, hde⟩ := h
    subst hbc hde
    rfl

/-- A series of diagrams on strands is group-like when splitting takes each term to the sum of the
products of the terms whose degrees add up to its degree. -/
theorem mem_groupLikeSeries_of_split {S : Type}
    {G : GradedCompletion (degreePart ℂ (fun _ : S => SiteKind.interval))}
    (h : ∀ d, splitTensor ℂ S (component _ d G) =
      ∑ p ∈ antidiagonal d, component _ p.1 G ⊗ₜ component _ p.2 G) :
    G ∈ groupLikeSeries ℂ S := by
  refine PowerSeries.ext fun d => ?_
  rw [squareSeries, PowerSeries.coeff_mul]
  simp only [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  refine (h d).trans (Finset.sum_congr rfl fun p _ => ?_)
  simp

open ChordDiagram.Space.Completed in
/-- The series `exp (w Θ / 2)`, by which a framing number enters the integral, has coproduct equal
to its square. -/
theorem isComulSquare_expTheta (w : ℤ) :
    IsComulSquare (framedIntegral.expTheta ((w : ℂ) / 2)) := by
  have hG := isComulSquare_finalFramedIntegral Invariance.isMorse_hump
  have h0 := finalFramedIntegral_apply_zero hump 0
  have h : Ring.inverse (finalFramedIntegral hump 0) * finalFramedIntegral hump (fun _ => w) =
      framedIntegral.expTheta ((w : ℂ) / 2) := by
    have e : finalFramedIntegral hump (fun _ => w) =
        finalFramedIntegral hump 0 * framedIntegral.expTheta ((w : ℂ) / 2) := by
      rw [finalFramedIntegral_eq_toFramed_mul, finalFramedIntegral_eq_toFramed_mul, Pi.zero_apply,
        Int.cast_zero, zero_div, framedIntegral.expTheta_zero, mul_one]
    rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_of_apply_zero _ h0), one_mul]
  rw [← h, mul_eq_connectedSum]
  exact ((hG 0).ringInverse h0).connectedSum (hG _) 0

open ChordDiagram.Space.Completed in
/-- The series by which the integral is corrected at a maximum of the height has coproduct equal to
its square. -/
theorem isComulSquare_inverse_hump :
    IsComulSquare (Ring.inverse (framedIntegral.toFramed (integral hump))) := by
  have h := isComulSquare_finalFramedIntegral Invariance.isMorse_hump 0
  rwa [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
    Invariance.unknot_isotopic_hump.symm] at h

/-- **The integral is group-like if it is before the correction**, for every framing. -/
theorem stringLinkIntegral_mem_groupLikeSeries {T : TangleB m 0}
    (hT : ∀ d, splitTensor ℂ (Fin m) (unframedTerm T d) =
      ∑ p ∈ antidiagonal d, unframedTerm T p.1 ⊗ₜ unframedTerm T p.2) (w : Fin m → ℤ) :
    stringLinkIntegral T w ∈ groupLikeSeries ℂ (Fin m) := by
  have h : ∀ (x : Fin m → ChordDiagram.Space.Completed ℂ 1)
      (_ : ∀ i, ChordDiagram.Space.Completed.IsComulSquare (x i)) (y : ℕ → StrandSpace ℂ (Fin m))
      (_ : ∀ d, splitTensor ℂ (Fin m) (y d) = ∑ p ∈ antidiagonal d, y p.1 ⊗ₜ y p.2)
      (l : List (Fin m)) (d : ℕ), splitTensor ℂ (Fin m)
        (l.foldr (fun i y => joinAt i (x i) y) y d) = ∑ p ∈ antidiagonal d,
          l.foldr (fun i y => joinAt i (x i) y) y p.1 ⊗ₜ
            l.foldr (fun i y => joinAt i (x i) y) y p.2 := fun x hx y hy l => by
    induction l with
    | nil => exact hy
    | cons i l ih => exact splitTensor_joinAt i (hx i) ih
  refine mem_groupLikeSeries_of_split fun d => ?_
  simp only [component_apply, stringLinkIntegral, PowerSeries.coeff_mk]
  exact h _ (fun i => isComulSquare_inverse_hump.pow _) _
    (h (fun i => framedIntegral.expTheta ((w i : ℂ) / 2)) (fun i => isComulSquare_expTheta (w i)) _
      hT (List.finRange m)) (List.finRange m) d

end FurtherTheory.StringLinkIntegral

end
