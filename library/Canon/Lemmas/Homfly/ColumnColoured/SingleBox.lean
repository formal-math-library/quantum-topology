/-
The invariant coloured by single boxes is the HOMFLY polynomial.
-/
import Canon.Lemmas.Braid.WeightedExponent
import Canon.Lemmas.Checks.Homfly.GeneralLinearValue
import Canon.Lemmas.Homfly.ClosureInvariant
import Canon.Lemmas.Homfly.ColumnColoured.Assembly
import Canon.Lemmas.ReshetikhinTuraev.FramedClosure
import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Lemmas.Young.LowerCovers

/-!
# The coloured invariant of single boxes

The HOMFLY-PT invariant of a link with the single box on every component is the HOMFLY polynomial
of the link, times the value of the unknot and a power of `a` that the linking numbers give.

## Main results

* `Homfly.IsColouredHomfly.apply_of_card_eq_one`
-/

noncomputable section

namespace Homfly

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Braid YoungDiagram
open scoped Manifold

variable {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {W : (Fin k → YoungDiagram) → AQField}

/-- Coloured by single boxes, a framed closure has the invariant of its braid. -/
theorem IsColouredHomfly.skeinTrace_eq {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {e : Fin k → ReshetikhinTuraev.Component w} (hW : IsColouredHomfly L W)
    (hfc : IsFramedClosure w ⟨L.toSphere, 0⟩ e) :
    skeinTrace 1 AQField.a⁻¹ AQField.q m
        (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk m (FreeGroup.mk w))) =
      W fun _ => (Std.column 1).shape := by
  have hM : ∑ _a : Fin m, 1 = m := by simp
  have h := ColumnColoured.sum_skeinTrace_cable_antisymmetrised (lab := hfc.label) hfc
    (fun x => hfc.equiv.apply_symm_apply _) hW (fun _ => 1) (fun _ => rfl) hM
  have hx : (Finset.univ.filter fun x : Equiv.Perm (Fin m) => ∀ y,
      ((cableSlot (fun _ => 1) hM (Equiv.refl _)).symm (x y)).1 =
        ((cableSlot (fun _ => 1) hM (Equiv.refl _)).symm y).1) = {1} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun x hx => Equiv.ext fun y => ?_⟩
    refine (cableSlot (fun _ => 1) hM (Equiv.refl _)).symm.injective
      (Sigma.ext ((Finset.mem_filter.1 hx).2 y) ?_)
    exact (Subsingleton.helim (by rfl) _ _)
  have hc : ColumnColoured.columnFactor AQField.q 1 = (1 : AQField) := by
    simp [ColumnColoured.columnFactor]
  rw [hx, Finset.sum_singleton, SymColour.positivePermBraid_one', mul_one,
    Soergel.Singular.cableBraid_unit] at h
  simpa [hc] using h

/-- **Coloured by single boxes, the invariant of a link is its HOMFLY polynomial**, times the value
`(a - a⁻¹) / (q - q⁻¹)` of the circle and the power of `a` that the linking numbers give. -/
theorem IsColouredHomfly.apply_of_card_eq_one
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ}
    {W : (Fin k.succ → YoungDiagram) → AQField} (hW : IsColouredHomfly L W)
    {A : Fin k.succ → YoungDiagram} (hA : ∀ c, (A c).card = 1)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      AQField}
    (hP : IsHomflyPolynomial AQField.a ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) P) :
    W A = (AQField.a : AQField) ^ linkingCorrection L A *
      (((AQField.a : AQField) - (AQField.a : AQField)⁻¹) /
        ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) * P k L.toSphere) := by
  obtain rfl : A = fun _ => (Std.column 1).shape :=
    funext fun c => eq_of_card_eq_one (hA c) (Std.card_shape _)
  obtain ⟨m, w, e, hfc⟩ := Knot.IntFramedLink.exists_isFramedClosure ⟨L.toSphere, 0⟩
  obtain ⟨f, L₀, hcb, hL₀, -⟩ := id hfc
  have hcl : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L :=
    ⟨w, L₀, rfl, ⟨f, hcb⟩, (Knot.Link.isotopic_of_isotopic_toSphere hL₀).symm⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => (Fin.cast h (f 0)).elim0
  have hz : (AQField.q : AQField) - (AQField.q : AQField)⁻¹ ≠ 0 :=
    Units.val_inv_eq_inv_val AQField.q ▸
      SymColour.sub_inv_ne_zero_of_transcendental SymColour.transcendental_q
  have : Invertible (1 : AQField) := invertibleOne
  obtain ⟨tr, htr⟩ := exists_isOcneanuTrace ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) 1
    (((AQField.q : AQField) - (AQField.q : AQField)⁻¹) /
      (1 - ((AQField.a⁻¹ : AQFieldˣ) : AQField) ^ 2))
  have h1 := hW.skeinTrace_eq hfc
  rw [skeinTrace_ofBraid 1 AQField.a⁻¹ AQField.q htr] at h1
  have h2 := (show IsHomflyPolynomial (AQField.a⁻¹)⁻¹ _ P by rwa [inv_inv]).apply_closure hz
    (div_mul_cancel₀ _ (sub_ne_zero.2 SymColour.inv_a_sq_ne_one.symm)) htr hm hcl
  have h3 := weightedExponent_one_eq_exponentSum (fun _ _ => 1 * 1) (fun _ _ => one_mul 1) w
    hfc.label
  rw [QuantumInvariant.weightedExponent_mul_eq_sum_linkingMatrix hfc (lab := hfc.label)
    (fun x => hfc.equiv.apply_symm_apply _) fun _ => 1] at h3
  have h4 := sum_linkingMatrix_mul (L := L) 0 fun _ => (Std.column 1).shape
  rw [show (Std.column 1).shape.card = 1 from hA 0] at h4
  have hE : linkingCorrection L (fun _ => (Std.column 1).shape) = Multiplicative.toAdd
      (BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk w))) := by
    rw [← h3]
    simpa using h4.symm
  have ha := zpow_ne_zero (linkingCorrection L fun _ => (Std.column 1).shape) AQField.a.ne_zero
  rw [← h1, h2, ← hE, circleValue, Units.val_one, one_zpow, Units.val_inv_eq_inv_val, inv_inv,
    inv_zpow, ← mul_pow_sub_one (Nat.one_le_iff_ne_zero.1 hm)]
  field_simp

end Homfly

end
