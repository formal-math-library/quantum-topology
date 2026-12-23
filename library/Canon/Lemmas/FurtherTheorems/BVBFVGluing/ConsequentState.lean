/-
The state of a consequent gauge fixing is an average of the state of joined forms.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConsequentFamily
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.JoinedImage
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.OffSeam

/-!
# The state of a consequent gauge fixing

The forms of a consequent gauge fixing are combinations of the joined forms off the seam, and its
propagator is the joined one with the products of the redshirts removed.  So its state is the
average of the state of the joined forms over the lines of the redshirts.

## Main definitions

* `FurtherTheorems.BVBFVGluing.crossSum`: a sum of products of forms.
* `FurtherTheorems.BVBFVGluing.redshirtShift`: the products of the redshirts.

## Main results

* `FurtherTheorems.BVBFVGluing.isSeriesExpectation_consequentState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module Set BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section CrossSum

variable {n : ℕ} {P : PolarisedManifold n} {κ : Type} [Fintype κ] {p q : κ → ℕ}

/-- The sum of the products of degree `n` of forms, with coefficients. -/
def crossSum (c : κ → ℝ) (A : ∀ j, Form P (p j)) (B : ∀ j, Form P (q j)) : P.PairForm n :=
  ∑ j, if h : p j + q j = n then c j • castForm h (externalWedge (A j) (B j)) else 0

/-- Its values. -/
theorem crossSum_apply (c : κ → ℝ) (A : ∀ j, Form P (p j)) (B : ∀ j, Form P (q j))
    (x : P.M × P.M) (w : Fin n → PointVector n × PointVector n) :
    crossSum c A B x w = ∑ j, c j * crossValue (A j x.1) (B j x.2) w := by
  refine (map_sum (pairEval x w) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  split
  next h => exact congrArg (c j * ·) (crossValue_eq_externalWedge h (A j) (B j) x w).symm
  next h => exact (mul_eq_zero_of_right _ (dif_neg (by simpa [degreeSum] using h))).symm

end CrossSum

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {g : GaugeFixing P} {c₁ : ResidualBases g₁}
  {c₂ : ResidualBases g₂} (c : ResidualBases g) (k : ConsequentGaugeFixing G g₁ g₂)
  (chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
  (chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- The products of the redshirts, which the propagator loses. -/
def redshirtShift : P.PairForm n :=
  crossSum (fun j => -(-1 : ℝ) ^ (n * (k.deg j + 1)))
    (fun j => (∑ r, pairCoordinateA c₁ c₂ (k.redshirtA j) 0 r • degreeCast (k.deg j) (chi r) :
      Form P (k.deg j)))
    fun j => (∑ r, pairCoordinateB c₁ c₂ 0 (k.redshirtB j) r •
      degreeCast (n - k.deg j) (chiDual r) : Form P (n - k.deg j))

/-- A sum over pairs of neighbouring degrees. -/
theorem sum_joinedPair (F : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res →
    c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ)
    (hF : ∀ r s, joinedDegree c₁ c₂ s ≠ joinedDegree c₁ c₂ r + 1 → F r s = 0) :
    ∑ s : JoinedPair c₁ c₂, F s.1.1 s.1.2 = ∑ r, ∑ s, F r s := by
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_subtype (Finset.univ.filter fun s : (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) ×
    (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) => joinedDegree c₁ c₂ s.2 = joinedDegree c₁ c₂ s.1 + 1)
      (fun s => by simp) fun s => F s.1 s.2).symm.trans ?_
  exact Finset.sum_filter_of_ne fun s _ h => by_contra fun e => h (hF _ _ e)

/-- The signs of the products of the redshirts. -/
theorem pairingSign_mul_signs (n d : ℕ) :
    QuantisationTheory.BVBFV.pairingSign n (d + 1) * (-1) ^ (n + d + 1) * (-1) ^ (d + 1) =
      -(-1 : ℝ) ^ (n * (d + 1)) := by
  rw [neg_eq_neg_one_mul ((-1 : ℝ) ^ _), ← pow_succ', QuantisationTheory.BVBFV.pairingSign,
    koszulSign]
  simp only [← Int.cast_negOnePow_natCast, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  refine ⟨-((n : ℤ) * d) + d + 1, ?_⟩
  push_cast
  ring

/-- **The products of the redshirts** as a sum over pairs of coordinates. -/
theorem redshirtShift_apply (x : P.M × P.M) (w : Fin n → PointVector n × PointVector n) :
    redshirtShift k chi chiDual x w = ∑ s : JoinedPair c₁ c₂,
      pairedKernel n k.deg (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) s.1.1 s.1.2 *
        (-1) ^ (joinedDegree c₁ c₂ s.1.1 + 1) *
          crossValue (chi s.1.1 x.1) (chiDual s.1.2 x.2) w := by
  have hA : ∀ j r, joinedDegree c₁ c₂ r ≠ k.deg j →
      pairCoordinateA c₁ c₂ (k.redshirtA j) 0 r = 0 := fun j r => pairCoordinateA_eq_zero c₁ c₂ _ _
  refine (crossSum_apply _ _ _ x w).trans (Eq.trans ?_ (sum_joinedPair (fun r s =>
    pairedKernel n k.deg (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) r s *
      (-1) ^ (joinedDegree c₁ c₂ r + 1) * crossValue (chi r x.1) (chiDual s x.2) w) ?_).symm)
  · simp only [pairedKernel, Finset.sum_mul]
    have hj : ∀ j, crossValue ((∑ r, pairCoordinateA c₁ c₂ (k.redshirtA j) 0 r •
          degreeCast (k.deg j) (chi r) : Form P (k.deg j)) x.1)
        ((∑ r, pairCoordinateB c₁ c₂ 0 (k.redshirtB j) r • degreeCast (n - k.deg j) (chiDual r) :
          Form P (n - k.deg j)) x.2) w =
        ∑ r, ∑ s, pairCoordinateA c₁ c₂ (k.redshirtA j) 0 r *
          pairCoordinateB c₁ c₂ 0 (k.redshirtB j) s * crossValue (chi r x.1) (chiDual s x.2) w := by
      intro j
      have hdeg := deg_redshirt_le j
      refine (crossValue_sum_degreeCast_left _ _ (fun _ _ => Or.inl (by omega)) _ x.1 w).trans
        (Finset.sum_congr rfl fun r _ => ?_)
      refine (congrArg (_ * ·) (crossValue_sum_degreeCast_right _ _ (fun s hs => Or.inr ?_) _ x.2
        w)).trans ?_
      · by_contra h
        exact hs (pairCoordinateB_eq_zero c₁ c₂ _ _ h)
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
    have hcomm : ∀ F : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res →
        c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → k.Redshirt → ℝ,
        ∑ r, ∑ s, ∑ j, F r s j = ∑ j, ∑ r, ∑ s, F r s j := fun F =>
      (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm
    simp only [hj, hcomm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
    generalize crossValue (chi r x.1) (chiDual s x.2) w = X
    by_cases hr : joinedDegree c₁ c₂ r = k.deg j
    · rw [← pairingSign_mul_signs, hr]
      show _ = _ * ((-1) ^ (n + k.deg j + 1) * pairCoordinateA c₁ c₂ (k.redshirtA j) 0 r *
        pairCoordinateB c₁ c₂ 0 (k.redshirtB j) s) * _ * _
      ring
    · rw [hA j r hr, redshirtFst_eq_zero c₁ c₂ k j r hr]
      ring
  · intro r s h
    rw [pairedKernel, Finset.sum_eq_zero fun j _ => ?_, zero_mul, zero_mul]
    by_cases hr : joinedDegree c₁ c₂ r = k.deg j
    · rw [redshirtSnd_eq_zero c₁ c₂ k j s (by rwa [← hr]), mul_zero, mul_zero]
    · rw [redshirtFst_eq_zero c₁ c₂ k j r hr, zero_mul, mul_zero]

/-- The values of a combination of forms read in one degree. -/
theorem sum_smul_degreeCast_apply {κ : Type} [Fintype κ] {d : κ → ℕ} {q : ℕ} (a : κ → ℝ)
    (ζ : ∀ r, Form P (d r)) (x : P.M) (w : Fin q → PointVector n) :
    (∑ r, a r • degreeCast q (ζ r) : Form P q) x w =
      ∑ r, if h : d r = q then a r * ζ r x (w ∘ Fin.cast h) else 0 := by
  refine (map_sum (formEval x w) _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
  by_cases h : d r = q
  · rw [dif_pos h]
    refine congrArg (a r * ·) ((congrArg (fun η : Form P q => η x w) (dif_pos h)).trans ?_)
    exact castForm_apply h (ζ r) x w
  · rw [dif_neg h, degreeCast_of_ne h, smul_zero, map_zero]

variable {chi chiDual} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n P.M ι}

/-- **The state of a consequent gauge fixing** is the average of the state of joined forms over the
lines of the redshirts. -/
theorem isSeriesExpectation_consequentState (hV : V.IsUnimodular)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hconv : FeynmanStateConverges V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation) :
    IsSeriesExpectation (fun r => pairedDegree k.deg (lineEquiv ι k.Redshirt r))
      (pairedForm ι n k.deg) _
      (comap (reductionMap G c₁ c₂ c ι (fun r => pairedDegree k.deg (lineEquiv ι k.Redshirt r))
          (fun r => pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k)
            (lineEquiv ι k.Redshirt r))
          (componentMatrix ι (identificationRow c₁ c₂ c k.toPieces)))
        (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation))
      (feynmanState V
        { c.gaugeData with
          chi := fun r => k.repA r.1 (c.basisA r.1 r.2)
          chiDual := fun r => k.repB _ (c.basisB r.1 r.2)
          eta := k.propagator } P.orientation P.boundaryOrientation) := by
  let χ : ∀ t : c.gaugeData.Res, Form P (c.gaugeData.deg t) := fun t =>
    ∑ r, identificationRow c₁ c₂ c k.toPieces true t r • degreeCast _ (chi r)
  let χ' : ∀ t : c.gaugeData.Res, Form P (n + 1 - c.gaugeData.deg t) := fun t =>
    ∑ r, identificationRow c₁ c₂ c k.toPieces false t r • degreeCast _ (chiDual r)
  have h := isSeriesExpectation_feynmanState G c₁ c₂ c (A := identificationRow c₁ c₂ c k.toPieces)
    hV (redshirtFst_eq_zero c₁ c₂ k) (redshirtSnd_eq_zero c₁ c₂ k)
    (fun b t r => identificationRow_eq_zero c₁ c₂ c k.toPieces)
    (μ := redshirtShift k chi chiDual) (redshirtShift_apply k chi chiDual) (χ := χ) (χ' := χ')
    (fun t x w => sum_smul_degreeCast_apply _ _ x w) (fun t x w => ?_) hconv
  · refine cast (congrArg _ ?_) h
    refine ((feynmanState_congr_offSeam (G := G)
      (D := c.gaugeData.withForms (eta + redshirtShift k chi chiDual) χ χ')
      (eta := k.propagator) (chi := fun r => k.repA r.1 (c.basisA r.1 r.2))
      (chiDual := fun r => k.repB _ (c.basisB r.1 r.2)) ?_ ?_ ?_ rfl V).2).symm
    · intro x y hx hy
      obtain ⟨η, φ, φ', hη, hφ, hφ', hk⟩ := k.isGlued_propagator
      refine ContinuousAlternatingMap.ext fun u => (hk (x, y) u).trans ?_
      refine (sub_eq_add_neg _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact congrArg (fun a => a u) (hη.eq_offSeam (isGluedPropagator_joined hJ) hx hy)
      · refine Eq.trans ?_ (crossSum_apply _ _ _ (x, y) u).symm
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [neg_mul, (hφ j).eq_offSeam (isGluedFieldA_combination hJ _ _) hx,
          (hφ' j).eq_offSeam (isGluedFieldB_combination hJ _ _) hy]
    · intro t x hx
      refine (k.isGluedFieldA_repA _ _).eq_offSeam ?_ hx
      have := isGluedFieldA_combination hJ
        (componentA P₁ t.1 (k.toPieces _ (residualA P t.1 (c.basisA t.1 t.2))).1)
        (componentA P₂ t.1 (k.toPieces _ (residualA P t.1 (c.basisA t.1 t.2))).2)
      rwa [← identificationRow_true] at this
    · intro t x hx
      refine (k.isGluedFieldB_repB _ _).eq_offSeam ?_ hx
      have := isGluedFieldB_combination hJ
        (componentB P₁ _ (k.toPieces _ (residualB P _ (c.basisB t.1 t.2))).1)
        (componentB P₂ _ (k.toPieces _ (residualB P _ (c.basisB t.1 t.2))).2)
      rwa [← identificationRow_false] at this
  · refine (sum_smul_degreeCast_apply _ _ x w).trans (Finset.sum_congr rfl fun r _ => ?_)
    have h₁ : joinedDegree c₁ c₂ r < n + 2 := by obtain ⟨i, -⟩ | ⟨i, -⟩ := r <;> exact i.isLt
    have h₂ : c.gaugeData.deg t < n + 2 := t.1.isLt
    by_cases h : joinedDegree c₁ c₂ r = c.gaugeData.deg t
    · rw [dif_pos h, dif_pos (by rw [h])]
    · rw [dif_neg h, dif_neg (by omega)]

end FurtherTheorems.BVBFVGluing
