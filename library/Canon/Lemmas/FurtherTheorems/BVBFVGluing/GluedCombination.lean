/-
The forms of a consequent gauge fixing as combinations of the joined representatives.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ClassCoordinates
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GluedForms
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.IdentificationRow
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Products

/-!
# The forms of a consequent gauge fixing

The form made of two classes of the pieces is the combination of the joined representatives with
the coordinates of the classes.  For the components of a class of the glued manifold these are the
coefficients of the identification.

## Main results

* `FurtherTheorems.BVBFVGluing.isGluedFieldA_combination`,
  `FurtherTheorems.BVBFVGluing.isGluedFieldB_combination`
* `FurtherTheorems.BVBFVGluing.identificationRow_true`,
  `FurtherTheorems.BVBFVGluing.identificationRow_false`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set
open BVBFV QuantisationTheory.BVBFV Manifold.BoundaryKernel
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)
  {p q : ℕ}

/-- The coordinates of a pair of classes of `H(M, ∂₁M)`. -/
def pairCoordinateA (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p) :
    c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ :=
  Sum.elim (coordinateA c₁ a₁) (coordinateA c₂ a₂)

/-- The coordinates of a pair of classes of `H(M, ∂₂M)`. -/
def pairCoordinateB (b₁ : P₁.cohomologyB q) (b₂ : P₂.cohomologyB q) :
    c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ :=
  Sum.elim (coordinateB c₁ b₁) (coordinateB c₂ b₂)

/-- They vanish in the other degrees. -/
theorem pairCoordinateA_eq_zero (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p)
    {r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res} (h : joinedDegree c₁ c₂ r ≠ p) :
    pairCoordinateA c₁ c₂ a₁ a₂ r = 0 := by
  cases r
  exacts [coordinateA_eq_zero c₁ a₁ h, coordinateA_eq_zero c₂ a₂ h]

/-- They vanish in the other degrees. -/
theorem pairCoordinateB_eq_zero (b₁ : P₁.cohomologyB q) (b₂ : P₂.cohomologyB q)
    {r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res} (h : n + 1 - joinedDegree c₁ c₂ r ≠ q) :
    pairCoordinateB c₁ c₂ b₁ b₂ r = 0 := by
  cases r
  exacts [coordinateB_eq_zero c₁ b₁ h, coordinateB_eq_zero c₂ b₂ h]

section Identification

variable {g : GaugeFixing P} (c : ResidualBases g)
  (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)

/-- **The coefficients of an identification are the coordinates of the components**, for
`A`-fields. -/
theorem identificationRow_true (t : c.gaugeData.Res) :
    identificationRow c₁ c₂ c Φ true t = pairCoordinateA c₁ c₂
      (componentA P₁ t.1 (Φ _ (residualA P t.1 (c.basisA t.1 t.2))).1)
      (componentA P₂ t.1 (Φ _ (residualA P t.1 (c.basisA t.1 t.2))).2) := by
  obtain ⟨p, j⟩ := t
  funext r
  by_cases hr : joinedDegree c₁ c₂ r = (p : ℕ)
  · obtain ⟨i, k⟩ | ⟨i, k⟩ := r <;> obtain rfl : i = p := Fin.ext hr
    · exact (dif_pos ⟨rfl, rfl⟩).trans (coordinateA_eq_repr c₁ i _ k).symm
    · exact (dif_pos ⟨rfl, rfl⟩).trans (coordinateA_eq_repr c₂ i _ k).symm
  · exact (identificationRow_eq_zero c₁ c₂ c Φ (t := ⟨p, j⟩) hr).trans
      (pairCoordinateA_eq_zero c₁ c₂ _ _ hr).symm

/-- **The coefficients of an identification are the coordinates of the components**, for
`B`-fields. -/
theorem identificationRow_false (t : c.gaugeData.Res) :
    identificationRow c₁ c₂ c Φ false t = pairCoordinateB c₁ c₂
      (componentB P₁ _ (Φ _ (residualB P _ (c.basisB t.1 t.2))).1)
      (componentB P₂ _ (Φ _ (residualB P _ (c.basisB t.1 t.2))).2) := by
  obtain ⟨p, j⟩ := t
  funext r
  by_cases hr : joinedDegree c₁ c₂ r = (p : ℕ)
  · obtain ⟨i, k⟩ | ⟨i, k⟩ := r <;> obtain rfl : i = p := Fin.ext hr
    · exact (dif_pos ⟨rfl, rfl⟩).trans (coordinateB_eq_repr c₁ i _ k).symm
    · exact (dif_pos ⟨rfl, rfl⟩).trans (coordinateB_eq_repr c₂ i _ k).symm
  · refine (identificationRow_eq_zero c₁ c₂ c Φ (t := ⟨p, j⟩) hr).trans
      (pairCoordinateB_eq_zero c₁ c₂ _ _ ?_).symm
    have := p.isLt
    have : joinedDegree c₁ c₂ r < n + 2 := by obtain ⟨i, -⟩ | ⟨i, -⟩ := r <;> exact i.isLt
    change n + 1 - joinedDegree c₁ c₂ r ≠ n + 1 - (p : ℕ)
    omega

end Identification

section Forms

variable {c₁ c₂} {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)

/-- A sum over residual coordinates is one over those of a degree. -/
theorem sum_residual_eq {Q : PolarisedManifold n} {h : GaugeFixing Q} (c : ResidualBases h)
    {E : Type*} [AddCommMonoid E] (f : c.gaugeData.Res → E) (p : Fin (n + 2))
    (hf : ∀ r, c.gaugeData.deg r ≠ p → f r = 0) :
    ∑ r, f r = ∑ j : Fin (c.rank p), f ⟨p, j⟩ :=
  (Fintype.sum_sigma _).trans (Finset.sum_eq_single p (fun i _ hi =>
    Finset.sum_eq_zero fun j _ => hf ⟨i, j⟩ fun h => hi (Fin.ext h))
      fun h => absurd (Finset.mem_univ _) h)

/-- A fibre integral of zero. -/
theorem fibreIntegral_eq_zero {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
    {Θ : (z : X × G.S) → TangentSpace (I.prod (𝓡 n)) z [⋀^Fin (n + q)]→L[ℝ] ℝ} {x : X}
    (h : ∀ s, Θ (x, s) = 0) (u : Fin q → TangentSpace I x) :
    fibreIntegral I G.seamOrientation Θ x u = 0 :=
  mul_eq_zero_of_right _ (integral_eq_zero _ fun s =>
    ContinuousAlternatingMap.ext fun _ => (Orientation.iteratedCurryLeft_apply_append _ _ _).trans
      (congrArg (fun a : (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (n + q)]→L[ℝ] ℝ => a _) (h s)))

include hJ

/-- **The form made of two classes** is the combination of the joined representatives with their
coordinates. -/
theorem isGluedFieldA_combination (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p) :
    IsGluedFieldA G g₁ g₂ a₁ a₂
      (∑ r, pairCoordinateA c₁ c₂ a₁ a₂ r • degreeCast p (chi r) : Form P p) := by
  by_cases hp : p < n + 2
  · obtain ⟨p, rfl⟩ : ∃ i : Fin (n + 2), (i : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
    refine cast (congrArg (IsGluedFieldA G g₁ g₂ a₁ a₂) ?_) (isGluedFieldA_sum hJ p a₁ a₂)
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        (sum_residual_eq c₁ _ p fun r hr => ?_).symm
      · exact congrArg₂ (· • ·) (coordinateA_eq_repr c₁ p a₁ j).symm (degreeCast_self _).symm
      · exact (congrArg (· • _) (coordinateA_eq_zero c₁ a₁ hr)).trans (zero_smul _ _)
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        (sum_residual_eq c₂ _ p fun r hr => ?_).symm
      · exact congrArg₂ (· • ·) (coordinateA_eq_repr c₂ p a₂ j).symm (degreeCast_self _).symm
      · exact (congrArg (· • _) (coordinateA_eq_zero c₂ a₂ hr)).trans (zero_smul _ _)
  · have h0 : ∀ a : PointVector n [⋀^Fin p]→L[ℝ] ℝ, a = 0 :=
      PolarisedManifold.alternating_eq_zero (by omega)
    refine ⟨fun x _ => (h0 _).trans (h0 _).symm, fun x _ u => ?_⟩
    rw [fibreIntegral_eq_zero (𝓡∂ (n + 1)) fun s => wedgeForms_eq_zero_right
      (ContinuousAlternatingMap.ext fun w => DFunLike.congr_fun (h0 _) _)]
    exact (congrArg (fun a : PointVector n [⋀^Fin p]→L[ℝ] ℝ => a u)
      ((h0 _).trans (h0 _).symm)).trans (by rw [mul_zero, add_zero]; rfl)

/-- **The dual form made of two classes** is the combination of the joined dual representatives with
their coordinates. -/
theorem isGluedFieldB_combination (b₁ : P₁.cohomologyB q) (b₂ : P₂.cohomologyB q) :
    IsGluedFieldB G g₁ g₂ b₁ b₂
      (∑ r, pairCoordinateB c₁ c₂ b₁ b₂ r • degreeCast q (chiDual r) : Form P q) := by
  by_cases hq : q < n + 2
  · obtain ⟨p, rfl⟩ : ∃ i : Fin (n + 2), n + 1 - (i : ℕ) = q :=
      ⟨⟨n + 1 - q, by omega⟩, show n + 1 - (n + 1 - q) = q by omega⟩
    have hdeg : ∀ {Q : PolarisedManifold n} {h : GaugeFixing Q} (c : ResidualBases h)
        (r : c.gaugeData.Res), c.gaugeData.deg r ≠ p → n + 1 - c.gaugeData.deg r ≠ n + 1 - p := by
      intro Q h c r hr
      have := p.isLt
      have : c.gaugeData.deg r < n + 2 := r.1.isLt
      omega
    refine cast (congrArg (IsGluedFieldB G g₁ g₂ b₁ b₂) ?_) (isGluedFieldB_sum hJ p b₁ b₂)
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        (sum_residual_eq c₁ _ p fun r hr => ?_).symm
      · exact congrArg₂ (· • ·) (coordinateB_eq_repr c₁ p b₁ j).symm (degreeCast_self _).symm
      · exact (congrArg (· • _) (coordinateB_eq_zero c₁ b₁ (hdeg c₁ r hr))).trans (zero_smul _ _)
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        (sum_residual_eq c₂ _ p fun r hr => ?_).symm
      · exact congrArg₂ (· • ·) (coordinateB_eq_repr c₂ p b₂ j).symm (degreeCast_self _).symm
      · exact (congrArg (· • _) (coordinateB_eq_zero c₂ b₂ (hdeg c₂ r hr))).trans (zero_smul _ _)
  · have h0 : ∀ a : PointVector n [⋀^Fin q]→L[ℝ] ℝ, a = 0 :=
      PolarisedManifold.alternating_eq_zero (by omega)
    refine ⟨fun x _ => (h0 _).trans (h0 _).symm, fun x _ u => ?_⟩
    rw [fibreIntegral_eq_zero (𝓡∂ (n + 1)) fun s => wedgeForms_eq_zero_right
      (ContinuousAlternatingMap.ext fun w => DFunLike.congr_fun (h0 _) _)]
    exact (congrArg (fun a : PointVector n [⋀^Fin q]→L[ℝ] ℝ => a u)
      ((h0 _).trans (h0 _).symm)).trans (by rw [add_zero]; rfl)

end Forms

end FurtherTheorems.BVBFVGluing
