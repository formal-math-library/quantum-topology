/-
Glued functionals where one piece has no residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.SeamConstant
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.NoLines
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.OuterFields

/-!
# Gluing along a seam to a piece without residual fields

If the first piece has no residual fields, the form of the seam on residual coordinates vanishes,
so the fibre integral of the pairing has no lines.  On boundary fields of the first piece the
result is a contraction along the seam, and so is its Laplacian.

## Main results

* `FurtherProofs.card_coordinates_eq`: the numbers of residual coordinates agree.
* `FurtherProofs.exists_gluedValues`: the values on boundary fields of the first piece.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState
open FieldTheoryResults.BVBFV hiding pairingSign

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf} {ι : Type} [Fintype ι]
  {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

variable (G c₁ c₂ V₁ V₂) in
omit [Fintype ι] in
/-- The sums over graphs of two pieces can be contracted along the seam. -/
theorem seamContractible_feynmanState : SeamContractible G
    (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
    (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) := by
  have h := markedContractible G c₁ c₂ V₁ V₂ [] []
  rwa [markedSum_nil_eq_feynmanState, markedSum_nil_eq_feynmanState] at h

/-- **Gluing to a piece without residual fields** keeps the number of residual coordinates. -/
theorem card_coordinates_eq (hn : n ≠ 0) [IsEmpty c₁.gaugeData.Res]
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀) :
    Fintype.card (Bool × ι × c.gaugeData.Res) =
      Fintype.card (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) := by
  set f₁ := feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation
  set f₂ := feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation
  have hcon : SeamContractible G f₁ f₂ := seamContractible_feynmanState G c₁ c₂ V₁ V₂
  obtain ⟨w, hw, hwc⟩ := exists_isBiformal_contraction G hcon
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges (ResidualSpace.ofBases c₁) V₁))
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges (ResidualSpace.ofBases c₂) V₂))
  obtain ⟨htwo, hlong⟩ :=
    hasCancelledBounds_of_staysInFamily (staysInFamily hn G c₁ c₂ V₁ V₂) hwc
  obtain ⟨R, -, hFR, hR₂, -⟩ := exists_factor_of_stripped G c₁ c₂ hw hwc htwo hlong hF
  have hR₀ : PowerSeries.coeff 0 (R []) = 1 := by
    rw [← coeff_zero_seamPairing_nil hF, hFR, mul_nil, exp_nil, one_mul]
  subst hFR
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, -, -, -, -, -, hsymm, hdet, -, hg₂, hFg, -, -⟩ := h
  have hL : fibreMap n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg de e
      (identificationMatrix c₁ c₂ c ι Φ) =
        reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ) := by
    simp only [fibreMap, reductionMap]
    congr 1
    funext i
    rcases i with (x | a) | r <;> rfl
  rw [hL] at hFg
  obtain ⟨hq, -⟩ := eq_seamMatrix_of_factor G c₁ c₂ c hb₁ hb₂ hΦ (fun r y => (hdeg r y).1)
    (fun r s => (hsymm r s).2) hg₂ hR₂ (by simp [hR₀]) hFg
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simpa using Fintype.card_congr σ
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine absurd ?_ hdet
    rw [show q = 0 from Matrix.ext fun r s => (hq r s).trans
      (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_), Matrix.det_zero]
    obtain ⟨a, i, r | r⟩ := y
    · exact isEmptyElim r
    obtain ⟨a', i', r' | r'⟩ := y'
    · exact isEmptyElim r'
    rw [(seamMatrix_same G c₁ c₂ a a' i i').2 r r', mul_zero]

omit [Fintype ι] in
/-- The matrix of a compatible identification keeps degrees. -/
theorem identificationMatrix_eq_zero (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (x : Bool × ι × c.gaugeData.Res) (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res))
    (h : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
      coordinateDegree c.gaugeData.deg x) : identificationMatrix c₁ c₂ c ι Φ x y = 0 := by
  rw [identificationMatrix_eq hb₁ hb₂ hΦ]
  exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y (by rwa [← c.coordinateVector_degree x.2.1])

/-- The matrix of a compatible identification keeps the pairing. -/
theorem coordinatePairing_identificationMatrix (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (x x' : Bool × ι × c.gaugeData.Res) :
    coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
        (identificationMatrix c₁ c₂ c ι Φ x) (identificationMatrix c₁ c₂ c ι Φ x') =
      pairingMatrix n c.gaugeData.deg x x' := by
  have key : ∀ y : Bool × ι × c.gaugeData.Res,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
        (identificationMatrix c₁ c₂ c ι Φ x) (identificationMatrix c₁ c₂ c ι Φ (!y.1, y.2)) =
      pairingMatrix n c.gaugeData.deg x (!y.1, y.2) := fun y => by
    rw [identificationMatrix_eq hb₁ hb₂ hΦ, identificationMatrix_eq hb₁ hb₂ hΦ,
      coordinatePairing_componentCoordinates hb₁ hb₂, hΦ.1]
    have hd := ResidualBases.coordinateRead_coordinateVector (c := c) hb (y.1, y.2.2) (x.1, x.2.2)
    rw [ResidualBases.coordinateRead_apply] at hd
    have h := congrArg (koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg y.2.2 : ℤ))) * ·) hd
    dsimp only at h ⊢
    rw [← mul_assoc, coordinateSign_mul_self, one_mul] at h
    rw [h]
    obtain ⟨a, i, r⟩ := x
    obtain ⟨a', i', r'⟩ := y
    simp only [pairingMatrix, Matrix.of_apply, QuantisationTheory.BVBFV.pairingSign, Prod.mk.injEq,
      mul_ite, mul_one, mul_zero]
    by_cases hi : i' = i <;> by_cases hr : r' = r <;> cases a <;> cases a' <;>
      simp [@eq_comm _ i i', hi, hr]
  obtain ⟨a', i', r'⟩ := x'
  cases a'
  · exact key (true, i', r')
  · exact key (false, i', r')

/-- The `A`-fields of a polarised manifold: a word, a form degree and a form. -/
abbrev SideField (P : PolarisedManifold n) (ι : Type) : Type :=
  Σ p : {I : List ι // I ≠ []} × ℕ, sideForms n P.N P.aPart p.2

/-- An `A`-field as a boundary field. -/
def SideField.toField (a : SideField P ι) : Σ c : FieldKind ι, KindForms n P.N P.aPart c :=
  ⟨(true, a.1), a.2⟩

variable (G) in
/-- An `A`-field of the first piece on the glued manifold. -/
def SideField.outer (a : SideField P₁ ι) : SideField P ι :=
  ⟨a.1, outerForm G a.2⟩

omit [Fintype ι] in
/-- **Boundary fields of the first piece** all go to this piece. -/
theorem pairSum_outer {w : List (c₁.gaugeData.variables ι).Point →
    List (c₂.gaugeData.variables ι).Point → StateRing} (hw : IsBiformal w)
    (k : List (SideField P₁ ι)) :
    pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) w
        (k.map fun a => fieldPoint _ (a.outer G).toField) =
      w (k.map fun a => fieldPoint _ a.toField) [] := by
  induction k generalizing w with
  | nil => simp [pairSum, splits]
  | cons a k ih =>
    obtain ⟨h₁, h₂⟩ := restrict_outerForm G a.2
    have hl : (leftVariable G c₁ c₂ ι).apply (fieldPoint _ (a.outer G).toField) =
        [fieldPoint _ a.toField] :=
      congrArg (fun β => [(⟨Sum.inr (true, a.1), β⟩ : (c₁.gaugeData.variables ι).Point)]) h₁
    have hr : (rightVariable G c₁ c₂ ι).apply (fieldPoint _ (a.outer G).toField) =
        [⟨Sum.inr (true, a.1), (0 : formsOn P₂ P₂.aPart a.1.2)⟩] :=
      congrArg (fun β => [(⟨Sum.inr (true, a.1), β⟩ : (c₂.gaugeData.variables ι).Point)]) h₂
    refine (pairSum_cons _ _ w (fieldPoint _ (a.outer G).toField) _).trans ?_
    rw [hl, hr]
    refine (congrArg₂ (· + ·) List.sum_singleton List.sum_singleton).trans ?_
    refine (congrArg₂ (· + ·) (ih (hw.insertLeft (fieldPoint _ a.toField)))
      (ih (hw.insertRight _ _))).trans ?_
    refine (congrArg (_ + ·) (mul_eq_zero_of_right _ ?_)).trans (add_zero _)
    exact apply_zero_cons (hw.2 _) (Sum.inr (true, a.1)) []

omit [Fintype ι] in
/-- **Two residual coordinates of the second piece** before boundary fields of the first. -/
theorem pairSum_unitPoint {w : List (c₁.gaugeData.variables ι).Point →
    List (c₂.gaugeData.variables ι).Point → StateRing} (hw : IsBiformal w)
    (b b' : Bool) (i i' : ι) (r r' : c₂.gaugeData.Res) (k : List (SideField P₁ ι)) :
    let l := k.map fun a => (fieldPoint _ a.toField : (c₁.gaugeData.variables ι).Point)
    pairSum (leftVariable G c₁ c₂ ι) (rightVariable G c₁ c₂ ι) w
        (unitPoint _ (b, i, Sum.inr r) :: unitPoint _ (b', i', Sum.inr r') ::
          k.map fun a => fieldPoint _ (a.outer G).toField) =
      koszulSign StateRing (coordinateDegree c₂.gaugeData.deg (b, i, r) +
        coordinateDegree c₂.gaugeData.deg (b', i', r')) ((c₁.gaugeData.variables ι).listDegree l) *
          w l [unitPoint _ (b, i, r), unitPoint _ (b', i', r')] := by
  intro l
  refine (pairSum_cons _ _ w (unitPoint _ (b, i, Sum.inr r)) _).trans ?_
  refine (congrArg₂ (· + ·) List.sum_nil List.sum_singleton).trans ((zero_add _).trans ?_)
  refine (pairSum_cons _ _ _ (unitPoint _ (b', i', Sum.inr r')) _).trans ?_
  refine (congrArg₂ (· + ·) List.sum_nil List.sum_singleton).trans ((zero_add _).trans ?_)
  refine (pairSum_outer ((hw.insertRight _ _).insertRight _ _) k).trans ?_
  rw [koszulSign_add_left, mul_comm (koszulSign StateRing _ _) (koszulSign StateRing _ _),
    mul_assoc]
  rfl

/-- **The values of a fibre integral of the pairing** with a piece without residual fields: on
boundary fields of this piece it is a contraction along the seam, and its Laplacian is that of the
contraction. -/
theorem exists_gluedValues (hn : n ≠ 0) [IsEmpty c₁.gaugeData.Res]
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀) :
    ∃ w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing,
      (∀ a a', IsCompositeSeamContraction G
        (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
        (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) a a' (w a a')) ∧
      ∀ k : List (SideField P₁ ι),
        let l := k.map fun a => (fieldPoint _ a.toField : (c₁.gaugeData.variables ι).Point)
        Ψ₀ (k.map fun a => fieldPoint _ (a.outer G).toField) = w l [] ∧
        ∑ i, ∑ t, pairingSign n (c.gaugeData.deg t) • Ψ₀ (unitPoint _ (false, i, t) ::
            unitPoint _ (true, i, t) :: k.map fun a => fieldPoint _ (a.outer G).toField) =
          koszulSign StateRing (-1) ((c₁.gaugeData.variables ι).listDegree l) *
            ∑ i, ∑ r, pairingSign n (c₂.gaugeData.deg r) •
              w l [unitPoint _ (false, i, r), unitPoint _ (true, i, r)] := by
  have hcard := card_coordinates_eq hn hb₁ hb₂ hΦ hF h
  have hcon := seamContractible_feynmanState G c₁ c₂ V₁ V₂
  obtain ⟨w, hw, hwc⟩ := exists_isBiformal_contraction G hcon
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges (ResidualSpace.ofBases c₁) V₁))
    (feynmanState_mem_formalFunctionals (fun r => Nat.le_of_lt_succ r.1.2)
      (feynmanStateConverges (ResidualSpace.ofBases c₂) V₂))
  have hFw := eq_pairSum_of_isCompositeSeamPairing G c₁ c₂ hw hwc hF
  refine ⟨w, hwc, fun k => ⟨?_, ?_⟩⟩
  · have e := fibreIntegral_fields hcard h (k.map fun a => (a.outer G).toField)
    rw [List.map_map, List.map_map] at e
    refine e.trans ?_
    rw [hFw]
    exact pairSum_outer hw k
  · have e := fibreIntegral_laplacian hcard h (k.map fun a => (a.outer G).toField) hF.1
      (identificationMatrix_eq_zero hb₁ hb₂ hΦ)
      (coordinatePairing_identificationMatrix hb₁ hb₂ hb hΦ)
    rw [List.map_map, List.map_map] at e
    refine e.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hFw, mul_smul_comm]
    refine congrArg _ ((pairSum_unitPoint hw false true i i r r k).trans ?_)
    rw [show coordinateDegree c₂.gaugeData.deg (false, i, r) +
      coordinateDegree c₂.gaugeData.deg (true, i, r) = -1 by simp [coordinateDegree]]

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
