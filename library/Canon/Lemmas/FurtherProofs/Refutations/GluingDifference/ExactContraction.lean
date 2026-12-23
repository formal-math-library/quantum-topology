/-
Contractions along a seam for gauge fixings that differ by exact forms.
-/
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.ExactShift
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.GluedValues
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.SeamIntegral

/-!
# Contractions along a seam for exact changes of the propagator

Glue BF theory on a manifold without cohomology to BF theory on another one, and add multiples of
`dλ` to the propagator of the first piece.  On three letters of the outer `A`-part of the first
piece the sixth difference of the glued functionals is `6!` times the sum over graphs with
propagator `dλ`, and the sixth difference of their Laplacians vanishes.

## Main results

* `FurtherProofs.sum_contraction_shifted`: the sixth difference of the contractions.
* `FurtherProofs.sum_laplacian_shifted`: that of the Laplacians.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState Module
open FieldTheoryResults.BVBFV hiding pairingSign

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

section Seam

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {ι : Type}

/-- An `𝔸`-field of one component on the seam, as a boundary field of the second piece. -/
def seamField (G : BoundaryGluing P₁ P₂ P) (i : ι) {q : ℕ} (α : formsOn P₂ (Set.range G.seam₂) q) :
    Σ c : FieldKind ι, KindForms n P₂.N P₂.aPart c :=
  ⟨(true, ⟨[i], List.cons_ne_nil _ _⟩, q),
    (⟨α.1, α.2.1, fun y hy => α.2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)⟩ :
      sideForms n P₂.N P₂.aPart q)⟩

/-- Fields on the seam as variables. -/
theorem map_seamField (G : BoundaryGluing P₁ P₂ P) {g : GaugeFixing P₂} (c : ResidualBases g)
    {j : ℕ} (i : Fin j → ι) {q : Fin j → ℕ} (α : ∀ a, formsOn P₂ (Set.range G.seam₂) (q a)) :
    ((List.ofFn fun a => seamField G (i a) (α a)).map (fieldPoint c.gaugeData.deg)) =
      List.ofFn fun a => seamVariableA G (c₂ := c) (i a) (α a) :=
  List.map_ofFn

/-- The degree of boundary fields does not see the residual coordinates. -/
theorem listDegree_fields {ρ ρ' : Type} (deg : ρ → ℕ) (deg' : ρ' → ℕ)
    (k : List (Σ c : FieldKind ι, KindForms n P.N P.aPart c)) :
    (compositeSpace n P.N ι ρ P.aPart deg).listDegree (k.map (fieldPoint deg)) =
      (compositeSpace n P.N ι ρ' P.aPart deg').listDegree (k.map (fieldPoint deg')) := by
  induction k with
  | nil => rfl
  | cons a k ih => exact congrArg₂ (· + ·) rfl ih

/-- A conjugate pair of residual coordinates may be moved to the front. -/
theorem apply_append_pair {W : GradedSpace.{0}} {F : List W.Point → StateRing}
    (hF : F ∈ formalFunctionals W StateRing) (l : List W.Point) {x y : W.Point}
    (h : W.degree x.1 + W.degree y.1 = -1) :
    F (l ++ [x, y]) = koszulSign StateRing (W.listDegree l) (-1) * F (x :: y :: l) := by
  have h₁ := formalFunctionals_perm_cons hF l [y] x
  have h₂ := formalFunctionals_perm_cons (insertion_mem hF x) l [] y
  rw [List.append_nil] at h₂
  rw [h₁, ← h, koszulSign_add_right, mul_assoc]
  exact congrArg (_ * ·) h₂

end Seam

variable {m : ℕ} {Q R P : PolarisedManifold (m + 1)} {G : BoundaryGluing Q R P} {ι 𝔤 : Type}
  [Fintype ι] [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Basis ι ℝ 𝔤) {g₁ : GaugeFixing Q}
  {c₁ : ResidualBases g₁} [IsEmpty c₁.gaugeData.Res] {lam : Q.PairForm m}
  (hlam : IsSmoothOnTwoPoints Q lam) (hparts : VanishesOnParts Q Set.univ lam)
  {g₂ : GaugeFixing R} {u₂ : ResidualBases g₂} (d : ℕ → ResidualBases g₂)
  (hd : ∀ t (k : List (Σ c : FieldKind ι, KindForms (m + 1) R.N R.aPart c)),
    let S := feynmanState (Interaction.bf (m + 1) R.M b) (d t).gaugeData R.orientation
      R.boundaryOrientation
    let S₂ := feynmanState (Interaction.bf (m + 1) R.M b) u₂.gaugeData R.orientation
      R.boundaryOrientation
    S (k.map (fieldPoint _)) = S₂ (k.map (fieldPoint _)) ∧
      ∑ i, ∑ r, pairingSign (m + 1) ((d t).gaugeData.deg r) •
          S (unitPoint _ (false, i, r) :: unitPoint _ (true, i, r) :: k.map (fieldPoint _)) =
        ∑ i, ∑ r, pairingSign (m + 1) (u₂.gaugeData.deg r) •
          S₂ (unitPoint _ (false, i, r) :: unitPoint _ (true, i, r) :: k.map (fieldPoint _)))
  {w : ∀ t : ℕ, List ((transportedBases c₁ (exactShift c₁ hlam hparts t)).gaugeData.variables
    ι).Point → List ((d t).gaugeData.variables ι).Point → StateRing}
  (hw : ∀ (t : ℕ) a a', IsCompositeSeamContraction G (feynmanState (Interaction.bf (m + 1) Q.M b)
      (transportedBases c₁ (exactShift c₁ hlam hparts t)).gaugeData Q.orientation
        Q.boundaryOrientation)
    (feynmanState (Interaction.bf (m + 1) R.M b) (d t).gaugeData R.orientation
      R.boundaryOrientation) a a' (w t a a'))
  (k : List (SideField Q ι)) (hk : (k.map fun a => a.1.1.1.length).sum = 3) (K : ℕ)

omit [Fintype ι] [IsEmpty c₁.gaugeData.Res] in
/-- The letters of boundary fields. -/
theorem letterCount_fields (inA : Bool) :
    letterCount c₁.gaugeData inA (k.map fun a => fieldPoint _ a.toField) =
      if inA then (k.map fun a => a.1.1.1.length).sum else 0 := by
  rw [letterCount, List.map_map]
  cases inA
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · rfl

include hk in
/-- On three letters only graphs with three vertices contribute. -/
theorem coeff_feynmanState_fields_eq_zero (η : Q.PairForm (m + 1)) (hK : K ≠ 3) :
    PowerSeries.coeff K (feynmanState (Interaction.bf (m + 1) Q.M b) { c₁.gaugeData with eta := η }
      Q.orientation Q.boundaryOrientation
      (k.map fun a => fieldPoint c₁.gaugeData.deg a.toField)) = 0 := by
  refine coeff_feynmanState_bf_eq_zero b { c₁.gaugeData with eta := η } _ _ fun e h₁ h₂ => hK ?_
  have e₁ : e + 0 = 2 * K + 0 := (congrArg (e + ·) (leafCount_eq_zero true _)).symm.trans
    (h₁.trans (congrArg (2 * K + ·) (letterCount_fields (c₁ := c₁) k false)))
  have e₂ : e + 0 = K + 3 := (congrArg (e + ·) (leafCount_eq_zero false _)).symm.trans
    (h₂.trans (congrArg (K + ·) ((letterCount_fields (c₁ := c₁) k true).trans hk)))
  omega

omit [Fintype ι] [IsEmpty c₁.gaugeData.Res] in
/-- The letters of boundary fields and of fields on the seam. -/
theorem letterCount_seam {j : ℕ} (i : Fin j → ι) (q : Fin j → Fin (m + 1 + 1))
    (β : ∀ a, formsOn Q (Set.range G.seam₁) (q a : ℕ)) (inA : Bool) :
    letterCount c₁.gaugeData inA ((List.ofFn fun a => seamVariableB G (c₁ := c₁) (i a) (β a)) ++
        k.map fun a => (fieldPoint _ a.toField : (c₁.gaugeData.variables ι).Point)) =
      if inA then (k.map fun a => a.1.1.1.length).sum else j := by
  have h₁ : letterCount c₁.gaugeData inA
      (List.ofFn fun a => seamVariableB G (c₁ := c₁) (i a) (β a)) = if inA then 0 else j := by
    rw [letterCount, List.map_ofFn, List.sum_ofFn]
    cases inA
    · exact (Finset.sum_congr rfl fun a _ => (rfl : _ = 1)).trans (by simp)
    · exact Finset.sum_eq_zero fun a _ => rfl
  have h₃ : ∀ l l' : List (c₁.gaugeData.variables ι).Point, letterCount c₁.gaugeData inA (l ++ l') =
      letterCount c₁.gaugeData inA l + letterCount c₁.gaugeData inA l' := fun l l' => by
    simp [letterCount]
  rw [h₃, h₁, letterCount_fields]
  cases inA <;> simp

include hk in
/-- **The states with fields on the seam** cancel in the sixth difference. -/
theorem sum_shifted_seam {j : ℕ} (i : Fin (j + 1) → ι) (q : Fin (j + 1) → Fin (m + 1 + 1))
    (β : ∀ a, formsOn Q (Set.range G.seam₁) (q a : ℕ)) :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • PowerSeries.coeff K
      (feynmanState (Interaction.bf (m + 1) Q.M b)
        (transportedBases c₁ (exactShift c₁ hlam hparts t)).gaugeData Q.orientation
        Q.boundaryOrientation ((List.ofFn fun a =>
          seamVariableB G (c₁ := transportedBases c₁ (exactShift c₁ hlam hparts t)) (i a) (β a)) ++
            k.map fun a => fieldPoint _ a.toField)) = 0 := by
  have h := letterCount_seam (G := G) (c₁ := c₁) k i q β
  exact (sum_shiftedState_bf c₁ hlam hparts b ((h true).trans hk) K).trans
    (if_neg fun h0 => Nat.succ_ne_zero j ((h false).symm.trans h0))

include hd hw hk in
/-- **The sixth difference of the contractions** on three letters. -/
theorem sum_contraction_shifted :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • PowerSeries.coeff K
        (w t (k.map fun a => fieldPoint _ a.toField) []) =
      (720 : ℂ) • PowerSeries.coeff K (feynmanState (Interaction.bf (m + 1) Q.M b)
        { c₁.gaugeData with
          eta := Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) lam } Q.orientation
        Q.boundaryOrientation (k.map fun a => fieldPoint _ a.toField)) := by
  have hcon := fun t t' : ℕ => seamContractible_feynmanState G
    (transportedBases c₁ (exactShift c₁ hlam hparts t)) (d t') (Interaction.bf (m + 1) Q.M b)
    (Interaction.bf (m + 1) R.M b)
  have hright : ∀ (t : ℕ) {j : ℕ} (i : Fin j → ι) (q : Fin j → Fin (m + 1 + 1))
      (α : ∀ a, formsOn R (Set.range G.seam₂) (m + 1 - (q a : ℕ))),
      feynmanState (Interaction.bf (m + 1) R.M b) (d t).gaugeData R.orientation
        R.boundaryOrientation (List.ofFn (fun a => seamVariableA G (c₂ := d t) (i a) (α a)) ++ []) =
      feynmanState (Interaction.bf (m + 1) R.M b) u₂.gaugeData R.orientation
        R.boundaryOrientation (List.ofFn fun a => seamVariableA G (c₂ := u₂) (i a) (α a)) :=
    fun t j i q α => by
      rw [List.append_nil, ← map_seamField, ← map_seamField]
      exact (hd t _).1
  have h := sum_contraction_eq (T := ℕ) (gf₁ := fun t => exactShift c₁ hlam hparts t)
    (c₁ := fun t => transportedBases c₁ (exactShift c₁ hlam hparts t)) (gf₂ := fun _ => g₂)
    (c₂ := d) (J := fun _ => Unit) hcon (Finset.range 7) differenceCoefficient
    (fun _ _ => 1) (fun t => k.map fun a => fieldPoint _ a.toField)
    (d := (c₁.gaugeData.variables ι).listDegree (k.map fun a => fieldPoint _ a.toField))
    (fun _ => rfl) (fun _ _ => []) (w := fun t _ => w t (k.map fun a => fieldPoint _ a.toField) [])
    (fun t _ => hw t _ _) K 1
  have hleft := fun (j : ℕ) (i : Fin (j + 1) → ι) (K' : ℕ) (q : Fin (j + 1) → Fin (m + 1 + 1)) β =>
    sum_shifted_seam (G := G) (c₁ := c₁) b hlam hparts k hk K' i q β
  have hval : ∀ (t K' : ℕ), PowerSeries.coeff K' (feynmanState (Interaction.bf (m + 1) R.M b)
      (d t).gaugeData R.orientation R.boundaryOrientation []) =
        if K' = 0 then hbarMonomial 1 0 else 0 := fun t K' => by
    split_ifs with hK
    · rw [hK, coeff_zero_feynmanState_empty]
      simp [hbarMonomial]
    · refine coeff_feynmanState_bf_eq_zero b _ _ _ fun e h₁ h₂ => hK ?_
      simp only [leafCount, letterCount, List.map_nil, List.sum_nil] at h₁ h₂
      omega
  have h1 := h (fun j i K' _ q β => hleft j i K' q β)
    (fun t _ t' _ j i K' _ q α => Finset.sum_congr rfl fun _ _ => by rw [hright t, hright t'])
    (fun t _ K' _ => by simpa using hval t K')
  simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_smul] at h1
  exact h1.trans ((sum_shiftedState_bf c₁ hlam hparts b ((letterCount_fields k true).trans hk)
    K).trans (if_pos (letterCount_fields k false)))

include hd hw hk in
/-- **The sixth difference of the Laplacians** on three letters vanishes. -/
theorem sum_laplacian_shifted :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • PowerSeries.coeff K
      (∑ i, ∑ r, pairingSign (m + 1) ((d t).gaugeData.deg r) •
        w t (k.map fun a => fieldPoint _ a.toField)
          [unitPoint _ (false, i, r), unitPoint _ (true, i, r)]) = 0 := by
  have hcon := fun t t' : ℕ => seamContractible_feynmanState G
    (transportedBases c₁ (exactShift c₁ hlam hparts t)) (d t') (Interaction.bf (m + 1) Q.M b)
    (Interaction.bf (m + 1) R.M b)
  have h := sum_contraction_eq (T := ℕ) (gf₁ := fun t => exactShift c₁ hlam hparts t)
    (c₁ := fun t => transportedBases c₁ (exactShift c₁ hlam hparts t)) (gf₂ := fun _ => g₂)
    (c₂ := d) (J := fun t => ι × (d t).gaugeData.Res) hcon (Finset.range 7) differenceCoefficient
    (fun t p => pairingSign (m + 1) ((d t).gaugeData.deg p.2))
    (fun t => k.map fun a => fieldPoint _ a.toField)
    (d := (c₁.gaugeData.variables ι).listDegree (k.map fun a => fieldPoint _ a.toField))
    (fun _ => rfl) (fun _ p => [unitPoint _ (false, p), unitPoint _ (true, p)])
    (w := fun t p => w t (k.map fun a => fieldPoint _ a.toField)
      [unitPoint _ (false, p), unitPoint _ (true, p)])
    (fun t _ => hw t _ _) K 0
  have hleft := fun (j : ℕ) (i : Fin (j + 1) → ι) (K' : ℕ) (q : Fin (j + 1) → Fin (m + 1 + 1)) β =>
    sum_shifted_seam (G := G) (c₁ := c₁) b hlam hparts k hk K' i q β
  have hflat : ∀ {ρ : Type} [Fintype ρ] (s : ρ → ℝ) (X : ι → ρ → StateRing) (K' : ℕ),
      ∑ p : ι × ρ, (s p.2 : ℂ) • PowerSeries.coeff K' (X p.1 p.2) =
        PowerSeries.coeff K' (∑ i, ∑ r, s r • X i r) := fun s X K' => by
    simp [Fintype.sum_prod_type, map_sum]
  have hright : ∀ (t : ℕ) {j : ℕ} (i : Fin j → ι) (q : Fin j → Fin (m + 1 + 1))
      (α : ∀ a, formsOn R (Set.range G.seam₂) (m + 1 - (q a : ℕ))) (K' : ℕ),
      ∑ p : ι × (d t).gaugeData.Res, (pairingSign (m + 1) ((d t).gaugeData.deg p.2) : ℂ) •
          PowerSeries.coeff K' (feynmanState (Interaction.bf (m + 1) R.M b) (d t).gaugeData
            R.orientation R.boundaryOrientation
            (List.ofFn (fun a => seamVariableA G (c₂ := d t) (i a) (α a)) ++
              [unitPoint _ (false, p), unitPoint _ (true, p)])) =
        PowerSeries.coeff K' (koszulSign StateRing ((u₂.gaugeData.variables ι).listDegree
            (List.ofFn fun a => seamVariableA G (c₂ := u₂) (i a) (α a))) (-1) *
          ∑ i', ∑ r, pairingSign (m + 1) (u₂.gaugeData.deg r) •
            feynmanState (Interaction.bf (m + 1) R.M b) u₂.gaugeData R.orientation
              R.boundaryOrientation (unitPoint _ (false, i', r) :: unitPoint _ (true, i', r) ::
                List.ofFn fun a => seamVariableA G (c₂ := u₂) (i a) (α a))) := by
    intro t j i q α K'
    have hF := feynmanState_mem_formalFunctionals (V := Interaction.bf (m + 1) R.M b)
      (ResidualSpace.ofBases (d t)).deg_le
      (feynmanStateConverges (ResidualSpace.ofBases (d t)) (Interaction.bf (m + 1) R.M b))
    set κ := koszulSign StateRing ((u₂.gaugeData.variables ι).listDegree
      (List.ofFn fun a => seamVariableA G (c₂ := u₂) (i a) (α a))) (-1) with hκ
    rw [← map_seamField G u₂, ← map_seamField G (d t)]
    refine Eq.trans ?_ (congrArg (fun z => PowerSeries.coeff K' (κ * z))
      (hd t (List.ofFn fun a => seamField G (i a) (α a))).2)
    simp only [Finset.mul_sum, mul_smul_comm]
    rw [← hflat]
    refine Finset.sum_congr rfl fun p _ => congrArg (_ • PowerSeries.coeff K' ·) ?_
    refine (apply_append_pair hF _ ?_).trans (congrArg (· * _) ?_)
    · show coordinateDegree (d t).gaugeData.deg (false, p) +
        coordinateDegree (d t).gaugeData.deg (true, p) = -1
      simp [coordinateDegree]
    · rw [hκ, ← map_seamField G u₂]
      exact congrArg (koszulSign StateRing · (-1)) (listDegree_fields _ _ _)
  have hval : ∀ t, ∀ K' ≤ K, ∑ p : ι × (d t).gaugeData.Res,
      (pairingSign (m + 1) ((d t).gaugeData.deg p.2) : ℂ) • PowerSeries.coeff K'
        (feynmanState (Interaction.bf (m + 1) R.M b) (d t).gaugeData R.orientation
          R.boundaryOrientation [unitPoint _ (false, p), unitPoint _ (true, p)]) =
      if K' = 0 then hbarMonomial 0 0 else 0 := by
    intro t K' _
    have hz : (if K' = 0 then hbarMonomial 0 0 else 0) = 0 := by simp [hbarMonomial]
    rw [hz]
    refine Finset.sum_eq_zero fun p _ => smul_eq_zero_of_right _ ?_
    refine coeff_feynmanState_bf_eq_zero b _ _ _ fun e h₁ h₂ => ?_
    have e₁ : ∀ kind, leafCount (d t).gaugeData kind [unitPoint _ (false, p), unitPoint _ (true, p)]
        = 1 := fun kind => by cases kind <;> rfl
    have e₂ : ∀ kind, letterCount (d t).gaugeData kind
        [unitPoint _ (false, p), unitPoint _ (true, p)] = 0 := fun kind => rfl
    rw [e₁, e₂] at h₁ h₂
    omega
  have h1 := h (fun j i K' _ q β => hleft j i K' q β)
    (fun t _ t' _ j i K' _ q α => (hright t i q α K').trans (hright t' i q α K').symm)
    fun t _ K' hK' => hval t K' hK'
  exact (Finset.sum_congr rfl fun t _ => congrArg _ (hflat _ _ K).symm).trans
    (h1.trans (zero_smul ℂ _))

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
