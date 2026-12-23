/-
Closed states on lists where nothing collapses.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.NormalisedMaster
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.GluedValues

/-!
# Closed states on lists where nothing collapses

If a state is killed by the operator of the modified master equation, then on a list of fields where
the perturbative part of the boundary operator vanishes the Laplacian and the de Rham differential
of the fields cancel.

## Main results

* `FurtherProofs.laplacian_add_derivation_eq_zero`: the two terms cancel.
* `FurtherProofs.derivation_outer`: the differential on boundary fields of one piece.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.NormalisedMaster
open FieldTheoryResults.BVBFV hiding pairingSign

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- **A closed state on a list where nothing collapses**: the Laplacian and the de Rham
differential cancel. -/
theorem laplacian_add_derivation_eq_zero {P : PolarisedManifold n} {V : Interaction n P.M ι}
    {W : ResidualSpace P} {η : P.PairForm n}
    {φ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (h : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) φ 0)
    {l : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point}
    (hl : ∀ e, perturbativeBoundaryOperator V { W.gaugeData with eta := η } P.boundaryOrientation
      (orderPart φ e) l = 0) :
    HahnSeries.single 2 1 * laplacian W φ l + HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) *
      derivation (MasterSquare.differentialField W) φ l = 0 := by
  let V₀ : Interaction n P.M ι :=
    { Monomial := Empty
      arity := fun t => t.elim
      field := fun t => t.elim
      coeffDegree := fun t => t.elim
      coeff := fun t => t.elim
      degree_eq := fun t => t.elim
      isSmooth := fun t => t.elim
      closed := fun t => t.elim }
  have : IsEmpty V₀.Monomial := inferInstanceAs (IsEmpty Empty)
  have h0 := (isFormalImage_master_iff V₀ W φ _).2 rfl
  have hΩ : ∀ (G : GaugeData n P.M P.N) (θ : P.PairForm n)
      (F : List (G.variables ι).Point → StateRing) (l pre : List (G.variables ι).Point),
      boundaryDeRhamAux { G with eta := η } F pre l =
        boundaryDeRhamAux { G with eta := θ } F pre l := fun G θ F l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      rcases x with ⟨_ | _, _⟩ <;> exact fun pre => congrArg₂ (· + ·) rfl (ih _)
  have hT : ∀ e, masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation
      (orderPart φ e) l = W.master V₀ (orderPart φ e) l := fun e =>
    congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (congrArg (_ * ·) (hΩ W.gaugeData W.propagator _ l []))
      ((hl e).trans
        (FreeModel.perturbative_eq_zero V₀ W.gaugeData P.boundaryOrientation _ l).symm))
  ext e
  refine (h0 l e).2.trans (Eq.trans (finsum_congr fun p => ?_) (h l e).2.symm)
  rw [hT]

/-- **The pairs of a series in the vertex variable and its value at one.** -/
def valuePairs : Submodule ℂ (StateRing × LaurentSeries ℂ) where
  carrier := {p | ∀ e, {K | (PowerSeries.coeff K p.1).coeff e ≠ 0}.Finite ∧
    p.2.coeff e = ∑ᶠ K, (PowerSeries.coeff K p.1).coeff e}
  zero_mem' e := by simp
  add_mem' {p q} hp hq e := by
    refine ⟨((hp e).1.union (hq e).1).subset fun K hK => ?_, ?_⟩
    · by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hK (by simp [h.1, h.2])
    · simp only [Prod.snd_add, Prod.fst_add, HahnSeries.coeff_add, (hp e).2, (hq e).2, map_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (finsum_add_distrib (hp e).1 (hq e).1).symm
  smul_mem' z p hp e := by
    have h : ∀ K, (PowerSeries.coeff K (z • p).1).coeff e =
        z * (PowerSeries.coeff K p.1).coeff e := fun K => by simp
    simp only [h]
    exact ⟨(hp e).1.subset fun K hK => right_ne_zero_of_mul hK,
      (congrArg (z * ·) (hp e).2).trans (mul_finsum' _ _ (hp e).1)⟩

/-- Signs keep values at one. -/
theorem koszulSign_mem_valuePairs (a b : ℤ) {x : StateRing} {y : LaurentSeries ℂ}
    (h : (x, y) ∈ valuePairs) :
    (koszulSign StateRing a b * x, koszulSign (LaurentSeries ℂ) a b * y) ∈ valuePairs := by
  simp only [koszulSign, ← zsmul_eq_mul]
  exact valuePairs.toAddSubgroup.zsmul_mem h _

/-- Sums keep values at one. -/
theorem sum_mem_valuePairs {J : Type} (T : Finset J) {x : J → StateRing} {y : J → LaurentSeries ℂ}
    (h : ∀ j ∈ T, (x j, y j) ∈ valuePairs) : (∑ j ∈ T, x j, ∑ j ∈ T, y j) ∈ valuePairs := by
  rw [prod_mk_sum]
  exact valuePairs.sum_mem h

/-- Values at one of derivations. -/
theorem derivation_mem_valuePairs {X : GradedSpace.{0}} {s : ℤ} (L : GradedMap X X s)
    {Ψ : List X.Point → StateRing} {f : List X.Point → LaurentSeries ℂ} (h : IsValueAtOne Ψ f)
    (l : List X.Point) : (derivation L Ψ l, derivation L f l) ∈ valuePairs := by
  induction l generalizing Ψ f with
  | nil => exact valuePairs.zero_mem
  | cons x l ih =>
    have hsum : ∀ T : List X.Point, ((T.map fun y => Ψ (y :: l)).sum,
        (T.map fun y => f (y :: l)).sum) ∈ valuePairs := fun T => by
      induction T with
      | nil => exact valuePairs.zero_mem
      | cons y T ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← Prod.mk_add_mk]
        exact valuePairs.add_mem (h (y :: l)) ih
    rw [derivation_cons, derivation_cons, ← Prod.mk_add_mk]
    exact valuePairs.add_mem (hsum _)
      (koszulSign_mem_valuePairs _ _ (ih fun l' => h (x :: l')))

/-- Values at one of the Laplacian of the residual fields. -/
theorem laplacian_mem_valuePairs {P : PolarisedManifold n} {W : ResidualSpace P}
    {Ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    {f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (h : IsValueAtOne Ψ f) (l : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point) :
    (∑ i, ∑ r, pairingSign n (W.deg r) •
        Ψ (unitPoint W.deg (false, i, r) :: unitPoint W.deg (true, i, r) :: l),
      NormalisedMaster.laplacian W f l) ∈ valuePairs := by
  have hs : ∀ (r : W.Res) (x : StateRing), pairingSign n (W.deg r) • x =
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) * x := fun r x => by
    simp only [pairingSign, koszulSign, ← zsmul_eq_mul]
    exact Int.cast_smul_eq_zsmul ℝ _ x
  simp only [hs, NormalisedMaster.laplacian]
  exact sum_mem_valuePairs _ fun i _ => sum_mem_valuePairs _ fun r _ =>
    koszulSign_mem_valuePairs _ _ (h _)

/-- The signed differential of a boundary field of the first piece. -/
theorem signedDerivative_outerForm {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (r : ℤ) {q : ℕ} (α : formsOn P₁ P₁.aPart q) :
    signedDerivative P.aPart r q (outerForm G α) =
      outerForm G (signedDerivative P₁.aPart r q α) := by
  set ε : ℝ := (((r.negOnePow : ℤˣ) : ℤ) : ℝ)
  have h := extDeriv_outerForm G (ε • α) (signedDerivative P₁.aPart r q α) (funext fun y =>
    (signedDerivative_apply P₁.isClopen_aPart.1 r α y).trans
      (congrFun (Manifold.extDeriv_smul ε α.1) y).symm)
  refine Subtype.ext (Eq.trans (funext fun y => ?_) h.symm)
  refine (signedDerivative_apply P.isClopen_aPart.1 r (outerForm G α) y).trans ?_
  rw [outerForm_smul]
  exact (congrFun (Manifold.extDeriv_smul ε (outerForm G α).1) y).symm

omit [Fintype ι] in
/-- **The de Rham differential on boundary fields of the first piece** is that of this piece. -/
theorem derivation_outer {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
    {W : ResidualSpace P} {W₁ : ResidualSpace P₁} {R : Type} [CommRing R] [Algebra ℝ R]
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → R)
    (F₁ : List (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg).Point → R)
    (k : List (SideField P₁ ι))
    (h : ∀ k' : List (SideField P₁ ι), k'.map (fun a => a.1.1) = k.map (fun a => a.1.1) →
      F (k'.map fun a => fieldPoint _ (a.outer G).toField) =
        F₁ (k'.map fun a => fieldPoint _ a.toField)) :
    derivation (MasterSquare.differentialField W)
        F (k.map fun a => fieldPoint _ (a.outer G).toField) =
      derivation (MasterSquare.differentialField W₁)
        F₁ (k.map fun a => fieldPoint _ a.toField) := by
  induction k generalizing F F₁ with
  | nil => rfl
  | cons a k ih =>
    let a' : SideField P₁ ι := ⟨(a.1.1, a.1.2 + 1), signedDerivative P₁.aPart
      (compositeDegree n true a.1.1.1.length - a.1.2) a.1.2 a.2⟩
    have h₁ : (MasterSquare.differentialField W₁).apply (fieldPoint _ a.toField) =
        [fieldPoint _ a'.toField] := rfl
    have h₂ : (MasterSquare.differentialField W).apply (fieldPoint _ (a.outer G).toField) =
        [fieldPoint _ (a'.outer G).toField] :=
      congrArg (fun β => [(⟨Sum.inr (true, a.1.1, a.1.2 + 1), β⟩ :
        (compositeSpace n P.N ι W.Res P.aPart W.deg).Point)]) (signedDerivative_outerForm G _ a.2)
    refine (derivation_cons _ F _ _).trans (Eq.trans ?_ (derivation_cons _ F₁ _ _).symm)
    rw [h₁, h₂]
    refine congrArg₂ (· + ·) ?_ (congrArg (_ * ·) (ih _ _ fun k' hk' => h (a :: k') ?_))
    · exact List.sum_singleton.trans ((h (a' :: k) rfl).trans List.sum_singleton.symm)
    · rw [List.map_cons, List.map_cons, hk']

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
