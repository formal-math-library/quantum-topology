import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.StatementNotions.DGGPR.EmptyStateSpace
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# The data and the radical of the line on the surfaces without points

For the polynomial colours the unit is the coend, its identity is an integral with stabilisation
coefficients `1`, and zero is a modified trace, no object being projective. On every surface the
relations of the line among fillings are the right radical of its pairing with cofillings.

## Main results

* `FurtherTheory.DGGPR.EmptyLineData.isNonzeroIntegral_one`,
  `EmptyLineData.isRenormalizationPair`: the data.
* `FurtherTheory.DGGPR.EmptyLineData.sum_eq_zero_iff_pairing`,
  `EmptyLineData.sum_eq_zero_iff_forms`: the radical.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR StatementNotions.DGGPR

noncomputable section

namespace FurtherTheory.DGGPR.EmptyLineData

attribute [local instance] ScalarColours.linear ScalarColours.braided ScalarColours.rigid

/-- The scalar colours are symmetric, so the trivial twist is a ribbon twist. -/
theorem isRibbon_refl {R : Type} [CommRing R] :
    TensorCat.IsRibbon (Iso.refl (𝟭 (TensorCat.ScalarPoint R))) := by
  refine ⟨fun X Y => TensorCat.ScalarPoint.hom_ext ?_, fun X => ?_⟩
  · show (1 : R) = 1 * (1 * (1 * 1))
    simp
  · exact rightAdjointMate_id

/-- The comparison of the dual of a product with the product of the duals is the scalar one. -/
theorem scalar_leftDualTensorIso_inv (X Y : PolynomialPoint) {P Q : PolynomialPoint} :
    TensorCat.ScalarPoint.scalar (P := P) (Q := Q) (leftDualTensorIso X Y).inv = 1 := by
  simp only [leftDualTensorIso, leftDualIso, leftAdjointMate]
  rw [TensorCat.ScalarPoint.scalar_comp, TensorCat.ScalarPoint.scalar_comp,
    TensorCat.ScalarPoint.scalar_comp, TensorCat.ScalarPoint.scalar_comp,
    TensorCat.ScalarPoint.scalar_comp]
  simp only [TensorCat.ScalarPoint.scalar_whiskerLeft, TensorCat.ScalarPoint.scalar_whiskerRight,
    TensorCat.ScalarPoint.scalar_id, TensorCat.ScalarPoint.scalar_associator_hom,
    TensorCat.ScalarPoint.scalar_leftUnitor_inv, TensorCat.ScalarPoint.scalar_rightUnitor_hom,
    one_mul, mul_one]
  show (1 : Polynomial ℂ) * _ = 1
  rw [one_mul]
  dsimp [ExactPairing.evaluation, ExactPairing.tensor, ExactPairing.evaluation']
  simp [monoidalComp, MonoidalCoherence.iso]
  show (1 : Polynomial ℂ) * (1 * 1) = 1
  simp

/-- The identity is a non-zero integral of the unit coend of the polynomial colours. -/
theorem isNonzeroIntegral_one :
    Lyubashenko.IsNonzeroIntegral (ScalarColours.isDualCoend_unit (R := Polynomial ℂ))
      (𝟙 (𝟙_ PolynomialPoint)) := by
  refine ⟨fun h => one_ne_zero (α := Polynomial ℂ) (congrArg TensorCat.ScalarPoint.scalar h),
    (λ_ (𝟙_ PolynomialPoint)).hom, 𝟙 _, fun L M => ?_,
    ⟨ScalarColours.isDualCoend_unit, fun X => ?_⟩, ?_, ?_⟩
  · have hb : ∀ (X Y P Q : PolynomialPoint),
        TensorCat.ScalarPoint.scalar (P := P) (Q := Q) (β_ X Y).hom = 1 := fun _ _ _ _ => rfl
    have hLM : TensorCat.ScalarPoint.scalar (P := L) (Q := L)
        (TensorCat.dualCoendBraidLM L M) = 1 := by
      simp only [TensorCat.dualCoendBraidLM, TensorCat.ScalarPoint.scalar_comp,
        TensorCat.ScalarPoint.scalar_whiskerLeft, TensorCat.ScalarPoint.scalar_associator_hom,
        TensorCat.ScalarPoint.scalar_associator_inv, scalar_leftDualTensorIso_inv, hb, one_mul]
    have hML : TensorCat.ScalarPoint.scalar (P := L) (Q := L)
        (TensorCat.dualCoendBraidML L M) = 1 := by
      simp only [TensorCat.dualCoendBraidML, TensorCat.ScalarPoint.scalar_comp,
        TensorCat.ScalarPoint.scalar_whiskerLeft, TensorCat.ScalarPoint.scalar_whiskerRight,
        TensorCat.ScalarPoint.scalar_associator_hom,
        TensorCat.ScalarPoint.scalar_associator_inv, scalar_leftDualTensorIso_inv, hb, one_mul]
    constructor
    · show (1 * 1 * 1 : Polynomial ℂ) =
        1 * (TensorCat.ScalarPoint.scalar (P := L) (Q := L) (TensorCat.dualCoendBraidLM L M) * 1)
      rw [hLM]
      simp
    · show (1 * 1 * 1 : Polynomial ℂ) =
        1 * (TensorCat.ScalarPoint.scalar (P := L) (Q := L) (TensorCat.dualCoendBraidML L M) * 1)
      rw [hML]
      simp
  all_goals exact TensorCat.ScalarPoint.hom_ext (by simp <;> rfl)

/-- Its stabilisation coefficients are `1`, so `D` is a square root of `1` and `δ = D`. -/
theorem isRenormalizationPair {D : ℂ} (hD : D ^ 2 = 1) :
    Lyubashenko.IsRenormalizationPair ℂ (Iso.refl (𝟭 PolynomialPoint))
      (fun _ => (1 : Polynomial ℂ)) (𝟙 (𝟙_ PolynomialPoint)) D D :=
  ⟨1, 1, ⟨𝟙 _, Iso.refl _, ⟨ScalarColours.isDualCoend_unit,
      fun X => TensorCat.ScalarPoint.hom_ext (by simp; rfl)⟩,
    fun X => by simp, by simp, by simp, one_ne_zero, one_ne_zero⟩, by rw [hD, one_mul], (div_one D).symm⟩

/-- Without projective objects zero is a modified trace. -/
theorem isRightTrace_zero :
    ModifiedTrace.IsRightTrace (k := ℂ) (Iso.refl (𝟭 PolynomialPoint))
      (isProjective PolynomialPoint) 0 := by
  exact ⟨isRibbon_refl,
    ⟨⟨fun {V W} _ hW => absurd hW (PolynomialPoint.not_projective W)⟩,
      fun V _ hV => absurd hV (PolynomialPoint.not_projective V)⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The closed admissible cobordisms act as the identity. -/
theorem map_closed_eq_id
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface PolynomialPoint)
      DecoratedSurface.empty) (hX : X.IsAdmissible) :
    EmptyLine.map X hX = 𝟙 (EmptyLine.obj DecoratedSurface.empty) :=
  FGModuleCat.hom_ext (LinearMap.ext fun x => funext fun h =>
    EmptyTheory.linMap_of_isEmpty X (PolynomialPoint.isEmpty_carrier X hX) x h h)

/-- A combination of closed values is the sum of the coefficients. -/
theorem sum_map_closed {ι : Type*} (c : ι →₀ ℂ)
    (Y : ι → {P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface PolynomialPoint)
      DecoratedSurface.empty // P.IsAdmissible}) :
    (c.sum fun i a => a • EmptyLine.map (Y i).1 (Y i).2) =
      (c.sum fun _ a => a) • 𝟙 (EmptyLine.obj DecoratedSurface.empty) := by
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_closed_eq_id]

/-- The fillings of a surface that has points form no combination but zero. -/
theorem eq_zero_of_nonempty {S : DecoratedSurface PolynomialPoint}
    (hS : ¬ IsEmpty S.surface.carrier)
    (a : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible} →₀ ℂ) : a = 0 :=
  Finsupp.ext fun N => absurd
    (EmptyTheory.isEmpty_out N.1 (PolynomialPoint.isEmpty_carrier N.1 N.2)) hS

/-- A combination of fillings has vector zero exactly when its coefficients add up to zero. -/
theorem sum_map_eq_zero_iff {S : DecoratedSurface PolynomialPoint} [IsEmpty S.surface.carrier]
    (a : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible} →₀ ℂ) :
    a.sum (fun N c => c • EmptyLine.map N.1 N.2) = 0 ↔ (a.sum fun _ c => c) = 0 := by
  let N₀ := DecoratedCobordism.ofIsEmpty
    (DecoratedSurface.empty : DecoratedSurface PolynomialPoint) S 0
  have hN₀ : N₀.IsAdmissible := fun x => isEmptyElim x
  have hsum : a.sum (fun N c => c • EmptyLine.map N.1 N.2) =
      (a.sum fun _ c => c) • EmptyLine.map N₀ hN₀ := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun N _ => by
      rw [EmptyLine.map_eq_of_isEmpty N.1 N₀ N.2 hN₀ (PolynomialPoint.isEmpty_carrier N.1 N.2)
        inferInstance]
  refine ⟨fun h => EmptyLine.eq_zero_of_smul_eq_zero (C := PolynomialPoint) ?_, fun h => by rw [hsum, h, zero_smul]⟩
  let N' := DecoratedCobordism.ofIsEmpty S
    (DecoratedSurface.empty : DecoratedSurface PolynomialPoint) 0
  rw [← EmptyLine.map_comp_map_of_isEmpty N₀ N' hN₀ (fun x => isEmptyElim x) inferInstance
    inferInstance, ← Linear.smul_comp, ← hsum, h, Limits.zero_comp]

/-- **The right radical of the pairing of fillings with cofillings.** -/
theorem sum_eq_zero_iff_pairing (S : DecoratedSurface PolynomialPoint)
    (a : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible} →₀ ℂ) :
    a.sum (fun N c => c • EmptyLine.map N.1 N.2) = 0 ↔
      ∀ (N' : DecoratedCobordism S DecoratedSurface.empty)
        (Y : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible} →
          {P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface PolynomialPoint)
            DecoratedSurface.empty // P.IsAdmissible}),
        N'.IsAdmissible →
        (∀ N : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible},
          N.1.IsGluing N' (Y N).1) →
          a.sum (fun N c => c • EmptyLine.map (Y N).1 (Y N).2) = 0 := by
  by_cases hS : IsEmpty S.surface.carrier
  · rw [sum_map_eq_zero_iff]
    refine ⟨fun h N' Y _ _ => by rw [sum_map_closed, h, zero_smul], fun h => ?_⟩
    let N' := DecoratedCobordism.ofIsEmpty S
      (DecoratedSurface.empty : DecoratedSurface PolynomialPoint) 0
    refine EmptyLine.eq_zero_of_smul_eq_zero ((sum_map_closed a _).symm.trans (h N'
      (fun N => ⟨DecoratedCobordism.ofIsEmpty _ _ N.1.weight, fun x => isEmptyElim x⟩)
      (fun x => isEmptyElim x) fun N => ?_))
    have := PolynomialPoint.isEmpty_carrier N.1 N.2
    exact isGluing_of_isEmpty N.1 N' _ (add_zero N.1.weight).symm
  · rw [eq_zero_of_nonempty hS a]
    simp

/-- **The relations are cut out by the forms along the surfaces with the property `P`**, the
property holding exactly of the surfaces without points. -/
theorem sum_eq_zero_iff_forms (P : DecoratedSurface PolynomialPoint → Prop)
    (hPe : ∀ R, P R → IsEmpty R.surface.carrier)
    (hP : ∀ R : DecoratedSurface PolynomialPoint, IsEmpty R.surface.carrier → P R)
    (S : DecoratedSurface PolynomialPoint)
    (a : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible} →₀ ℂ) :
    a.sum (fun N c => c • EmptyLine.map N.1 N.2) = 0 ↔
      ∀ l : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible} → ℂ,
        (∀ R : DecoratedSurface PolynomialPoint, P R →
          ∀ M : DecoratedCobordism R S, M.IsAdmissible →
            ∃ c : {N : DecoratedCobordism R DecoratedSurface.empty // N.IsAdmissible} →₀ ℂ,
              ∀ (N : DecoratedCobordism DecoratedSurface.empty R)
                (X : DecoratedCobordism DecoratedSurface.empty S) (hX : X.IsAdmissible),
                N.IsAdmissible → N.IsGluing M X →
                  ∀ Y : {N : DecoratedCobordism R DecoratedSurface.empty // N.IsAdmissible} →
                      {P : DecoratedCobordism
                        (DecoratedSurface.empty : DecoratedSurface PolynomialPoint)
                        DecoratedSurface.empty // P.IsAdmissible},
                    (∀ N', N.IsGluing N'.1 (Y N').1) →
                      l ⟨X, hX⟩ • 𝟙 (EmptyLine.obj DecoratedSurface.empty) =
                        c.sum fun N' a => a • EmptyLine.map (Y N').1 (Y N').2) →
          a.sum (fun N c => c * l N) = 0 := by
  by_cases hS : IsEmpty S.surface.carrier
  · rw [sum_map_eq_zero_iff]
    refine ⟨fun h0 l hl => ?_, fun h => ?_⟩
    · let I := DecoratedCobordism.ofIsEmpty S S 0
      obtain ⟨c, hc⟩ := hl S (hP S hS) I fun x => isEmptyElim x
      have hconst : ∀ N : {N : DecoratedCobordism DecoratedSurface.empty S // N.IsAdmissible},
          l N = c.sum fun _ b => b := fun N => by
        have := PolynomialPoint.isEmpty_carrier N.1 N.2
        have e := hc N.1 N.1 N.2 N.2 (isGluing_of_isEmpty N.1 I N.1 (add_zero N.1.weight).symm)
          (fun N' => ⟨DecoratedCobordism.ofIsEmpty _ _ (N.1.weight + N'.1.weight),
            fun x => isEmptyElim x⟩) fun N' => by
              have := PolynomialPoint.isEmpty_carrier N'.1 N'.2
              exact isGluing_of_isEmpty N.1 N'.1 _ rfl
        rw [sum_map_closed] at e
        exact sub_eq_zero.1 (EmptyLine.eq_zero_of_smul_eq_zero (by rw [sub_smul, e, sub_self]))
      simp only [hconst]
      rw [Finsupp.sum, ← Finset.sum_mul]
      exact mul_eq_zero_of_left h0 _
    · refine Eq.trans ?_ (h (fun _ => 1) fun R hR M hM => ?_)
      · simp
      have := hPe R hR
      refine ⟨Finsupp.single ⟨DecoratedCobordism.ofIsEmpty R
        (DecoratedSurface.empty : DecoratedSurface PolynomialPoint) 0, fun x => isEmptyElim x⟩ 1,
        fun N X hX _ _ Y _ => ?_⟩
      rw [sum_map_closed, Finsupp.sum_single_index rfl]
  · rw [eq_zero_of_nonempty hS a]
    simp

end FurtherTheory.DGGPR.EmptyLineData

end
