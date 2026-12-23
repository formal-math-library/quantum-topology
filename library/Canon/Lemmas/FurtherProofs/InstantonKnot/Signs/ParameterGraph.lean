/-
Linearised problems with a condition on the parameters.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns

/-!
# Parameters on a graph

The parameters of a linearised problem are `e (m, s)`, with a number `s`.  They may be restricted to
those with `s = G m`, which are given by `m`.  Or `s = G m` may be one more condition.  Both ways
give the same problem, up to a sign.

## Main definitions

* `FurtherProofs.InstantonKnot.onGraph e G L`: the operator `L` for the parameters `e (m, G m)`.
* `FurtherProofs.InstantonKnot.withGraph e G L`: the operator `L` with the condition `s = G m`.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_withGraph_iff`: when they are isomorphisms.
* `FurtherProofs.InstantonKnot.Orientation.signOf_withGraph`: their signs.
-/

open Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Shears

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : X →L[ℝ] X}

/-- An operator whose square is zero may be added to the identity. -/
private def shear (hN : ∀ x, N (N x) = 0) (t : ℝ) : X ≃L[ℝ] X :=
  .equivOfInverse (.id ℝ X + t • N) (.id ℝ X - t • N) (fun x => by simp [hN]) fun x => by simp [hN]

private theorem shear_apply (hN : ∀ x, N (N x) = 0) (t : ℝ) (x : X) :
    shear hN t x = x + t • N x := rfl

private theorem continuous_shear (hN : ∀ x, N (N x) = 0) :
    Continuous fun t => (shear hN t : X →L[ℝ] X) :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem shear_zero (hN : ∀ x, N (N x) = 0) : shear hN 0 = .refl ℝ X :=
  ContinuousLinearEquiv.ext (funext fun x => by simp [shear_apply])

end Shears

variable {E F Λ Λ' Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

section Signs

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {Z : Type*} [TopologicalSpace Z]
  {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z} {A : Λ × E →L[ℝ] F × Φ}
  (hz : .fst ℝ F Φ ∘L A ∘L .inr ℝ Λ E = D z) (hA : A.IsInvertible)
include hz hA

/-- A shear of the parameters does not change the sign. -/
private theorem Orientation.signOf_comp_shear {N : Λ × E →L[ℝ] Λ × E} (hN : ∀ x, N (N x) = 0)
    (hN0 : ∀ x, N (0, x) = 0) : o.signOf z (A ∘L (shear hN 1).toContinuousLinearMap) =
      o.signOf z A := by
  have h1 := o.sign_eq_of_continuous (f := fun _ : ℝ => z) continuous_const
    (R := fun t => bordered (A ∘L (shear hN t).toContinuousLinearMap))
    (continuous_bordered.comp (continuous_const.clm_comp (continuous_shear hN))) (fun t => ?_)
    (fun t => isInvertible_bordered (ContinuousLinearMap.isInvertible_comp_equiv.2 hA)) 1 0
  · refine h1.trans (congrArg (o.signOf z) (ContinuousLinearMap.ext fun x => ?_))
    exact congrArg A (DFunLike.congr_fun (shear_zero hN) x)
  · refine (corner_bordered _).trans (Eq.trans (ContinuousLinearMap.ext fun x => ?_) hz)
    refine congrArg (fun y => (A y).1) ((shear_apply hN t (0, x)).trans ?_)
    rw [hN0, smul_zero, add_zero]
    rfl

/-- A shear of the conditions does not change the sign. -/
private theorem Orientation.signOf_shear_comp {N : F × Φ →L[ℝ] F × Φ} (hN : ∀ x, N (N x) = 0)
    (hN0 : ∀ x, N (A (0, x)) = 0) : o.signOf z ((shear hN 1).toContinuousLinearMap ∘L A) =
      o.signOf z A := by
  have h1 := o.sign_eq_of_continuous (f := fun _ : ℝ => z) continuous_const
    (R := fun t => bordered ((shear hN t).toContinuousLinearMap ∘L A))
    (continuous_bordered.comp ((continuous_shear hN).clm_comp continuous_const)) (fun t => ?_)
    (fun t => isInvertible_bordered (ContinuousLinearMap.isInvertible_equiv_comp.2 hA)) 1 0
  · refine h1.trans (congrArg (o.signOf z) (ContinuousLinearMap.ext fun x => ?_))
    exact DFunLike.congr_fun (shear_zero hN) (A x)
  · refine (corner_bordered _).trans (Eq.trans (ContinuousLinearMap.ext fun x => ?_) hz)
    refine congrArg Prod.fst ((shear_apply hN t (A (0, x))).trans ?_)
    rw [hN0, smul_zero, add_zero]
    rfl

end Signs

variable (e : (Λ' × ℝ) ≃L[ℝ] Λ) (G : Λ' →L[ℝ] ℝ) (L : Λ × E →L[ℝ] F × Φ)

/-- The operator `L` for the parameters `e (m, G m)`. -/
def onGraph : Λ' × E →L[ℝ] F × Φ :=
  L ∘L ((e : Λ' × ℝ →L[ℝ] Λ) ∘L (ContinuousLinearMap.id ℝ Λ').prod G).prodMap (.id ℝ E)

/-- The operator `L` with the condition that the parameters are of the form `e (m, G m)`. -/
def withGraph : Λ × E →L[ℝ] F × Φ × ℝ :=
  withCondition L
    ((.snd ℝ Λ' ℝ - G ∘L .fst ℝ Λ' ℝ) ∘L (e.symm : Λ →L[ℝ] Λ' × ℝ) ∘L .fst ℝ Λ E)

private theorem withGraph_apply (m : Λ') (s : ℝ) (x : E) : withGraph e G L (e (m, s + G m), x) =
    ((onGraph e G L (m, x) + s • L (e (0, 1), 0)).1,
      (onGraph e G L (m, x) + s • L (e (0, 1), 0)).2, s) := by
  have h1 : L (e (m, s + G m), x) = onGraph e G L (m, x) + s • L (e (0, 1), 0) := by
    rw [← map_smul]
    refine (congrArg L (Prod.ext ?_ (by simp))).trans (map_add L (e (m, G m), x) _)
    show e (m, s + G m) = e (m, G m) + s • e (0, 1)
    rw [← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp [add_comm])
  rw [← h1]
  refine congrArg (fun t => ((L (e (m, s + G m), x)).1, (L (e (m, s + G m), x)).2, t)) ?_
  simp

/-- The last parameter moves by `G`. -/
private def turn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Λ' × ℝ) × E →L[ℝ] (Λ' × ℝ) × E :=
  .inl ℝ (Λ' × ℝ) E ∘L .inr ℝ Λ' ℝ ∘L G ∘L .fst ℝ Λ' ℝ ∘L .fst ℝ (Λ' × ℝ) E

/-- The multiples of `v`. -/
private def column (v : F × Φ) : F × Φ × ℝ →L[ℝ] F × Φ × ℝ :=
  ((ContinuousLinearEquiv.prodAssoc ℝ F Φ ℝ).toContinuousLinearMap ∘L .inl ℝ (F × Φ) ℝ) ∘L
    (ContinuousLinearMap.toSpanSingleton ℝ v) ∘L .snd ℝ Φ ℝ ∘L .snd ℝ F (Φ × ℝ)

private theorem turn_turn (x : (Λ' × ℝ) × E) : turn G E (turn G E x) = 0 := by
  simp [turn]

private theorem column_column (v : F × Φ) (x : F × Φ × ℝ) : column v (column v x) = 0 := by
  simp [column]

/-- The two operators, up to shears. -/
private theorem withGraph_comp : (withGraph e G L ∘L (e : Λ' × ℝ →L[ℝ] Λ).prodMap (.id ℝ E)) ∘L
    (shear (turn_turn (E := E) G) 1 : _ →L[ℝ] _) =
      (shear (column_column (L (e (0, 1), 0))) 1 : _ →L[ℝ] _) ∘L
        withParameter (onGraph e G L) 1 := by
  refine ContinuousLinearMap.ext fun ⟨⟨m, s⟩, x⟩ => ?_
  have h1 : shear (turn_turn (E := E) G) 1 ((m, s), x) = ((m, s + G m), x) := by
    simp [shear_apply, turn]
  refine (congrArg (fun y => withGraph e G L (e y.1, y.2)) h1).trans
    ((withGraph_apply e G L m s x).trans ?_)
  simp [shear_apply, column, withParameter_apply]

variable {e G L}

theorem isInvertible_withGraph_iff :
    (withGraph e G L).IsInvertible ↔ (onGraph e G L).IsInvertible := by
  have h1 := ContinuousLinearMap.isInvertible_comp_equiv (f := withGraph e G L)
    (e := (shear (turn_turn (E := E) G) 1).trans (e.prodCongr (.refl ℝ E)))
  have h2 := ContinuousLinearMap.isInvertible_equiv_comp (f := withParameter (onGraph e G L) 1)
    (e := shear (column_column (L (e (0, 1), 0))) 1)
  rw [← isInvertible_withParameter_iff (L := onGraph e G L) one_ne_zero, ← h1, ← h2,
    ← withGraph_comp]
  rfl

theorem surjective_withGraph (h : Surjective (onGraph e G L)) : Surjective (withGraph e G L) := by
  intro y
  obtain ⟨x, hx⟩ := h ((y.1, y.2.1) - y.2.2 • L (e (0, 1), 0))
  refine ⟨(e (x.1, y.2.2 + G x.1), x.2), (withGraph_apply e G L x.1 y.2.2 x.2).trans ?_⟩
  rw [Prod.mk.eta, hx, sub_add_cancel]

/-- The index of the operators. -/
theorem isFredholm_withParameter_onGraph (h : (withGraph e G L).IsFredholm) :
    (withParameter (onGraph e G L) 1).IsFredholm ∧
      (withParameter (onGraph e G L) 1).toLinearMap.index =
        (withGraph e G L).toLinearMap.index := by
  have h1 := FloerAnalysis.isFredholm_equiv_comp h
    ((shear (turn_turn (E := E) G) 1).trans (e.prodCongr (.refl ℝ E)))
    (shear (column_column (L (e (0, 1), 0))) 1).symm
  have h2 : (shear (column_column (L (e (0, 1), 0))) 1).symm ∘L withGraph e G L ∘L
      ((shear (turn_turn (E := E) G) 1).trans (e.prodCongr (.refl ℝ E)) : _ →L[ℝ] _) =
        withParameter (onGraph e G L) 1 := by
    refine ContinuousLinearMap.ext fun x => (ContinuousLinearEquiv.symm_apply_eq _).2 ?_
    exact DFunLike.congr_fun (withGraph_comp e G L) x
  rwa [h2] at h1

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ]

/-- **The signs of the two operators.** -/
theorem Orientation.signOf_withGraph {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} (hz : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z)
    (hL : (onGraph e G L).IsInvertible) : o.signOf (Φ := Φ × ℝ) z (withGraph e G L) =
      basisSign e * (lastSign Λ' * lastSign Φ) * o.signOf z (onGraph e G L) := by
  have hc (m : Λ) (hm : m = 0) (x : E) : (L (m, x)).1 = D z x := hm ▸ DFunLike.congr_fun hz x
  have h0 := isInvertible_withGraph_iff.2 hL
  have h1 := o.signOf_comp_equiv (Φ := Φ × ℝ) (Φ' := Φ × ℝ) (z := z) (L := withGraph e G L)
    (ContinuousLinearMap.ext fun x => hc 0 rfl x) h0 e (.refl ℝ (Φ × ℝ))
  have h2 := o.signOf_comp_shear (Φ := Φ × ℝ) (z := z)
    (A := withGraph e G L ∘L (e : Λ' × ℝ →L[ℝ] Λ).prodMap (.id ℝ E))
    (ContinuousLinearMap.ext fun x => hc (e 0) (map_zero e) x)
    ((ContinuousLinearMap.isInvertible_comp_equiv (e := e.prodCongr (.refl ℝ E))).2 h0)
    (turn_turn G) fun x => by simp [turn]
  have h3 : ContinuousLinearMap.fst ℝ F Φ ∘L onGraph e G L ∘L .inr ℝ Λ' E = D z :=
    ContinuousLinearMap.ext fun x => hc (e (0, G 0)) (by simp) x
  have h4 : ContinuousLinearMap.fst ℝ F (Φ × ℝ) ∘L withParameter (onGraph e G L) 1 ∘L
      .inr ℝ (Λ' × ℝ) E = D z := ContinuousLinearMap.ext fun x => DFunLike.congr_fun h3 x
  have h5 (x : E) : column (L (e (0, 1), 0)) (withParameter (onGraph e G L) 1 (0, x)) = 0 := by
    simp [column, withParameter_apply]
  have h6 := o.signOf_shear_comp (Φ := Φ × ℝ) h4
    ((isInvertible_withParameter_iff one_ne_zero).2 hL) (column_column (L (e (0, 1), 0))) h5
  have h7 := o.signOf_withParameter (c := 1) h3 hL one_ne_zero
  rw [basisSign_refl, mul_one] at h1
  rw [sign_one, SignType.coe_one, mul_one] at h7
  have h8 := h1.symm.trans (h2.symm.trans ((congrArg (o.signOf (Φ := Φ × ℝ) z)
    (withGraph_comp e G L)).trans (h6.trans h7)))
  rw [mul_assoc, ← h8, ← mul_assoc, basisSign_mul_self, one_mul]

end FurtherProofs.InstantonKnot
