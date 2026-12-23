/-
Turns and complex structures of adjoint operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Inverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Turned
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexUnknowns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FredholmBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairedBorders
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised

/-!
# Signs of adjoint operators

Coherent signs of operators over a line determine such signs of their adjoints: an operator beside
an operator like its adjoint has a distinguished sign, since their direct sum is skew-adjoint.
Isometries of the values which keep the signs of the operators keep those of the adjoints.  If the
former signs are complex ones, so are the latter.

## Main definition

* `FurtherProofs.InstantonKnot.AreAdjointSigns`: coherent signs of adjoint operators.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.adjoint`,
  `FurtherProofs.InstantonKnot.IsComplexFor.adjoint`: isometries and complex structures of the
  values for the adjoint operators.
* `FurtherProofs.InstantonKnot.IsSignedLine.exists_areAdjointSigns`: **these signs exist.**
* `FurtherProofs.InstantonKnot.AreAdjointSigns.eq_mul`: the sign of an adjoint operator.
* `FurtherProofs.InstantonKnot.AreAdjointSigns.eq_of_isTurn`: **isometries keep these signs.**
* `FurtherProofs.InstantonKnot.AreAdjointSigns.isMultiple_complexSigns`: complex signs.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H} {v v' : (H →L[ℝ] H)ˣ} {w : H →L[ℝ] H}

private theorem inner_fibreMul (b : ℝ →ᵇ H →L[ℝ] H) (f g : SquarePaths H) :
    ⟪fibreMul volume 2 (adjointTerm b) f, g⟫ = ⟪f, fibreMul volume 2 b g⟫ := by
  rw [← adjoint_fibreMul, ContinuousLinearMap.adjoint_inner_left]

/-- Terms which commute with an operator up to another term, and their adjoints. -/
private theorem adjoint_comm {a c a' c' : ℝ →ᵇ H →L[ℝ] H} (ha : a' = adjointTerm a)
    (hc : c' = -adjointTerm c)
    (h : ∀ f, R (fibreMul volume 2 a f + fibreMul volume 2 c (R f)) = fibreMul volume 2 a (R f))
    (f : SquarePaths H) :
    fibreMul volume 2 a' (adjoint R f) =
      adjoint R (fibreMul volume 2 a' f + fibreMul volume 2 c' (adjoint R f)) := by
  refine Eq.symm (ext_inner_right ℝ fun g => ?_)
  rw [ha, hc, map_neg, neg_apply, ← sub_eq_add_neg, ContinuousLinearMap.adjoint_inner_left,
    inner_sub_left, inner_fibreMul, inner_fibreMul, inner_fibreMul, ← h, map_add,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, inner_add_right,
    add_sub_cancel_right]

private theorem inv_eq_adjoint (hv : v'.1 = adjoint v⁻¹.1) : v'⁻¹.1 = adjoint v.1 := by
  have h1 : adjoint v.1 * v'.1 = 1 := by
    rw [hv]
    refine (ContinuousLinearMap.adjoint_comp v⁻¹.1 v.1).symm.trans ?_
    exact (congrArg adjoint v.inv_mul).trans (ContinuousLinearMap.adjoint_id)
  exact Units.inv_eq_of_mul_eq_one_left h1

/-- Isometries of the values which do not depend on the time are **turns for the adjoint
operator**. -/
theorem IsTurn.adjoint (h : IsTurn R (constTurn v) (.const ℝ w)) (hv : v'.1 = adjoint v⁻¹.1) :
    IsTurn (adjoint R) (constTurn v')
      (.const ℝ (ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1))) := by
  have h1 := inv_eq_adjoint hv
  refine ⟨fun f => ?_, (constTurn v')⁻¹.1, -((constTurn v')⁻¹.1 *
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1)) *
      (constTurn v')⁻¹.1), fun _ => v'.mul_inv, fun _ => v'.inv_mul, fun _ => ?_, fun f => ?_⟩
  · have h2 := h.comm_inv
    simp only [turnedUnknowns_apply] at h2
    refine adjoint_comm (BoundedContinuousFunction.ext fun _ => hv)
      (BoundedContinuousFunction.ext fun _ => ?_) h2 f
    change ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1) =
      -ContinuousLinearMap.adjoint (-(v⁻¹.1 * w * v⁻¹.1))
    rw [map_neg, neg_neg]
  · change v'.1 * -(v'⁻¹.1 * ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1) * v'⁻¹.1) +
      ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1) * v'⁻¹.1 = 0
    rw [mul_neg, ← mul_assoc, ← mul_assoc, v'.mul_inv, one_mul, neg_add_cancel]
  · have h2 (f : SquarePaths H) := (h.comm f).symm
    refine adjoint_comm (BoundedContinuousFunction.ext fun _ => h1)
      (BoundedContinuousFunction.ext fun _ => congrArg Neg.neg ?_) h2 f
    change v'⁻¹.1 * ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1) * v'⁻¹.1 = _
    rw [h1]
    refine (congrArg (· * ContinuousLinearMap.adjoint v.1)
      (ContinuousLinearMap.adjoint_comp (v⁻¹.1 * w * v⁻¹.1) v.1).symm).trans
        ((ContinuousLinearMap.adjoint_comp v.1 (v⁻¹.1 * w * v⁻¹.1 * v.1)).symm.trans
          (congrArg ContinuousLinearMap.adjoint ?_))
    change v.1 * (v⁻¹.1 * w * v⁻¹.1 * v.1) = w
    rw [mul_assoc, v.inv_mul, mul_one, ← mul_assoc, v.mul_inv, one_mul]

/-- The adjoint of a turned term. -/
private theorem adjointTerm_mul_sub_mul (hv : v'.1 = adjoint v⁻¹.1) :
    adjointTerm (((constTurn v).1 * b - BoundedContinuousFunction.const ℝ w) *
      (constTurn v)⁻¹.1) = ((constTurn v').1 * adjointTerm b - BoundedContinuousFunction.const ℝ
        (ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1))) * (constTurn v')⁻¹.1 := by
  refine BoundedContinuousFunction.ext fun t => ?_
  change ContinuousLinearMap.adjoint ((v.1 * b t - w) * v⁻¹.1) =
    (v'.1 * ContinuousLinearMap.adjoint (b t) -
      ContinuousLinearMap.adjoint (v⁻¹.1 * w * v⁻¹.1)) * v'⁻¹.1
  have h1 (A B : H →L[ℝ] H) : ContinuousLinearMap.adjoint A * ContinuousLinearMap.adjoint B =
    ContinuousLinearMap.adjoint (B * A) := (ContinuousLinearMap.adjoint_comp B A).symm
  rw [inv_eq_adjoint hv, hv, h1, ← map_sub, h1]
  refine congrArg ContinuousLinearMap.adjoint ?_
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, v.mul_inv, one_mul]

omit [CompleteSpace H] in
/-- Operators with turned terms, after the unknowns are turned. -/
private theorem greenOperator_turned_unknowns (hv : IsTurn R (constTurn v) (.const ℝ w))
    (f : SquarePaths H) :
    greenOperator R (((constTurn v).1 * b - BoundedContinuousFunction.const ℝ w) *
      (constTurn v)⁻¹.1) (hv.unknowns f) = turnValues (constTurn v) (greenOperator R b f) := by
  have h1 : R (hv.unknowns f) = fibreMul volume 2 (constTurn v).1 (R f) := (hv.comm f).symm
  change hv.unknowns f + fibreMul volume 2 (((constTurn v).1 * b -
    BoundedContinuousFunction.const ℝ w) * (constTurn v)⁻¹.1) (R (hv.unknowns f)) =
      fibreMul volume 2 (constTurn v).1 (f + fibreMul volume 2 b (R f))
  rw [h1, ← fibreMul_mul, Units.inv_mul_cancel_right, map_sub, map_add, ← fibreMul_mul]
  change fibreMul volume 2 (constTurn v).1 f +
    fibreMul volume 2 (BoundedContinuousFunction.const ℝ w) (R f) +
      (fibreMul volume 2 ((constTurn v).1 * b) (R f) -
        fibreMul volume 2 (BoundedContinuousFunction.const ℝ w) (R f)) =
    fibreMul volume 2 (constTurn v).1 f + fibreMul volume 2 ((constTurn v).1 * b) (R f)
  abel

variable {p q : ℕ} {S₁ : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
  {S₂ : SquarePaths H × (Fin q → ℝ) →L[ℝ] SquarePaths H × (Fin p → ℝ)}

private theorem inner_turnValues (hv : v'.1 = adjoint v⁻¹.1) (f g : SquarePaths H) :
    ⟪turnValues (constTurn v') f, turnValues (constTurn v) g⟫ = ⟪f, g⟫ := by
  have h1 : (constTurn v').1 = adjointTerm (constTurn v)⁻¹.1 :=
    BoundedContinuousFunction.ext fun _ => hv
  change ⟪fibreMul volume 2 (constTurn v').1 f, _⟫ = _
  rw [h1, inner_fibreMul]
  exact congrArg (inner ℝ f) ((turnValues (constTurn v)).symm_apply_apply g)

private theorem carried_apply {E F U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F)
    (S : E × U →L[ℝ] F × V) (x : E) (p : U) :
    carried a b S (a x, p) = (b (S (x, p)).1, (S (x, p)).2) := by
  simp [carried]
  rfl

/-- **Turned operators** have turned adjoints. -/
theorem AreAdjoint.turned (h : AreAdjoint R b S₁ S₂) (hv : IsTurn R (constTurn v) (.const ℝ w))
    (hv' : v'.1 = adjoint v⁻¹.1) :
    AreAdjoint R (((constTurn v).1 * b - BoundedContinuousFunction.const ℝ w) * (constTurn v)⁻¹.1)
      (carried hv.unknowns (turnValues (constTurn v)) S₁)
      (carried (hv.adjoint hv').unknowns (turnValues (constTurn v')) S₂) := by
  obtain ⟨e, c, h1, h2⟩ := h
  have h3 := greenOperator_turned_unknowns (b := b) hv
  have h4 := greenOperator_turned_unknowns (b := adjointTerm b) (hv.adjoint hv')
  refine ⟨fun i => turnValues (constTurn v) (e i), fun j => turnValues (constTurn v') (c j),
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨f, hf⟩ := hv.unknowns.surjective x.1
    obtain ⟨_, y⟩ := x
    subst hf
    have h5 : R (hv.unknowns f) = turnValues (constTurn v) (R f) := (hv.comm f).symm
    refine (carried_apply _ _ _ _ _).trans ?_
    dsimp only
    rw [h1, h3, h5, map_add, map_sum]
    simp only [map_smul, inner_turnValues hv']
  · obtain ⟨f, hf⟩ := (hv.adjoint hv').unknowns.surjective x.1
    obtain ⟨_, y⟩ := x
    subst hf
    have h5 : adjoint R ((hv.adjoint hv').unknowns f) = turnValues (constTurn v') (adjoint R f) :=
      ((hv.adjoint hv').comm f).symm
    refine (carried_apply _ _ _ _ _).trans ?_
    dsimp only
    rw [h2, adjointTerm_mul_sub_mul hv', h4, h5, map_add, map_sum]
    simp only [map_smul, real_inner_comm (turnValues (constTurn v') (adjoint R f)),
      inner_turnValues hv', real_inner_comm (adjoint R f)]

/-- Operators with given unknowns and equations are adjoint. -/
private theorem areAdjoint_borderedBy (e : Fin p → SquarePaths H) (c : Fin q → SquarePaths H) :
    AreAdjoint R b (borderedBy (greenOperator R b) e (fun j => innerSL ℝ (c j) ∘L R) 0)
      (borderedBy (greenOperator (adjoint R) (adjointTerm b)) c
        (fun i => -(innerSL ℝ (e i) ∘L adjoint R)) 0) :=
  ⟨e, c, fun x => by simp [borderedBy_apply], fun x => by simp [borderedBy_apply]⟩

/-- **Adjoint operators** with further unknowns and equations exist. -/
theorem exists_areAdjoint (hR : Function.Injective R) (hb : (greenOperator R b).IsFredholm) :
    ∃ (p q : ℕ) (S₁ : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ))
      (S₂ : SquarePaths H × (Fin q → ℝ) →L[ℝ] SquarePaths H × (Fin p → ℝ)),
      AreAdjoint R b S₁ S₂ ∧ S₁.IsInvertible := by
  let g : SquarePaths H →ₗ[ℝ] SquarePaths H →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (SquarePaths H) (SquarePaths H) ℝ).flip R).toLinearMap ∘ₗ
      (innerSL ℝ).toLinearMap
  obtain ⟨p, q, e, c, h⟩ := exists_isInvertible_borderedBy hb (f := LinearMap.id)
    Function.surjective_id.denseRange (g := g) fun x hx => by
      have h1 : ⟪R x, R x⟫ = 0 := hx (R x)
      exact (injective_iff_map_eq_zero R).1 hR x (inner_self_eq_zero.1 h1)
  exact ⟨p, q, _, _, areAdjoint_borderedBy e c, h⟩

omit [CompleteSpace H] in
private theorem turnValues_turnValues (hvv : v.1 * v.1 = -1) :
    (turnValues (constTurn v)).toContinuousLinearMap ∘L
      (turnValues (constTurn v)).toContinuousLinearMap = -.id ℝ (SquarePaths H) := by
  have h1 : (constTurn v).1 * (constTurn v).1 = -1 := BoundedContinuousFunction.ext fun _ => hvv
  refine ContinuousLinearMap.ext fun f => ?_
  change fibreMul volume 2 (constTurn v).1 (fibreMul volume 2 (constTurn v).1 f) = -f
  rw [← fibreMul_mul, h1, map_neg, neg_apply, fibreMul_one]

omit [CompleteSpace H] in
private theorem unknowns_unknowns (hR : Function.Injective R)
    (hv : IsTurn R (constTurn v) (.const ℝ w)) (hvv : v.1 * v.1 = -1) :
    hv.unknowns.toContinuousLinearMap ∘L hv.unknowns.toContinuousLinearMap =
      -.id ℝ (SquarePaths H) := by
  refine ContinuousLinearMap.ext fun f => hR ?_
  have h1 (f : SquarePaths H) : R (hv.unknowns f) = turnValues (constTurn v) (R f) :=
    (hv.comm f).symm
  exact (h1 _).trans ((congrArg _ (h1 f)).trans
    ((DFunLike.congr_fun (turnValues_turnValues hvv) (R f)).trans (map_neg R f).symm))

omit [CompleteSpace H] in
/-- Operators with turned terms. -/
private theorem greenOperator_comp_unknowns (hv : IsTurn R (constTurn v) (.const ℝ w))
    (hvb : ((constTurn v).1 * b - BoundedContinuousFunction.const ℝ w) * (constTurn v)⁻¹.1 = b) :
    greenOperator R b ∘L hv.unknowns.toContinuousLinearMap =
      (turnValues (constTurn v)).toContinuousLinearMap ∘L greenOperator R b := by
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 := greenOperator_turned_unknowns (b := b) hv f
  rw [hvb] at h1
  exact h1

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

private theorem divNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

private theorem modNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).modNat = x :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, x))

/-- A complex structure of pairs of vectors. -/
private def pairsOf (v : (H →L[ℝ] H)ˣ) {m : ℕ} (u : Fin m → SquarePaths H) (i : Fin (m * 2)) :
    SquarePaths H :=
  if i.modNat = 0 then u i.divNat else turnValues (constTurn v) (u i.divNat)

omit [CompleteSpace H] in
private theorem pairsOf_part_one {m : ℕ} (u : Fin m → SquarePaths H) (a : Fin m) :
    pairsOf v u (part a 1) = turnValues (constTurn v) (pairsOf v u (part a 0)) := by
  simp [pairsOf, divNat_part, modNat_part]

/-- Equations which are given by pairs of vectors. -/
private theorem innerSL_pairsOf {R : PathOperator H} {m : ℕ} (u : Fin m → SquarePaths H)
    (hv : IsTurn R (constTurn v) (.const ℝ w)) (hv' : v.1 = adjoint v⁻¹.1) (a : Fin m) :
    innerSL ℝ (pairsOf v u (part a 0)) ∘L R = (innerSL ℝ (pairsOf v u (part a 1)) ∘L R) ∘L
      hv.unknowns.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [pairsOf_part_one]
  have h1 : R (hv.unknowns f) = turnValues (constTurn v) (R f) := (hv.comm f).symm
  exact (inner_turnValues hv' _ _).symm.trans (congrArg (inner ℝ _) h1.symm)

/-- **Complex linear operators and their adjoints.** -/
theorem exists_areAdjoint_pairs (hR : IsInverse R) (hb : (greenOperator R b).IsFredholm)
    (hv : IsTurn R (constTurn v) (.const ℝ w)) (hv' : v.1 = adjoint v⁻¹.1) (hvv : v.1 * v.1 = -1)
    (hvb : ((constTurn v).1 * b - BoundedContinuousFunction.const ℝ w) * (constTurn v)⁻¹.1 = b) :
    ∃ (m n : ℕ) (S₁ : SquarePaths H × (Fin (m * 2) → ℝ) →L[ℝ] SquarePaths H × (Fin (n * 2) → ℝ))
      (S₂ : SquarePaths H × (Fin (n * 2) → ℝ) →L[ℝ] SquarePaths H × (Fin (m * 2) → ℝ)),
      AreAdjoint R b S₁ S₂ ∧ S₁.IsInvertible ∧
      S₁ ∘L hv.unknowns.toContinuousLinearMap.prodMap (pairI (m * 2)) =
        (turnValues (constTurn v)).toContinuousLinearMap.prodMap (pairI (n * 2)) ∘L S₁ ∧
      S₂ ∘L (hv.adjoint hv').unknowns.toContinuousLinearMap.prodMap (pairI (n * 2)) =
        (turnValues (constTurn v)).toContinuousLinearMap.prodMap (pairI (m * 2)) ∘L S₂ := by
  have h1 := unknowns_unknowns hR.injective hv hvv
  have h2 := turnValues_turnValues hvv
  have h3 := greenOperator_comp_unknowns hv hvb
  obtain ⟨m, n, u, ω, -, hω, h⟩ := exists_isInvertible_borderedBy_pairs hb
    (J := hv.unknowns.toContinuousLinearMap)
    (J' := (turnValues (constTurn v)).toContinuousLinearMap) (DFunLike.congr_fun h1)
    (DFunLike.congr_fun h2) (DFunLike.congr_fun h3) (U := univ) dense_univ
    (W := range fun c => innerSL ℝ c ∘L R) fun x hx => by
      have h4 : ⟪R x, R x⟫ = 0 := hx _ ⟨R x, rfl⟩
      exact (injective_iff_map_eq_zero R).1 hR.injective x (inner_self_eq_zero.1 h4)
  choose c hc using hω
  refine ⟨m, n, _, _, areAdjoint_borderedBy (pairsOf v u) (pairsOf v c), ?_, ?_, ?_⟩
  · have h4 : (fun i : Fin (n * 2) => if i.modNat = 0 then ω i.divNat else
        -(ω i.divNat).comp hv.unknowns.toContinuousLinearMap) =
          fun j => innerSL ℝ (pairsOf v c j) ∘L R := by
      refine funext fun i => ?_
      by_cases hi : i.modNat = 0
      · rw [if_pos hi, ← hc, pairsOf, if_pos hi]
      · rw [if_neg hi, ← hc, pairsOf, if_neg hi]
        refine ContinuousLinearMap.ext fun f => ?_
        have h5 : R (hv.unknowns f) = turnValues (constTurn v) (R f) := (hv.comm f).symm
        refine (congrArg (fun y => -⟪c i.divNat, y⟫) h5).trans ?_
        have h6 : turnValues (constTurn v) (turnValues (constTurn v) (R f)) = -R f :=
          DFunLike.congr_fun h2 (R f)
        rw [← inner_turnValues hv', h6, inner_neg_right, neg_neg]
        rfl
    rw [h4] at h
    exact h
  · exact borderedBy_comp_pairI h1 h2 h3 (pairsOf_part_one u) (innerSL_pairsOf c hv hv')
  · have h4 := adjointTerm_mul_sub_mul (b := b) (w := w) hv'
    rw [hvb] at h4
    exact borderedBy_comp_pairI (unknowns_unknowns hR.adjoint.injective (hv.adjoint hv') hvv) h2
      (greenOperator_comp_unknowns (hv.adjoint hv') h4.symm) (pairsOf_part_one c) fun a => by
        rw [innerSL_pairsOf u (hv.adjoint hv') hv']
        rfl

variable {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}

omit [CompleteSpace H] in
/-- The limits of turned terms. -/
private theorem tendsto_turnedTerm_const {l : Filter ℝ} {β : H →L[ℝ] H}
    (h : Tendsto (fun t => b (σ * t)) l (𝓝 β)) :
    Tendsto (fun t => (((constTurn v).1 * b - BoundedContinuousFunction.const ℝ w) *
      (constTurn v)⁻¹.1) (σ * t)) l (𝓝 ((v.1 * β - w) * v⁻¹.1)) := by
  change Tendsto (fun t => (v.1 * b (σ * t) - w) * v⁻¹.1) l (𝓝 ((v.1 * β - w) * v⁻¹.1))
  exact ((tendsto_const_nhds.mul h).sub tendsto_const_nhds).mul tendsto_const_nhds

-- This theorem was called `IsSignedLine.exists_isGreenLine_adjoint`.  `Moves` has a theorem of that
-- name with a different statement, and neither statement replaces the other, so both are kept and
-- this one is renamed.
/-- **Signs of adjoint operators over a line.**  Turns which keep the signs of operators keep those
of their adjoints. -/
theorem IsSignedLine.exists_isGreenLine_adjoint_turns
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {d : 𝓛 → ZMod 2}
    (h₁ : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ R (β s) (β t)) σ₁) (hG : IsGreen R) (hR : IsInverse R)
    (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible)
    (hd : ∀ s t, HasParity (greenOperators σ R (β s) (β t)) (d s + d t)) :
    ∃ τ, IsGreenLine hσ (adjoint R) (fun s => adjoint (β s)) τ ∧
      (∀ {s t b p q S₁ S₂}, Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)) →
        Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)) → AreAdjoint (p := p) (q := q) R b S₁ S₂ →
          S₁.IsInvertible → σ₁ s t S₁ * τ s t S₂ = (-1) ^ (p + (d s).val * (p + q))) ∧
      ∀ {φ v v' w} (hv : IsTurn R (constTurn v) (.const ℝ w)) (hv' : v'.1 = adjoint v⁻¹.1),
        KeepsLine φ hv.unknowns (turnValues (constTurn v))
          (fun s t => greenOperators σ R (β s) (β t)) σ₁ →
        (∀ s, β (φ s) = (v.1 * β s - w) * v⁻¹.1 ∧ d (φ s) = d s) →
        KeepsLine φ (hv.adjoint hv').unknowns (turnValues (constTurn v'))
          (fun s t => greenHull σ (adjoint R) (adjoint (β s)) (adjoint (β t))) τ := by
  obtain ⟨σ₂, h2, h3⟩ := h₁.exists_adjoint hG hi hd
  have hi' (s) : (greenOperator (adjoint R) (.const ℝ (adjoint (β s)))).IsInvertible := by
    rw [← adjointTerm_const]
    exact isInvertible_greenOperator_adjoint (hi s)
  obtain ⟨τ, h4, h5⟩ := hG.adjoint.exists_isGreenLine hi' h2
  have h6 {s t b p q S₁ S₂} (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)))
      (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)))
      (hS : AreAdjoint (p := p) (q := q) R b S₁ S₂) (hSi : S₁.IsInvertible) :
      σ₁ s t S₁ * τ s t S₂ = (-1) ^ (p + (d s).val * (p + q)) := by
    rw [h5 s t S₂ ?_ (hS.isInvertible hSi), one_mul, h3 hb₀ hb₁ hS hSi]
    have hA := (adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous
    exact ⟨adjointTerm b, (hA.tendsto _).comp hb₀, (hA.tendsto _).comp hb₁, hS.corner_snd⟩
  refine ⟨τ, h4, h6, fun {φ v v' w} hv hv' hk hφ => ?_⟩
  refine .of_exists h4.isSignedLine.orients h4.isSignedLine.isOperatorClass (fun {s t T} hT => ?_)
    fun s t => ?_
  · have h7 (s) : adjoint (β (φ s)) =
        (v'.1 * adjoint (β s) - adjoint (v⁻¹.1 * w * v⁻¹.1)) * v'⁻¹.1 := by
      rw [(hφ s).1]
      exact DFunLike.congr_fun (adjointTerm_mul_sub_mul (b := .const ℝ (β s)) (w := w) hv') 0
    rw [h7, h7]
    exact (hv.adjoint hv').comp_comp_mem_of_const hT
  · obtain ⟨_, _, S, ⟨b, hb₀, hb₁, hb⟩, hS⟩ := (h₁.isOperatorClass s t).exists_isInvertible
    have hF : (corner S).IsFredholm := (PropertyP.isFredholm_of_prod hS).1
    rw [hb] at hF
    obtain ⟨p, q, S₁, S₂, hS, hSi⟩ := exists_areAdjoint hR.injective hF
    have h7 := tendsto_turnedTerm_const (v := v) (w := w) hb₀
    have h8 := tendsto_turnedTerm_const (v := v) (w := w) hb₁
    rw [← (hφ s).1] at h7
    rw [← (hφ t).1] at h8
    have h9 := h6 h7 h8 (hS.turned hv hv') (isInvertible_carried hSi)
    have hS₁ : corner S₁ ∈ greenOperators σ R (β s) (β t) := ⟨b, hb₀, hb₁, hS.corner_fst⟩
    rw [hk.sign_eq hS₁ hSi, (hφ s).2, ← h6 hb₀ hb₁ hS hSi] at h9
    have hA := (adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous
    refine ⟨q, p, S₂, ?_, hS.isInvertible hSi, ?_⟩
    · exact subset_hull _
        ⟨adjointTerm b, (hA.tendsto _).comp hb₀, (hA.tendsto _).comp hb₁, hS.corner_snd⟩
    · have h10 := (h₁.orients s t).mul_self hS₁ hSi
      linear_combination σ₁ s t S₁ * h9 - (τ (φ s) (φ t) (InstantonKnot.carried
        (hv.adjoint hv').unknowns (turnValues (constTurn v')) S₂) - τ s t S₂) * h10

end FurtherProofs.InstantonKnot
