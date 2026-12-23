/-
A perturbation of the equation of anti-self-duality in a second frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Sizes
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Perturbation.Basic

/-!
# Perturbations in a second frame

A perturbation for the frame `e` is one for every frame `f` such that the matrices of the two frames
in each other are bounded with all derivatives.  It may be multiplied by a bounded matrix of
functions.

## Main results

* `FurtherProofs.PropertyP.Perturbation.exists_inFrame_of_le`: with a bound of the majorant.
* `FurtherProofs.PropertyP.Perturbation.exists_inFrame`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Matrix

variable {M : Type*} (S : M → Matrix (Fin 3) (Fin 3) ℝ)

/-- A matrix of functions in front of a form. -/
private def matrixMul : (Fin 3 → M → ℍ[ℝ]) →ₗ[ℝ] Fin 3 → M → ℍ[ℝ] where
  toFun w i x := ∑ k, S x i k • w k x
  map_add' v w := by
    funext i x
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    funext i x
    simp only [Pi.smul_apply, Finset.smul_sum, smul_comm c, RingHom.id_apply]

private theorem matrixMul_apply (w : Fin 3 → M → ℍ[ℝ]) (i : Fin 3) (x : M) :
    matrixMul S w i x = ∑ k, S x i k • w k x := rfl

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {S : M → Matrix (Fin 3) (Fin 3) ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem contMDiff_matrixMul (hS : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => S x i j)
    {w : Fin 3 → M → ℍ[ℝ]} (hw : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (w j)) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (matrixMul S w i) :=
  (contMDiff_finsetSum fun j _ => (hS i j).smul (hw j) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ∑ k, S x i k • w k x)

/-- The estimates for the terms of a perturbation in a second frame. -/
private structure IsComparison (P : Perturbation (I := I) e q) (hf : IsLocalFrameOn I E ∞ f univ)
    (S : M → Matrix (Fin 3) (Fin 3) ℝ) (c κ : ℝ≥0) : Prop where
  isConnection {A : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q (formIn hf e A)
  contMDiff (i j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ fun x => S x i j
  one_le : 1 ≤ c
  eq : 2 * (c * c) = κ
  formSize_le {w : Fin 3 → M → ℍ[ℝ]} (x : M) : (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (w j)) →
    formSize (matrixMul S w) x ≤ c * formSize w x
  sum_le {w : Fin 3 → M → ℍ[ℝ]} (x : M) : (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (w j)) →
    ∑ k, formSize (fun i => frameDeriv f k (matrixMul S w i)) x ≤
      c * (formSize w x + ∑ k, formSize (fun i => frameDeriv e k (w i)) x)
  majorant_formSize_le {a : Fin 4 → M → ℍ[ℝ]} (x : M) : (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
    P.majorant.toFun (formSize (formIn hf e a)) x ≤ c * P.majorant.toFun (formSize a) x
  majorant_jetSize_le {a : Fin 4 → M → ℍ[ℝ]} (x : M) : (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
    P.majorant.toFun (jetSize e (formIn hf e a)) x ≤ c * P.majorant.toFun (jetSize f a) x
  exists_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (w : Fin 3 → M → ℍ[ℝ]) (x : M),
    (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (w j)) → orderSize f m (matrixMul S w) x ≤ C * orderSize e m w x
  exists_majorant_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (a : Fin 4 → M → ℍ[ℝ]) (x : M),
    (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
      P.majorant.toFun (orderSize e m (formIn hf e a)) x ≤
        C * P.majorant.toFun (orderSize f m a) x

namespace IsComparison

variable {P : Perturbation (I := I) e q} {hf : IsLocalFrameOn I E ∞ f univ} {c κ : ℝ≥0}
  {A B a b d : Fin 4 → M → ℍ[ℝ]} (h : IsComparison P hf S c κ) (x : M)
include h

private theorem mul_le : (c : ℝ≥0∞) * c ≤ κ := by
  rw [← h.eq]
  push_cast
  rw [two_mul]
  exact le_self_add

private theorem le : (c : ℝ≥0∞) ≤ κ :=
  (le_mul_of_one_le_left' (by exact_mod_cast h.one_le)).trans h.mul_le

private theorem mul_mul_le (u v : ℝ≥0∞) : c * (c * u * (c * v)) ≤ κ * u * (κ * v) :=
  calc _ = c * c * u * (c * v) := by ring
    _ ≤ _ := mul_le_mul' (mul_le_mul_left h.mul_le _) (mul_le_mul_left h.le _)

private theorem mul_sub_le {φ : M → ℍ[ℝ]} (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hq : IsTwisted q φ) :
    formSize (fun i y => φ y * matrixMul S (P.toFun (formIn hf e B)) i y -
        matrixMul S (P.toFun (formIn hf e A)) i y * φ y) x ≤
      κ * P.majorant.toFun (formSize fun i y => frameDeriv f i φ y + A i y * φ y - φ y * B i y)
        x := by
  have h1 : (fun i y => φ y * matrixMul S (P.toFun (formIn hf e B)) i y -
      matrixMul S (P.toFun (formIn hf e A)) i y * φ y) = matrixMul S fun i y =>
        φ y * P.toFun (formIn hf e B) i y - P.toFun (formIn hf e A) i y * φ y := by
    funext i y
    simp only [matrixMul_apply, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  have h2 : (fun i y => frameDeriv e i φ y + formIn hf e A i y * φ y - φ y * formIn hf e B i y) =
      formIn hf e fun i y => frameDeriv f i φ y + A i y * φ y - φ y * B i y := by
    funext i y
    simp only [frameDeriv_eq_sum_frameMatrix_smul hf e i φ, formIn, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  have hmul : ∀ {u v : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x * v x := fun hu hv =>
    contDiff_mul.comp_contMDiff (hu.prodMk_space hv)
  rw [h1]
  refine (h.formSize_le x fun j => (hmul hφ (P.contMDiff j (h.isConnection hB))).sub
    (hmul (P.contMDiff j (h.isConnection hA)) hφ)).trans ((mul_le_mul_right
      ((P.formSize_mul_sub_le x (h.isConnection hA) (h.isConnection hB) hφ hq).trans ?_) _).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left h.mul_le _)))
  rw [h2]
  exact h.majorant_formSize_le x fun j => ((contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn hf j) hφ).add (hmul (hA j).1 hφ)).sub (hmul hφ (hB j).1)

private theorem jetSize_le (hA : IsConnection I q A) :
    ∑ k, formSize (fun i => frameDeriv f k (matrixMul S (P.toFun (formIn hf e A)) i)) x ≤
      2 * c * P.bound + κ * P.majorant.toFun (jetSize f A) x := by
  have hA' := h.isConnection hA
  refine (h.sum_le x fun j => P.contMDiff j hA').trans ((mul_le_mul_right (add_le_add
    (P.formSize_le x hA') ((P.jetSize_le x hA').trans (add_le_add le_rfl
      (h.majorant_jetSize_le x fun j => (hA j).1)))) _).trans ?_)
  rw [← add_assoc, ← two_mul, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (c : ℝ≥0∞) 2]
  exact add_le_add le_rfl (mul_le_mul_left h.mul_le _)

private theorem deriv_le (hA : IsConnection I q A) (ha : IsConnection I q a) :
    formSize (matrixMul S (P.deriv (formIn hf e A) (formIn hf e a))) x ≤
      κ * P.majorant.toFun (formSize a) x :=
  (h.formSize_le x fun j => P.contMDiff_deriv j (h.isConnection hA) (h.isConnection ha)).trans
    ((mul_le_mul_right ((P.formSize_deriv_le x (h.isConnection hA) (h.isConnection ha)).trans
      (h.majorant_formSize_le x fun j => (ha j).1)) _).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left h.mul_le _)))

private theorem sub_le (hA : IsConnection I q A) (ha : IsConnection I q a) :
    formSize (matrixMul S (P.toFun (formIn hf e (A + a))) - matrixMul S (P.toFun (formIn hf e A)) -
        matrixMul S (P.deriv (formIn hf e A) (formIn hf e a))) x ≤
      (κ * P.majorant.toFun (formSize a) x) ^ 2 := by
  have hA' := h.isConnection hA
  have ha' := h.isConnection ha
  rw [formIn_add hf, ← map_sub, ← map_sub]
  refine (h.formSize_le x fun j => ((P.contMDiff j (hA'.add ha')).sub (P.contMDiff j hA')).sub
    (P.contMDiff_deriv j hA' ha')).trans ((mul_le_mul_right ((P.formSize_sub_le x hA' ha').trans
      (pow_le_pow_left' (h.majorant_formSize_le x fun j => (ha j).1) 2)) _).trans ?_)
  rw [sq, sq]
  exact h.mul_mul_le _ _

private theorem deriv_sub_le (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hb : IsConnection I q b) :
    formSize (matrixMul S (P.deriv (formIn hf e (A + b)) (formIn hf e a)) -
        matrixMul S (P.deriv (formIn hf e A) (formIn hf e a))) x ≤
      κ * P.majorant.toFun (formSize b) x * (κ * P.majorant.toFun (formSize a) x) := by
  have hA' := h.isConnection hA
  have ha' := h.isConnection ha
  have hb' := h.isConnection hb
  rw [formIn_add hf, ← map_sub]
  refine (h.formSize_le x fun j => (P.contMDiff_deriv j (hA'.add hb') ha').sub
    (P.contMDiff_deriv j hA' ha')).trans ((mul_le_mul_right
      ((P.formSize_deriv_sub_le x hA' ha' hb').trans (mul_le_mul'
        (h.majorant_formSize_le x fun j => (hb j).1)
        (h.majorant_formSize_le x fun j => (ha j).1))) _).trans (h.mul_mul_le _ _))

private theorem jetSize_deriv_le (hA : IsConnection I q A) (ha : IsConnection I q a) :
    ∑ k, formSize (fun i => frameDeriv f k
        (matrixMul S (P.deriv (formIn hf e A) (formIn hf e a)) i)) x ≤
      κ * P.majorant.toFun (jetSize f a) x +
        κ * P.majorant.toFun (jetSize f A) x * (κ * P.majorant.toFun (formSize a) x) := by
  have hA' := h.isConnection hA
  have ha' := h.isConnection ha
  have h1 := h.majorant_formSize_le x fun j => (ha j).1
  have h2 : P.majorant.toFun (formSize a) x ≤ P.majorant.toFun (jetSize f a) x :=
    P.majorant.mono (fun y => le_self_add) x
  refine (h.sum_le x fun j => P.contMDiff_deriv j hA' ha').trans ((mul_le_mul_right (add_le_add
    ((P.formSize_deriv_le x hA' ha').trans (h1.trans (mul_le_mul_right h2 _)))
    ((P.jetSize_deriv_le x hA' ha').trans (add_le_add
      (h.majorant_jetSize_le x fun j => (ha j).1)
      (mul_le_mul' (h.majorant_jetSize_le x fun j => (hA j).1) h1)))) _).trans ?_)
  rw [← add_assoc, ← two_mul, mul_add]
  refine add_le_add (le_of_eq ?_) (h.mul_mul_le _ _)
  rw [← h.eq]
  push_cast
  ring

private theorem secondDifference_le (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hb : IsConnection I q b) (hd : IsConnection I q d) :
    formSize (matrixMul S (P.deriv (formIn hf e (A + b + d)) (formIn hf e a)) -
        matrixMul S (P.deriv (formIn hf e (A + b)) (formIn hf e a)) -
        matrixMul S (P.deriv (formIn hf e (A + d)) (formIn hf e a)) +
        matrixMul S (P.deriv (formIn hf e A) (formIn hf e a))) x ≤
      κ * P.majorant.toFun (formSize b) x * (κ * P.majorant.toFun (formSize d) x) *
        (κ * P.majorant.toFun (formSize a) x) := by
  have hA' := h.isConnection hA
  have ha' := h.isConnection ha
  have hb' := h.isConnection hb
  have hd' := h.isConnection hd
  rw [formIn_add hf, formIn_add hf, formIn_add hf, ← map_sub, ← map_sub, ← map_add]
  refine (h.formSize_le x fun j => (((P.contMDiff_deriv j ((hA'.add hb').add hd') ha').sub
    (P.contMDiff_deriv j (hA'.add hb') ha')).sub (P.contMDiff_deriv j (hA'.add hd') ha')).add
      (P.contMDiff_deriv j hA' ha')).trans ((mul_le_mul_right
        ((P.formSize_secondDifference_le x hA' ha' hb' hd').trans (mul_le_mul' (mul_le_mul'
          (h.majorant_formSize_le x fun j => (hb j).1) (h.majorant_formSize_le x fun j => (hd j).1))
          (h.majorant_formSize_le x fun j => (ha j).1))) _).trans ((mul_assoc _ _ _).symm.trans_le
            (mul_le_mul' (h.mul_mul_le _ _) (mul_le_mul_left h.le _))))

omit x in
/-- The averages of the derivatives with one constant for all orders. -/
private theorem exists_le (m : ℕ) : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ i ≤ m, ∀ (a : Fin 4 → M → ℍ[ℝ]) (x : M)
    (r : ℝ≥0), IsConnection I q a → κ * P.majorant.toFun (orderSize f i a) x ≤ r →
      P.majorant.toFun (orderSize e i (formIn hf e a)) x ≤ (C * r : ℝ≥0) := by
  choose C hC using h.exists_majorant_le
  have h0 : (1 : ℝ≥0∞) ≤ κ := (show (1 : ℝ≥0∞) ≤ c by exact_mod_cast h.one_le).trans h.le
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), C i, le_self_add, fun i hi a x r ha hr => ?_⟩
  refine (hC i a x fun j => (ha j).1).trans ?_
  rw [ENNReal.coe_mul]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_left (Finset.single_le_sum (f := C)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))) ?_
  exact (le_mul_of_one_le_left' h0).trans hr

omit x in
private theorem orderSize_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (A : Fin 4 → M → ℍ[ℝ]) (x : M) (R : ℝ≥0), IsConnection I q A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → κ * P.majorant.toFun (orderSize f i A) x ≤ R ^ i) →
      orderSize f m (matrixMul S (P.toFun (formIn hf e A))) x ≤ C * R ^ m := by
  obtain ⟨C, hC⟩ := P.orderSize_le m he
  obtain ⟨D, hD⟩ := h.exists_orderSize_le m
  obtain ⟨Q, hQ, hQ'⟩ := h.exists_le m
  refine ⟨D * (C * Q ^ m), fun A x R hA hR hx => (hD _ x fun j =>
    P.contMDiff j (h.isConnection hA)).trans ?_⟩
  refine (mul_le_mul_right (hC _ x (Q * R) (h.isConnection hA) (one_le_mul hQ hR)
    fun i h1 h2 => ?_) _).trans (le_of_eq ?_)
  · refine (hQ' i h2 A x (R ^ i) hA (by exact_mod_cast hx i h1 h2)).trans ?_
    rw [← ENNReal.coe_pow, mul_pow]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_self_pow₀ hQ (by lia)) _)
  · push_cast
    ring

omit x in
private theorem orderSize_deriv_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (A a : Fin 4 → M → ℍ[ℝ]) (x : M) (R B : ℝ≥0),
    IsConnection I q A → IsConnection I q a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → κ * P.majorant.toFun (orderSize f i A) x ≤ R ^ i) →
    (∀ i ≤ m, κ * P.majorant.toFun (orderSize f i a) x ≤ B * R ^ i) →
      orderSize f m (matrixMul S (P.deriv (formIn hf e A) (formIn hf e a))) x ≤ C * B * R ^ m := by
  obtain ⟨C, hC⟩ := P.orderSize_deriv_le m he
  obtain ⟨D, hD⟩ := h.exists_orderSize_le m
  obtain ⟨Q, hQ, hQ'⟩ := h.exists_le m
  refine ⟨D * (C * Q * Q ^ m), fun A a x R B hA ha hR hx hx' => (hD _ x fun j =>
    P.contMDiff_deriv j (h.isConnection hA) (h.isConnection ha)).trans ?_⟩
  refine (mul_le_mul_right (hC _ _ x (Q * R) (Q * B) (h.isConnection hA) (h.isConnection ha)
    (one_le_mul hQ hR) (fun i h1 h2 => ?_) fun i h1 => ?_) _).trans (le_of_eq ?_)
  · refine (hQ' i h2 A x (R ^ i) hA (by exact_mod_cast hx i h1 h2)).trans ?_
    rw [← ENNReal.coe_pow, mul_pow]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_self_pow₀ hQ (by lia)) _)
  · refine (hQ' i h1 a x (B * R ^ i) ha (by exact_mod_cast hx' i h1)).trans ?_
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, mul_pow, ← mul_assoc]
    exact ENNReal.coe_le_coe.2 (mul_le_mul_right (le_mul_of_one_le_left' (one_le_pow₀ hQ)) _)
  · push_cast
    ring

end IsComparison

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The volume of a frame in which the first one has a bounded matrix. -/
private theorem exists_frameVolume_le (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, ∃ C : ℝ≥0, ∀ x, ‖frameMatrix hf e x i j‖₊ ≤ C) :
    ∃ c : ℝ≥0, 1 ≤ c ∧ frameVolume f ≤ (c : ℝ≥0∞) • frameVolume e := by
  choose C hC using hR
  set b : ℝ := ∑ i, ∑ j, (C i j : ℝ)
  have hb : ∀ x i j, |frameMatrix hf e x i j| ≤ b := fun x i j =>
    (show |frameMatrix hf e x i j| ≤ C i j from hC i j x).trans
      ((Finset.single_le_sum (f := fun j => (C i j : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (C i j : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ i)))
  refine ⟨1 + (24 * b ^ 4).toNNReal, le_self_add, ?_⟩
  rw [frameVolume_eq_withDensity_frameRatio he hf, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  have h1 : (frameMatrix he f x).det * (frameMatrix hf e x).det = 1 := by
    rw [← Matrix.det_mul, frameMatrix_mul_symm he hf, Matrix.det_one]
  have h2 : frameRatio he f x = |(frameMatrix hf e x).det| := by
    rw [frameRatio, inv_eq_iff_eq_inv, ← one_div, eq_div_iff, ← abs_mul, h1, abs_one]
    exact abs_ne_zero.2 fun h3 => by simp [h3] at h1
  have h3 := Matrix.det_le (A := frameMatrix hf e x) (abv := AbsoluteValue.abs) (x := b) (hb x)
  rw [ENNReal.coe_add]
  refine le_add_left (ENNReal.ofReal_le_ofReal (h2.trans_le (h3.trans_eq ?_)))
  norm_num [Nat.factorial]

/-- The perturbation in the second frame. -/
private def IsComparison.perturbation {P : Perturbation (I := I) e q}
    {hf : IsLocalFrameOn I E ∞ f univ} {c κ : ℝ≥0} (h : IsComparison P hf S c κ)
    (he : IsLocalFrameOn I E ∞ e univ) (hSg : ∀ (g : G) x, S (g • x) = S x) {v v' : ℝ≥0}
    (hν : frameVolume f ≤ (v : ℝ≥0∞) • frameVolume e)
    (hμ : frameVolume e ≤ (v' : ℝ≥0∞) • frameVolume f) (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (hj : ∀ a : Fin 4 → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ x,
      jetSize e a x ≤ c * jetSize f a x) : Perturbation (I := I) f q where
  toFun A := matrixMul S (P.toFun (formIn hf e A))
  deriv A a := matrixMul S (P.deriv (formIn hf e A) (formIn hf e a))
  majorant := κ • P.majorant.change hν hμ hv hv'
  bound := 2 * c * P.bound + κ * (v * (P.bound * (c * v')))
  support := P.support
  contMDiff i hA := contMDiff_matrixMul h.contMDiff (fun k => P.contMDiff k (h.isConnection hA)) i
  re_eq_zero {A} i x hA := by
    have h1 : realPart (∑ k, S x i k • P.toFun (formIn hf e A) k x) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun k _ => by
        rw [map_smul, realPart_apply, P.re_eq_zero k x (h.isConnection hA), smul_zero]
    exact h1
  isTwisted i hA g x := by
    simp only [matrixMul_apply, hSg, P.isTwisted _ (h.isConnection hA) g x, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  eq_zero i x hx := by
    rw [matrixMul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [P.eq_zero k hx, smul_zero]
  gaugeTransform {A u} i x hA hu := by
    simp only [matrixMul_apply, ← gaugeTransform_formIn hf e u A,
      P.gaugeTransform _ x (h.isConnection hA) hu, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  formSize_mul_sub_le x hA hB hφ hq := by
    rw [Majorant.smul_toFun]
    exact h.mul_sub_le x hA hB hφ hq
  formSize_le x hA := by
    refine (h.formSize_le x fun k => P.contMDiff k (h.isConnection hA)).trans
      ((mul_le_mul_right (P.formSize_le x (h.isConnection hA)) _).trans ?_)
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 (by rw [mul_assoc, two_mul, add_assoc]; exact le_self_add)
  jetSize_le x hA := by
    rw [Majorant.smul_toFun, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
    exact (h.jetSize_le x hA).trans (add_le_add le_self_add le_rfl)
  contMDiff_deriv i hA ha := contMDiff_matrixMul h.contMDiff
    (fun k => P.contMDiff_deriv k (h.isConnection hA) (h.isConnection ha)) i
  deriv_add hA ha hb := by
    rw [formIn_add hf, P.deriv_add (h.isConnection hA) (h.isConnection ha) (h.isConnection hb),
      map_add]
  deriv_smul r hA ha := by
    rw [formIn_smul hf, P.deriv_smul r (h.isConnection hA) (h.isConnection ha), map_smul]
  formSize_deriv_le x hA ha := by
    rw [Majorant.smul_toFun]
    exact h.deriv_le x hA ha
  formSize_sub_le x hA ha := by
    rw [Majorant.smul_toFun]
    exact h.sub_le x hA ha
  formSize_deriv_sub_le x hA ha hb := by
    simp only [Majorant.smul_toFun]
    exact h.deriv_sub_le x hA ha hb
  jetSize_deriv_le x hA ha := by
    simp only [Majorant.smul_toFun]
    exact h.jetSize_deriv_le x hA ha
  formSize_secondDifference_le x hA ha hb hd := by
    simp only [Majorant.smul_toFun]
    exact h.secondDifference_le x hA ha hb hd
  exists_isCompact hK := by
    obtain ⟨L, hL, h⟩ := P.exists_isCompact hK
    refine ⟨L, hL, fun g g' hg x hx => ?_⟩
    rw [Majorant.smul_toFun, Majorant.smul_toFun]
    show (κ : ℝ≥0∞) * P.majorant.toFun g x = κ * P.majorant.toFun g' x
    rw [h g g' hg hx]
  eLpNorm_six_le {a} ha := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := κ)
      (g := P.majorant.toFun (formSize a)) (ae_of_all _ fun x => le_rfl) 6).trans ?_
    have h1 : eLpNorm (jetSize e a) 2 (frameVolume e) ≤
        c * (v' * eLpNorm (jetSize f a) 2 (frameVolume f)) := by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := c)
        (g := jetSize f a) (ae_of_all _ fun x => hj a (fun j => (ha j).1) x) 2).trans ?_
      rw [ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_right (eLpNorm_le_mul_of_le_smul hμ hv' (by norm_num) _) _
    rw [ENNReal.smul_def, smul_eq_mul]
    refine (mul_le_mul_right ((eLpNorm_le_mul_of_le_smul hν hv (by norm_num) _).trans
      (mul_le_mul_right ((P.eLpNorm_six_le ha).trans (mul_le_mul_right h1 _)) _)) _).trans ?_
    push_cast
    rw [add_mul]
    exact (le_of_eq (by ring)).trans le_add_self
  orderSize_le m _ := h.orderSize_le he m
  orderSize_deriv_le m _ := h.orderSize_deriv_le he m

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **A perturbation in a second frame**, with a bounded invariant matrix of functions in front and
an explicit bound of its majorant. -/
theorem Perturbation.exists_inFrame_of_le (P : Perturbation (I := I) e q) (ht : IsTwist e q)
    (ht' : IsTwist f q) (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he f x i j)
    (hR' : ∀ i j, IsBoundedFunction e fun x => frameMatrix hf e x i j)
    (hS : ∀ i j, IsBoundedFunction e fun x => S x i j) (hSg : ∀ (g : G) x, S (g • x) = S x)
    {c v v' : ℝ≥0} (hc : 1 ≤ c) (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (hν : frameVolume f ≤ (v : ℝ≥0∞) • frameVolume e)
    (hμ : frameVolume e ≤ (v' : ℝ≥0∞) • frameVolume f)
    (hcS : ∀ m ≤ 1, ∀ (w : Fin 3 → M → ℍ[ℝ]) (x : M), (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (w j)) →
      orderSize f m (fun i y => ∑ k, S y i k • w k y) x ≤ c * orderSize e m w x)
    (hcR : ∀ m ≤ 1, ∀ (a : Fin 4 → M → ℍ[ℝ]) (x : M), (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
      orderSize e m a x ≤ c * orderSize f m a x ∧
        orderSize e m (formIn hf e a) x ≤ c * orderSize f m a x) :
    ∃ P' : Perturbation (I := I) f q, P'.support = P.support ∧
      (P.HasCompactDomain → P'.HasCompactDomain) ∧
      (∀ A, IsConnection I q A → ∀ i x,
        P'.toFun (formIn he f A) i x = ∑ k, S x i k • P.toFun A k x) ∧
      (∀ A a, IsConnection I q A → IsConnection I q a → ∀ i x,
        P'.deriv (formIn he f A) (formIn he f a) i x = ∑ k, S x i k • P.deriv A a k x) ∧
      P'.majorant.bound = 2 * (c * c) * (v * (P.majorant.bound * v')) := by
  have hma : ∀ m (C : ℝ≥0) (a : Fin 4 → M → ℍ[ℝ]), (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
      (∀ x, orderSize e m (formIn hf e a) x ≤ C * orderSize f m a x) → ∀ x,
        P.majorant.toFun (orderSize e m (formIn hf e a)) x ≤
          C * P.majorant.toFun (orderSize f m a) x := fun m C a ha h x =>
    (P.majorant.mono h x).trans_eq
      (congrFun (P.majorant.smul C (measurable_orderSize hf m ha)) x)
  have h : IsComparison P hf S c (2 * (c * c)) :=
    { isConnection := fun hA => hA.formIn ht' ht hf he
      contMDiff := fun i j => (hS i j).contMDiff
      one_le := hc
      eq := rfl
      formSize_le := fun x hw => hcS 0 zero_le_one _ x hw
      sum_le := fun x hw => le_add_self.trans (hcS 1 le_rfl _ x hw)
      majorant_formSize_le := fun x ha =>
        hma 0 c _ ha (fun x => (hcR 0 zero_le_one _ x ha).2) x
      majorant_jetSize_le := fun x ha => hma 1 c _ ha (fun x => (hcR 1 le_rfl _ x ha).2) x
      exists_orderSize_le := fun m => by
        obtain ⟨C, hC⟩ := exists_orderSize_le_of_frame (κ := Fin 3) he hf hR m
        obtain ⟨D, hD⟩ := exists_orderSize_sum_smul_le he m hS
        refine ⟨C * D, fun w x hw => (hC _ (contMDiff_matrixMul (fun i j => (hS i j).contMDiff) hw)
          x).trans ?_⟩
        rw [ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (hD w hw x) _
      exists_majorant_le := fun m => by
        obtain ⟨C, hC⟩ := exists_orderSize_ge_of_frame (κ := Fin 4) he hf hR' m
        obtain ⟨D, hD⟩ := exists_orderSize_sum_smul_le he m hR'
        refine ⟨D * C, fun a x ha => hma m _ a ha (fun x => ?_) x⟩
        rw [ENNReal.coe_mul, mul_assoc]
        exact (hD a ha x).trans (mul_le_mul_right (hC a ha x) _) }
  refine ⟨h.perturbation he hSg hν hμ hv hv' fun a ha x => (hcR 1 le_rfl a x ha).1, rfl, ?_,
    fun A hA i x => ?_, fun A a hA ha i x => ?_, rfl⟩
  · rintro ⟨L, hL, h⟩
    exact ⟨L, hL, fun g g' hg => congrArg (fun (u : M → ℝ≥0∞) x =>
      ((2 * (c * c) : ℝ≥0) : ℝ≥0∞) * u x) (h g g' hg)⟩
  · show matrixMul S (P.toFun (formIn hf e (formIn he f A))) i x = _
    rw [formIn_formIn hf he, matrixMul_apply]
  · show matrixMul S (P.deriv (formIn hf e (formIn he f A)) (formIn hf e (formIn he f a))) i x = _
    rw [formIn_formIn hf he, formIn_formIn hf he, matrixMul_apply]

/-- **A perturbation in a second frame**, with a bounded invariant matrix of functions in front. -/
theorem Perturbation.exists_inFrame (P : Perturbation (I := I) e q) (ht : IsTwist e q)
    (ht' : IsTwist f q) (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he f x i j)
    (hR' : ∀ i j, IsBoundedFunction e fun x => frameMatrix hf e x i j)
    (hS : ∀ i j, IsBoundedFunction e fun x => S x i j) (hSg : ∀ (g : G) x, S (g • x) = S x) :
    ∃ P' : Perturbation (I := I) f q, P'.support = P.support ∧
      (P.HasCompactDomain → P'.HasCompactDomain) ∧
      (∀ A, IsConnection I q A → ∀ i x,
        P'.toFun (formIn he f A) i x = ∑ k, S x i k • P.toFun A k x) ∧
      ∀ A a, IsConnection I q A → IsConnection I q a → ∀ i x,
        P'.deriv (formIn he f A) (formIn he f a) i x = ∑ k, S x i k • P.deriv A a k x := by
  choose C hC using exists_orderSize_ge_of_frame (κ := Fin 4) he hf hR'
  choose D hD using fun m => exists_orderSize_sum_smul_le he m hR'
  choose C' hC' using exists_orderSize_le_of_frame (κ := Fin 3) he hf hR
  choose D' hD' using fun m => exists_orderSize_sum_smul_le he m hS
  obtain ⟨v, hv, hν⟩ := exists_frameVolume_le he hf fun i j => (hR' i j).exists_le []
  obtain ⟨v', hv', hμ⟩ := exists_frameVolume_le hf he fun i j => (hR i j).exists_le []
  set c : ℝ≥0 := 1 + ∑ m ∈ Finset.range 2, (C m + D m * C m + C' m * D' m)
  have hc : ∀ m ≤ 1, C m + D m * C m + C' m * D' m ≤ c := fun m hm =>
    (Finset.single_le_sum (f := fun m => C m + D m * C m + C' m * D' m) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).trans le_add_self
  obtain ⟨P', h1, h2, h3, h4, -⟩ := P.exists_inFrame_of_le ht ht' he hf hR hR' hS hSg
    (c := c) le_self_add hv hv' hν hμ (fun m hm w x hw => by
      refine (hC' m _ (contMDiff_matrixMul (fun i j => (hS i j).contMDiff) hw) x).trans
        ((mul_le_mul_right (hD' m w hw x) _).trans ?_)
      rw [← mul_assoc, ← ENNReal.coe_mul]
      exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_add_self.trans (hc m hm))) _)
    fun m hm a x ha => ⟨(hC m a ha x).trans (mul_le_mul_left (ENNReal.coe_le_coe.2
      ((le_self_add.trans le_self_add).trans (hc m hm))) _), by
        refine (hD m a ha x).trans ((mul_le_mul_right (hC m a ha x) _).trans ?_)
        rw [← mul_assoc, ← ENNReal.coe_mul]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2
          ((le_add_self.trans le_self_add).trans (hc m hm))) _⟩
  exact ⟨P', h1, h2, h3, h4⟩

end FurtherProofs.PropertyP
