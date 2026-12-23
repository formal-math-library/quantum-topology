/-
The operators of the quasi-R-matrix between a vector and a form.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.TopComponent

/-!
# Legs of the quasi-R-matrix

A mode of the quasi-R-matrix acts on `V ⊗ W`; a vector and a form of `W` leave an operator on `V`, a
leg.  The legs are natural in `V` and inherit the relations of the modes with the `e_o`.

## Main statements

* `FurtherNotions.TransferMatrix.leg_relation_some`, `leg_relation_none`: the relations with the `e_o`.
* `FurtherNotions.TransferMatrix.thetaMode_map`: the legs are natural.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer

namespace FurtherNotions.TransferMatrix

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] {W : TypeOneModule C q}

omit [Fintype I] [DecidableEq I] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] in
/-- The operator on `V` between a vector and a form of `W` of an operator on `V ⊗ W`. -/
noncomputable def leg (T : End ℂ (V ⊗[ℂ] W)) : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] W →ₗ[ℂ] End ℂ V :=
  LinearMap.mk₂ ℂ (fun ψ w => (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ψ.lTensor V ∘ₗ T ∘ₗ
    (TensorProduct.mk ℂ V W).flip w)
    (fun ψ ψ' w => by simp [LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add])
    (fun c ψ w => by simp [LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul])
    (fun ψ w w' => by simp [LinearMap.comp_add])
    (fun c ψ w => by simp [LinearMap.comp_smul])

omit [Fintype I] [DecidableEq I] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] in
/-- The value of `leg`. -/
theorem leg_apply (T : End ℂ (V ⊗[ℂ] W)) (ψ : W →ₗ[ℂ] ℂ) (w : W) (v : V) :
    leg T ψ w v = TensorProduct.rid ℂ V (ψ.lTensor V (T (v ⊗ₜ w))) := rfl

omit [Fintype I] [DecidableEq I] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] in
/-- The legs of a sum. -/
theorem leg_add (S T : End ℂ (V ⊗[ℂ] W)) (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    leg (S + T) ψ w = leg S ψ w + leg T ψ w :=
  LinearMap.ext fun v => by simp [leg_apply]

/-- The legs of a product with an element of the algebras on the right. -/
theorem leg_mul_pairEnd (T : End ℂ (V ⊗[ℂ] W)) (a : borel C q) (x : QuantumLoop C q)
    (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    leg (T * pairEnd V W (a ⊗ₜ x)) ψ w = leg T ψ (W.loopEnd x w) * Algebra.lsmul ℂ ℂ V a :=
  LinearMap.ext fun v => by simp [leg_apply, pairEnd_tmul]

/-- The legs of a product with an element of the algebras on the left. -/
theorem leg_pairEnd_mul (T : End ℂ (V ⊗[ℂ] W)) (a : borel C q) (x : QuantumLoop C q)
    (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    leg (pairEnd V W (a ⊗ₜ x) * T) ψ w = Algebra.lsmul ℂ ℂ V a * leg T (ψ ∘ₗ W.loopEnd x) w := by
  have h : ((TensorProduct.rid ℂ V).toLinearMap ∘ₗ ψ.lTensor V) ∘ₗ pairEnd V W (a ⊗ₜ x) =
      Algebra.lsmul ℂ ℂ V a ∘ₗ (TensorProduct.rid ℂ V).toLinearMap ∘ₗ
        (ψ ∘ₗ W.loopEnd x).lTensor V :=
    TensorProduct.ext' fun v w => by
      simp only [LinearMap.comp_apply, pairEnd_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, Algebra.lsmul_coe]
      exact smul_comm _ _ _
  exact LinearMap.ext fun v => LinearMap.congr_fun h (T (v ⊗ₜ w))

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- The relation of the legs of the modes with `e_i`. -/
theorem leg_relation_some (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (i : I) (m : ℕ) (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    leg (thetaMode V W Θ m) ψ (W.loopEnd (Borel.e C q i) w) +
        leg (thetaMode V W Θ m) ψ (W.loopEnd (Borel.k C q (-1) i) w) *
          Algebra.lsmul ℂ ℂ V (Borel.e C q i) =
      leg (thetaMode V W Θ m) (ψ ∘ₗ W.loopEnd (Borel.e C q i)) w +
        Algebra.lsmul ℂ ℂ V (Borel.e C q i) *
          leg (thetaMode V W Θ m) (ψ ∘ₗ W.loopEnd (Borel.k C q 1 i)) w := by
  have h := congrArg (leg · ψ w) (thetaMode_relation_some (V := V) (W := W) hC hq hΘ i m)
  simpa only [leg_add, leg_mul_pairEnd, leg_pairEnd_mul, map_one, mul_one, one_mul] using h

/-- The relation of the legs of the modes with `e_0`. -/
theorem leg_relation_none (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (m : ℕ) (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    leg (thetaMode V W Θ (m + 1)) ψ (W.loopEnd e₀ w) +
        leg (thetaMode V W Θ m) ψ (W.loopEnd (Borel.kZero C q (-1)) w) *
          Algebra.lsmul ℂ ℂ V e₀ =
      leg (thetaMode V W Θ (m + 1)) (ψ ∘ₗ W.loopEnd e₀) w +
        Algebra.lsmul ℂ ℂ V e₀ *
          leg (thetaMode V W Θ m) (ψ ∘ₗ W.loopEnd (Borel.kZero C q 1)) w := by
  have h := congrArg (leg · ψ w) (thetaMode_relation_none (V := V) (W := W) hC hq hΘ m)
  simpa only [leg_add, leg_mul_pairEnd, leg_pairEnd_mul, map_one, mul_one, one_mul] using h

/-- The relation of the legs of the zeroth mode with `e_0`. -/
theorem leg_relation_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (ψ : W →ₗ[ℂ] ℂ) (w : W) :
    leg (thetaMode V W Θ 0) ψ (W.loopEnd e₀ w) =
      leg (thetaMode V W Θ 0) (ψ ∘ₗ W.loopEnd e₀) w := by
  have h := congrArg (leg · ψ w) (thetaMode_zero_commute (V := V) (W := W) hC hq hΘ).eq
  simpa only [leg_mul_pairEnd, leg_pairEnd_mul, map_one, mul_one, one_mul] using h

/-- The modes commute with the maps of modules over the `e_o`. -/
theorem thetaMode_map (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    [Module (borel C q) V'] [IsScalarTower ℂ (borel C q) V'] (f : V →ₗ[ℂ] V')
    (hf : ∀ o v, f (nodeE C q e₀ o • v) = nodeE C q e₀ o • f v) (m : ℕ) (ψ : W →ₗ[ℂ] ℂ) (w : W)
    (v : V) : f (leg (thetaMode V W Θ m) ψ w v) = leg (thetaMode V' W Θ m) ψ w (f v) := by
  have key : ∀ β, f.rTensor W ∘ₗ pairEnd V W (Θ β) = pairEnd V' W (Θ β) ∘ₗ f.rTensor W := by
    intro β
    have h := rMatrix_mem_span hΘ β
    generalize Θ β = t at h
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨l, l', -, -, rfl⟩ := ht
      have hl : ∀ v, f ((l.map (nodeE C q e₀)).prod • v) = (l.map (nodeE C q e₀)).prod • f v := by
        induction l with
        | nil => simp
        | cons o l ih => intro v; simp [mul_smul, hf, ih]
      exact TensorProduct.ext' fun v w => by simp [pairEnd_tmul, hl]
    | zero => simp
    | add s t _ _ hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | smul c t _ ht => simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ht]
  have h : f.rTensor W ∘ₗ thetaMode V W Θ m = thetaMode V' W Θ m ∘ₗ f.rTensor W :=
    ((LinearMap.compRight ℂ (f.rTensor W)).toAddMonoidHom.map_finsum_mem'
      (finite_pairEnd_ne_zero (V := V) (W := W) hC hq hΘ m)).trans <|
        (finsum_mem_congr rfl fun β _ => key β).trans
          ((LinearMap.lcomp ℂ _ (f.rTensor W)).toAddMonoidHom.map_finsum_mem'
            (finite_pairEnd_ne_zero (V := V') (W := W) hC hq hΘ m)).symm
  have h1 := congrArg (fun t => TensorProduct.rid ℂ V' (ψ.lTensor V' t))
    (LinearMap.congr_fun h (v ⊗ₜ w))
  have h2 (t : V ⊗[ℂ] W) : TensorProduct.rid ℂ V' (ψ.lTensor V' (f.rTensor W t)) =
      f (TensorProduct.rid ℂ V (ψ.lTensor V t)) := by
    induction t with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [leg_apply, leg_apply, ← h2]
  simpa using h1

end FurtherNotions.TransferMatrix
