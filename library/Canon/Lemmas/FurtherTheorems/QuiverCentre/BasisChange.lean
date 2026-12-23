/-
Examples of a quantum change of basis at the vertices of a quiver.
-/
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Shear
import Canon.QuantumGroup.QuantumQuiver.Framed
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Flat.Basic

/-!
# Quantum changes of basis

Matrices at the vertices of a quiver that the R-matrix exchanges are a quantum change of basis over
every algebra in which they commute with the image of `D_q(Mat(Q, d))`.  For a primitive root of
unity `q` of odd order `ℓ` there is one whose `ℓ`-th powers are the matrices that add one row to the
next.

* `FurtherTheorems.QuiverCentre.exists_gauge`: the homomorphism of a change of basis.
* `FurtherTheorems.QuiverCentre.isExchangeFamily_scalar`: scalars.
* `FurtherTheorems.QuiverCentre.exists_basisChange_shear`: a matrix with an entry below the diagonal.
* `FurtherTheorems.QuiverCentre.exists_basisChange`: a matrix whose `ℓ`-th powers add a row to the
  next.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace FurtherTheorems.QuiverCentre

open QuantumGroup QuantumGroup.QuiverFrobenius

/-- Two algebras are contained in one in which they commute. -/
theorem exists_commuting (A E : Type) [Ring A] [Algebra ℂ A] [Ring E] [Algebra ℂ E]
    [Nontrivial E] : ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (f : A →ₐ[ℂ] B) (r : E →ₐ[ℂ] B),
      Function.Injective f ∧ ∀ a b, Commute (f a) (r b) :=
  ⟨A ⊗[ℂ] E, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.includeLeft_injective (algebraMap ℂ E).injective, fun a b => by
      simp [Commute, SemiconjBy]⟩

/-- Operators `x`, `y`, `e` on the functions on `ℤ/ℓ` with `x y = 1` and `y e = q e y`, all of order
`ℓ`. -/
theorem exists_shear_entries {q : ℂˣ} {ℓ : ℕ} (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : 0 < ℓ) :
    ∃ x y e : Module.End ℂ (ZMod ℓ → ℂ), x * y = 1 ∧ y * x = 1 ∧ y * e = (q : ℂ) • (e * y) ∧
      x ^ ℓ = 1 ∧ y ^ ℓ = 1 ∧ e ^ ℓ = 1 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  let ε := AddChar.zmodChar ℓ hq.pow_eq_one
  have hε0 : ∀ n, ε n ≠ 0 := fun n => pow_ne_zero _ q.ne_zero
  have hεℓ : ∀ n, ε n ^ ℓ = 1 := fun n => by
    rw [AddChar.zmodChar_apply, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hε1 : ∀ n, ε (n + 1) = q * ε n := fun n => by
    have : ε 1 = q := by simpa using AddChar.zmodChar_apply' hq.pow_eq_one 1
    rw [AddChar.map_add_eq_mul, this, mul_comm]
  have h1 : (1 : Module.End ℂ (ZMod ℓ → ℂ)) = weightedShift (fun _ => 1) 0 := by
    rw [weightedShift_const, map_one]
  refine ⟨weightedShift (fun n => (ε n)⁻¹) 0, weightedShift ε 0, weightedShift (fun _ => 1) (-1),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weightedShift_mul, h1, add_zero]
    exact congrArg₂ _ (funext fun n => by simp [hε0]) rfl
  · rw [weightedShift_mul, h1, add_zero]
    exact congrArg₂ _ (funext fun n => by simp [hε0]) rfl
  · rw [weightedShift_mul, weightedShift_mul, weightedShift_smul, add_comm]
    refine congrArg₂ _ (funext fun n => ?_) rfl
    have := hε1 (n + -1)
    rw [neg_add_cancel_right] at this
    simp [this]
  · rw [weightedShift_pow, ZMod.natCast_self, mul_zero, h1]
    exact congrArg₂ _ (funext fun n => by simp [hεℓ]) rfl
  · rw [weightedShift_pow, ZMod.natCast_self, mul_zero, h1]
    exact congrArg₂ _ (funext fun n => by simp [hεℓ]) rfl
  · rw [weightedShift_pow, ZMod.natCast_self, zero_mul, h1]
    exact congrArg₂ _ (funext fun n => by simp) rfl

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ} {ℓ : ℕ}

/-- Every quantum change of basis over an algebra gives a homomorphism. -/
theorem exists_gauge {B : Type} [Ring B] [Algebra ℂ B] (f : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B)
    {T T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B} (hT : IsExchangeFamily d q T T')
    (hf : ∀ a w i j, Commute (f a) (T w i j)) :
    ∃ g : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B, ∀ x, (QuantumQuiverAlgebra.gen q Q d x).map g =
      T (Q.doubledSource x) * (QuantumQuiverAlgebra.gen q Q d x).map f * T' (Q.doubledTarget x) :=
  have h := (isQuiverFamily_gen (q := q) (Q := Q) (d := d)).map f |>.gauge hT
    fun _ _ _ _ _ _ => hf _ _ _ _
  ⟨quiverLift _ h, fun x => Matrix.ext fun i j => quiverLift_gen _ h x i j⟩

omit [LinearOrder Q.I₁] in
/-- Scalars at the vertices satisfy the relations of a quantum change of basis. -/
theorem isExchangeFamily_scalar (B : Type) [Ring B] [Algebra ℂ B] (d : Q.I₀ → ℕ) (q : ℂˣ)
    (t : Q.I₀ → ℂˣ) : IsExchangeFamily d q (fun v => (t v : ℂ) • (1 : Matrix (Fin (d v)) _ B))
      fun v => (↑(t v)⁻¹ : ℂ) • 1 := by
  refine ⟨fun v => ?_, fun v => ?_, fun v w => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, one_mul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, one_mul]
  · simp only [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.one_kronecker_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    exact smul_comm _ _ _

/-- A quantum change of basis at one vertex by a shear. -/
theorem exists_basisChange_shear {B : Type} [Ring B] [Algebra ℂ B]
    (f : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B) {v : Q.I₀} {a b : Fin (d v)} (hab : (b : ℕ) = a + 1)
    {x y e : B} (hxy : x * y = 1) (hyx : y * x = 1) (hye : y * e = (q : ℂ) • (e * y))
    (hx : ∀ c, Commute (f c) x) (hy : ∀ c, Commute (f c) y) (he : ∀ c, Commute (f c) e) :
    ∃ (g : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B) (T T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B),
      IsExchangeFamily d q T T' ∧ (∀ a w i j, Commute (f a) (T w i j)) ∧
      (∀ x, (QuantumQuiverAlgebra.gen q Q d x).map g =
        T (Q.doubledSource x) * (QuantumQuiverAlgebra.gen q Q d x).map f *
          T' (Q.doubledTarget x)) ∧
      T v = shear a b x y e ∧ T' v = shear a b y x (-((↑q⁻¹ : ℂ) • e)) ∧
        ∀ w, w ≠ v → T w = 1 ∧ T' w = 1 := by
  have hS := exch_shear hab hxy hyx hye
  set S := shear a b x y e
  set S' := shear a b y x (-((↑q⁻¹ : ℂ) • e))
  let T : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B := Function.update (fun _ => 1) v S
  let T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B := Function.update (fun _ => 1) v S'
  have hTv : T v = S := Function.update_self ..
  have hTv' : T' v = S' := Function.update_self ..
  have hTw : ∀ w, w ≠ v → T w = 1 := fun w hw => Function.update_of_ne hw ..
  have hTw' : ∀ w, w ≠ v → T' w = 1 := fun w hw => Function.update_of_ne hw ..
  have hT : IsExchangeFamily d q T T' := by
    refine ⟨fun w => ?_, fun w => ?_, fun u w => ?_⟩
    · rcases eq_or_ne w v with rfl | hw
      · rw [hTv, hTv', hS.t_mul]
      · rw [hTw w hw, hTw' w hw, one_mul]
    · rcases eq_or_ne w v with rfl | hw
      · rw [hTv, hTv', hS.t'_mul]
      · rw [hTw w hw, hTw' w hw, one_mul]
    · rcases eq_or_ne u w with rfl | hu
      · rw [vertexRMatrix_self]
        rcases eq_or_ne u v with rfl | hv
        · rw [hTv]
          exact hS.exch
        · simp [hTw u hv]
      · rw [vertexRMatrix_ne _ _ hu, Matrix.one_mul, Matrix.mul_one]
        refine leg_comm _ _ fun i j s t => ?_
        rcases eq_or_ne u v with rfl | hv
        · rw [hTw w hu.symm, Matrix.one_apply]
          split_ifs
          · exact Commute.one_right _
          · exact Commute.zero_right _
        · rw [hTw u hv, Matrix.one_apply]
          split_ifs
          · exact Commute.one_left _
          · exact Commute.zero_left _
  have hfT : ∀ a w i j, Commute (f a) (T w i j) := fun c w i j => by
    rcases eq_or_ne w v with rfl | hw
    · rw [hTv, show S i j = _ from shear_apply i j, shearDiag]
      refine Commute.add_right ?_ ?_ <;> split_ifs <;>
        first | exact hx c | exact hy c | exact he c | exact Commute.one_right _ |
          exact Commute.zero_right _
    · rw [hTw w hw, Matrix.one_apply]
      split_ifs
      · exact Commute.one_right _
      · exact Commute.zero_right _
  obtain ⟨g, hg⟩ := exists_gauge f hT hfT
  exact ⟨g, T, T', hT, hfT, hg, hTv, hTv', fun w hw => ⟨hTw w hw, hTw' w hw⟩⟩

/-- A quantum change of basis at one vertex, whose `ℓ`-th powers add the row `a` to the row
`a + 1`. -/
theorem exists_basisChange (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ) {v : Q.I₀}
    {a b : Fin (d v)} (hab : (b : ℕ) = a + 1) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (f g : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B)
      (T T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B), IsExchangeFamily d q T T' ∧
      (∀ a w i j, Commute (f a) (T w i j)) ∧
      (∀ x, (QuantumQuiverAlgebra.gen q Q d x).map g =
        T (Q.doubledSource x) * (QuantumQuiverAlgebra.gen q Q d x).map f *
          T' (Q.doubledTarget x)) ∧
      Function.Injective f ∧ (∀ w, (T' w).map (· ^ ℓ) * (T w).map (· ^ ℓ) = 1) ∧
      (T v).map (· ^ ℓ) = shear a b 1 1 1 := by
  obtain ⟨x, y, e, hxy, hyx, hye, hx, hy, he⟩ := exists_shear_entries hq hℓ.pos
  have hne : a ≠ b := fun h => by simp [h] at hab
  have : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  obtain ⟨B, _, _, f, r, hf, hr⟩ :=
    exists_commuting (QuantumQuiverAlgebra q Q d) (Module.End ℂ (ZMod ℓ → ℂ))
  obtain ⟨g, T, T', hT, hfT, hg, hTv, hTv', hTw⟩ := exists_basisChange_shear f hab
    (x := r x) (y := r y) (e := r e) (by rw [← map_mul, hxy, map_one])
    (by rw [← map_mul, hyx, map_one]) (by rw [← map_mul, ← map_mul, hye, map_smul])
    (fun c => hr c x) (fun c => hr c y) (fun c => hr c e)
  have hpow : ∀ z, z ^ ℓ = 1 → r z ^ ℓ = 1 := fun z hz => by rw [← map_pow, hz, map_one]
  have hTℓ : (T v).map (· ^ ℓ) = shear a b 1 1 1 := by
    rw [hTv, shear_map_pow hne hℓ.pos.ne', hpow x hx, hpow y hy, hpow e he]
  refine ⟨B, _, _, f, g, T, T', hT, hfT, hg, hf, fun w => ?_, hTℓ⟩
  rcases eq_or_ne w v with rfl | hw
  · have hq' : (↑q⁻¹ : ℂ) ^ ℓ = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow, hq.pow_eq_one, inv_one]
    rw [hTℓ, hTv', shear_map_pow hne hℓ.pos.ne', hpow x hx, hpow y hy, hℓ.neg_pow, smul_pow, hq',
      hpow e he, one_smul]
    exact shear_mul hne (one_mul 1) (one_mul 1) (by simp)
  · rw [(hTw w hw).1, (hTw w hw).2, Matrix.map_one (· ^ ℓ) (zero_pow hℓ.pos.ne') (one_pow ℓ),
      one_mul]

end FurtherTheorems.QuiverCentre

end
