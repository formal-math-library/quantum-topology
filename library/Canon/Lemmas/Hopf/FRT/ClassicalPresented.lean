/-
The classical quotients of types B, C and D as algebras presented by intertwiners.
-/
import Canon.Lemmas.Hopf.FRT.ClassicalExterior
import Canon.Lemmas.Hopf.FRT.DualityInputs
import Mathlib.Algebra.Category.HopfAlgCat.Basic

/-!
# The classical quotients of types B, C, D as presented algebras

In an algebra with the metric relations the reversed products of the inverse of the gauged matrix
multiply the top form by the element by which the gauged transpose does, as the half turn and a
diagonal symmetry keep the form up to a scalar. So the quantum determinant is `1` exactly when the
gauged matrix fixes the form. Hence the classical quotient is presented by the braiding, the cup,
the cap and, in types B and D, the top form, and is a Hopf algebra.

## Main results

* `ClassicalSeries.scalar_eq_one_iff`.
* `ClassicalSeries.isPresented_coordinateAlgebra`.
* `ClassicalSeries.exists_hopfAlgCat`.
-/

open scoped TensorProduct

open Finset Matrix Bialgebra.FRT YangBaxter
open Bialgebra (IsComatrix)

universe u v

namespace Bialgebra.FRT

variable {B : Type v} [Semiring B] {ι : Type}

/-- The reverse of a word given by its letters. -/
theorem reverse_ofFn_eq {α : Type*} {a : ℕ} (g : Fin a → α) :
    (List.ofFn g).reverse = List.ofFn (g ∘ Fin.rev) := by
  refine List.ext_getElem (by simp) fun r h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- The reversed products are the products along the reversed words. -/
theorem revWordMatrix_eq (Y : Matrix ι ι B) {a : ℕ} (I J : Fin a → ι) :
    revWordMatrix Y a I J = wordMatrix Y a (I ∘ Fin.rev) (J ∘ Fin.rev) := by
  simp only [revWordMatrix, Matrix.map_apply, wordMatrix_apply, MulOpposite.unop_list_prod,
    List.map_ofFn, reverse_ofFn_eq, Function.comp_def, MulOpposite.unop_op]

end Bialgebra.FRT

noncomputable section

namespace BMW.Datum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
  {B : Type v} [Semiring B] [Algebra k B] {T : Matrix ι ι B}

omit [DecidableEq ι] in
/-- The form word intertwines a matrix exactly when the matrix fixes the values of the form. -/
theorem intertwines_formWord_iff {N : ℕ} (f : List ι → k) :
    Intertwines T (formWord N f) ↔ ∀ J : Fin N → ι,
      ∑ I, f (List.ofFn I) • wordMatrix T N I J = f (List.ofFn J) • (1 : B) := by
  unfold Intertwines
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply, formWord, Matrix.map_apply, Matrix.of_apply, Fintype.sum_unique,
    Algebra.smul_def, mul_one]
  refine ⟨fun h J => ?_, fun h I J => ?_⟩
  · simpa [Subsingleton.elim _ (default : Fin 0 → ι)] using (h default J).symm
  · rw [h J]
    simp [Subsingleton.elim I (default : Fin 0 → ι)]

end BMW.Datum

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} (hS : S ≠ A) {n : ℕ} {t : kˣ}
  {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)
include hS hd

omit hS in
/-- The inverse of the gauged matrix is the rescaled half turn of the gauged transpose. -/
theorem cup_mul_transpose_mul_cap {B : Type v} [Semiring B] [Algebra k B]
    (X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B) :
    (Matrix.of d.C).map (algebraMap k B) * (rescale (S.gauge n t) X)ᵀ *
        (Matrix.of d.D).map (algebraMap k B) =
      rescale (fun a => (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k)
          a.rev * S.gauge n t a.rev * S.gauge n t a.rev)⁻¹)
        ((rescale (S.gauge n t) Xᵀ).submatrix Fin.rev Fin.rev) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single b.rev (fun y _ hy => by
      rw [Matrix.map_apply, Matrix.of_apply, hd.D_eq,
        if_neg fun h => hy (by rw [h, Fin.rev_rev]), map_zero, mul_zero]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single a.rev (fun x _ hx => by
      rw [Matrix.map_apply, Matrix.of_apply, hd.C_eq,
        if_neg fun h => hx (by rw [h, Fin.rev_rev]), map_zero, zero_mul]) (by simp)]
  simp only [Matrix.map_apply, Matrix.of_apply, hd.C_eq, hd.D_eq, Fin.rev_rev, if_true,
    Matrix.transpose_apply, rescale_apply, Matrix.submatrix_apply, ← Algebra.commutes,
    ← Algebra.smul_def, smul_smul]
  congr 1
  have := S.gauge_ne_zero n t a.rev
  have := S.gauge_ne_zero n t b.rev
  field_simp

/-- The weights times the squares of the gauge multiply to `ε` at opposite indices. -/
theorem weight_mul_rev (a : Fin (S.dim n)) :
    (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) a * S.gauge n t a *
        S.gauge n t a) *
      (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) a.rev *
        S.gauge n t a.rev * S.gauge n t a.rev) = ((S.formParity : ℤ) : k) := by
  have e₁ := gauge_mul_vectorWeight hS n t a
  have e₂ := gauge_mul_vectorWeight hS n t a.rev
  rw [Fin.rev_rev] at e₂
  have hpow : ((t ^ S.rhoExponent n a : kˣ) : k) * ((t ^ S.rhoExponent n a.rev : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, rhoExponent_rev hS, add_neg_cancel, zpow_zero,
      Units.val_one]
  have hs : S.formSign (k := k) n a * S.formSign n a.rev = ((S.formParity : ℤ) : k) := by
    have := a.isLt
    have hr := Fin.val_rev a
    have hN := dim_eq hS n
    rcases S with _ | (_ | _) | _
    · exact absurd rfl hS
    · simp [formSign, formParity]
    · simp [formSign, formParity]
    · simp only [reduceCtorEq, if_false] at hN
      simp only [formSign, formParity, true_and, if_true]
      split_ifs <;> first | omega | simp
  calc _ = (S.gauge n t a * S.gauge n t a.rev *
          YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) a) *
        (S.gauge n t a.rev * S.gauge n t a *
          YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) a.rev) := by ring
    _ = (S.formSign n a * S.formSign n a.rev) * (((t ^ S.rhoExponent n a : kˣ) : k) *
        ((t ^ S.rhoExponent n a.rev : kˣ) : k)) := by rw [e₁, e₂]; ring
    _ = _ := by rw [hpow, hs, mul_one]

/-- With the metric relations, the element by which the gauged transpose multiplies the top form
is `1` exactly when the gauged matrix fixes the form. -/
theorem scalar_eq_one_iff (hb : d.IsExteriorBounded (S.dim n)) {B : Type v} [Ring B] [Algebra k B]
    {X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B}
    (hcup : Intertwines (rescale (S.gauge n t) X) d.cupWord)
    (hcap : Intertwines (rescale (S.gauge n t) X) d.capWord)
    {f : List (Fin (S.dim n)) → k} (hf : d.KillsRelations (S.dim n) f)
    {J₀ : Fin (S.dim n) → Fin (S.dim n)} (hne : f (List.ofFn J₀) ≠ 0) {Dv : B}
    (hDv : ∀ J : Fin (S.dim n) → Fin (S.dim n), ∑ I, f (List.ofFn I) •
      wordMatrix (rescale (S.gauge n t) Xᵀ) (S.dim n) I J = f (List.ofFn J) • Dv) :
    Dv = 1 ↔ Intertwines (rescale (S.gauge n t) X) (BMW.Datum.formWord (S.dim n) f) := by
  set X' := rescale (S.gauge n t) X
  set U := rescale (S.gauge n t) Xᵀ
  set Y := (Matrix.of d.C).map (algebraMap k B) * X'ᵀ * (Matrix.of d.D).map (algebraMap k B)
  obtain ⟨h₁, h₂⟩ := d.mul_inverse_eq_one hcup hcap
  let ν : Fin (S.dim n) → k := fun a => YangBaxter.vectorWeight S.formParity (S.dim n)
    ((t ^ S.scale : kˣ) : k) a * S.gauge n t a * S.gauge n t a
  have hν : ∀ a, ν a * ν a.rev = ((S.formParity : ℤ) : k) := weight_mul_rev hS hd
  have hν0 : ∀ a, ν a ≠ 0 := fun a h => left_ne_zero_of_mul_eq_one
    (BMW.intCast_units_mul_self (K := k) S.formParity) (by rw [← hν a, h, zero_mul])
  let ψ : List (Fin (S.dim n)) → k := fun w => (w.map ν).prod * f (w.reverse.map Fin.rev)
  have hψ : d.KillsRelations (S.dim n) ψ :=
    hd.killsRelations_mul_prod hν (hd.killsRelations_halfTurn hf)
  have hψf : ∀ J : Fin (S.dim n) → Fin (S.dim n),
      ∑ I, ψ (List.ofFn I) • wordMatrix U (S.dim n) I J = ψ (List.ofFn J) • Dv := fun J => by
    obtain ⟨c, hp⟩ : ∃ c : k, ∀ I : Fin (S.dim n) → Fin (S.dim n),
        ψ (List.ofFn I) = c * f (List.ofFn I) :=
      ⟨ψ (List.ofFn J₀) / f (List.ofFn J₀), fun I => by
        rw [div_mul_eq_mul_div, eq_div_iff hne, hb.proportional ψ f hψ hf _ _ List.length_ofFn
          (List.length_ofFn (f := J₀))]⟩
    simp only [hp, mul_smul, ← smul_sum, hDv]
  -- the reversed products of the inverse
  let τ : (Fin (S.dim n) → Fin (S.dim n)) → (Fin (S.dim n) → Fin (S.dim n)) :=
    fun I => Fin.rev ∘ I ∘ Fin.rev
  have hττ : ∀ I, τ (τ I) = I := fun I => by funext r; simp [τ]
  have hτ : ∀ I, (List.ofFn (τ I)).reverse.map Fin.rev = List.ofFn I := fun I => by
    simp [τ, reverse_ofFn_eq, List.map_ofFn, Function.comp_def]
  have hV : ∀ I J, revWordMatrix Y (S.dim n) I J =
      ((∏ r, ν (τ I r)) * (∏ r, ν (τ J r))⁻¹) • wordMatrix U (S.dim n) (τ I) (τ J) := fun I J => by
    rw [revWordMatrix_eq, show Y = _ from cup_mul_transpose_mul_cap hd X, wordMatrix_rescale]
    simp only [prod_inv_distrib, inv_inv]
    rfl
  have hfV : ∀ J, ∑ I, f (List.ofFn I) • revWordMatrix Y (S.dim n) I J = f (List.ofFn J) • Dv := by
    intro J
    have hJ : ∏ r, ν (τ J r) ≠ 0 := prod_ne_zero_iff.2 fun r _ => hν0 _
    have hψτ : ∀ I, ψ (List.ofFn (τ I)) = (∏ r, ν (τ I r)) * f (List.ofFn I) := fun I => by
      simp only [ψ, hτ, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    calc ∑ I, f (List.ofFn I) • revWordMatrix Y (S.dim n) I J
        = (∏ r, ν (τ J r))⁻¹ • ∑ I, ψ (List.ofFn (τ I)) • wordMatrix U (S.dim n) (τ I) (τ J) := by
          rw [smul_sum]
          refine sum_congr rfl fun I _ => ?_
          rw [hV, hψτ, smul_smul, smul_smul]
          congr 1
          ring
      _ = (∏ r, ν (τ J r))⁻¹ • ψ (List.ofFn (τ J)) • Dv := by
          rw [← hψf, Fintype.sum_equiv (Function.Involutive.toPerm τ hττ)
            (fun I => ψ (List.ofFn (τ I)) • wordMatrix U (S.dim n) (τ I) (τ J))
            (fun I => ψ (List.ofFn I) • wordMatrix U (S.dim n) I (τ J)) fun I => rfl]
      _ = _ := by rw [hψτ, smul_smul, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
  let v : (Fin (S.dim n) → Fin (S.dim n)) → B := fun I => algebraMap k B (f (List.ofFn I))
  have hv : ∀ M : Matrix (Fin (S.dim n) → Fin (S.dim n)) (Fin (S.dim n) → Fin (S.dim n)) B,
      ∀ J, (v ᵥ* M) J = ∑ I, f (List.ofFn I) • M I J := fun M J => by
    simp [Matrix.vecMul, dotProduct, v, Algebra.smul_def]
  rw [BMW.Datum.intertwines_formWord_iff]
  constructor
  · intro h J
    have e : v ᵥ* revWordMatrix Y (S.dim n) = v := funext fun K => by
      rw [hv, hfV, h, Algebra.smul_def, mul_one]
    have e' := congrFun (congrArg (· ᵥ* wordMatrix X' (S.dim n)) e) J
    simp only [Matrix.vecMul_vecMul, revWordMatrix_mul_wordMatrix (show Y * X' = 1 from h₂),
      Matrix.vecMul_one] at e'
    rw [hv] at e'
    rw [← e', Algebra.smul_def, mul_one]
  · intro h
    have e : v ᵥ* wordMatrix X' (S.dim n) = v := funext fun K => by
      rw [hv, h, Algebra.smul_def, mul_one]
    have e' := congrFun (congrArg (· ᵥ* revWordMatrix Y (S.dim n)) e) J₀
    simp only [Matrix.vecMul_vecMul, wordMatrix_mul_revWordMatrix (show X' * Y = 1 from h₁),
      Matrix.vecMul_one] at e'
    rw [hv, hfV] at e'
    have e'' : f (List.ofFn J₀) • Dv = f (List.ofFn J₀) • (1 : B) := by
      rw [← e', Algebra.smul_def, mul_one]
    simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((f (List.ofFn J₀))⁻¹ • ·) e''

omit hS hd in
/-- The relations of the classical quotient on the gauged matrix: braiding, cup and cap, and the
top form in types B and D. -/
inductive ClassicalRel (d : BMW.Datum k k (Fin (S.dim n))) (f : List (Fin (S.dim n)) → k) :
    ∀ a b : ℕ, Matrix (Fin b → Fin (S.dim n)) (Fin a → Fin (S.dim n)) k → Prop
  | metric {a b : ℕ} {m : Matrix (Fin b → Fin (S.dim n)) (Fin a → Fin (S.dim n)) k} :
      d.MetricRel a b m → ClassicalRel d f a b m
  | top : S.formParity = 1 → ClassicalRel d f (S.dim n) 0 (BMW.Datum.formWord (S.dim n) f)

omit hd in
/-- Type `C` is the only series beside `A` without the determinant. -/
theorem ne_C_iff : S ≠ C ↔ S.formParity = 1 := by
  rcases S with _ | (_ | _) | _ <;> simp [formParity, Units.ext_iff]

variable (hn : S.minParam ≤ n) (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
  {f : List (Fin (S.dim n)) → k} (hf : d.KillsRelations (S.dim n) f)
  (hne : S.formParity = 1 → ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0)
include hn ht hf hne

/-- The classical quotient is presented by the braiding, the cup, the cap and the top form. -/
theorem isPresented_coordinateAlgebra :
    IsPresented (fun a b => {m | ClassicalRel d f a b m})
      (rescale (S.gauge n t) (CoordinateAlgebra.gen S n t)) := by
  let π := CoordinateAlgebra.mk S n t
  let T := FRTBialgebra.gen (S.rMatrix n t)
  have hb : d.IsExteriorBounded (S.dim n) :=
    hd.isExteriorBounded (formParity_eq_one_or_two_dvd hS n) (q_sq (S := S) ht).2
  -- the image of the products of matrices
  have hmap : ∀ {C : Type u} [Ring C] [Algebra k C] (φ : FRTBialgebra (S.rMatrix n t) →ₐ[k] C),
      ((T * (S.formMatrix n t).map (algebraMap k _) * Tᵀ *
          (S.formMatrix n t)⁻¹.map (algebraMap k _)).map φ = T.map φ *
            (S.formMatrix n t).map (algebraMap k C) * (T.map φ)ᵀ *
            (S.formMatrix n t)⁻¹.map (algebraMap k C)) ∧
      (((S.formMatrix n t).map (algebraMap k _) * Tᵀ *
          (S.formMatrix n t)⁻¹.map (algebraMap k _) * T).map φ =
            (S.formMatrix n t).map (algebraMap k C) * (T.map φ)ᵀ *
            (S.formMatrix n t)⁻¹.map (algebraMap k C) * T.map φ) := by
    intro C _ _ φ
    simp only [Matrix.map_mul, Matrix.map_map, Matrix.transpose_map,
      show ((φ : FRTBialgebra (S.rMatrix n t) → C) ∘ algebraMap k _) = algebraMap k C from
        funext φ.commutes, and_self]
  have hscal : ∀ {C : Type u} [Ring C] [Algebra k C] (φ : FRTBialgebra (S.rMatrix n t) →ₐ[k] C)
      {D : FRTBialgebra (S.rMatrix n t)} (_ : S.formParity = 1)
      (_ : S.IsQuantumDeterminant n t D) (J : Fin (S.dim n) → Fin (S.dim n)),
      ∑ I, f (List.ofFn I) • wordMatrix (rescale (S.gauge n t) (T.map φ)ᵀ) (S.dim n) I J =
        f (List.ofFn J) • φ D := by
    intro C _ _ φ D hC hD J
    have h := congrArg φ
      ((isQuantumDeterminant_iff_scalar hS hn ht hd hC hf (hne hC) D).1 hD J)
    rw [map_sum, map_smul] at h
    rw [← h]
    refine sum_congr rfl fun I _ => ?_
    rw [map_smul, ← Matrix.transpose_map, ← map_rescale]
    exact congrArg _ (congrFun (congrFun (wordMatrix_map φ.toRingHom
      (rescale (S.gauge n t) Tᵀ) (S.dim n)) I) J)
  refine ⟨?_, ?_, ?_⟩
  · -- the relations hold
    have hX : Intertwines (rescale (S.gauge n t) (T.map π)) d.braidWord :=
      (isRTT_iff_gauge hS hd _).1 ((FRTBialgebra.isRTT_gen _).map π)
    have hrel : ∀ {x y}, S.QuotientRel n t x y → π x = π y := fun h =>
      RingQuot.mkAlgHom_rel k h
    have hcup : Intertwines (rescale (S.gauge n t) (T.map π)) d.cupWord := by
      refine (form_left_iff_gauge hS hd _).1 ((hmap π).1.symm.trans (Matrix.ext fun i j => ?_))
      rw [Matrix.map_apply, hrel (Or.inr (Or.inl ⟨hS, i, j, rfl, rfl⟩)), Matrix.one_apply,
        Matrix.one_apply, apply_ite π, map_one, map_zero]
    have hcap : Intertwines (rescale (S.gauge n t) (T.map π)) d.capWord := by
      refine (form_right_iff_gauge hS hd _).1 ((hmap π).2.symm.trans (Matrix.ext fun i j => ?_))
      rw [Matrix.map_apply, hrel (Or.inr (Or.inr ⟨hS, i, j, rfl, rfl⟩)), Matrix.one_apply,
        Matrix.one_apply, apply_ite π, map_one, map_zero]
    intro a b m hm
    rcases hm with hm | hC
    · cases hm with
      | braid => exact hX
      | cup => exact hcup
      | cap => exact hcap
    · obtain ⟨D, hD, -⟩ := existsUnique_quantumDeterminant hS hn ht hd hC
      obtain ⟨J₀, hJ₀⟩ := hne hC
      refine (scalar_eq_one_iff hS hd hb hcup hcap hf hJ₀ (Dv := π D) (hscal π hC hD)).1 ?_
      rw [hrel (Or.inl ⟨(ne_C_iff hS).2 hC, hD, rfl⟩), map_one]
  · -- universality
    intro C _ _ X' hX'
    let X := rescale (fun a => (S.gauge n t a)⁻¹) X'
    have hg : rescale (S.gauge n t) X = X' := rescale_rescale_inv (S.gauge_ne_zero n t) X'
    have hR : IsRTT (S.rMatrix n t) X := (isRTT_iff_gauge hS hd X).2 (by
      rw [hg]; exact hX' _ _ _ (ClassicalRel.metric .braid))
    let φ := FRTBialgebra.lift X hR
    have hφ : T.map φ = X := Matrix.ext fun i j => FRTBialgebra.lift_gen _ _ i j
    have hcup : Intertwines (rescale (S.gauge n t) X) d.cupWord := by
      rw [hg]; exact hX' _ _ _ (ClassicalRel.metric .cup)
    have hcap : Intertwines (rescale (S.gauge n t) X) d.capWord := by
      rw [hg]; exact hX' _ _ _ (ClassicalRel.metric .cap)
    have hresp : ∀ ⦃x y⦄, S.QuotientRel n t x y → φ x = φ y := by
      rintro x y (⟨hC, hx, rfl⟩ | ⟨-, i, j, rfl, rfl⟩ | ⟨-, i, j, rfl, rfl⟩)
      · have hC' := (ne_C_iff hS).1 hC
        obtain ⟨J₀, hJ₀⟩ := hne hC'
        rw [map_one]
        refine (scalar_eq_one_iff hS hd hb hcup hcap hf hJ₀ (fun J => ?_)).2 ?_
        · have := hscal φ hC' hx J
          rwa [hφ] at this
        · rw [hg]; exact hX' _ _ _ (ClassicalRel.top hC')
      · have := congrFun (congrFun ((hmap φ).1.trans (show _ = (1 : Matrix _ _ C) by
          rw [hφ]; exact (form_left_iff_gauge hS hd X).2 hcup)) i) j
        rw [Matrix.map_apply] at this
        rw [this, Matrix.one_apply, Matrix.one_apply, apply_ite φ, map_one, map_zero]
      · have := congrFun (congrFun ((hmap φ).2.trans (show _ = (1 : Matrix _ _ C) by
          rw [hφ]; exact (form_right_iff_gauge hS hd X).2 hcap)) i) j
        rw [Matrix.map_apply] at this
        rw [this, Matrix.one_apply, Matrix.one_apply, apply_ite φ, map_one, map_zero]
    refine ⟨RingQuot.liftAlgHom k ⟨φ, hresp⟩, fun i j => ?_⟩
    have hgen : RingQuot.liftAlgHom k ⟨φ, hresp⟩ (CoordinateAlgebra.gen S n t i j) = X i j :=
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FRTBialgebra.lift_gen _ _ i j)
    rw [rescale_apply]
    refine (map_smul (RingQuot.liftAlgHom k ⟨φ, hresp⟩) _ _).trans ?_
    rw [hgen]
    exact congrFun (congrFun hg i) j
  · -- generation
    refine eq_top_iff.2 ?_
    rw [← adjoin_range_equiv_gen (S := S) (n := n) (t := t) AlgEquiv.refl]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨p, rfl⟩
    have e := congrFun (congrFun (rescale_inv_rescale (S.gauge_ne_zero n t)
      (CoordinateAlgebra.gen S n t)) p.1) p.2
    rw [rescale_apply] at e
    change CoordinateAlgebra.gen S n t p.1 p.2 ∈ Algebra.adjoin k _
    rw [← e]
    refine Subalgebra.smul_mem _ ?_ _
    exact Algebra.subset_adjoin ⟨p, rfl⟩

omit hf hne in
/-- The classical quotient is a Hopf algebra for the comultiplication of the generators. -/
theorem exists_hopfAlgCat :
    ∃ (O : HopfAlgCat.{u} k) (e : S.CoordinateAlgebra n t ≃ₐ[k] O),
      ∀ i j, Coalgebra.comul (R := k) (e (CoordinateAlgebra.gen S n t i j)) =
          ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[k] e (CoordinateAlgebra.gen S n t l j) ∧
        Coalgebra.counit (R := k) (e (CoordinateAlgebra.gen S n t i j)) =
          if i = j then 1 else 0 := by
  obtain ⟨f, hf, hne⟩ : ∃ f, d.KillsRelations (S.dim n) f ∧ (S.formParity = 1 →
      ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0) := by
    by_cases hC : S.formParity = 1
    · obtain ⟨f, _, J₀, hf, hne, -⟩ := exists_topValues hS hn ht hd hC
      exact ⟨f, hf, fun _ => ⟨J₀, hne⟩⟩
    · exact ⟨fun _ => 0, fun x y _ u v => by simp, fun h => absurd h hC⟩
  have h := isPresented_coordinateAlgebra hS hd hn ht hf hne
  obtain ⟨Δ, hΔ, -⟩ := h.existsUnique_comul
  obtain ⟨ε, hε, -⟩ := h.existsUnique_counit
  obtain ⟨a₁, a₂, a₃⟩ := h.coalgebra_axioms Δ ε hΔ hε
  let _ : Bialgebra k (S.CoordinateAlgebra n t) := Bialgebra.ofAlgHom Δ ε a₁ a₂ a₃
  have hg := S.gauge_ne_zero n t
  have hT : IsComatrix (k := k) (rescale (S.gauge n t) (CoordinateAlgebra.gen S n t)) :=
    ⟨hΔ, hε⟩
  obtain ⟨h₁, h₂⟩ := d.mul_inverse_eq_one (h.rel 0 2 _ (ClassicalRel.metric .cup))
    (h.rel 2 0 _ (ClassicalRel.metric .cap))
  obtain ⟨Sa, -, -, -, hl, hr⟩ := h.exists_antipode hT h₁ h₂
  let _ : HopfAlgebra k (S.CoordinateAlgebra n t) :=
    { antipode := Sa
      mul_antipode_rTensor_comul := hl
      mul_antipode_lTensor_comul := hr }
  refine ⟨HopfAlgCat.of k (S.CoordinateAlgebra n t), AlgEquiv.refl, fun i j => ?_⟩
  have e : ∀ i j, CoordinateAlgebra.gen S n t i j =
      (S.gauge n t i * (S.gauge n t j)⁻¹) •
        rescale (S.gauge n t) (CoordinateAlgebra.gen S n t) i j := fun i j => by
    have := hg i
    have := hg j
    rw [rescale_apply, smul_smul]
    rw [show S.gauge n t i * (S.gauge n t j)⁻¹ * ((S.gauge n t i)⁻¹ * S.gauge n t j) = 1 by
      field_simp, one_smul]
  constructor
  · change Δ (CoordinateAlgebra.gen S n t i j) = ∑ l,
      CoordinateAlgebra.gen S n t i l ⊗ₜ[k] CoordinateAlgebra.gen S n t l j
    rw [e i j, map_smul, hΔ, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [e i l, e l j, TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      smul_smul]
    congr 2
    have := hg l
    field_simp
  · change ε (CoordinateAlgebra.gen S n t i j) = if i = j then 1 else 0
    rw [e i j, map_smul, hε, smul_eq_mul]
    have := hg i
    split_ifs with hij
    · subst hij
      field_simp
    · rw [mul_zero]

end ClassicalSeries
