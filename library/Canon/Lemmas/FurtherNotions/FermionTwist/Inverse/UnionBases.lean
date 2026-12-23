import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.GlueBases

/-!
# Linear forms on disjoint unions

For an invertible twist the linear forms on a disjoint union are the tensor product of those on its
parts.

## Main results

* `FurtherNotions.FlatTwist.IsInvertible.isTensorProduct_unionForms`
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions

theorem pow_apply_homogeneous {V : Type*} [AddCommGroup V] [Module ℝ V] {P : V →ₗ[ℝ] V} {x : V}
    {p : ℕ} (hx : P x = (-1 : ℤ) ^ p • x) (n : ℕ) : (P ^ n) x = (-1 : ℤ) ^ (p * n) • x := by
  induction n with
  | zero => rw [pow_zero, mul_zero, pow_zero, one_smul, Module.End.one_apply]
  | succ n h =>
    rw [pow_succ', Module.End.mul_apply, h, map_zsmul, hx, smul_smul, ← pow_add, mul_add_one]

theorem pow_pow_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {P : V →ₗ[ℝ] V}
    (hP : ∀ x, P (P x) = x) (n : ℕ) (x : V) : (P ^ n) ((P ^ n) x) = x := by
  have h : P * P = 1 := LinearMap.ext hP
  rw [← Module.End.mul_apply, ← (Commute.refl P).mul_pow, h, one_pow, Module.End.one_apply]

namespace FlatTwist

open Supermanifold LineBordism LocalSystem

variable {T : FlatTwist.{u}} {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
  {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
  {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} {s : S.space}

/-- The value of a product of linear forms if one argument is homogeneous. -/
theorem ev_unionForms_pow {w : φ.IsUnion ψ} {y : (T.obj C).fibre s} {q : ℕ}
    (hy : (T.obj C).parity s y = (-1 : ℤ) ^ q • y) (α : (T.forms B).fibre s)
    (β : (T.forms C).fibre s) (x : (T.obj B).fibre s) :
    (T.ev D).app s ((T.union w).app s x y) ((T.unionForms w).app s α β) =
      (T.unionTarget w).app s ((T.ev B).app s x (((T.forms B).parity s ^ q) α))
        ((T.ev C).app s y β) := by
  induction α using induction_homogeneous ((T.forms B).parity_parity s) with
  | hadd α α' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | h p α hα =>
  rw [ev_unionForms hα hy, pow_apply_homogeneous hα, map_zsmul, map_zsmul, LinearMap.smul_apply]

theorem parity_mulForm {α : (T.forms B).fibre s} {a : (T.obj Y₁.refl).fibre s} {p q : ℕ}
    (hα : (T.forms B).parity s α = (-1 : ℤ) ^ p • α)
    (ha : (T.obj Y₁.refl).parity s a = (-1 : ℤ) ^ q • a) :
    (T.forms B).parity s (mulForm α a) = (-1 : ℤ) ^ (p + q) • mulForm α a := by
  refine ev_ext (((T.obj B).parityEquiv s).surjective.forall.2 fun x => ?_)
  refine ((T.ev B).app_parity s x _).symm.trans ?_
  rw [ev_mulForm, (T.left Y₁.refl).app_parity, (T.ev B).app_parity, hα, ha, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]
  rfl

/-- A linear form in terms of a dual basis. -/
theorem sum_mulForm {n : ℕ} {φ : Fin n → (T.forms B).fibre s} {y : Fin n → (T.obj B).fibre s}
    (h : ∀ x, ∑ j, (T.left B).app s ((T.ev B).app s x (φ j)) (y j) = x) (α : (T.forms B).fibre s) :
    ∑ j, mulForm (φ j) ((T.ev B).app s (y j) α) = α := by
  refine ev_ext fun x => ?_
  simp only [map_sum, ev_mulForm, ← ev_left]
  rw [← LinearMap.sum_apply, ← map_sum, h]

/-- The linear forms on a disjoint union are the tensor product of those on its parts. -/
theorem IsInvertible.isTensorProduct_unionForms (hT : T.IsInvertible) (w : φ.IsUnion ψ)
    (s : S.space) : IsTensorProduct ((T.unionForms w).app s) := by
  obtain ⟨m, d, α, x, hα, hx, h⟩ := hT.exists_dualBasis B s
  obtain ⟨n, e, β, y, hβ, hy, h'⟩ := hT.exists_dualBasis C s
  have u := T.isTensorProduct_union (Map.isUnion_ofObject w.2.1) s
  let N i j : (T.obj W₁.refl).fibre s →ₗ[ℝ] (T.forms B).fibre s ⊗[ℝ] (T.forms C).fibre s :=
    (TensorProduct.map (((T.forms B).parity s ^ e j).comp (mulForm (α i))) (mulForm (β j))).comp
      u.equiv.symm.toLinearMap
  have hN i j a b : N i j ((T.unionTarget w).app s a b) =
      ((T.forms B).parity s ^ e j) (mulForm (α i) a) ⊗ₜ mulForm (β j) b :=
    congrArg (TensorProduct.map (((T.forms B).parity s ^ e j).comp (mulForm (α i)))
      (mulForm (β j))) (u.equiv_symm_apply a b)
  have key z : ∑ j, ∑ i, N i j ((T.ev D).app s ((T.union w).app s (x i) (y j))
      (lift ((T.unionForms w).app s) z)) = z := by
    induction z with
    | zero => simp only [map_zero, Finset.sum_const_zero]
    | add z z' hz hz' => simp only [map_add, Finset.sum_add_distrib, hz, hz']
    | tmul a b =>
      simp only [lift.tmul, ev_unionForms_pow (hy _), hN, ← sum_tmul, ← map_sum, sum_mulForm h,
        pow_pow_apply ((T.forms B).parity_parity s), ← tmul_sum, sum_mulForm h']
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun θ => ⟨∑ j, ∑ i,
    N i j ((T.ev D).app s ((T.union w).app s (x i) (y j)) θ), ?_⟩⟩
  · rw [← key z, hz]
    simp only [map_zero, Finset.sum_const_zero]
  refine forms_ext_union (w := w) fun v z => ?_
  induction z using induction_homogeneous ((T.obj C).parity_parity s) with
  | hadd z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | h k z hz =>
  have hv i j (t : (T.obj W₁.refl).fibre s) : (T.ev D).app s ((T.union w).app s v z)
      (lift ((T.unionForms w).app s) (N i j t)) = (-1 : ℤ) ^ (d i * (k + e j)) •
        (T.left W₁.refl).app s ((T.unionTarget w).app s ((T.ev B).app s v (α i))
          ((T.ev C).app s z (β j))) t := by
    induction t using union_induction (w := Map.isUnion_ofObject w.2.1) with
    | hadd t t' ht ht' => simp only [map_add, ht, ht', smul_add]
    | h k' l a b ha hb =>
    refine (congrArg (fun t => (T.ev D).app s _ (lift ((T.unionForms w).app s) t))
      (hN i j a b)).trans ?_
    rw [pow_apply_homogeneous (parity_mulForm (hα i) ha), ← smul_tmul', map_zsmul, map_zsmul,
      lift.tmul, ev_unionForms (parity_mulForm (hα i) ha) hz, smul_smul, ← pow_add]
    refine Eq.trans ?_ (congrArg (_ • ·) (T.left_union (Map.isUnion_ofObject w.2.1)
      ((T.ev B).app s v (α i)) b ha ((T.ev C).parity_app hz (hβ j))).symm)
    rw [smul_smul, ← pow_add]
    congr 2
    ring
  have hl i j : (-1 : ℤ) ^ (d i * (k + e j)) • (T.left W₁.refl).app s ((T.unionTarget w).app s
      ((T.ev B).app s v (α i)) ((T.ev C).app s z (β j)))
        ((T.ev D).app s ((T.union w).app s (x i) (y j)) θ) =
      (T.ev D).app s ((T.union w).app s ((T.left B).app s ((T.ev B).app s v (α i)) (x i))
        ((T.left C).app s ((T.ev C).app s z (β j)) (y j))) θ := by
    rw [← ev_left, T.left_union w _ _ (hx i) ((T.ev C).parity_app hz (hβ j)), map_zsmul,
      LinearMap.smul_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  simp only [map_sum, hv, hl]
  refine Eq.trans ?_ (congrArg₂ (fun v z => (T.ev D).app s ((T.union w).app s v z) θ) (h v) (h' z))
  simp only [map_sum, LinearMap.sum_apply]

end FlatTwist

end FurtherNotions

end
