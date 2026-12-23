/-
Matrices of points in weight bases and the shape of the unipotent radical.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Torus
import Canon.Lemmas.LanglandsStatement.Satake.WeightSlots

/-!
# The unipotent radical in weight bases

In a weight basis the torus is diagonal and, for a cocharacter `γ` positive on the positive roots,
a point of the unipotent radical and its inverse are the identity on all entries that do not raise
`γ`: the entry from the weight `χ'` to `χ` is homogeneous of degree `χ - χ'` for conjugation by the
torus, and the grading of the functions on the radical is positive for `γ`.

## Main definitions

* `Matrix.IsRaising`: the identity on all entries that do not raise a function.
* `FDComod.WeightFrame.pointMatrix`: the matrix of a point in the weight basis.

## Main results

* `FDComod.WeightFrame.pointMatrix_loopPoint`: translations are diagonal.
* `FDComod.WeightFrame.isRaising_pointMatrix`: the radical raises `γ`.
-/

noncomputable section

universe u

open HopfAlgebra WithConv

namespace Matrix

/-- A matrix is the identity on all entries that do not raise `f`. -/
def IsRaising {n R : Type*} [DecidableEq n] [Zero R] [One R] (f : n → ℤ) (A : Matrix n n R) :
    Prop :=
  ∀ a b, f a ≤ f b → A a b = (1 : Matrix n n R) a b

/-- Conjugation by matrices matching the levels of two functions keeps raising matrices. -/
theorem IsRaising.conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {f f' : n → ℤ}
    {U A A' : Matrix n n R} (hU : U.IsRaising f) (hA : ∀ a b, A a b ≠ 0 → f a = f' b)
    (hA' : ∀ a b, A' a b ≠ 0 → f' a = f b) (h : A' * A = 1) : (A' * U * A).IsRaising f' := by
  intro a b hab
  rw [← h, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy0 : A y b = 0
  · simp [hy0]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single y (fun x _ hxy => ?_) (by simp)]
  · rw [hU y y le_rfl, Matrix.one_apply_eq, mul_one]
  · by_cases hx : A' a x = 0
    · rw [hx, zero_mul]
    · rw [hU x y (by rw [← hA' a x hx, hA y b hy0]; exact hab),
        Matrix.one_apply_ne hxy, mul_zero]

end Matrix

namespace FDComod.WeightFrame

section Point

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {n : ℕ}
  {T : H →ₐc[k] AddMonoidAlgebra k X} {c : Fin n → Fin n → H} (F : WeightFrame T c)
  {R : Type*} [CommRing R] [Algebra k R]

/-- The matrix of a point in the weight basis. -/
def pointMatrix (g : Points k H R) : Matrix (Fin n) (Fin n) R :=
  F.inv.map (algebraMap k R) * (Matrix.of c).map g.val.ofConv * F.basis.map (algebraMap k R)

theorem pointMatrix_apply (g : Points k H R) (a b : Fin n) :
    F.pointMatrix g a b = g.val.ofConv (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q) := by
  simp only [pointMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul,
    map_sum, Algebra.smul_def, map_mul, AlgHom.commutes]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem inv_mul_map : F.inv.map (algebraMap k R) * F.basis.map (algebraMap k R) = 1 := by
  rw [← Matrix.map_mul, F.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem mul_inv_map : F.basis.map (algebraMap k R) * F.inv.map (algebraMap k R) = 1 := by
  rw [← Matrix.map_mul, F.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

theorem pointMatrix_mul (hc : IsComatrix (k := k) c) (g g' : Points k H R) :
    F.pointMatrix (g * g') = F.pointMatrix g * F.pointMatrix g' := by
  rw [pointMatrix, Units.val_mul, map_comatrix_convMul hc, pointMatrix, pointMatrix]
  conv_lhs => rw [← Matrix.mul_one ((Matrix.of c).map g.val.ofConv), ← F.mul_inv_map (R := R)]
  simp only [Matrix.mul_assoc]

theorem pointMatrix_one (hc : IsComatrix (k := k) c) :
    F.pointMatrix (1 : Points k H R) = 1 := by
  rw [pointMatrix, Units.val_one, map_comatrix_convOne hc, Matrix.mul_one, inv_mul_map]

theorem pointMatrix_inv_mul (hc : IsComatrix (k := k) c) (g : Points k H R) :
    F.pointMatrix g⁻¹ * F.pointMatrix g = 1 := by
  rw [← F.pointMatrix_mul hc, inv_mul_cancel, F.pointMatrix_one hc]

theorem pointMatrix_mul_inv (hc : IsComatrix (k := k) c) (g : Points k H R) :
    F.pointMatrix g * F.pointMatrix g⁻¹ = 1 := by
  rw [← F.pointMatrix_mul hc, mul_inv_cancel, F.pointMatrix_one hc]

/-- Points of the torus are diagonal. -/
theorem pointMatrix_torusPoint (t : Multiplicative X →* R) :
    F.pointMatrix (HopfAlgebra.torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) t) =
      Matrix.diagonal fun a => t (Multiplicative.ofAdd (F.weight a)) := by
  ext a b
  rw [pointMatrix_apply]
  have e : (HopfAlgebra.torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) t).val.ofConv
      (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q) =
      AddMonoidAlgebra.lift k R X t (T (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q)) := rfl
  rw [e, F.torus_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

end Point

section Radical

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {n : ℕ} {c : Fin n → Fin n → H} (F : WeightFrame P.torus c)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Translations are diagonal. -/
theorem pointMatrix_loopPoint (l : X →+ ℤ) :
    F.pointMatrix (P.loopPoint l) =
      Matrix.diagonal fun a => HahnSeries.single (l (F.weight a)) 1 := by
  refine Matrix.ext fun a b => ?_
  rw [pointMatrix_apply, BorelTorus.loopPoint_apply]
  have e : P.cocharacterHom l (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q) =
      AddMonoidAlgebra.mapDomainBialgHom k l
        (P.torus (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q)) := rfl
  rw [e, F.torus_apply]
  split_ifs with h
  · subst h
    rw [BorelTorus.toLaurentSeries_mapDomain_single, map_one, one_mul, Matrix.diagonal_apply_eq]
  · rw [map_zero, map_zero, Matrix.diagonal_apply_ne _ h]

open PositiveGradedBialgebra in
/-- **Points of the unipotent radical raise a cocharacter positive on the positive roots.** -/
theorem isRaising_pointMatrix (hH : IsReductive k H) (hc : IsComatrix (k := k) c)
    {γ : X →+ ℤ} (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α) {R : Type u} [CommRing R] [Algebra k R]
    {u : Points k H R} (hu : ∀ a ∈ P.radical, u.val.ofConv a = 0) :
    (F.pointMatrix u).IsRaising (fun a => γ (F.weight a)) ∧
      (F.pointMatrix u⁻¹).IsRaising (fun a => γ (F.weight a)) := by
  classical
  have : Algebra.Smooth k H := hH.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨-, -, -, -, hbot⟩ := P.exists_isPositiveGrading_radical hH
  set A := CharacterAction.conjugation P.isNormalised_radical with hAdef
  have hA : IsPositiveGrading γ A.grading :=
    P.isPositiveGrading_radical fun x hx => hbot x fun hx' => hx.not_gt (hγ x hx')
  obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq P.radical hu
  suffices key : ∀ v : Points k (H ⧸ P.radical) R,
      (F.pointMatrix (subgroupPoints P.radical v)).IsRaising (fun a => γ (F.weight a)) from
    ⟨key v, by rw [← map_inv]; exact key v⁻¹⟩
  intro v a b hab
  set f := ∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q with hf
  have hcounit : Coalgebra.counit (R := k) f = if a = b then 1 else 0 := by
    have h := congrFun (congrFun F.inv_mul a) b
    simp only [hf, map_sum, map_smul, hc.2, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have hmem : Ideal.Quotient.mk P.radical f ∈ A.grading (F.weight a - F.weight b) := by
    rw [CharacterAction.mem_grading]
    let t := AddMonoidAlgebra.of (H ⧸ P.radical) X
    have ht : (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ =
        HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (t.comp invMonoidHom) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← torusPoint_mul, show t * t.comp invMonoidHom = 1 from
        MonoidHom.ext fun x => by simp [← map_mul], torusPoint_one]
    change (subgroupPoints P.radical (A.act t (CharacterAction.genericPoint))).val.ofConv f = _
    rw [hAdef, CharacterAction.subgroupPoints_act, hf, ← F.pointMatrix_apply,
      F.pointMatrix_mul hc, F.pointMatrix_mul hc, ht, F.pointMatrix_torusPoint,
      F.pointMatrix_torusPoint, Matrix.mul_diagonal, Matrix.diagonal_mul,
      F.pointMatrix_apply, ← hf]
    change AddMonoidAlgebra.single _ (1 : H ⧸ P.radical) *
      AddMonoidAlgebra.single 0 (Ideal.Quotient.mk P.radical f) *
        AddMonoidAlgebra.single _ (1 : H ⧸ P.radical) = _
    simp [AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]
  rw [pointMatrix_apply, ← hf, subgroupPoints_apply, Matrix.one_apply]
  by_cases hw : F.weight a = F.weight b
  · rw [hw, sub_self] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hA.zero_le hmem)
    have hr' := congrArg (Coalgebra.counit (R := k)) hr
    rw [Bialgebra.counit_algebraMap, counit_mk, hcounit] at hr'
    rw [← hr, AlgHom.commutes, hr']
    split_ifs <;> simp
  · have hbot' := hA.eq_bot _ (sub_ne_zero.2 hw) (by simp only [map_sub] at hab ⊢; omega)
    rw [hbot', Submodule.mem_bot] at hmem
    rw [hmem, map_zero, if_neg fun e => hw (congrArg F.weight e)]

end Radical

end FDComod.WeightFrame
