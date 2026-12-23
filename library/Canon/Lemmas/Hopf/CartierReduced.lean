/-
Cartier's theorem: affine algebraic groups in characteristic zero are reduced.
-/
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cartier's theorem

Let `k` be algebraically closed with `ℚ ⊆ k`.  Then every commutative Hopf `k`-algebra of finite
type is reduced.  At the unit the Euler derivation `E = ∑ xᵢ Dᵢ`, for coordinates `xᵢ` in the
augmentation ideal `m` and the dual left-invariant derivations `Dᵢ`, acts as `n` on `mⁿ` modulo
`mⁿ⁺¹`, and derivations keep nilpotent elements nilpotent; so a nilpotent element lies in every
power of `m`, by translation in every power of every maximal ideal, and hence is zero by Krull's
intersection theorem.

## Main results

* `HopfAlgebra.isReduced_of_charZero`: the coordinate ring is reduced.
* `HopfAlgebra.tensor_ext_of_points`: points separate a tensor product with the coordinate ring.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- A derivation in characteristic zero keeps nilpotent elements nilpotent. -/
theorem isNilpotent_derivation [CharZero k] (D : Derivation k H H) {f : H}
    (hf : IsNilpotent f) : IsNilpotent (D f) := by
  obtain ⟨N, hN⟩ := hf
  have step : ∀ j m : ℕ, f ^ (j + 1) * D f ^ m = 0 → f ^ j * D f ^ (m + 2) = 0 := by
    intro j m h
    have h1 : D (f ^ (j + 1) * D f ^ m) = 0 := by rw [h, map_zero]
    rw [D.leibniz, D.leibniz_pow, D.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right] at h1
    have h2 : ((j + 1 : ℕ) : k) • (f ^ j * D f ^ (m + 2)) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      rcases m with _ | m
      · push_cast at h1 ⊢
        linear_combination (D f) * h1
      · simp only [add_tsub_cancel_right] at h1
        push_cast at h1 ⊢
        linear_combination (D f) * h1 - ((m : H) + 1) * D (D f) * h
    exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j))
  have key : ∀ j, f ^ (N - j) * D f ^ (2 * j) = 0 := by
    intro j
    induction j with
    | zero => simp [hN]
    | succ j ih =>
      by_cases hj : j < N
      · have h3 : N - j = N - (j + 1) + 1 := by omega
        rw [h3] at ih
        exact (step _ _ ih : f ^ (N - (j + 1)) * D f ^ (2 * (j + 1)) = 0)
      · rw [show N - (j + 1) = N - j by omega, mul_add, pow_add, ← mul_assoc, ih, zero_mul]
  exact ⟨2 * N, by simpa using key N⟩

/-- The left-invariant derivation of a point derivation exists, and its value at the unit is the
point derivation. -/
theorem exists_leftInvariantDerivation (ξ : PointDerivation k H) :
    ∃ D : Derivation k H H, ∀ f, counit (R := k) (D f) = PointDerivation.toForm k H ξ f := by
  let Z : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (PointDerivation.toForm k H ξ).lTensor H
  let V : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (counit (R := k) (A := H)).lTensor H
  have hV : ∀ f : H, V (comul f) = f := fun f ↦ by
    simp [V, Coalgebra.lTensor_counit_comul]
  have hmul : ∀ u w, Z (u * w) = V u * Z w + V w * Z u := fun u w ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; ring
      | tmul c d =>
        simp only [Z, V, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          PointDerivation.toForm_mul, Algebra.smul_def, map_add, map_mul]
        ring
  refine ⟨Derivation.mk' (Z ∘ₗ comul) fun a b ↦ ?_, fun f ↦ ?_⟩
  · simp only [LinearMap.comp_apply, Bialgebra.comul_mul, hmul, hV, smul_eq_mul]
  · have h : ∀ u : H ⊗[k] H, counit (R := k) (Z u) = PointDerivation.toForm k H ξ
        (TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H u)) := fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp [Z, mul_comm]
    change counit (R := k) (Z (comul f)) = _
    rw [h, Coalgebra.rTensor_counit_comul]
    simp

variable [Algebra.FiniteType k H]

/-- A set of functions that vanish at the unit and that is stable under a derivation of `H` for
each point derivation, with that value at the unit, lies in every power of the augmentation
ideal. -/
theorem mem_pow_ker_counit_of_forall_derivation_mem [CharZero k] (S : Set H)
    (hS : ∀ f ∈ S, counit (R := k) f = 0) (D₀ : PointDerivation k H → Derivation k H H)
    (hD₀ : ∀ ξ f, counit (R := k) (D₀ ξ f) = PointDerivation.toForm k H ξ f)
    (hstable : ∀ ξ, ∀ f ∈ S, D₀ ξ f ∈ S) {f : H} (hf : f ∈ S) (n : ℕ) :
    f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n := by
  classical
  set m := RingHom.ker (Bialgebra.counitAlgHom k H) with hm
  have hmem : ∀ a : H, a ∈ m ↔ counit (R := k) a = 0 := fun a ↦ RingHom.mem_ker
  have hcentred : ∀ a : H, a - algebraMap k H (counit (R := k) a) ∈ m := fun a ↦ by
    rw [hmem, map_sub, Bialgebra.counit_algebraMap, sub_self]
  let W : Submodule k H := (m ^ 2).restrictScalars k
  let P : H →ₗ[k] H ⧸ W :=
    W.mkQ ∘ₗ (LinearMap.id - Algebra.linearMap k H ∘ₗ counit)
  have hP : ∀ y, (∀ ξ, PointDerivation.toForm k H ξ y = 0) → y ∈ m → y ∈ m ^ 2 := by
    intro y hy hym
    have h0 : P y = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ ↦ hy
        (PointDerivation.mk (φ ∘ₗ P) fun a b ↦ ?_)
      simp only [LinearMap.comp_apply]
      refine Eq.trans (congrArg φ (?_ : P (a * b) =
        counit (R := k) a • P b + counit (R := k) b • P a)) (by simp [mul_comm])
      simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Algebra.linearMap_apply, ← map_smul, ← map_add]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have h2 : (a - algebraMap k H (counit a)) * (b - algebraMap k H (counit b)) ∈ m ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (hcentred a) (hcentred b)
      simp only [W, Submodule.restrictScalars_mem]
      convert h2 using 1
      simp only [Bialgebra.counit_mul, map_mul, Algebra.smul_def]
      ring
    simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      (hmem y).1 hym, map_zero, sub_zero] at h0
    exact (Submodule.Quotient.mk_eq_zero W).1 h0
  let b := Module.finBasis k (PointDerivation k H)
  let ev : H →ₗ[k] Module.Dual k (PointDerivation k H) := (PointDerivation.toForm k H).flip
  have hev : Function.Surjective ev := LinearMap.dualMap_injective_iff.1 <| by
    rw [injective_iff_map_eq_zero]
    intro Ψ hΨ
    obtain ⟨ξ, rfl⟩ := (Module.evalEquiv k (PointDerivation k H)).surjective Ψ
    have hξ : ξ = 0 := PointDerivation.ext fun a ↦ by
      rw [map_zero, LinearMap.zero_apply]
      exact LinearMap.congr_fun hΨ a
    rw [hξ, map_zero]
  choose a ha using fun i ↦ hev (b.coord i)
  let x := fun i ↦ a i - algebraMap k H (counit (R := k) (a i))
  have hx : ∀ i j, PointDerivation.toForm k H (b j) (x i) = b.coord i (b j) := fun i j ↦ by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one,
      smul_zero, sub_zero, ← ha i]
    rfl
  have hspan : ∀ y ∈ m, (∑ i, PointDerivation.toForm k H (b i) y • x i) - y ∈ m ^ 2 := by
    intro y hy
    refine hP _ (fun ξ ↦ ?_) (sub_mem (sum_mem fun i _ ↦
      Submodule.smul_of_tower_mem m _ (hcentred (a i))) hy)
    have hlin : (PointDerivation.toForm k H).flip
        ((∑ i, PointDerivation.toForm k H (b i) y • x i) - y) = 0 := b.ext fun j ↦ by
      simp only [LinearMap.flip_apply, LinearMap.zero_apply, map_sub, map_sum, map_smul,
        LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hx,
        Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
      simp [Finsupp.single_apply]
    exact LinearMap.congr_fun hlin ξ
  let D := fun i ↦ D₀ (b i)
  have hD : ∀ i y, counit (R := k) (D i y) = PointDerivation.toForm k H (b i) y :=
    fun i ↦ hD₀ (b i)
  let E : Derivation k H H := ∑ i, x i • D i
  have hE : ∀ f, E f = ∑ i, x i * D i f := fun f ↦ by
    rw [show E f = (∑ i, x i • D i) f from rfl, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
      Finset.sum_apply]
    rfl
  have hE1 : ∀ y ∈ m, E y - y ∈ m ^ 2 := by
    intro y hy
    have h1 : E y - ∑ i, PointDerivation.toForm k H (b i) y • x i ∈ m ^ 2 := by
      rw [hE, ← Finset.sum_sub_distrib, pow_two]
      refine sum_mem fun i _ ↦ ?_
      rw [← hD, Algebra.smul_def, mul_comm (algebraMap k H _), ← mul_sub]
      exact Ideal.mul_mem_mul (hcentred (a i)) (hcentred _)
    simpa using add_mem h1 (hspan y hy)
  have hEn : ∀ n, ∀ g ∈ m ^ n, E g - n • g ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro g _
      rw [zero_smul, sub_zero, zero_add, pow_one, hE]
      exact sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (hcentred (a i))
    | succ n ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg (fun p hp q hq ↦ ?_) fun p q hp hq ↦ ?_
      · have e : E (p * q) - (n + 1) • (p * q) = p * (E q - q) + (E p - n • p) * q := by
          rw [E.leibniz, smul_eq_mul, smul_eq_mul, succ_nsmul, nsmul_eq_mul, nsmul_eq_mul]
          ring
        rw [e]
        refine add_mem ?_ ?_
        · rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul hp (hE1 q hq)
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih p hp) hq
      · rw [map_add, smul_add, add_sub_add_comm]
        exact add_mem hp hq
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · rw [zero_add, pow_one, hmem]
      exact hS f hf
    · have h1 : E f ∈ m ^ (n + 1 + 1) := by
        rw [hE]
        refine sum_mem fun i _ ↦ ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hcentred (a i)) (ih (hstable (b i) f hf))
      have h2 : (n + 1 : ℕ) • f ∈ m ^ (n + 1 + 1) := by
        simpa using sub_mem h1 (hEn (n + 1) f (ih hf))
      rw [← Nat.cast_smul_eq_nsmul k] at h2
      have h3 := Submodule.smul_of_tower_mem (m ^ (n + 1 + 1)) (((n + 1 : ℕ) : k)⁻¹) h2
      rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), one_smul] at h3

/-- A nilpotent element lies in every power of the augmentation ideal. -/
theorem mem_pow_ker_counit_of_isNilpotent [CharZero k] {f : H} (hf : IsNilpotent f) (n : ℕ) :
    f ∈ RingHom.ker (Bialgebra.counitAlgHom k H) ^ n := by
  choose D hD using exists_leftInvariantDerivation (k := k) (H := H)
  exact mem_pow_ker_counit_of_forall_derivation_mem {f | IsNilpotent f}
    (fun g hg ↦ (hg.map (Bialgebra.counitAlgHom k H)).eq_zero) D hD
    (fun ξ g hg ↦ isNilpotent_derivation (D ξ) hg) hf n

/-- **Cartier's theorem.**  A Hopf algebra `H` of finite type over such a field `k` has no
non-zero nilpotent element. -/
theorem isReduced_of_charZero [CharZero k] [IsAlgClosed k] : IsReduced H := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  refine ⟨fun f hf ↦ ?_⟩
  by_contra hne
  have htop : (Submodule.span H {f}).annihilator ≠ ⊤ := fun h ↦ hne <|
    (one_smul H f).symm.trans
      ((Submodule.mem_annihilator_span_singleton f 1).1 (h ▸ Submodule.mem_top))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (H ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k (H ⧸ M) :=
    .of_surjective (Ideal.Quotient.mkₐ k M) (Ideal.Quotient.mkₐ_surjective k M)
  have : Module.Finite k (H ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let e : k ≃ₐ[k] (H ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let g : H →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)
  have hg : ∀ y, g y = 0 → y ∈ M := fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.1
    ((map_eq_zero_iff e.symm e.symm.injective).1 hy)
  have hmap : (RingHom.ker (Bialgebra.counitAlgHom k H)).map (rightShift (pointInv g)) ≤ M := by
    refine Ideal.map_le_iff_le_comap.2 fun y hy ↦ hg _ ?_
    rw [apply_rightShift, toConv_pointInv, mul_inv_cancel]
    exact hy
  have hback : rightShift (pointInv g) (rightShift g f) = f := by
    rw [← AlgHom.comp_apply, rightShift_comp_rightShift, toConv_pointInv, inv_mul_cancel,
      rightShift_one, AlgHom.id_apply]
  have hf' : f ∈ (⨅ i : ℕ, M ^ i • ⊤ : Submodule H H) := by
    simp only [Submodule.mem_iInf, smul_eq_mul, Ideal.mul_top]
    intro i
    have h1 : f ∈ ((RingHom.ker (Bialgebra.counitAlgHom k H)) ^ i).map (rightShift (pointInv g)) :=
      hback ▸ Ideal.mem_map_of_mem _ (mem_pow_ker_counit_of_isNilpotent (hf.map (rightShift g)) i)
    rw [Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hmap i h1
  obtain ⟨r, hr⟩ := (M.mem_iInf_smul_pow_eq_bot_iff f).1 hf'
  have h1 : (1 - (r : H)) ∈ M := hle ((Submodule.mem_annihilator_span_singleton f _).2
    (by rw [sub_smul, one_smul, hr, sub_self]))
  exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (by simpa using add_mem h1 r.2))

/-- The points separate the elements of a tensor product with the coordinate ring. -/
theorem tensor_ext_of_points [CharZero k] [IsAlgClosed k] {M : Type*} [AddCommGroup M]
    [Module k M] {z w : M ⊗[k] H}
    (h : ∀ g : H →ₐ[k] k, TensorProduct.rid k M (g.toLinearMap.lTensor M z) =
      TensorProduct.rid k M (g.toLinearMap.lTensor M w)) : z = w := by
  classical
  have : IsReduced H := isReduced_of_charZero (k := k)
  let b := Module.Basis.ofVectorSpace k M
  have key : ∀ (g : H →ₐ[k] k) (x : M ⊗[k] H) i,
      b.repr (TensorProduct.rid k M (g.toLinearMap.lTensor M x)) i =
        g (TensorProduct.equivFinsuppOfBasisLeft b x i) := fun g x i ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m a =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
      simp [Finsupp.mapRange_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ sub_eq_zero.mp ?_)
  set c := TensorProduct.equivFinsuppOfBasisLeft b z i -
    TensorProduct.equivFinsuppOfBasisLeft b w i with hc
  have hpt : ∀ g : H →ₐ[k] k, g c = 0 := fun g ↦ by
    rw [hc, map_sub, ← key, ← key, h, sub_self]
  have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k)
  have hjac : c ∈ (⊥ : Ideal H).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M' ⟨-, hM'⟩
    let _ : Field (H ⧸ M') := Ideal.Quotient.field M'
    have : Algebra.FiniteType k (H ⧸ M') :=
      .of_surjective (Ideal.Quotient.mkₐ k M') (Ideal.Quotient.mkₐ_surjective k M')
    have : Module.Finite k (H ⧸ M') := finite_of_finite_type_of_isJacobsonRing k _
    let e : k ≃ₐ[k] (H ⧸ M') := AlgEquiv.ofBijective (Algebra.ofId k _)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff e.symm e.symm.injective).1
      (hpt (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M'))))
  rwa [IsJacobsonRing.out ‹_› (Ideal.isRadical_bot : (⊥ : Ideal H).IsRadical), Ideal.mem_bot] at hjac

end HopfAlgebra

end
