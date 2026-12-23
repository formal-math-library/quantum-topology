import Canon.Lemmas.FurtherProofs.QuiverAzumaya.DiagonalPolynomial
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Fibre
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Hilbert functions of invariants over a graded polynomial ring

A graded algebra is free over polynomials in central elements, and the quotient by the variables has
a linear section that commutes with some elements of degree zero.  Then the multiplications by these
elements are constant in a suitable homogeneous basis, and the elements of a left ideal which they
kill have the Hilbert function of a free module over the polynomials.

* `FurtherProofs.QuiverAzumaya.exists_constant_basis`: the basis.
* `FurtherProofs.QuiverAzumaya.exists_finrank_eq_sum_powerCount`: the dimensions.
-/

noncomputable section

open MvPolynomial

namespace FurtherProofs.QuiverAzumaya

section Graded

variable {G J I M : Type} [AddCommGroup G] [Fintype I] [AddCommGroup M] [Module ℂ M]
  [Module (MvPolynomial J ℂ) M] [IsScalarTower ℂ (MvPolynomial J ℂ) M] {wt : J → G}
  {𝒜 : G → Submodule ℂ M}

omit [IsScalarTower ℂ (MvPolynomial J ℂ) M] in
/-- Multiplication by a monomial raises the degree by that of the monomial. -/
theorem monomial_smul_mem (hX : ∀ u g, ∀ w ∈ 𝒜 g, (X u : MvPolynomial J ℂ) • w ∈ 𝒜 (g + wt u))
    (m : J →₀ ℕ) {g : G} {w : M} (hw : w ∈ 𝒜 g) :
    monomial m (1 : ℂ) • w ∈ 𝒜 (g + Finsupp.weight wt m) := by
  induction m using Finsupp.induction_linear generalizing g w with
  | zero => simpa using hw
  | add m m' h h' =>
    have h1 := h (h' hw)
    rwa [smul_smul, monomial_mul, one_mul, add_assoc, add_comm (Finsupp.weight wt m'),
      ← map_add] at h1
  | single u n =>
    induction n generalizing g w with
    | zero => simpa using hw
    | succ n ih =>
      have h1 := hX u _ _ (ih hw)
      rwa [smul_smul, X, monomial_mul, one_mul, ← Finsupp.single_add, add_comm 1, add_assoc,
        show Finsupp.weight wt (Finsupp.single u n) + wt u =
          Finsupp.weight wt (Finsupp.single u (n + 1)) by
            simp [Finsupp.weight_single]] at h1

omit [AddCommGroup G] [Module ℂ M] [IsScalarTower ℂ (MvPolynomial J ℂ) M] in
/-- The elements whose coordinates have no constant coefficients are kept by all operators. -/
theorem constantCoeff_repr_map (b : Module.Basis I (MvPolynomial J ℂ) M)
    (f : M →ₗ[MvPolynomial J ℂ] M) {w : M} (hw : ∀ k, constantCoeff (b.repr w k) = 0) (k : I) :
    constantCoeff (b.repr (f w) k) = 0 := by
  rw [← b.sum_repr w]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_mul, hw, zero_mul, Finset.sum_const_zero]

variable [DecidableEq G] [DirectSum.Decomposition 𝒜]

omit [AddCommGroup G] in
/-- The coordinates of a homogeneous element in a homogeneous basis. -/
theorem repr_eq_zero_of_mem {B : Type*} (b : Module.Basis B ℂ M) {δ : B → G}
    (hb : ∀ i, b i ∈ 𝒜 (δ i)) {g : G} {w : M} (hw : w ∈ 𝒜 g) {i : B} (hi : δ i ≠ g) :
    b.repr w i = 0 := by
  have h : b.coord i ∘ₗ (𝒜 g).subtype ∘ₗ DirectSum.component ℂ G (fun i => 𝒜 i) g ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap = 0 := by
    refine b.ext fun j => ?_
    show b.repr (DirectSum.decompose 𝒜 (b j) g : M) i = 0
    by_cases hj : δ j = g
    · have hij : j ≠ i := fun h => hi (h ▸ hj)
      rw [DirectSum.decompose_of_mem_same 𝒜 (hj ▸ hb j), b.repr_self, Finsupp.single_eq_of_ne' hij]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 (hb j) hj, map_zero, Finsupp.zero_apply]
  have h1 : b.repr (DirectSum.decompose 𝒜 w g : M) i = 0 := LinearMap.congr_fun h w
  rwa [DirectSum.decompose_of_mem_same 𝒜 hw] at h1

omit [Fintype I] in
/-- The coefficients of the coordinates of a homogeneous element in a homogeneous basis over the
polynomials. -/
theorem coeff_repr_eq_zero_of_mem
    (hX : ∀ u g, ∀ w ∈ 𝒜 g, (X u : MvPolynomial J ℂ) • w ∈ 𝒜 (g + wt u))
    (b : Module.Basis I (MvPolynomial J ℂ) M) {δ : I → G} (hb : ∀ i, b i ∈ 𝒜 (δ i)) {g : G} {w : M}
    (hw : w ∈ 𝒜 g) {m : J →₀ ℕ} {i : I} (h : δ i + Finsupp.weight wt m ≠ g) :
    coeff m (b.repr w i) = 0 := by
  have h1 := repr_eq_zero_of_mem ((basisMonomials J ℂ).smulTower b) (i := (m, i))
    (δ := fun p => δ p.2 + Finsupp.weight wt p.1) (fun p => ?_) hw h
  · exact h1
  · rw [Module.Basis.smulTower_apply, coe_basisMonomials]
    exact monomial_smul_mem hX p.1 (hb p.2)

omit [DecidableEq G] [DirectSum.Decomposition 𝒜] in
/-- The coefficients of degree `h` in a basis for which the elements with constant coefficients are
kept by some operators, that are killed by these operators. -/
def constantPart (b : Module.Basis I (MvPolynomial J ℂ) M) (δ : I → G)
    (T : Set (M →ₗ[MvPolynomial J ℂ] M)) (h : G) : Submodule ℂ (I → ℂ) where
  carrier := {r | (∀ i, δ i ≠ h → r i = 0) ∧ ∀ f ∈ T, f (∑ i, r i • b i) = 0}
  zero_mem' := by simp
  add_mem' h h' := ⟨fun i hi => by simp [h.1 i hi, h'.1 i hi], fun f hf => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, h.2 f hf, h'.2 f hf,
      add_zero]⟩
  smul_mem' a r h := ⟨fun i hi => by simp [h.1 i hi], fun f hf => by
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
    rw [← algebraMap_smul (MvPolynomial J ℂ), map_smul, h.2 f hf, smul_zero]⟩

/-- A free module over polynomials with a homogeneous basis, and operators that are constant in
it: the elements of degree `g` which the operators kill. -/
theorem finrank_eq_sum_constantPart
    (hX : ∀ u g, ∀ w ∈ 𝒜 g, (X u : MvPolynomial J ℂ) • w ∈ 𝒜 (g + wt u))
    (b : Module.Basis I (MvPolynomial J ℂ) M) {δ : I → G} (hb : ∀ i, b i ∈ 𝒜 (δ i))
    {T : Set (M →ₗ[MvPolynomial J ℂ] M)}
    (hT : ∀ f ∈ T, ∀ i, ∃ τ : I → ℂ, f (b i) = ∑ k, τ k • b k) {g : G}
    {S : Finset (J →₀ ℕ)} (hS : ∀ m i, δ i + Finsupp.weight wt m = g → m ∈ S)
    {W : Submodule ℂ M} (hW : ∀ w, w ∈ W ↔ w ∈ 𝒜 g ∧ ∀ f ∈ T, f w = 0) :
    Module.finrank ℂ W =
      ∑ m ∈ S, Module.finrank ℂ (constantPart b δ T (g - Finsupp.weight wt m)) := by
  classical
  let B := (basisMonomials J ℂ).smulTower b
  have hB (m i) : B (m, i) = monomial m (1 : ℂ) • b i := by
    rw [Module.Basis.smulTower_apply, coe_basisMonomials]
  let E : (∀ m : S, constantPart b δ T (g - Finsupp.weight wt m.1)) →ₗ[ℂ] M :=
    { toFun := fun r => ∑ m : S, ∑ i, (r m : I → ℂ) i • B (m, i)
      map_add' := fun r r' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a r => by simp [Finset.smul_sum, mul_smul] }
  have hE (r) (m : J →₀ ℕ) (i) : B.repr (E r) (m, i) =
      if h : m ∈ S then (r ⟨m, h⟩ : I → ℂ) i else 0 := by
    rw [show E r = ∑ m : S, ∑ i, (r m : I → ℂ) i • B (m, i) from rfl]
    simp only [map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    split_ifs with h
    · exact (Finset.sum_eq_single (⟨m, h⟩ : S)
        (fun m' _ hm' => if_neg fun h' => hm' (Subtype.ext h'))
        fun h' => absurd (Finset.mem_univ _) h').trans (if_pos rfl)
    · exact Finset.sum_eq_zero fun m' _ => if_neg fun h' : (m' : J →₀ ℕ) = m => h (h' ▸ m'.2)
  have hrange : LinearMap.range E = W := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨r, rfl⟩
      have hr : E r = ∑ m : S, monomial m.1 (1 : ℂ) • ∑ i, (r m : I → ℂ) i • b i := by
        simp only [Finset.smul_sum, smul_comm _ (_ : ℂ), ← hB]
        rfl
      refine (hW _).2 ⟨?_, fun f hf => ?_⟩
      · refine sum_mem fun m _ => sum_mem fun i _ => ?_
        by_cases hi : δ i = g - Finsupp.weight wt m.1
        · refine Submodule.smul_mem _ _ ?_
          have h1 := monomial_smul_mem hX m.1 (hb i)
          rwa [← hB, hi, sub_add_cancel] at h1
        · rw [(r m).2.1 i hi, zero_smul]
          exact zero_mem _
      · rw [hr, map_sum]
        exact Finset.sum_eq_zero fun m _ => by rw [map_smul, (r m).2.2 f hf, smul_zero]
    · obtain ⟨hg, hf⟩ := (hW w).1 hw
      refine ⟨fun m => ⟨fun i => B.repr w (m, i), fun i hi =>
        coeff_repr_eq_zero_of_mem hX b hb hg fun h => hi (eq_sub_of_add_eq h), fun f hfT => ?_⟩,
        B.ext_elem fun ⟨m, i⟩ => ?_⟩
      · choose τ hτ using hT f hfT
        have hf' : ∀ k, ∑ i, τ i k • B.coord (m, i) =
            B.coord (m, k) ∘ₗ f.restrictScalars ℂ := fun k => B.ext fun ⟨m', i⟩ => by
          simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hB, map_smul, hτ,
            Finset.smul_sum, smul_comm _ (_ : ℂ)]
          simp only [← hB]
          simp [Finsupp.single_apply, ite_and]
        have h1 : ∀ k, ∑ i, B.repr w (m, i) * τ i k = 0 := fun k => by
          simpa [hf f hfT, mul_comm] using LinearMap.congr_fun (hf' k) w
        have h2 (a : ℂ) (x : M) : f (a • x) = a • f x := map_smul (f.restrictScalars ℂ) a x
        simp only [map_sum, h2, hτ, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun k _ => by rw [← Finset.sum_smul, h1, zero_smul]
      · rw [hE]
        split_ifs with h
        · rfl
        · exact (coeff_repr_eq_zero_of_mem hX b hb hg fun h' => h (hS m i h')).symm
  rw [← hrange, LinearMap.finrank_range_of_inj, Module.finrank_pi_fintype, Finset.sum_coe_sort S
    fun m => Module.finrank ℂ (constantPart b δ T (g - Finsupp.weight wt m))]
  refine (injective_iff_map_eq_zero E).2 fun r hr =>
    funext fun m => Subtype.ext (funext fun i => ?_)
  simpa [hr] using (hE r m i).symm

omit [Fintype I] in
/-- The coordinates of the homogeneous parts of an element. -/
theorem coeff_repr_decompose
    (hX : ∀ u g, ∀ w ∈ 𝒜 g, (X u : MvPolynomial J ℂ) • w ∈ 𝒜 (g + wt u))
    (b : Module.Basis I (MvPolynomial J ℂ) M) {δ : I → G} (hb : ∀ i, b i ∈ 𝒜 (δ i)) (w : M) (g : G)
    (m : J →₀ ℕ) (i : I) : coeff m (b.repr (DirectSum.decompose 𝒜 w g) i) =
      if δ i + Finsupp.weight wt m = g then coeff m (b.repr w i) else 0 := by
  induction w using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous h w =>
    rcases eq_or_ne h g with rfl | hg
    · rw [DirectSum.decompose_of_mem_same 𝒜 w.2]
      split_ifs with h1
      · rfl
      · exact coeff_repr_eq_zero_of_mem hX b hb w.2 h1
    · rw [DirectSum.decompose_of_mem_ne 𝒜 w.2 hg]
      split_ifs with h1
      · simpa using (coeff_repr_eq_zero_of_mem hX b hb w.2 (h1.trans_ne hg.symm)).symm
      · simp
  | add w w' h h' =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, Finsupp.add_apply,
      coeff_add, h, h', map_add, Finsupp.add_apply, coeff_add]
    split_ifs <;> simp

omit [AddCommGroup G] in
/-- The homogeneous parts of an element, and operators of degree zero. -/
theorem map_decompose {f : M →ₗ[ℂ] M} (hf : ∀ g, ∀ w ∈ 𝒜 g, f w ∈ 𝒜 g) (w : M) (g : G) :
    f (DirectSum.decompose 𝒜 w g) = DirectSum.decompose 𝒜 (f w) g := by
  induction w using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous h w =>
    rcases eq_or_ne h g with rfl | hg
    · rw [DirectSum.decompose_of_mem_same 𝒜 w.2, DirectSum.decompose_of_mem_same 𝒜 (hf _ _ w.2)]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 w.2 hg, DirectSum.decompose_of_mem_ne 𝒜 (hf _ _ w.2) hg,
        map_zero]
  | add w w' h h' =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, h, h', map_add,
      DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]

/-- A linear section of the quotient by the variables gives a new homogeneous basis, in which the
operators that commute with the section are constant. -/
theorem exists_constant_basis [DecidableEq I]
    (h0 : ∀ m : J →₀ ℕ, Finsupp.weight wt m = 0 → m = 0)
    (hX : ∀ u g, ∀ w ∈ 𝒜 g, (X u : MvPolynomial J ℂ) • w ∈ 𝒜 (g + wt u))
    (b : Module.Basis I (MvPolynomial J ℂ) M) {δ : I → G} (hb : ∀ i, b i ∈ 𝒜 (δ i))
    (s : M →ₗ[ℂ] M) (hs0 : ∀ u w, s ((X u : MvPolynomial J ℂ) • w) = 0)
    (hs1 : ∀ i k, constantCoeff (b.repr (s (b i)) k) = if i = k then 1 else 0) :
    ∃ b' : Module.Basis I (MvPolynomial J ℂ) M, (∀ i, b' i ∈ 𝒜 (δ i)) ∧
      ∀ f : M →ₗ[MvPolynomial J ℂ] M, (∀ g, ∀ w ∈ 𝒜 g, f w ∈ 𝒜 g) → (∀ w, s (f w) = f (s w)) →
        ∀ i, ∃ τ : I → ℂ, f (b' i) = ∑ k, τ k • b' k := by
  let v (i : I) : M := DirectSum.decompose 𝒜 (s (b i)) (δ i)
  have hv (m : J →₀ ℕ) (i k : I) : coeff m (b.repr (v i) k) =
      if δ k + Finsupp.weight wt m = δ i then coeff m (b.repr (s (b i)) k) else 0 :=
    coeff_repr_decompose hX b hb _ _ m k
  have hdet : b.det v = 1 := by
    rw [Module.Basis.det_apply]
    have hw : IsWeightedHomogeneous wt (b.toMatrix v).det 0 := by
      rw [Matrix.det_apply]
      refine Submodule.sum_mem (weightedHomogeneousSubmodule ℂ wt 0) fun σ _ => ?_
      rw [Units.smul_def]
      refine zsmul_mem ?_ _
      have h1 := IsWeightedHomogeneous.prod Finset.univ (fun i => b.toMatrix v (σ i) i)
        (fun i => δ i - δ (σ i)) (w := wt) fun i _ m hm => ?_
      · rwa [Finset.sum_sub_distrib, Equiv.sum_comp σ δ, sub_self] at h1
      · rw [Module.Basis.toMatrix_apply, hv] at hm
        exact eq_sub_of_add_eq' (by_contra fun h => hm (if_neg h))
    have h1 : constantCoeff (b.toMatrix v).det = 1 := by
      rw [RingHom.map_det, ← Matrix.det_one (n := I)]
      congr 1
      ext k i
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply, constantCoeff_eq,
        hv, ← constantCoeff_eq, hs1, map_zero, add_zero, Matrix.one_apply]
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [hk, hk.symm]
    classical
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [coeff_one]
    split_ifs with hm
    · rw [← hm, ← constantCoeff_eq, h1]
    · exact by_contra fun h => hm (h0 m (hw h)).symm
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2 (hdet ▸ isUnit_one)
  refine ⟨Module.Basis.mk hli hsp.ge, fun i => ?_, fun f hf hsf i => ?_⟩
  · rw [Module.Basis.mk_apply]
    exact SetLike.coe_mem _
  · have hs (p : MvPolynomial J ℂ) (w : M) : s (p • w) = constantCoeff p • s w := by
      induction p using MvPolynomial.induction_on generalizing w with
      | C a => rw [← algebraMap_eq, algebraMap_smul, map_smul, algebraMap_eq, constantCoeff_C]
      | add p p' h h' => rw [add_smul, map_add, h, h', map_add, add_smul]
      | mul_X p u h => rw [mul_comm, mul_smul, hs0, map_mul, constantCoeff_X, zero_mul, zero_smul]
    refine ⟨fun k => constantCoeff (b.repr (f (b i)) k), ?_⟩
    simp only [Module.Basis.mk_apply]
    have h1 : f (v i) = DirectSum.decompose 𝒜 (s (f (b i))) (δ i) := by
      rw [hsf]
      exact map_decompose (f := f.restrictScalars ℂ) hf _ _
    let π : M →ₗ[ℂ] M := (𝒜 (δ i)).subtype ∘ₗ DirectSum.component ℂ G (fun i => 𝒜 i) (δ i) ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
    refine h1.trans (Eq.trans (b := π (s (f (b i)))) rfl ?_)
    conv_lhs => rw [← b.sum_repr (f (b i)), map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs, map_smul]
    by_cases hk : δ k = δ i
    · show _ = _ • (DirectSum.decompose 𝒜 (s (b k)) (δ k) : M)
      rw [hk]
      rfl
    · rw [constantCoeff_eq, coeff_repr_eq_zero_of_mem hX b hb (hf _ _ (hb i)) (by simpa using hk),
        zero_smul, zero_smul]

end Graded

/-- The number of tuples whose sum is a given multiple. -/
theorem card_sum_eq {J : Type*} [Fintype J] (hJ : 0 < Fintype.card J) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (a α : ℕ) : Nat.card {m : J → ℕ // (ℓ : ℤ) * ∑ u, (m u : ℤ) = a - α} =
      powerCount (Fintype.card J) ℓ a α := by
  classical
  unfold powerCount
  split_ifs with h
  · obtain ⟨hle, p, hp⟩ := h
    have hm (m : J → ℕ) : (ℓ : ℤ) * ∑ u, (m u : ℤ) = a - α ↔ ∑ u, m u = p := by
      have : (a : ℤ) - α = ℓ * p := by omega
      rw [this, mul_right_inj' (by omega)]
      exact_mod_cast Iff.rfl
    rw [Nat.card_congr ((Equiv.subtypeEquivRight hm).trans (Sym.equivNatSumOfFintype J p).symm),
      Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, hp, Nat.mul_div_cancel_left p hℓ,
      add_comm p]
    exact Nat.choose_symm_of_eq_add (by omega)
  · have : IsEmpty {m : J → ℕ // (ℓ : ℤ) * ∑ u, (m u : ℤ) = a - α} := by
      refine ⟨fun ⟨m, hm⟩ => h ?_⟩
      have h1 : ℓ * ∑ u, m u + α = a := by
        have : ((ℓ * ∑ u, m u + α : ℕ) : ℤ) = a := by push_cast; omega
        exact_mod_cast this
      exact ⟨by omega, ∑ u, m u, by omega⟩
    exact Nat.card_of_isEmpty

variable {κ J : Type} [DecidableEq κ] [Fintype J] {ℓ : ℕ} {c : J → κ}

variable (ℓ c) in
/-- The variable `u` has degree `ℓ` in the direction `c u`. -/
abbrev directionWeight (u : J) : κ → ℤ := Pi.single (c u) (ℓ : ℤ)

/-- The degree of a monomial in the direction `k`. -/
theorem weight_directionWeight (m : J →₀ ℕ) (k : κ) :
    Finsupp.weight (directionWeight ℓ c) m k = ℓ * ∑ u : {u // c u = k}, (m u : ℤ) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun u => c u = k) (by simp) fun u => (m u : ℤ),
    Finset.mul_sum, Finset.sum_filter, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Pi.smul_apply, directionWeight, Pi.single_apply, nsmul_eq_mul, mul_ite, mul_zero, mul_comm]
  exact if_congr eq_comm rfl rfl

/-- The number of monomials of a given degree. -/
theorem card_weight_eq [Fintype κ] (hℓ : 0 < ℓ) {n : κ → ℕ}
    (hn : ∀ k, n k = Fintype.card {u // c u = k}) (hn0 : ∀ k, 0 < n k) (a α : κ → ℕ) :
    Nat.card {m : J →₀ ℕ // ∀ k, Finsupp.weight (directionWeight ℓ c) m k = a k - α k} =
      ∏ k, powerCount (n k) ℓ (a k) (α k) := by
  simp only [hn, ← card_sum_eq (hn _ ▸ hn0 _) hℓ, ← Nat.card_pi, weight_directionWeight]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquiv (Finsupp.equivFunOnFinite.trans
    ((Equiv.piCongrLeft (fun _ => ℕ) (Equiv.sigmaFiberEquiv c)).symm.trans
      (Equiv.piCurry fun _ _ => ℕ))) fun m => ?_) Equiv.subtypePiEquivPi)
  rfl

/-- A graded free module over the polynomials, and operators that are constant in a basis: the
elements killed by the operators have the Hilbert function of a free module. -/
theorem exists_finrank_eq_sum_of_constant {I M : Type} [Fintype κ] [Fintype I] [AddCommGroup M]
    [Module ℂ M] [Module (MvPolynomial J ℂ) M] [IsScalarTower ℂ (MvPolynomial J ℂ) M]
    {𝒜 : (κ → ℤ) → Submodule ℂ M} [DirectSum.Decomposition 𝒜] (hℓ : 0 < ℓ)
    (hX : ∀ u g, ∀ w ∈ 𝒜 g, (X u : MvPolynomial J ℂ) • w ∈ 𝒜 (g + directionWeight ℓ c u))
    (b : Module.Basis I (MvPolynomial J ℂ) M) {δ : I → κ → ℤ} (hb : ∀ i, b i ∈ 𝒜 (δ i))
    {T : Set (M →ₗ[MvPolynomial J ℂ] M)}
    (hT : ∀ f ∈ T, ∀ i, ∃ τ : I → ℂ, f (b i) = ∑ k, τ k • b k) {n : κ → ℕ}
    (hn : ∀ k, n k = Fintype.card {u // c u = k}) (hn0 : ∀ k, 0 < n k) (N : κ → ℕ)
    (hN : ∀ h, constantPart b δ T h ≠ ⊥ → ∀ k, -(N k : ℤ) ≤ h k ∧ h k ≤ 0) :
    ∃ (I' : Type) (_ : Fintype I') (α : I' → κ → ℕ), (∀ i k, α i k ≤ N k) ∧
      ∀ (a : κ → ℕ) (W : Submodule ℂ M),
        (∀ w, w ∈ W ↔ w ∈ 𝒜 (fun k => a k - N k) ∧ ∀ f ∈ T, f w = 0) →
          Module.finrank ℂ W = ∑ i, ∏ k, powerCount (n k) ℓ (a k) (α i k) := by
  classical
  let F (h : κ → ℤ) : ℕ := Module.finrank ℂ (constantPart b δ T h)
  have hF (h) (hh : F h ≠ 0) : constantPart b δ T h ≠ ⊥ := fun h' => hh (by simp [F, h'])
  refine ⟨Σ h : Finset.univ.image δ, Fin (F h), inferInstance, fun i k => (i.1.1 k + N k).toNat,
    fun i k => ?_, fun a W hW => ?_⟩
  · have h1 := hN i.1 (hF _ (Fin.pos i.2).ne') k
    dsimp only
    omega
  have hfin : {m : J →₀ ℕ | ∃ i, δ i + Finsupp.weight (directionWeight ℓ c) m =
      fun k => (a k : ℤ) - N k}.Finite := by
    rw [Set.ofPred_exists]
    refine Set.finite_iUnion fun i => ((Set.Finite.pi' fun u => Set.finite_Iic
      ((a (c u) : ℤ) - N (c u) - δ i (c u)).toNat).preimage (f := fun m : J →₀ ℕ => ⇑m)
        DFunLike.coe_injective.injOn).subset fun m hm u => ?_
    have h1 := congrFun hm (c u)
    rw [Pi.add_apply, weight_directionWeight] at h1
    have h2 : (m u : ℤ) ≤ ∑ u' : {u' // c u' = c u}, (m u' : ℤ) :=
      Finset.single_le_sum (f := fun u' : {u' // c u' = c u} => (m u' : ℤ))
        (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ ⟨u, rfl⟩)
    have h3 : ∑ u' : {u' // c u' = c u}, (m u' : ℤ) ≤ ℓ * ∑ u' : {u' // c u' = c u}, (m u' : ℤ) :=
      le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _) (by omega)
    show m u ≤ _
    omega
  rw [finrank_eq_sum_constantPart hX b hb hT (S := hfin.toFinset)
    (fun m i h => hfin.mem_toFinset.2 ⟨i, h⟩) hW, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h1 (h : κ → ℤ) : F h = ∑ h' : Finset.univ.image δ, if h = h' then F h' else 0 := by
    rw [Finset.sum_coe_sort (Finset.univ.image δ) fun h' => if h = h' then F h' else 0,
      Finset.sum_ite_eq]
    split_ifs with hh
    · rfl
    · have h2 : constantPart b δ T h = ⊥ := (Submodule.eq_bot_iff _).2 fun r hr =>
        funext fun i => hr.1 i fun hi => hh (hi ▸ Finset.mem_image_of_mem δ (Finset.mem_univ i))
      simp [F, h2]
  refine (Finset.sum_congr rfl fun m _ => h1 _).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun h _ => ?_))
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm]
  rcases eq_or_ne (F h) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  · rw [← card_weight_eq hℓ hn hn0, Nat.subtype_card]
    intro m
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h.2
    have h2 := hN h.1 (hF _ h0)
    rw [Finset.mem_filter, hfin.mem_toFinset]
    refine ⟨fun hm k => ?_, fun hm => ?_⟩
    · have h3 : (a k : ℤ) - N k - Finsupp.weight (directionWeight ℓ c) m k = h.1 k :=
        congrFun hm.2 k
      have h4 := h2 k
      omega
    · have h3 : (fun k => (a k : ℤ) - N k) - Finsupp.weight (directionWeight ℓ c) m = h.1 :=
        funext fun k => by
          have h4 := h2 k
          rw [Pi.sub_apply, hm]
          omega
      exact ⟨⟨i, by rw [hi, ← h3, sub_add_cancel]⟩, h3⟩

/-- Let `B` be a graded algebra, free over the polynomials in central elements `X u` of degree `ℓ`
in the directions `c u`, with a basis of degrees at most `n k (ℓ - 1)` in absolute value, `n k` the
number of `u` with `c u = k`.  Let `t` have the lowest degree and be regular.  If the quotient by
the `X u` has a section that commutes with the elements of `S`, of degree zero, then the elements of
`B t` killed by `S` have the Hilbert function of a free module. -/
theorem exists_finrank_eq_sum_powerCount {κ J I : Type} [Fintype κ] [DecidableEq κ] [Fintype J]
    [Fintype I] {ℓ : ℕ} (hℓ : 0 < ℓ) (c : J → κ) {B : Type} [Ring B] [Algebra ℂ B]
    [Algebra (MvPolynomial J ℂ) B] [IsScalarTower ℂ (MvPolynomial J ℂ) B]
    (𝒜 : (κ → ℤ) → Submodule ℂ B) [GradedAlgebra 𝒜]
    (hX : ∀ u, algebraMap (MvPolynomial J ℂ) B (X u) ∈ 𝒜 (Pi.single (c u) (ℓ : ℤ)))
    (b : Module.Basis I (MvPolynomial J ℂ) B) (δ : I → κ → ℤ) (hb : ∀ i, b i ∈ 𝒜 (δ i))
    (n : κ → ℕ) (hn : ∀ k, n k = Fintype.card {u // c u = k}) (hn0 : ∀ k, 0 < n k)
    (hδ : ∀ i k, |δ i k| ≤ n k * (ℓ - 1 : ℕ))
    {t : B} (ht : t ∈ 𝒜 fun k => -(n k * (ℓ - 1 : ℕ) : ℤ)) (hreg : ∃ y, t * y * t = t)
    {S : Set B} (hS : ∀ σ ∈ S, σ ∈ 𝒜 0) (s : B →ₗ[ℂ] B)
    (hs0 : ∀ u w, s (algebraMap (MvPolynomial J ℂ) B (X u) * w) = 0)
    (hs1 : ∀ w, w - s w ∈
      Submodule.span B (Set.range fun u => algebraMap (MvPolynomial J ℂ) B (X u)))
    (hsS : ∀ σ ∈ S, ∀ w, s (σ * w) = σ * s w) :
    ∃ (I' : Type) (_ : Fintype I') (α : I' → κ → ℕ), (∀ i k, α i k ≤ n k * (ℓ - 1)) ∧
      ∀ a : κ → ℕ, Module.finrank ℂ (killedPart 𝒜 t S fun k => a k - (n k * (ℓ - 1 : ℕ) : ℤ)) =
        ∑ i, ∏ k, powerCount (n k) ℓ (a k) (α i k) := by
  classical
  let R := MvPolynomial J ℂ
  -- an idempotent of degree zero with the same left ideal
  let N (k : κ) : ℤ := n k * (ℓ - 1 : ℕ)
  replace ht : t ∈ 𝒜 (-N) := ht
  obtain ⟨y, hy, hyt⟩ : ∃ y ∈ 𝒜 N, t * (y * t) = t := by
    obtain ⟨y, hy⟩ := hreg
    refine ⟨DirectSum.decompose 𝒜 y N, SetLike.coe_mem _, ?_⟩
    rw [← DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 ht,
      ← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 ht, ← mul_assoc, hy, add_neg_cancel, add_zero,
      DirectSum.decompose_of_mem_same 𝒜 ht]
  let e := y * t
  have he0 : e ∈ 𝒜 0 := add_neg_cancel N ▸ SetLike.mul_mem_graded hy ht
  have hee : e * e = e := by rw [mul_assoc, hyt]
  have hee' : (1 - e) * (1 - e) = 1 - e := IsIdempotentElem.one_sub hee
  have hX' (u) (g) (w) (hw : w ∈ 𝒜 g) : (X u : R) • w ∈ 𝒜 (g + directionWeight ℓ c u) := by
    rw [Algebra.smul_def, add_comm]
    exact SetLike.mul_mem_graded (hX u) hw
  -- a section that commutes with the idempotent
  let s' : B →ₗ[ℂ] B := LinearMap.mulRight ℂ e ∘ₗ s ∘ₗ LinearMap.mulRight ℂ e +
    LinearMap.mulRight ℂ (1 - e) ∘ₗ s ∘ₗ LinearMap.mulRight ℂ (1 - e)
  have hs' (w : B) : s' w = s (w * e) * e + s (w * (1 - e)) * (1 - e) := rfl
  have h1 (m : J →₀ ℕ) (hm : Finsupp.weight (directionWeight ℓ c) m = 0) : m = 0 := by
    ext u
    have h1 := congrFun hm (c u)
    rw [weight_directionWeight, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Int.natCast_nonneg _] at h1
    simpa using h1.resolve_left hℓ.ne' ⟨u, rfl⟩ (Finset.mem_univ _)
  have h2 (u : J) (w : B) : s' ((X u : R) • w) = 0 := by
    rw [hs', Algebra.smul_def, mul_assoc, mul_assoc, hs0, hs0, zero_mul, zero_mul, add_zero]
  have hX0 (x : B) (hx : x ∈ Submodule.span B (Set.range fun u => algebraMap R B (X u))) :
      ∀ k, constantCoeff (b.repr x k) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      simp [Algebra.algebraMap_eq_smul_one]
    | zero => simp
    | add x x' _ _ h h' => simp [h, h']
    | smul a x _ h => exact constantCoeff_repr_map b (LinearMap.mulLeft R a) h
  have h3 (i k : I) : constantCoeff (b.repr (s' (b i)) k) = if i = k then 1 else 0 := by
    have h4 : b i - s' (b i) = LinearMap.mulRight R e (b i * e - s (b i * e)) +
        LinearMap.mulRight R (1 - e) (b i * (1 - e) - s (b i * (1 - e))) := by
      rw [hs', LinearMap.mulRight_apply, LinearMap.mulRight_apply, sub_mul, sub_mul, mul_assoc, hee,
        mul_assoc (b i), hee', sub_add_sub_comm, ← mul_add, add_sub_cancel, mul_one]
    have h5 : constantCoeff (b.repr (b i - s' (b i)) k) = 0 := by
      rw [h4, map_add, Finsupp.add_apply, map_add, constantCoeff_repr_map b _ (hX0 _ (hs1 _)),
        constantCoeff_repr_map b _ (hX0 _ (hs1 _)), add_zero]
    rw [map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero] at h5
    rw [← h5, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  obtain ⟨b', hb', hf⟩ := exists_constant_basis h1 hX' b hb s' h2 h3
  let T : Set (B →ₗ[R] B) := {f | (∃ σ ∈ S, f = LinearMap.mulLeft R σ) ∨
    f = LinearMap.mulRight R (1 - e)}
  have hT : ∀ f ∈ T, ∀ i, ∃ τ : I → ℂ, f (b' i) = ∑ k, τ k • b' k := by
    rintro f (⟨σ, hσ, rfl⟩ | rfl)
    · refine hf _ (fun g w hw => zero_add g ▸ SetLike.mul_mem_graded (hS σ hσ) hw) fun w => ?_
      simp only [LinearMap.mulLeft_apply, hs', mul_assoc, hsS σ hσ, mul_add]
    · refine hf _ (fun g w hw => add_zero g ▸ SetLike.mul_mem_graded hw
        (sub_mem (SetLike.one_mem_graded 𝒜) he0)) fun w => ?_
      have h4 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
      have h5 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
      simp only [LinearMap.mulRight_apply, hs', mul_assoc, hee', h4, h5, mul_zero, map_zero,
        zero_mul, zero_add, add_mul]
  have hN (h : κ → ℤ) (hh : constantPart b' δ T h ≠ ⊥) (k : κ) :
      -((n k * (ℓ - 1) : ℕ) : ℤ) ≤ h k ∧ h k ≤ 0 := by
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hr0
    have hδi : δ i = h := by_contra fun h' => hi (hr.1 i h')
    rw [← hδi, Nat.cast_mul]
    refine ⟨(abs_le.1 (hδ i k)).1, not_lt.1 fun hk => hi ?_⟩
    let v := ∑ i, r i • b' i
    have hv : v ∈ 𝒜 h := sum_mem fun i _ => by
      by_cases hi : δ i = h
      · exact Submodule.smul_mem _ _ (hi ▸ hb' i)
      · rw [hr.1 i hi, zero_smul]
        exact zero_mem _
    have hve : v * y * t = v := by
      have h4 : v * (1 - e) = 0 := hr.2 _ (Or.inr rfl)
      rw [mul_sub, mul_one, sub_eq_zero] at h4
      rw [mul_assoc, ← h4]
    have h4 := constantCoeff_repr_map b' (LinearMap.mulRight R t) (w := v * y) (fun i' =>
      coeff_repr_eq_zero_of_mem hX' b' hb' (SetLike.mul_mem_graded hv hy) fun h' => ?_) i
    · have hvC : v = ∑ i, (C (r i) : R) • b' i := Finset.sum_congr rfl fun i _ => by
        rw [← algebraMap_eq, algebraMap_smul]
      rwa [LinearMap.mulRight_apply, hve, hvC, b'.repr_sum_self, constantCoeff_C] at h4
    · have h5 : δ i' k + 0 = h k + N k := by simpa using congrFun h' k
      have h6 := (abs_le.1 (hδ i' k)).2
      rw [hδi] at hk
      simp only [N] at h5
      omega
  obtain ⟨I', hI', α, hα, h⟩ := exists_finrank_eq_sum_of_constant hℓ hX' b' hb' hT hn hn0 _ hN
  refine ⟨I', hI', α, hα, fun a => h a _ fun w => ?_⟩
  simp only [Nat.cast_mul]
  refine and_congr_right fun _ => ⟨fun hw => ?_, fun hw => ⟨?_, fun σ hσ => ?_⟩⟩
  · rintro f (⟨σ, hσ, rfl⟩ | rfl)
    · exact hw.2 σ hσ
    · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hw.1
      rw [LinearMap.mulRight_apply, smul_eq_mul, mul_assoc, mul_sub, mul_one, hyt, sub_self,
        mul_zero]
  · have h4 : w * (1 - e) = 0 := hw _ (Or.inr rfl)
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h4
    exact Submodule.mem_span_singleton.2 ⟨w * y, h4.symm⟩
  · exact hw _ (Or.inl ⟨σ, hσ, rfl⟩)

end FurtherProofs.QuiverAzumaya
