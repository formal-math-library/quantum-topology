/-
The braiding of the weight modules of quantum `sl₂` is the R-matrix of the representations that
realise them.
-/
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.Morphisms
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.DividedIntertwine
import Canon.Lemmas.Tilting.Ribbon.Naturality

/-!
# The R-matrix on realisations

Let `q = s ^ 2`, and let `M`, `N` be representations of Lusztig's form of quantum `sl₂` that
realise the weight modules `X`, `Y` with genuine divided powers.

* `FurtherTheorems.VerlindeTilting.braidingMatrix_apply_eq_sum`: the entries of the braiding of `X` and
  `Y` in terms of the divided powers.
* `FurtherTheorems.VerlindeTilting.IsRMatrix s M N c`: the homomorphism `c : M ⊗ N ⟶ N ⊗ M` acts on
  weight vectors by the formula of the R-matrix.
* `FurtherTheorems.VerlindeTilting.IsRMatrix.eq_hom`: such a homomorphism is given by the braiding of
  `X` and `Y`.
-/

namespace FurtherTheorems.VerlindeTilting

open QuantumGroup QuantumSl2 LusztigModule CategoryTheory MonoidalCategory

open scoped Kronecker TensorProduct

universe u

variable {k : Type u} [Field k]

/-- The coefficients of the quasi-R-matrix: `κₜ = v ^ (t (t - 1) / 2) (v - v⁻¹) ^ t`. -/
theorem quasiCoeff_eq_choose (v : kˣ) (t : ℕ) :
    Sl2RMatrix.quasiCoeff v t = (v : k) ^ t.choose 2 * ((v : k) - ((v⁻¹ : kˣ) : k)) ^ t := by
  induction t with
  | zero => simp [Sl2RMatrix.quasiCoeff]
  | succ t ih =>
    have h : (v : k) * ((v⁻¹ : kˣ) : k) = 1 := Units.mul_inv v
    have e : (t + 1).choose 2 = t + t.choose 2 := by
      rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]
    rw [Sl2RMatrix.quasiCoeff, ih, e, pow_add (v : k) t (t.choose 2), pow_succ, pow_succ]
    linear_combination (-(v : k) ^ t.choose 2 * ((v : k) - ((v⁻¹ : kˣ) : k)) ^ t * (v : k) ^ t *
      ((v⁻¹ : kˣ) : k)) * h

variable {s : kˣ}

/-- The entries of the braiding of two weight modules with genuine divided powers. -/
theorem braidingMatrix_apply_eq_sum {X Y : LusztigModule (s ^ 2)} (hX : X.IsGenuine)
    (hY : Y.IsGenuine) {N : ℕ} (hN : Fintype.card X.obj.ι ≤ N) (i a : X.obj.ι) (j b : Y.obj.ι) :
    WeightModuleB.braidingMatrix X.obj Y.obj (b, a) (i, j) =
      ∑ t ∈ Finset.range N, (Sl2RMatrix.quasiCoeff (s ^ 2) t * qFactorial (s ^ 2) t *
        ((s ^ ((X.obj.wt i + 2 * (t : ℤ)) * (Y.obj.wt j - 2 * (t : ℤ))) : kˣ) : k)) *
          (Y.divF t b j * X.divE t a i) := by
  have hz : (WeightModuleB.lam (s ^ 2) • (X.obj.E ⊗ₖ Y.obj.F)) ^ Fintype.card X.obj.ι = 0 := by
    rw [smul_pow, kronecker_pow, WeightModuleB.E_pow_eq_zero X.obj le_rfl, Matrix.zero_kronecker,
      smul_zero]
  rw [WeightModuleB.braidingMatrix_apply, WeightModuleB.rMatrix_apply, WeightModuleB.theta_def,
    ← qExp_eq_of_pow_eq_zero hN hz, qExp, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_pow, kronecker_pow, Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    ← hX.1, ← hY.2.1, Matrix.smul_apply, Matrix.smul_apply, quasiCoeff_eq_choose]
  by_cases hE : X.divE t a i = 0
  · rw [hE, smul_zero, zero_mul, smul_zero, smul_zero, mul_zero, mul_zero, mul_zero]
  by_cases hF : Y.divF t b j = 0
  · rw [hF, smul_zero, mul_zero, smul_zero, smul_zero, mul_zero, zero_mul, mul_zero]
  rw [hX.2.2.1 t a i hE, hY.2.2.2 t b j hF]
  by_cases h0 : qFactorial (s ^ 2) t = (0 : k)
  · rw [h0]
    simp
  rw [qExpCoeff_eq, WeightModuleB.lam]
  simp only [smul_eq_mul]
  field_simp

/-- The homomorphism `c : M ⊗ N ⟶ N ⊗ M` sends the tensor of a vector `v` of weight `x` and a vector
`u` of weight `y` to `∑ₜ κₜ [t]! s ^ ((x + 2 t) (y - 2 t)) F^(t) u ⊗ E^(t) v`. -/
def IsRMatrix (s : kˣ) {q : kˣ} (M N : Hopf.FDRep k (LusztigForm q)) [Algebra ℚ k]
    (c : M ⊗ N ⟶ N ⊗ M) : Prop :=
  ∀ (x y : ℤ), ∀ v ∈ RestrictedUq.weightSpace M.ρ fun _ => x,
    ∀ u ∈ RestrictedUq.weightSpace N.ρ fun _ => y,
    ∀ n : ℕ, (∀ t, n ≤ t → M.ρ (LusztigForm.E q t) = 0) →
      c.1 (v ⊗ₜ[k] u) = ∑ t ∈ Finset.range n, (Sl2RMatrix.quasiCoeff q t * qFactorial q t *
        ((s ^ ((x + 2 * (t : ℤ)) * (y - 2 * (t : ℤ))) : kˣ) : k)) •
          (N.ρ (LusztigForm.F q t) u ⊗ₜ[k] M.ρ (LusztigForm.E q t) v)

variable [Algebra ℚ k] {X Y : LusztigModule (s ^ 2)} {M N : Hopf.FDRep k (LusztigForm (s ^ 2))}
  {b : Module.Basis X.obj.ι k M.V} {c : Module.Basis Y.obj.ι k N.V}

/-- A homomorphism that acts by the formula of the R-matrix is given by the braiding of the weight
modules. -/
theorem IsRMatrix.eq_hom (hX : IsRealization X M b) (hY : IsRealization Y N c) (gX : X.IsGenuine)
    (gY : Y.IsGenuine) {φ : M ⊗ N ⟶ N ⊗ M} (hφ : IsRMatrix s M N φ) {f : X ⊗ Y ⟶ Y ⊗ X}
    (hf : f.1.1 = WeightModuleB.braidingMatrix X.obj Y.obj) :
    φ = (hX.tensor hY).hom (hY.tensor hX) f := by
  obtain ⟨n₀, hn₀⟩ := hX.isTypeOne.exists_forall_E_F_eq_zero_of_fintype
  set n := max n₀ (Fintype.card X.obj.ι) with hn
  refine Hopf.FDRep.hom_ext ((b.tensorProduct c).ext fun p => ?_)
  have h1 : ((hX.tensor hY).hom (hY.tensor hX) f).1 (b.tensorProduct c p) =
      ∑ r : Y.obj.ι × X.obj.ι, WeightModuleB.braidingMatrix X.obj Y.obj r p •
        c.tensorProduct b r := by
    rw [← hf]
    exact Matrix.toLin_self _ _ _ _
  have hE : ∀ t, M.ρ (LusztigForm.E (s ^ 2) t) (b p.1) = ∑ a, X.divE t a p.1 • b a := fun t => by
    rw [← hX.toMatrix_E, ← Matrix.toLin_self b b, Matrix.toLin_toMatrix]
  have hF : ∀ t, N.ρ (LusztigForm.F (s ^ 2) t) (c p.2) = ∑ a, Y.divF t a p.2 • c a := fun t => by
    rw [← hY.toMatrix_F, ← Matrix.toLin_self c c, Matrix.toLin_toMatrix]
  rw [h1, Module.Basis.tensorProduct_apply', hφ _ _ _ (hX.mem_weightSpace p.1) _
    (hY.mem_weightSpace p.2) n fun t ht => (hn₀ 0 t ((le_max_left _ _).trans ht)).1,
    Fintype.sum_prod_type]
  simp only [hE, hF, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.smul_sum,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, Module.Basis.tensorProduct_apply,
    braidingMatrix_apply_eq_sum gX gY (le_max_right n₀ _), Finset.sum_smul]
  refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun y _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  rw [smul_smul, smul_smul, mul_assoc, mul_comm (X.divE t x p.1)]

end FurtherTheorems.VerlindeTilting
