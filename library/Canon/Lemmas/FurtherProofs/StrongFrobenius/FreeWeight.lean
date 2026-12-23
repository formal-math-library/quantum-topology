/-
Weights of module categories along a free functor.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.ModuleHom
import Canon.Lemmas.TensorCat.FreeFunctorFPdim

/-!
# Weights of module categories along a free functor

Let `C` and `D` be fusion categories of the same Frobenius–Perron dimension over an algebraically
closed field and let `F` and `U` be maps of objects from `C` to `D` and back with the properties of
the free bimodules `F X = A ⊗ X ⊗ A` over an algebra `A` of `C` and the underlying objects `U M` of
bimodules:

* `dim Hom(F X, M) = dim Hom(X, U M)`,
* `F X ⊗ F Y ≅ F (X ⊗ (A ⊗ Y))` for `A = U 𝟙`,
* `FPdim (U (F X)) = FPdim A ^ 2 * FPdim X`.

Then `FPdim (F X) = FPdim A * FPdim X` and `FPdim (U M) = FPdim A * FPdim M`, and the weights of a
module category over `D` are sums over the simple objects of `C`:
`FPdim A * moduleWeight k D m n = ∑ x, FPdim x * dim Hom(F x ⊙ m, n)`.

* `FPdim_free_eq`, `FPdim_underlying_out_eq`: the two dimensions.
* `mul_moduleWeight_eq_sum`: the weights.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat

universe w v₁ u₁ v₂ u₂ v₃ u₃

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] {F : C → D} {U : D → C}
  (h1 : ∀ X Y : C, Nonempty (F X ⊗ F Y ≅ F (X ⊗ (U (𝟙_ D) ⊗ Y))))
  (h2 : ∀ (X : C) (M : D), finrank k (F X ⟶ M) = finrank k (X ⟶ U M))

omit [MonoidalCategory D] [IsFusion k D] in
include h2 in
/-- The dimension of the underlying object of `M`, through the morphisms out of free objects. -/
theorem FPdim_underlying_eq_sum [Fintype (SimpleClass C)] (M : D) :
    FPdim (U M) = ∑ x : SimpleClass C, (finrank k (F x.out ⟶ M) : ℝ) * FPdim x.out := by
  rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
  exact Finset.sum_congr rfl fun x _ => by rw [h2]

include h2 in
/-- The dimension of a free object is the sum of the dimensions of the free objects on the simple
constituents. -/
theorem FPdim_free_eq_sum [Fintype (SimpleClass C)] (Z : C) :
    FPdim (F Z) = ∑ y : SimpleClass C, (finrank k (y.out ⟶ Z) : ℝ) * FPdim (F y.out) := by
  have hfin : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hsC := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hsD := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := D)
  have hf : ∀ X : C, FPdim (F X) =
      ∑ m : SimpleClass D, (finrank k (F X ⟶ m.out) : ℝ) * FPdim m.out := fun X => by
    rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k]
    exact Finset.sum_congr rfl fun m _ => by rw [finrank_hom_symm_of_split k hsD]
  have hmult : ∀ M : D, finrank k (F Z ⟶ M) =
      ∑ y : SimpleClass C, finrank k (y.out ⟶ Z) * finrank k (F y.out ⟶ M) := fun M => by
    rw [h2, finrank_hom_eq_sum_simpleClass k hsC]
    exact Finset.sum_congr rfl fun y _ => by rw [h2, finrank_hom_symm_of_split k hsC]
  simp_rw [hf, hmult]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => mul_assoc _ _ _

include h1 h2 in
/-- The free object on `X` has the dimension `FPdim A * FPdim X`, where `A` is the object under the
unit object. -/
theorem FPdim_free_eq (hA : ¬ IsZero (U (𝟙_ D))) (X : C) :
    FPdim (F X) = FPdim (U (𝟙_ D)) * FPdim X := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hdC : ∀ x : SimpleClass C, 0 < FPdim x.out := fun x =>
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _))
  have hS : 0 < ∑ w : SimpleClass C, FPdim w.out * FPdim (F w.out) := by
    obtain ⟨x, hx⟩ := exists_finrank_out_ne_zero k hA
    have hFx : ¬ IsZero (F x.out) := fun h0 => by
      apply hx
      rw [← h2]
      have : Subsingleton (F x.out ⟶ 𝟙_ D) := ⟨fun f g => h0.eq_of_src f g⟩
      exact finrank_zero_of_subsingleton
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hdC w).le (FrobeniusPerron.FPdim_nonneg _))
      ⟨x, Finset.mem_univ _, mul_pos (hdC x)
        (lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k _ hFx))⟩
  refine mul_right_cancel₀ hS.ne' ?_
  calc FPdim (F X) * ∑ w : SimpleClass C, FPdim w.out * FPdim (F w.out)
      = ∑ w : SimpleClass C, FPdim w.out * FPdim (F (X ⊗ (U (𝟙_ D) ⊗ w.out))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        obtain ⟨e⟩ := h1 X w.out
        rw [← FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_tensor k]
        ring
    _ = ∑ y : SimpleClass C, (∑ w : SimpleClass C,
          (finrank k (y.out ⟶ (X ⊗ U (𝟙_ D)) ⊗ w.out) : ℝ) * FPdim w.out) * FPdim (F y.out) := by
        simp_rw [fun w : SimpleClass C => FPdim_free_eq_sum k h2 (X ⊗ (U (𝟙_ D) ⊗ w.out)),
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
        rw [(Linear.homCongr k (Iso.refl y.out) (α_ X (U (𝟙_ D)) w.out).symm).finrank_eq]
        ring
    _ = FPdim (U (𝟙_ D)) * FPdim X * ∑ w : SimpleClass C, FPdim w.out * FPdim (F w.out) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_finrank_hom_tensor_out_mul_FPdim k y.out (X ⊗ U (𝟙_ D)),
          FrobeniusPerron.FPdim_tensor k]
        ring

variable (h5 : ∀ X : C, FPdim (U (F X)) = FPdim (U (𝟙_ D)) ^ 2 * FPdim X)
  (hN : FPdimCat k D = FPdimCat k C)

include h2 in
/-- The dimension of the underlying object of `M` is the sum of those of the underlying objects of
the simple constituents of `M`. -/
theorem FPdim_underlying_eq_sum_out [Fintype (SimpleClass D)] (M : D) :
    FPdim (U M) = ∑ m : SimpleClass D, (finrank k (M ⟶ m.out) : ℝ) * FPdim (U m.out) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsD := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := D)
  simp_rw [FPdim_underlying_eq_sum k h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [finrank_hom_eq_sum_simpleClass k hsD (F x.out) M]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by
    rw [finrank_hom_symm_of_split k hsD m.out M]
    ring

include h1 h2 h5 hN in
/-- The underlying object of a simple object `m` has the dimension `FPdim A * FPdim m`, where `A`
is the object under the unit object: by the dimensions of the free objects, the squares of the
differences add up to zero. -/
theorem FPdim_underlying_out_eq (hA : ¬ IsZero (U (𝟙_ D))) (m : SimpleClass D) :
    FPdim (U m.out) = FPdim (U (𝟙_ D)) * FPdim m.out := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfin' : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hsD := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := D)
  have hNC : FPdimCat k C = ∑ x : SimpleClass C, FPdim x.out ^ 2 := finsum_eq_sum_of_fintype _
  have hND : FPdimCat k D = ∑ m : SimpleClass D, FPdim m.out ^ 2 := finsum_eq_sum_of_fintype _
  have e1 : ∑ m : SimpleClass D, FPdim m.out * FPdim (U m.out) =
      FPdim (U (𝟙_ D)) * FPdimCat k C := by
    simp_rw [fun m : SimpleClass D => FPdim_underlying_eq_sum k h2 m.out, Finset.mul_sum]
    rw [Finset.sum_comm, hNC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_two, ← mul_assoc, ← FPdim_free_eq k h1 h2 hA,
      FrobeniusPerron.FPdim_eq_sum_finrank_mul k (F x.out), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by
      rw [finrank_hom_symm_of_split k hsD m.out]
      ring
  have e2 : ∑ m : SimpleClass D, FPdim (U m.out) ^ 2 =
      FPdim (U (𝟙_ D)) ^ 2 * FPdimCat k C := by
    have h : ∀ m : SimpleClass D, FPdim (U m.out) ^ 2 = ∑ x : SimpleClass C,
        FPdim x.out * ((finrank k (F x.out ⟶ m.out) : ℝ) * FPdim (U m.out)) := fun m => by
      rw [pow_two]
      nth_rw 1 [FPdim_underlying_eq_sum k h2]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h]
    rw [Finset.sum_comm, hNC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← FPdim_underlying_eq_sum_out k h2, h5]
    ring
  have e3 : ∑ m : SimpleClass D, (FPdim (U m.out) - FPdim (U (𝟙_ D)) * FPdim m.out) ^ 2 = 0 := by
    have h : ∀ m : SimpleClass D, (FPdim (U m.out) - FPdim (U (𝟙_ D)) * FPdim m.out) ^ 2 =
        FPdim (U m.out) ^ 2 - 2 * FPdim (U (𝟙_ D)) * (FPdim m.out * FPdim (U m.out)) +
          FPdim (U (𝟙_ D)) ^ 2 * FPdim m.out ^ 2 := fun m => by ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2,
      ← hND, hN]
    ring
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg _).1 e3 m (Finset.mem_univ m)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

include h1 h2 h5 hN in
/-- The weights of a module category over `D` as sums over the simple objects of `C`:
`FPdim A * moduleWeight k D m n = ∑ x, FPdim x * dim Hom(F x ⊙ m, n)`. -/
theorem mul_moduleWeight_eq_sum [Fintype (SimpleClass C)] (hA : ¬ IsZero (U (𝟙_ D)))
    {K : Type u₃} [Category.{v₃} K] [Preadditive K] [Linear k K] [MonoidalLeftAction D K]
    [ActionLinear k D K] [IsLocallyFinite k K] (m n : K) :
    FPdim (U (𝟙_ D)) * moduleWeight k D m n =
      ∑ x : SimpleClass C, FPdim x.out * (finrank k (F x.out ⊙ₗ m ⟶ n) : ℝ) := by
  have hfin' : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hsD := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := D)
  simp_rw [fun x : SimpleClass C => finrank_hom_action_eq_sum k (F x.out) m n]
  rw [moduleWeight, finsum_eq_sum_of_fintype]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← FPdim_underlying_out_eq k h1 h2 h5 hN hA, FPdim_underlying_eq_sum k h2,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by
    rw [finrank_hom_symm_of_split k hsD y.out]
    ring

end FurtherProofs.StrongFrobenius
