import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicTower
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The first level of the tower of an automorphism

The fixed points of the circle in `M₂ ⊗ (A ⋊ θ)` are a copy of `M₂(A)`: the matrix `b` goes to
`∑ E_{pq} ⊗ U⁻ᵖ b_{pq} U^q`. The zeroth level consists of the images of the matrices
`diag (a, θ a)`.

## Main definitions

* `FurtherTheorems.IndexFour.matrixHom θ`: the embedding of the matrices.

## Main results

* `FurtherTheorems.IndexFour.matrixHom_injective`, `FurtherTheorems.IndexFour.exists_matrixHom_eq`: it is
  an isomorphism onto the first level.
* `FurtherTheorems.IndexFour.matrixHom_mem_zero_iff`: the zeroth level.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.IndexFour

open TensorTower Subfactor Subfactor.JonesAmplification Crossed

section Site

variable {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- The functional that reads a matrix entry at the site zero. -/
def siteEntry (p q : Fin 2) : TensorTower 2 →ₗ[ℂ] ℂ :=
  entry {0} (cstEquiv 2 0 p, cstEquiv 2 0 q)

/-- The entries of the matrix units. -/
theorem siteEntry_siteUnit (p q k l : Fin 2) :
    siteEntry p q (siteUnit 0 k l) = if p = k ∧ q = l then 1 else 0 := by
  have h := entry_of_single {0} (cstEquiv 2 0 p, cstEquiv 2 0 q) (cstEquiv 2 0 k, cstEquiv 2 0 l)
  unfold siteEntry siteUnit
  rw [h]
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]

omit [StarRing C] [StarModule ℂ C] in
/-- The coefficients of a combination of matrix units. -/
theorem slice_sum_siteUnit (b : Fin 2 → Fin 2 → C) (p q : Fin 2) :
    slice (siteEntry p q) (∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ] b k l) = b p q := by
  rw [map_sum, Finset.sum_eq_single p]
  · rw [map_sum, Finset.sum_eq_single q]
    · rw [slice_tmul, siteEntry_siteUnit, if_pos ⟨rfl, rfl⟩, one_smul]
    · exact fun l _ hl => by
        rw [slice_tmul, siteEntry_siteUnit, if_neg fun h => hl h.2.symm, zero_smul]
    · exact fun h => absurd (Finset.mem_univ q) h
  · intro k _ hk
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [slice_tmul, siteEntry_siteUnit, if_neg fun h => hk h.1.symm, zero_smul]
  · exact fun h => absurd (Finset.mem_univ p) h

/-- An element of the first amplified level is a combination of the matrix units of the site
zero. -/
theorem exists_eq_sum_siteUnit {x : TensorTower 2 ⊗[ℂ] C} (hx : x ∈ ampLevel C (level 2 1)) :
    ∃ b : Fin 2 → Fin 2 → C, x = ∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ] b k l := by
  unfold level at hx
  rw [Finset.range_one] at hx
  obtain ⟨b, rfl⟩ := exists_eq_sum_of_single_tmul hx
  refine ⟨fun k l => b (cstEquiv 2 0 k, cstEquiv 2 0 l), ?_⟩
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ((cstEquiv 2 0).prodCongr (cstEquiv 2 0))]
  rfl

end Site

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {θ : A ≃⋆ₐ[ℂ] A}

/-- The entries `U⁻ᵖ b U^q` of the image of a matrix. -/
def twistedEntry (θ : A ≃⋆ₐ[ℂ] A) (p q : Fin 2) (b : A) : Crossed θ :=
  (shift θ (Multiplicative.ofAdd (-(p : ℤ))) : Crossed θ) * coeffHom θ b *
    shift θ (Multiplicative.ofAdd (q : ℤ))

/-- The unitaries `U` cancel. -/
private theorem shift_mul_shift_neg (j : ℤ) :
    (shift θ (Multiplicative.ofAdd j) : Crossed θ) * shift θ (Multiplicative.ofAdd (-j)) = 1 := by
  rw [← Submonoid.coe_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  rfl

/-- The entries multiply. -/
theorem twistedEntry_mul (p q r : Fin 2) (a b : A) :
    twistedEntry θ p q a * twistedEntry θ q r b = twistedEntry θ p r (a * b) := by
  unfold twistedEntry
  calc (shift θ (Multiplicative.ofAdd (-(p : ℤ))) : Crossed θ) * coeffHom θ a *
        shift θ (Multiplicative.ofAdd (q : ℤ)) * (shift θ (Multiplicative.ofAdd (-(q : ℤ))) *
          coeffHom θ b * shift θ (Multiplicative.ofAdd (r : ℤ)))
      = (shift θ (Multiplicative.ofAdd (-(p : ℤ))) : Crossed θ) * coeffHom θ a *
          (shift θ (Multiplicative.ofAdd (q : ℤ)) * shift θ (Multiplicative.ofAdd (-(q : ℤ)))) *
          coeffHom θ b * shift θ (Multiplicative.ofAdd (r : ℤ)) := by simp only [mul_assoc]
    _ = _ := by rw [shift_mul_shift_neg, mul_one, map_mul, mul_assoc (shift θ _ : Crossed θ)]

/-- The adjoint of an entry. -/
theorem star_twistedEntry (p q : Fin 2) (a : A) :
    star (twistedEntry θ p q a) = twistedEntry θ q p (star a) := by
  have h : ∀ j : ℤ, star (shift θ (Multiplicative.ofAdd j) : Crossed θ) =
      shift θ (Multiplicative.ofAdd (-j)) := fun j => by
    rw [ofAdd_neg, map_inv]
    rfl
  unfold twistedEntry
  rw [star_mul, star_mul, h, h, neg_neg, ← map_star, mul_assoc]

/-- The diagonal entries of the unit. -/
theorem twistedEntry_one (p : Fin 2) : twistedEntry θ p p 1 = 1 := by
  have h := shift_mul_shift_neg (θ := θ) (-(p : ℤ))
  rw [neg_neg] at h
  unfold twistedEntry
  rw [map_one, mul_one, h]

/-- The entries are additive. -/
theorem twistedEntry_add (p q : Fin 2) (a b : A) :
    twistedEntry θ p q (a + b) = twistedEntry θ p q a + twistedEntry θ p q b := by
  unfold twistedEntry
  rw [map_add, mul_add, add_mul]

/-- The entries are homogeneous. -/
theorem twistedEntry_smul (p q : Fin 2) (c : ℂ) (a : A) :
    twistedEntry θ p q (c • a) = c • twistedEntry θ p q a := by
  unfold twistedEntry
  rw [map_smul, mul_smul_comm, smul_mul_assoc]

/-- The underlying function of the embedding of the matrices. -/
private def matrixFun (θ : A ≃⋆ₐ[ℂ] A) (b : Matrix (Fin 2) (Fin 2) A) :
    TensorTower 2 ⊗[ℂ] Crossed θ :=
  ∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ] twistedEntry θ p q (b p q)

private theorem matrixFun_smul (c : ℂ) (b : Matrix (Fin 2) (Fin 2) A) :
    matrixFun θ (c • b) = c • matrixFun θ b := by
  unfold matrixFun
  simp only [Matrix.smul_apply, twistedEntry_smul, TensorProduct.tmul_smul, Finset.smul_sum]

private theorem matrixFun_one : matrixFun θ 1 = 1 := by
  have h : ∀ p q, twistedEntry θ p q ((1 : Matrix (Fin 2) (Fin 2) A) p q) =
      if p = q then 1 else 0 := fun p q => by
    rw [Matrix.one_apply]
    split_ifs with hpq
    · rw [hpq, twistedEntry_one]
    · rw [← zero_smul ℂ (0 : A), twistedEntry_smul, zero_smul]
  unfold matrixFun
  simp only [h, TensorProduct.tmul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← TensorProduct.sum_tmul, sum_siteUnit_diag, Algebra.TensorProduct.one_def]

variable [StarModule ℂ A]

/-- The embedding of the matrices over `A` in the first level. -/
def matrixHom (θ : A ≃⋆ₐ[ℂ] A) :
    Matrix (Fin 2) (Fin 2) A →⋆ₐ[ℂ] TensorTower 2 ⊗[ℂ] Crossed θ where
  toFun := matrixFun θ
  map_one' := matrixFun_one
  map_mul' a b := by
    unfold matrixFun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    have h : ∀ q, siteUnit 0 p q ⊗ₜ[ℂ] twistedEntry θ p q (a p q) *
        (∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ] twistedEntry θ k l (b k l)) =
          ∑ r, siteUnit 0 p r ⊗ₜ[ℂ] twistedEntry θ p r (a p q * b q r) := fun q => by
      rw [Finset.mul_sum, Finset.sum_eq_single q, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun r _ => by
          rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same, twistedEntry_mul]
      · intro k _ hk
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l _ => by
          rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hk),
            TensorProduct.zero_tmul]
      · exact fun h => absurd (Finset.mem_univ q) h
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_apply, ← TensorProduct.tmul_sum]
    congr 1
    exact map_sum (⟨⟨fun x => twistedEntry θ p r x, by
      rw [← zero_smul ℂ (0 : A), twistedEntry_smul, zero_smul]⟩, twistedEntry_add p r⟩ :
        A →+ Crossed θ) _ _
  map_zero' := by
    rw [← zero_smul ℂ (0 : Matrix (Fin 2) (Fin 2) A), matrixFun_smul, zero_smul]
  map_add' a b := by
    unfold matrixFun
    simp only [Matrix.add_apply, twistedEntry_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrixFun_smul,
      matrixFun_one]
  map_star' a := by
    unfold matrixFun
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [TensorProduct.star_tmul, star_siteUnit, star_twistedEntry, Matrix.star_apply]

/-- The embedding of a matrix. -/
theorem matrixHom_apply (b : Matrix (Fin 2) (Fin 2) A) :
    matrixHom θ b = ∑ p, ∑ q, siteUnit 0 p q ⊗ₜ[ℂ] twistedEntry θ p q (b p q) := rfl

omit [StarModule ℂ A] in
/-- The entries are terms of the crossed product. -/
theorem twistedEntry_eq_term (p q : Fin 2) (b : A) :
    twistedEntry θ p q b = term θ ((θ ^ (-(p : ℤ))) b) ((q : ℤ) - p) := by
  unfold twistedEntry term
  rw [shift_mul_coeffHom, mul_assoc, ← Submonoid.coe_mul, ← map_mul, ← ofAdd_add]
  show coeffHom θ ((θ ^ (-(p : ℤ))) b) * _ = _
  rw [neg_add_eq_sub]

/-- The embedding is injective. -/
theorem matrixHom_injective : Function.Injective (matrixHom θ) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => Matrix.ext fun p q => ?_
  have h := slice_sum_siteUnit (fun p q => twistedEntry θ p q (b p q)) p q
  rw [← matrixHom_apply, hb, map_zero, twistedEntry_eq_term] at h
  have h1 := at_term (θ := θ) ((θ ^ (-(p : ℤ))) (b p q)) ((q : ℤ) - p) ((q : ℤ) - p)
  rw [if_pos rfl, ← h] at h1
  exact (map_eq_zero_iff _ (EquivLike.injective (θ ^ (-(p : ℤ))))).1 h1.symm

/-- An eigenvector of the circle is a term. -/
theorem exists_eq_term {x : Crossed θ} {j : ℤ} (h : ∀ c, rot θ c x = ((c ^ j : Circle) : ℂ) • x) :
    ∃ a, x = term θ a j := by
  have hshift : (shift θ (Multiplicative.ofAdd (-j)) : Crossed θ) = term θ 1 (-j) := by
    unfold term
    rw [map_one, one_mul]
  have h1 := eq_coeffHom_of_rot (x := x * (shift θ (Multiplicative.ofAdd (-j)) : Crossed θ))
    fun c => by
      rw [map_mul, h, hshift, rot_term, smul_mul_smul_comm, ← Circle.coe_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Circle.coe_one, one_smul]
  have h2 := shift_mul_shift_neg (θ := θ) (-j)
  rw [neg_neg] at h2
  refine ⟨at' (x * (shift θ (Multiplicative.ofAdd (-j)) : Crossed θ)) 0, ?_⟩
  unfold term
  rw [← h1, mul_assoc, h2, mul_one]

/-- The image of a matrix lies in the first level. -/
theorem matrixHom_mem (b : Matrix (Fin 2) (Fin 2) A) :
    matrixHom θ b ∈ fixedLevel phase (rot θ) 1 := by
  refine FixedTower.mem_level.2 ⟨?_, fun c => ?_⟩
  · rw [matrixHom_apply]
    refine sum_mem fun p _ => sum_mem fun q _ => tmul_mem_ampLevel ?_ _
    unfold level
    rw [Finset.range_one]
    exact siteUnit_mem_loc 0 p q
  · rw [matrixHom_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h : siteWeight c 0 p / siteWeight c 0 q * c ^ ((q : ℤ) - (p : ℤ)) = 1 := by
      rw [siteWeight_zero, siteWeight_zero, zpow_sub, ← div_eq_mul_inv, div_mul_div_cancel,
        div_self']
    rw [tensorHom_tmul, phase_siteUnit, twistedEntry_eq_term, rot_term,
      TensorProduct.smul_tmul_smul,
      ← Circle.coe_mul, h, Circle.coe_one, one_smul]

/-- Every element of the first level is the image of a matrix. -/
theorem exists_matrixHom_eq {x : TensorTower 2 ⊗[ℂ] Crossed θ}
    (hx : x ∈ fixedLevel phase (rot θ) 1) : ∃ b, matrixHom θ b = x := by
  obtain ⟨hxl, hxc⟩ := FixedTower.mem_level.1 hx
  obtain ⟨y, rfl⟩ := exists_eq_sum_siteUnit hxl
  have h : ∀ p q, ∃ a, y p q = twistedEntry θ p q a := fun p q => by
    obtain ⟨a, ha⟩ := exists_eq_term (x := y p q) (j := (q : ℤ) - p) fun c => by
      have h1 := congrArg (slice (siteEntry p q)) (hxc c)
      have h2 : tensorHom (phase c) (rot θ c) (∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ] y k l) =
          ∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ]
            (((siteWeight c 0 k / siteWeight c 0 l : Circle) : ℂ) • rot θ c (y k l)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [tensorHom_tmul, phase_siteUnit, TensorProduct.smul_tmul]
      rw [h2, slice_sum_siteUnit, slice_sum_siteUnit] at h1
      have h3 : c ^ ((q : ℤ) - (p : ℤ)) * (siteWeight c 0 p / siteWeight c 0 q) = 1 := by
        rw [siteWeight_zero, siteWeight_zero, zpow_sub, ← div_eq_mul_inv, div_mul_div_cancel,
          div_self']
      calc rot θ c (y p q) = ((c ^ ((q : ℤ) - (p : ℤ)) : Circle) : ℂ) •
            ((siteWeight c 0 p / siteWeight c 0 q : Circle) : ℂ) • rot θ c (y p q) := by
            rw [smul_smul, ← Circle.coe_mul, h3, Circle.coe_one, one_smul]
        _ = _ := by rw [h1]
    refine ⟨(θ ^ (p : ℤ)) a, ?_⟩
    rw [twistedEntry_eq_term, ha, zpow_neg]
    congr 1
    exact ((θ ^ (p : ℤ)).symm_apply_apply a).symm
  choose b hb using h
  refine ⟨Matrix.of b, ?_⟩
  rw [matrixHom_apply]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hb, Matrix.of_apply]

/-- The matrices `diag (a, θ a)` are the coefficients. -/
theorem matrixHom_diagonal (a : A) : matrixHom θ (Matrix.diagonal ![a, θ a]) =
    (1 : TensorTower 2) ⊗ₜ[ℂ] coeffHom θ a := by
  have h : ∀ p q, twistedEntry θ p q (Matrix.diagonal ![a, θ a] p q) =
      if p = q then coeffHom θ a else 0 := fun p q => by
    rw [Matrix.diagonal_apply]
    split_ifs with hpq
    · subst hpq
      have h1 : ![a, θ a] p = (θ ^ (p : ℤ)) a := by
        fin_cases p
        · rfl
        · rfl
      rw [twistedEntry_eq_term, h1, zpow_neg, sub_self]
      unfold term
      rw [ofAdd_zero, map_one, OneMemClass.coe_one, mul_one]
      exact congrArg (coeffHom θ) ((θ ^ (p : ℤ)).symm_apply_apply a)
    · rw [← zero_smul ℂ (0 : A), twistedEntry_smul, zero_smul]
  rw [matrixHom_apply]
  simp only [h, TensorProduct.tmul_ite, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← TensorProduct.sum_tmul, sum_siteUnit_diag]

/-- The zeroth level consists of the images of the matrices `diag (a, θ a)`. -/
theorem matrixHom_mem_zero_iff {b : Matrix (Fin 2) (Fin 2) A} :
    matrixHom θ b ∈ fixedLevel phase (rot θ) 0 ↔ ∃ a, b = Matrix.diagonal ![a, θ a] := by
  constructor
  · intro h
    obtain ⟨x, hx, hbx⟩ := exists_eq_one_tmul h
    obtain ⟨a, rfl⟩ := forall_rot_eq_iff.1 hx
    exact ⟨a, matrixHom_injective (hbx.trans (matrixHom_diagonal a).symm)⟩
  · rintro ⟨a, rfl⟩
    rw [matrixHom_diagonal]
    exact one_tmul_mem_fixedLevel (fun c => rot_coeffHom c a) 0

end FurtherTheorems.IndexFour
