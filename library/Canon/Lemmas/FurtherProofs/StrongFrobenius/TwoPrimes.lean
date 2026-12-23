/-
Integral weights of fusion categories of dimension `p ^ r * q ^ s`.
-/
import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.Lemmas.FurtherProofs.StrongFrobenius.BosonGrading
import Canon.Lemmas.FurtherProofs.StrongFrobenius.BosonStep
import Canon.Lemmas.FurtherProofs.StrongFrobenius.ModuleAlgebra
import Canon.Lemmas.TensorCat.ModuleCategory

/-!
# Fusion categories of dimension `p ^ r * q ^ s` have integral weights

Over an algebraically closed field of characteristic zero, a fusion category whose Frobenius–Perron
dimension is a product of powers of two primes has integral weights
(`hasIntegralWeights_of_FPdimCat_eq`): the square of its dimension, divided by the weight of a
simple object of a semisimple module category, is an algebraic integer.

The induction on `r + s` is that of `TensorCat.hasSolvableAlgebra_of_FPdimCat_eq`: either the
category has a faithful grading by a group of prime order, or its centre has a boson of prime order,
and then the bimodules over the algebra of the boson have such a grading.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- A fusion category of dimension `1` has integral weights. -/
theorem hasIntegralWeights_of_FPdimCat_eq_one {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : FPdimCat k C = 1) :
    HasIntegralWeights k C := by
  refine hasIntegralWeights_of_forall_algebra k fun B _ hB1 => ?_
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := simple_unit k (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hd : ∀ x : SimpleClass C, 1 ≤ FPdim x.out ^ 2 := fun x =>
    one_le_pow₀ (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _))
  -- the unit object is the only simple object
  have hx : ∀ x : SimpleClass C, x = SimpleClass.mk (𝟙_ C) := by
    intro x
    by_contra hne
    have h1 : FPdim x.out ^ 2 + FPdim (SimpleClass.mk (𝟙_ C)).out ^ 2 ≤ FPdimCat k C := by
      rw [FPdimCat, finsum_eq_sum_of_fintype]
      exact Finset.add_le_sum (f := fun y : SimpleClass C => FPdim y.out ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ x) (Finset.mem_univ _) hne
    linarith [hd x, hd (SimpleClass.mk (𝟙_ C))]
  have h1 : FPdim B.X = 1 := by
    rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k, Finset.sum_eq_single (SimpleClass.mk (𝟙_ C))
      (fun y _ hy => absurd (hx y) hy) (fun hy => absurd (Finset.mem_univ _) hy),
      (Linear.homCongr k e (Iso.refl B.X)).finrank_eq, hB1, FrobeniusPerron.FPdim_eq_of_iso e,
      FrobeniusPerron.FPdim_unit k, Nat.cast_one, one_mul]
  rw [h, h1]
  simpa using isIntegral_one

omit [CharZero k] in
/-- The inductive step: a fusion category with a faithful grading by a group of prime order. -/
theorem hasIntegralWeights_component (n : ℕ)
    (ih : ∀ (C : Type (max u v)) [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C] [IsFusion k C] (p q r s : ℕ), p.Prime → q.Prime → r + s = n →
      FPdimCat k C = (p : ℝ) ^ r * (q : ℝ) ^ s → HasIntegralWeights k C)
    (E : Type (max u v)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] {G : Type} [Group G] [Finite G] (γ : Grading G E) (hγ : γ.IsFaithful)
    {l : ℕ} (hl : l.Prime) (hG : Nat.card G = l)
    [IsFusion k (γ.component 1).FullSubcategory] (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hn : r + s = n + 1) (hdim : FPdimCat k E = (p : ℝ) ^ r * (q : ℝ) ^ s) :
    HasIntegralWeights k (γ.component 1).FullSubcategory := by
  have h := Grading.card_mul_FPdimCat_component_one k γ hγ
  rw [hG, hdim] at h
  obtain ⟨r', s', hrs, hN⟩ :=
    exists_prime_pow_mul_prime_pow_of_prime_mul_eq (isIntegral_FPdimCat k) hl hp hq h
  exact ih (γ.component 1).FullSubcategory p q r' s' hp hq (by omega) hN

/-- A fusion category of Frobenius–Perron dimension `p ^ r * q ^ s`, for primes `p` and `q`, over an
algebraically closed field of characteristic zero has integral weights. -/
theorem hasIntegralWeights_of_FPdimCat_eq (n : ℕ) :
    ∀ (C : Type (max u v)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsFusion k C] (p q r s : ℕ), p.Prime → q.Prime → r + s = n →
      FPdimCat k C = (p : ℝ) ^ r * (q : ℝ) ^ s → HasIntegralWeights k C := by
  induction n with
  | zero =>
    intro C _ _ _ _ _ p q r s hp hq hn h
    obtain rfl : r = 0 := by omega
    obtain rfl : s = 0 := by omega
    exact hasIntegralWeights_of_FPdimCat_eq_one k (by simpa using h)
  | succ n ih =>
    intro C _ _ _ _ _ p q r s hp hq hn h
    have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
    have hco := IsMultitensor.hasCoequalizers k C
    have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
    have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
    by_cases hint : IsIntegral k C
    · obtain ⟨g, l, hl, hg, hg1, hgl, hβ⟩ :=
        DrinfeldCenter.exists_isInvertible_prime_order_braiding_eq_id k hint p q r s hp hq
          (by omega) h
      by_cases hF : Nonempty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C)
      · -- the object lies over the unit object: the category is graded
        obtain ⟨G, _, _, γ, hγ, hG⟩ := exists_grading_of_forget_iso_unit k g l hl hg hg1 hgl hF
        have : IsFusion k (γ.component 1).FullSubcategory :=
          IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
        exact HasIntegralWeights.of_grading k γ hγ
          (hasIntegralWeights_component k n ih C γ hγ hl hG p q r s hp hq hn h)
      · -- otherwise the bimodules over the sum of the powers of the object are graded
        obtain ⟨A, S, b, hS, ⟨hb⟩, ⟨e⟩, hA, -, hfus, G, _, _, γ, hγ, hG⟩ :=
          exists_grading_of_boson_card_eq k g l hl hg hgl hβ (not_nonempty_iff.1 hF)
        have : IsFusion k (γ.component 1).FullSubcategory :=
          IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
        have hw := hasIntegralWeights_component k n ih (BimodCatB A) γ hγ hl hG p q r s hp hq hn
          ((BimodCatB.FPdimCat_eq k A).trans h)
        exact hasIntegralWeights_of_forall_algebra k fun B hB hB1 =>
          isIntegral_sq_div_FPdim_of_grading k hA hB hB1 hl.ne_zero hb e hS γ hγ hG hw
    · -- a category that is not integral is graded by a group with two elements
      obtain ⟨G, _, _, γ, hγ, hG⟩ := exists_grading_card_two_of_not_isIntegral k
        ⟨p ^ r * q ^ s, by rw [h]; push_cast; rfl⟩ hint
      have : IsFusion k (γ.component 1).FullSubcategory :=
        IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
      exact HasIntegralWeights.of_grading k γ hγ
        (hasIntegralWeights_component k n ih C γ hγ Nat.prime_two hG p q r s hp hq hn h)

attribute [local instance] selfLeftAction in
omit [CharZero k] in
/-- In a fusion category with integral weights, the dimension of the category divided by the
dimension of a simple object is an algebraic integer. Indeed the category is a module category over
itself, in which the weight of an object is the square of its dimension. -/
theorem HasIntegralWeights.isIntegral_FPdimCat_div_FPdim {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : HasIntegralWeights k C)
    (V : C) [hV : Simple V] : _root_.IsIntegral ℤ (FPdimCat k C / FPdim V) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hw : moduleWeight k C V V = FPdim V ^ 2 := by
    rw [moduleWeight, finsum_eq_sum_of_fintype, pow_two]
    exact sum_FPdim_mul_finrank_tensor_hom k V V
  have h1 := h C V hV
  rw [hw, ← div_pow] at h1
  exact h1.of_pow two_pos

end FurtherProofs.StrongFrobenius
