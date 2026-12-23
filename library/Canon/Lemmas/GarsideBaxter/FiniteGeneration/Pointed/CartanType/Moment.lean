/-
The centre of the graded dimension and its change under a reflection.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Reflection
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The centre of the graded dimension

The first moments of an element of the group ring of a lattice are read off a homomorphism to the
dual numbers.  Twice the centre of mass of the graded dimension of a Nichols algebra obeys an
affine reflection law.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.momentHom`: mass and moment along a linear form.
* `GarsideBaxter.FiniteGeneration.Pointed.centre`: twice the centre of mass.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.centre_pos`: the centre is positive.
* `GarsideBaxter.FiniteGeneration.Pointed.centre_reflect_of_ne`, `centre_reflect_self`: its
  behaviour under reflection.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {L : Type*} [AddCommGroup L]

/-- Mass and moment along `φ`, as a homomorphism to the dual numbers. -/
def momentHom (φ : L →+ ℤ) : AddMonoidAlgebra ℤ L →ₐ[ℤ] DualNumber ℤ :=
  AddMonoidAlgebra.lift ℤ (DualNumber ℤ) L
    { toFun := fun v => TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (φ v.toAdd)
      map_one' := by ext <;> simp
      map_mul' := fun u v => by ext <;> simp [add_comm] }

/-- Mass and moment of a monomial. -/
theorem momentHom_single (φ : L →+ ℤ) (v : L) (c : ℤ) :
    momentHom φ (AddMonoidAlgebra.single v c) =
      TrivSqZeroExt.inl c + TrivSqZeroExt.inr (c * φ v) := by
  rw [momentHom, AddMonoidAlgebra.lift_single]
  ext <;> simp

/-- The mass is the sum of the coefficients. -/
theorem fst_momentHom (φ : L →+ ℤ) (f : AddMonoidAlgebra ℤ L) :
    TrivSqZeroExt.fst (momentHom φ f) = f.coeff.sum fun _ c => c := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    classical
    rw [map_add, TrivSqZeroExt.fst_add, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index (by simp) (by simp)]
  | single v c => simp [momentHom_single]

/-- The moment is the weighted sum of the coefficients. -/
theorem snd_momentHom (φ : L →+ ℤ) (f : AddMonoidAlgebra ℤ L) :
    TrivSqZeroExt.snd (momentHom φ f) = f.coeff.sum fun v c => c * φ v := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    classical
    rw [map_add, TrivSqZeroExt.snd_add, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index (by simp) (by simp [add_mul])]
  | single v c => simp [momentHom_single]

/-- Mass and moment of the image under a change of lattice. -/
theorem momentHom_mapDomain {L' : Type*} [AddCommGroup L'] (g : L →+ L') (φ : L' →+ ℤ)
    (f : AddMonoidAlgebra ℤ L) :
    momentHom φ (AddMonoidAlgebra.mapDomain g f) = momentHom (φ.comp g) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g' hf hg => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg]
  | single v c => simp [momentHom_single]

variable {k ι : Type*} [Field k] [DecidableEq ι] {q : ι → ι → k}

omit [DecidableEq ι] in
/-- The mass of `1 + t + ⋯ + t ^ (N - 1)`. -/
theorem fst_momentHom_geomSum (φ : (ι → ℤ) →+ ℤ) (v : ι → ℤ) (N : ℕ) :
    TrivSqZeroExt.fst (momentHom φ (geomSum v N)) = N := by
  simp only [geomSum, map_sum, TrivSqZeroExt.fst_sum, momentHom_single, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

omit [DecidableEq ι] in
/-- The moment of `1 + t + ⋯ + t ^ (N - 1)`. -/
theorem snd_momentHom_geomSum (φ : (ι → ℤ) →+ ℤ) (v : ι → ℤ) (N : ℕ) :
    2 * TrivSqZeroExt.snd (momentHom φ (geomSum v N)) = N * (N - 1) * φ v := by
  induction N with
  | zero => simp [geomSum]
  | succ N ih =>
    rw [geomSum, Finset.sum_range_succ, map_add, TrivSqZeroExt.snd_add, mul_add, ← geomSum, ih,
      momentHom_single]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, map_zsmul,
      smul_eq_mul, Nat.cast_succ]
    ring

variable (q) in
/-- Twice the centre of mass of the graded dimension. -/
def centre (a : ι) : ℚ :=
  2 * ((TrivSqZeroExt.snd (momentHom (Pi.evalAddMonoidHom (fun _ : ι => ℤ) a) (hilbert q)) :
      ℤ) : ℚ) / ((TrivSqZeroExt.fst (momentHom (0 : (ι → ℤ) →+ ℤ) (hilbert q)) : ℤ) : ℚ)

variable [CharZero k] [Module.Finite k (NullQuotient q)]

omit [CharZero k] in
/-- The graded dimension has non-negative coefficients, in non-negative degrees. -/
theorem nonneg_of_coeff_hilbert (v : ι → ℤ) :
    0 ≤ (hilbert q).coeff v ∧ ((hilbert q).coeff v ≠ 0 → 0 ≤ v) := by
  refine ⟨by rw [hilbert_apply]; exact Int.natCast_nonneg _, fun h j => ?_⟩
  by_contra hj
  apply h
  have hbot : piece q v = ⊥ := by
    rw [piece, freePiece, Submodule.map_span, show {w : List ι | wordDegree w = v} = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun w hw => hj (by
        rw [← show wordDegree w = v from hw]
        exact Int.natCast_nonneg _)]
    simp
  rw [hilbert_apply, Submodule.finrank_eq_zero.2 hbot, Nat.cast_zero]

/-- The mass of the graded dimension is positive. -/
theorem mass_pos (φ : (ι → ℤ) →+ ℤ) : 0 < TrivSqZeroExt.fst (momentHom φ (hilbert q)) := by
  rw [fst_momentHom]
  refine Finset.sum_pos' (fun v _ => (nonneg_of_coeff_hilbert v).1) ⟨0, ?_, ?_⟩
  · simp [coeff_hilbert_zero]
  · simp [coeff_hilbert_zero]

/-- **The centre is positive.** -/
theorem centre_pos (a : ι) : 0 < centre q a := by
  have hN : 1 < orderOf (q a a) := by
    have h0 := orderOf_diag_pos (q := q) a
    have h1 : orderOf (q a a) ≠ 1 := fun h => diag_ne_one a (orderOf_eq_one_iff.1 h)
    omega
  have h1 : (hilbert q).coeff (Pi.single a 1) = 1 := by
    simpa using coeff_hilbert_pow a hN
  refine div_pos (mul_pos two_pos (Int.cast_pos.2 ?_)) (Int.cast_pos.2 (mass_pos 0))
  rw [snd_momentHom]
  refine Finset.sum_pos' (fun v hv => ?_) ⟨Pi.single a 1, ?_, ?_⟩
  · exact mul_nonneg (nonneg_of_coeff_hilbert v).1
      ((nonneg_of_coeff_hilbert v).2 (Finsupp.mem_support_iff.1 hv) a)
  · simp [h1]
  · simp [h1]

variable [Fintype ι]

/-- The centres of a braiding and of its reflection, by way of their common factor. -/
theorem exists_centre_eq (hq : IsLargeBraiding q) (i : ι) :
    ∃ c : ι → ℚ, (∀ a, centre q a = (if a = i then (orderOf (q i i) : ℚ) - 1 else 0) + c a) ∧
      ∀ a, centre (reflect q i) a = (if a = i then (orderOf (q i i) : ℚ) - 1 else 0) +
        (if a = i then -c i + ∑ b ∈ Finset.univ.erase i, (stringLength q i b : ℚ) * c b
          else c a) := by
  obtain ⟨-, K, hK, hK0, -, hhq, hhr⟩ := exists_hilbert_factor (i := i) hq
  set R := reflectDegree q i
  set N := orderOf (q i i)
  set ev : ι → ((ι → ℤ) →+ ℤ) := fun a => Pi.evalAddMonoidHom (fun _ : ι => ℤ) a with hev
  set m : ℤ := K.coeff.sum fun _ c => c with hm
  have hfst : ∀ φ : (ι → ℤ) →+ ℤ, TrivSqZeroExt.fst (momentHom φ K) = m :=
    fun φ => fst_momentHom φ K
  have hm0 : (0 : ℚ) < m := by
    refine Int.cast_pos.2 (Finset.sum_pos' (fun v _ => hK v) ⟨0, ?_, ?_⟩) <;> simp [hK0]
  have hN0 : (0 : ℚ) < N := Nat.cast_pos.2 (orderOf_diag_pos i)
  -- the centre of a product with the geometric sum
  have key : ∀ (a : ι) (F : AddMonoidAlgebra ℤ (ι → ℤ)),
      (∀ φ : (ι → ℤ) →+ ℤ, TrivSqZeroExt.fst (momentHom φ F) = m) →
      2 * ((TrivSqZeroExt.snd (momentHom (ev a) (geomSum (Pi.single i 1) N * F)) : ℤ) : ℚ) /
        ((TrivSqZeroExt.fst (momentHom (0 : (ι → ℤ) →+ ℤ)
          (geomSum (Pi.single i 1) N * F)) : ℤ) : ℚ) =
      (if a = i then (N : ℚ) - 1 else 0) +
        2 * ((TrivSqZeroExt.snd (momentHom (ev a) F) : ℤ) : ℚ) / m := by
    intro a F hF
    have h1 : 2 * ((TrivSqZeroExt.snd (momentHom (ev a) (geomSum (Pi.single i 1) N)) : ℤ) : ℚ) =
        (N : ℚ) * ((N : ℚ) - 1) * (if a = i then 1 else 0) := by
      have h := congrArg (Int.cast : ℤ → ℚ)
        (snd_momentHom_geomSum (ev a) (Pi.single i 1) N)
      push_cast at h
      rw [h]
      simp [hev, Pi.single_apply]
    simp only [map_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, fst_momentHom_geomSum, hF,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have := hm0.ne'
    have := hN0.ne'
    split_ifs at h1 ⊢ <;> field_simp <;> linear_combination (m : ℚ) * h1
  refine ⟨fun a => 2 * ((TrivSqZeroExt.snd (momentHom (ev a) K) : ℤ) : ℚ) / m,
    fun a => ?_, fun a => ?_⟩
  · rw [centre, hhq]
    exact key a K hfst
  rw [centre, hhr, key a _ fun φ => by rw [momentHom_mapDomain]; exact hfst _, add_right_inj,
    momentHom_mapDomain, snd_momentHom]
  simp only [snd_momentHom, AddMonoidHom.comp_apply, hev, Pi.evalAddMonoidHom_apply]
  split_ifs with ha
  · subst ha
    simp only [R, reflectDegree_apply_self, Finsupp.sum, Int.cast_sum, Int.cast_mul,
      Int.cast_add, Int.cast_neg, Int.cast_natCast, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul, Finset.sum_add_distrib]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm (s := Finset.univ.erase a)]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by ring
    · exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by ring
  · simp [R, reflectDegree_apply_of_ne q ha]

/-- A reflection keeps the centre away from its index. -/
theorem centre_reflect_of_ne (hq : IsLargeBraiding q) {i a : ι} (h : a ≠ i) :
    centre (reflect q i) a = centre q a := by
  obtain ⟨c, h1, h2⟩ := exists_centre_eq hq i
  simp [h1, h2, h]

/-- **The reflection of the centre at its index.** -/
theorem centre_reflect_self (hq : IsLargeBraiding q) (i : ι) :
    centre (reflect q i) i + centre q i = 2 * ((orderOf (q i i) : ℚ) - 1) +
      ∑ a ∈ Finset.univ.erase i, (stringLength q i a : ℚ) * centre q a := by
  obtain ⟨c, h1, h2⟩ := exists_centre_eq hq i
  rw [Finset.sum_congr rfl fun a ha =>
    show (stringLength q i a : ℚ) * centre q a = (stringLength q i a : ℚ) * c a by
      rw [h1, if_neg (Finset.ne_of_mem_erase ha), zero_add], h1, h2]
  simp only [if_true]
  ring

end GarsideBaxter.FiniteGeneration.Pointed
