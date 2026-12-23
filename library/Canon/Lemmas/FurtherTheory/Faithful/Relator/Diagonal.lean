import Canon.Lemmas.FurtherTheory.Faithful.Relator.Index

/-!
# Critical tuples with a diagonal relator

For the matrix `B = diag(dⱼ t̄ⱼ)` with positive weights `dⱼ` and numbers `tⱼ` of modulus one, a
special unitary matrix `y` such that the skew-Hermitian part of `y B` is a scalar is diagonal with
the entries `± tⱼ`.  When the `tⱼ` are generic, a tuple with this relator is irreducible, and the
second derivative of the height is negative on a space of three parameters unless all signs are `+`.

## Main results

* `FurtherTheory.Faithful.Relator.exists_signs`: the diagonal form.
-/

open Matrix FlatConnection Module
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Faithful.Relator

variable {n : ℕ}

/-- The imaginary part of a product of numbers of modulus one. -/
theorem abs_im_prod_le {ι : Type*} (s : Finset ι) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    |(∏ i ∈ s, z i).im| ≤ ∑ i ∈ s, |(z i).im| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.mul_im]
    have h1 : ‖∏ i ∈ s, z i‖ = 1 := by rw [norm_prod]; exact Finset.prod_eq_one fun i _ => hz i
    have h2 : |(z i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hz i).le
    have h3 : |(∏ i ∈ s, z i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h1.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_comm]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h3)
      ((mul_le_of_le_one_left (abs_nonneg _) h2).trans ih)

/-- The matrix that defines the height. -/
def weightMatrix (d : Fin n → ℝ) (t : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun j => d j * star (t j)

variable {d : Fin n → ℝ} {t : Fin n → ℂ}

/-- **The diagonal form.** A special unitary matrix whose product with the matrix of weights has a
scalar skew-Hermitian part is diagonal with the entries `± tⱼ`. -/
theorem exists_signs (hd : ∀ j, 0 < d j) (hdi : Function.Injective d)
    (hdm : ∃ m, ∑ j ∈ Finset.univ.erase m, d m / d j < 1) (ht : ∀ j, ‖t j‖ = 1)
    (htp : ∏ j, t j = 1) (y : specialUnitaryGroup (Fin n) ℂ) {c : ℂ}
    (hy : y.1 * weightMatrix d t - star (y.1 * weightMatrix d t) = c • 1) :
    ∃ s : Fin n → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧ ∏ j, s j = 1 ∧
      y.1 = diagonal fun j => s j * t j := by
  have htt : ∀ j, star (t j) * t j = 1 := fun j => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]
    simp
  -- `w = y diag(t̄)` is unitary and commutes with the squares of the weights
  set w : Matrix (Fin n) (Fin n) ℂ := y.1 * diagonal fun j => star (t j) with hw
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => (d j : ℂ) with hD
  have hyw : y.1 = w * diagonal t := by
    rw [hw, mul_assoc, diagonal_mul_diagonal]
    simp only [htt, diagonal_one, mul_one]
  have hDs : star D = D := by
    rw [hD, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext j
    simp
  have hww : star w * w = 1 := by
    rw [hw, StarMul.star_mul, mul_assoc, ← mul_assoc (star y.1), su_star_mul, one_mul,
      star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    show star (star (t j)) * star (t j) = 1
    rw [star_star, mul_comm, htt]
  have hM : y.1 * weightMatrix d t = w * D := by
    rw [hw, mul_assoc, diagonal_mul_diagonal, weightMatrix]
    simp [mul_comm]
  rw [hM] at hy
  have hcomm : w * (D * D) = D * D * w := by
    have h1 : star (w * D) = w * D - c • 1 := by rw [← hy]; abel
    have h2 : w * D * star (w * D) = star (w * D) * (w * D) := by
      rw [h1, mul_sub, sub_mul]
      simp
    rw [StarMul.star_mul, hDs] at h2
    have h3 := congrArg (· * w) h2
    simp only [mul_assoc] at h3
    rw [hww, mul_one, ← mul_assoc (star w), hww, one_mul] at h3
    simpa only [mul_assoc] using h3
  have hoff : ∀ i j, i ≠ j → w i j = 0 := fun i j hij => by
    have h1 := congrFun (congrFun hcomm i) j
    rw [hD, diagonal_mul_diagonal, mul_diagonal, diagonal_mul] at h1
    have h2 : (d j : ℂ) * d j - d i * d i ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      refine Complex.ofReal_ne_zero.2 fun h => hij (hdi ?_)
      have := hd i
      have := hd j
      nlinarith
    refine (mul_eq_zero.1 (?_ : w i j * ((d j : ℂ) * d j - d i * d i) = 0)).resolve_right h2
    linear_combination h1
  have hwd : w = diagonal fun j => w j j := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [hoff i j hij, diagonal_apply_ne _ hij]
  -- the imaginary parts of the diagonal entries are proportional to the inverse weights
  have hn' : ∀ j, star (w j j) * w j j = 1 := fun j => by
    have h1 := congrFun (congrFun hww j) j
    rw [hwd, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, one_apply_eq] at h1
    exact h1
  have hn : ∀ j, ‖w j j‖ = 1 := fun j => by
    have h1 := hn' j
    rw [Complex.star_def, Complex.conj_mul'] at h1
    have h2 : ‖w j j‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have him : ∀ j, d j * (w j j).im = c.im / 2 := fun j => by
    have h1 := congrArg Complex.im (congrFun (congrFun hy j) j)
    rw [Matrix.sub_apply, star_apply, hD, mul_diagonal, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at h1
    simp at h1
    linarith
  have hprod : ∏ j, w j j = 1 := by
    have h1 := (mem_specialUnitaryGroup_iff.1 y.2).2
    rw [hyw, det_mul, det_diagonal, htp, mul_one, hwd, det_diagonal] at h1
    exact h1
  have him0 : c.im = 0 := by
    obtain ⟨m, hm⟩ := hdm
    have h1 : ∏ j ∈ Finset.univ.erase m, w j j = star (w m m) := by
      rw [← one_mul (∏ j ∈ Finset.univ.erase m, w j j), ← hn' m, mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun j => w j j) (Finset.mem_univ m), hprod, mul_one]
    have h2 := abs_im_prod_le (Finset.univ.erase m) hn
    have h3 : ∀ j, |(w j j).im| = |c.im / 2| / d j := fun j => by
      rw [← him j, abs_mul, abs_of_pos (hd j), mul_div_cancel_left₀ _ (hd j).ne']
    simp only [h1, Complex.star_def, Complex.conj_im, abs_neg, h3] at h2
    rw [div_le_iff₀ (hd m), Finset.sum_mul] at h2
    have h4 : ∑ j ∈ Finset.univ.erase m, |c.im / 2| / d j * d m =
        |c.im / 2| * ∑ j ∈ Finset.univ.erase m, d m / d j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4] at h2
    by_contra h0
    have h5 : 0 < |c.im / 2| := abs_pos.2 (div_ne_zero h0 two_ne_zero)
    nlinarith
  have hre : ∀ j, w j j = (w j j).re := fun j => by
    refine Complex.ext rfl ?_
    have h1 := him j
    rw [him0, zero_div] at h1
    simpa using (mul_eq_zero.1 h1).resolve_left (hd j).ne'
  refine ⟨fun j => (w j j).re, fun j => ?_, ?_, ?_⟩
  · have h1 := hn j
    rw [hre, Complex.norm_real, Real.norm_eq_abs] at h1
    exact eq_or_eq_neg_of_abs_eq h1
  · have h1 : ((∏ j, (w j j).re : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_prod, ← hprod]
      exact Finset.prod_congr rfl fun j _ => (hre j).symm
    exact_mod_cast h1
  · rw [hyw]
    conv_lhs => rw [hwd, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun j => congrArg (· * t j) (hre j))

variable {g : ℕ}

/-- A homomorphism to a commutative monoid is trivial on the relator. -/
theorem map_surfaceWord_eq_one {A : Type*} [CommMonoid A] (F : FreeGroup (Fin g × Fin 2) →* A) :
    F (FreeGroup.mk (surfaceWord g)) = 1 := by
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  have h : ∀ x y, F ⁅x, y⁆ = 1 := fun x y => by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, mul_assoc, mul_mul_mul_comm, ← map_mul,
      ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, mul_one]
  exact h _ _

/-- What is fixed by a tuple is fixed by the values of all words. -/
theorem suAd_lift_eq {S : Type*} {a : S → specialUnitaryGroup (Fin n) ℂ} {X : suAlgebra n}
    (hX : ∀ x, suAd n (a x) X = X) (w : FreeGroup S) : suAd n (FreeGroup.lift a w) X = X := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simpa using hX x
  | inv_of x h =>
    rw [map_inv]
    conv_lhs => rw [← h]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  | mul v w hv hw => rw [map_mul, map_mul, Module.End.mul_apply, hw, hv]

/-- What is fixed by the adjoint action commutes. -/
theorem commute_of_suAd_eq {k : specialUnitaryGroup (Fin n) ℂ} {X : suAlgebra n}
    (h : suAd n k X = X) : Commute k.1 X.1 := by
  have h1 := congrArg (fun Y : suAlgebra n => Y.1 * k.1) h
  simp only [coe_suAd, mul_assoc, su_star_mul, mul_one] at h1
  exact h1

/-- **A tuple with a generic diagonal relator is irreducible.** -/
theorem eq_zero_of_relator_eq_diagonal {a : Tuple g n} {z : Fin n → ℂ}
    (hy : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = diagonal z)
    (hz : Function.Injective z)
    (hS : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∏ j ∈ S, z j ≠ 1)
    {X : suAlgebra n} (hX : ∀ x, suAd n (a x) X = X) : X = 0 := by
  classical
  -- `X` is diagonal
  have hoff : ∀ i j, i ≠ j → X.1 i j = 0 := fun i j hij => by
    have h1 := congrFun (congrFun (commute_of_suAd_eq
      (suAd_lift_eq hX (FreeGroup.mk (surfaceWord g)))).eq i) j
    rw [hy, diagonal_mul, mul_diagonal] at h1
    refine (mul_eq_zero.1 (?_ : X.1 i j * (z j - z i) = 0)).resolve_right
      (sub_ne_zero.2 fun h => hij (hz h.symm))
    linear_combination -h1
  have hXd : X.1 = diagonal fun i => X.1 i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [hoff i j hij, diagonal_apply_ne _ hij]
  by_contra h0
  -- an eigenspace of `X` is invariant and proper
  obtain ⟨i₀, i₁, h01⟩ : ∃ i₀ i₁, X.1 i₀ i₀ ≠ X.1 i₁ i₁ := by
    by_contra! h
    refine h0 (Subtype.ext (hXd.trans ?_))
    rw [Submodule.coe_zero, ← diagonal_zero]
    congr 1
    funext i
    have ht : ∑ j, X.1 j j = 0 := X.2.2
    rw [Finset.sum_congr rfl fun j _ => h j i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_zero] at ht
    exact ht.resolve_left (Fin.pos i).ne'
  set S : Finset (Fin n) := Finset.univ.filter fun i => X.1 i i = X.1 i₀ i₀ with hSdef
  set P : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => if i ∈ S then 1 else 0 with hP
  have haP : ∀ x, (a x).1 * P = P * (a x).1 := fun x => by
    ext i j
    have h1 := congrFun (congrFun (commute_of_suAd_eq (hX x)).eq i) j
    rw [hXd, diagonal_mul, mul_diagonal] at h1
    rw [hP, diagonal_mul, mul_diagonal]
    by_cases h2 : (a x).1 i j = 0
    · rw [h2, zero_mul, mul_zero]
    · have h3 : X.1 j j = X.1 i i := mul_left_cancel₀ h2 (by rw [h1, mul_comm])
      have h4 : i ∈ S ↔ j ∈ S := by simp [hSdef, h3]
      simp only [h4]
      ring
  have hPP : P * P = P := by
    rw [hP, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  let C : Subgroup (specialUnitaryGroup (Fin n) ℂ) :=
    { carrier := {k | k.1 * P = P * k.1}
      one_mem' := by simp
      mul_mem' := fun {k l} hk hl => by
        show k.1 * l.1 * P = P * (k.1 * l.1)
        rw [mul_assoc, hl, ← mul_assoc, hk, mul_assoc]
      inv_mem' := fun {k} hk => by
        show star k.1 * P = P * star k.1
        have hk' : k.1 * P = P * k.1 := hk
        calc star k.1 * P = star k.1 * (P * k.1) * star k.1 := by
              rw [mul_assoc, mul_assoc, su_mul_star, mul_one]
          _ = P * star k.1 := by rw [← hk', ← mul_assoc, su_star_mul, one_mul] }
  let χ : C →* ℂ :=
    { toFun := fun k => det (P * k.1.1 + (1 - P))
      map_one' := by simp
      map_mul' := fun k l => by
        have hk : k.1.1 * P = P * k.1.1 := k.2
        have h1 : P * k.1.1 * (P * l.1.1) = P * (k.1.1 * l.1.1) := by
          rw [mul_assoc, ← mul_assoc k.1.1, hk, mul_assoc, ← mul_assoc P P, hPP]
        have h2 : P * k.1.1 * P = P * k.1.1 := by rw [mul_assoc, hk, ← mul_assoc, hPP]
        have h3 : P * (P * l.1.1) = P * l.1.1 := by rw [← mul_assoc, hPP]
        rw [← det_mul]
        congr 1
        show P * (k.1.1 * l.1.1) + (1 - P) = _
        simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, h1, h2, h3, hPP]
        abel }
  have h1 := map_surfaceWord_eq_one (χ.comp (FreeGroup.lift fun x => (⟨a x, haP x⟩ : C)))
  have h2 : C.subtype.comp (FreeGroup.lift fun x => (⟨a x, haP x⟩ : C)) = FreeGroup.lift a :=
    FreeGroup.ext_hom _ _ fun x => by simp
  have h3 : χ ((FreeGroup.lift fun x => (⟨a x, haP x⟩ : C)) (FreeGroup.mk (surfaceWord g))) =
      det (P * (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 + (1 - P)) := by
    rw [← h2]
    rfl
  rw [MonoidHom.comp_apply, h3, hy, hP, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub,
    diagonal_add, det_diagonal] at h1
  refine hS S ⟨i₀, by simp [hSdef]⟩ (fun h => ?_) ?_
  · have h4 : i₁ ∈ S := h ▸ Finset.mem_univ _
    exact h01 (Finset.mem_filter.1 h4).2.symm
  · rw [← h1, ← Finset.prod_ite_mem_eq]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

/-- The elements of the Lie algebra that act on two coordinates, with three parameters. -/
theorem exists_block {j k : Fin n} (hjk : j ≠ k) : ∃ D : Parameters →ₗ[ℝ] suAlgebra n, ∀ v,
    (D v).1 * (D v).1 = -((‖v‖ ^ 2 : ℝ) • (single j j 1 + single k k 1)) := by
  let X : suAlgebra n := ⟨Complex.I • (single j j 1 - single k k 1), by
    rw [star_smul, star_eq_conjTranspose, conjTranspose_sub]
    simp [conjTranspose_single], by
    simp⟩
  let Y : suAlgebra n := ⟨single j k 1 - single k j 1, by
    simp [star_eq_conjTranspose, conjTranspose_single], by
    simp [trace_single_eq_of_ne, hjk, hjk.symm]⟩
  let Z : suAlgebra n := ⟨Complex.I • (single j k 1 + single k j 1), by
    rw [star_smul, star_eq_conjTranspose, conjTranspose_add]
    simp [conjTranspose_single, add_comm], by
    simp [trace_single_eq_of_ne, hjk, hjk.symm]⟩
  have h0 : ∀ i l : Fin n, i ≠ l → ∀ p q : Fin n,
      single p i (1 : ℂ) * single l q (1 : ℂ) = 0 := fun i l hil p q =>
    single_mul_single_of_ne _ _ _ _ hil _
  have h1 : ∀ p i q : Fin n, single p i (1 : ℂ) * single i q (1 : ℂ) = single p q 1 :=
    fun p i q => by rw [single_mul_single_same, mul_one]
  have hX : X.1 * X.1 = -(single j j 1 + single k k 1) := by
    simp only [X, smul_mul_smul_comm, Complex.I_mul_I, mul_sub, sub_mul, h0 _ _ hjk,
      h0 _ _ hjk.symm, h1]
    module
  have hY : Y.1 * Y.1 = -(single j j 1 + single k k 1) := by
    simp only [Y, mul_sub, sub_mul, h0 _ _ hjk, h0 _ _ hjk.symm, h1]
    module
  have hZ : Z.1 * Z.1 = -(single j j 1 + single k k 1) := by
    simp only [Z, smul_mul_smul_comm, Complex.I_mul_I, mul_add, add_mul, h0 _ _ hjk,
      h0 _ _ hjk.symm, h1]
    module
  have hXY : X.1 * Y.1 = -(Y.1 * X.1) := by
    simp only [X, Y, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, h0 _ _ hjk, h0 _ _ hjk.symm,
      h1]
    module
  have hXZ : X.1 * Z.1 = -(Z.1 * X.1) := by
    simp only [X, Z, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, h0 _ _ hjk,
      h0 _ _ hjk.symm, h1]
    module
  have hYZ : Y.1 * Z.1 = -(Z.1 * Y.1) := by
    simp only [Y, Z, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_add, add_mul, h0 _ _ hjk,
      h0 _ _ hjk.symm, h1]
    module
  refine ⟨{ toFun := fun v => v 0 • X + v 1 • Y + v 2 • Z
            map_add' := fun v w => by simp; module
            map_smul' := fun r v => by simp; module }, fun v => ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul, add_mul,
    mul_add, smul_mul_smul_comm, hX, hY, hZ, hXY, hXZ, hYZ, Real.norm_eq_abs, sq_abs]
  module

/-- The second derivative of the height is negative on a space of three parameters at an irreducible
tuple whose relator times `B` is a real diagonal matrix, when two of its entries have a negative
sum. -/
theorem exists_curvature_neg_of_surjective {B : Matrix (Fin n) (Fin n) ℂ} {a : Tuple g n}
    {m : Fin n → ℝ} (hM : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 * B =
      diagonal fun j => (m j : ℂ)) (hs : Function.Surjective (relatorMap a)) {j k : Fin n}
    (hjk : j ≠ k) (hm : m j + m k < 0) :
    ∃ ι : Parameters →ₗ[ℝ] (Fin g × Fin 2 → suAlgebra n), ∀ v ≠ 0, curvature B a (ι v) < 0 := by
  obtain ⟨σ, hσ⟩ := (relatorMap a).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  obtain ⟨D, hD⟩ := exists_block hjk
  refine ⟨σ ∘ₗ D, fun v hv => ?_⟩
  have h1 : ∀ Y, heightForm B (Y * (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1) =
      -∑ i, (Y i i).re * m i := fun Y => by
    show -(Matrix.trace (Y * _ * B)).re = _
    rw [mul_assoc, hM]
    simp [Matrix.trace]
  have h2 : ∀ (C : suAlgebra n) i, (C.1 i i).re = 0 := fun C i => by
    have h3 := congrArg Complex.re (congrFun (congrFun C.2.1 i) i)
    simp [star_apply] at h3
    linarith
  have h4 : (relatorJet a ((σ ∘ₗ D) v)).fst = D v := by
    rw [fst_relatorJet]
    exact LinearMap.congr_fun hσ (D v)
  have h5 : (relatorJet a ((σ ∘ₗ D) v)).val = FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) :=
    val_wordJet _ _ _
  have h6 : ∀ i, ((-((‖v‖ ^ 2 : ℝ) • (single j j 1 + single k k 1 : Matrix (Fin n) (Fin n) ℂ)) +
      (relatorJet a ((σ ∘ₗ D) v)).snd.1) i i).re * m i =
        -(‖v‖ ^ 2 * ((if i = j then m i else 0) + if i = k then m i else 0)) := fun i => by
    rw [Matrix.add_apply, Complex.add_re, h2, add_zero, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.add_apply, Complex.neg_re, Complex.smul_re, Complex.add_re]
    by_cases hj : i = j <;> by_cases hk : i = k
    · exact absurd (hj.symm.trans hk) hjk
    · subst hj
      simp [single_apply_of_ne, hk, Ne.symm hk]
    · subst hk
      simp [single_apply_of_ne, hj, Ne.symm hj]
    · simp [single_apply_of_ne, hj, hk, Ne.symm hj, Ne.symm hk]
  rw [curvature, h5, h1, h4, hD, Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_neg_distrib,
    neg_neg, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_neg_of_pos_of_neg (by positivity) hm

end FurtherTheory.Faithful.Relator
