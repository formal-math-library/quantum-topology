/-
The values of a surface of genus two from one trace.
-/
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Algebra

/-!
# The values of a surface of genus two

On the instanton homology of the product of a surface of genus two with the circle, the operators
`R` of the surface and `P` of the point are determined up to one number, the trace of `R ^ 2 P`: the
degrees modulo eight turn the common eigenvalues, and the homology has dimension eight.

## Main results

* `InstantonKnot.hasValues_two`: the values from the trace of `R ^ 2 P`.
* `InstantonKnot.apply_apply_eq_of_action`: the square of `P` is `4` for every manifold with an odd
  torus if it is for the 3-torus.
-/

open Set Module InstantonFloer.Admissible
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Different members of a family count at most as often as the family has members. -/
private theorem sum_count_le_card (m : Multiset ℂ) (s : Finset ℂ) :
    ∑ x ∈ s, m.count x ≤ m.card := by
  rw [← Multiset.sum_count_eq_card (s := s ∪ m.toFinset) fun a ha =>
    Finset.mem_union_right _ (Multiset.mem_toFinset.2 ha)]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

/-- A family of at most eight numbers with the sum `32` which contains `0` and every other number a
multiple of four times contains `8` four times and no other number. -/
private theorem eq_eight_of_sum {m : Multiset ℂ} (h8 : m.card ≤ 8) (h0 : 0 ∈ m)
    (h4 : ∀ x ≠ 0, 4 ∣ m.count x) (hs : m.sum = 32) : m.count 8 = 4 ∧ ∀ x ∈ m, x ≠ 0 → x = 8 := by
  have hc (s : Finset ℂ) := (sum_count_le_card m s).trans h8
  have h0' := Multiset.count_pos.2 h0
  have h1 {x : ℂ} (hx : x ∈ m) (hx0 : x ≠ 0) : m.count x = 4 := by
    have h2 := hc {0, x}
    rw [Finset.sum_pair hx0.symm] at h2
    have h3 := Multiset.count_pos.2 hx
    have h5 := h4 x hx0
    omega
  have h2 {x y : ℂ} (hx : x ∈ m) (hx0 : x ≠ 0) (hy : y ∈ m) (hy0 : y ≠ 0) : y = x := by
    by_contra hyx
    have h3 := hc {0, x, y}
    rw [Finset.sum_insert (by simp [hx0.symm, hy0.symm]), Finset.sum_pair (Ne.symm hyx), h1 hx hx0,
      h1 hy hy0] at h3
    omega
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ m, x ≠ 0 := by
    by_contra! h
    rw [Multiset.eq_replicate_card.2 h, Multiset.sum_replicate, smul_zero] at hs
    norm_num at hs
  have h3 : m.sum = 4 • x := by
    rw [Finset.sum_multiset_count, Finset.sum_eq_single_of_mem x (Multiset.mem_toFinset.2 hx),
      h1 hx hx0]
    intro y hy hyx
    by_cases hy0 : y = 0
    · rw [hy0, smul_zero]
    · exact (hyx (h2 hx hx0 (Multiset.mem_toFinset.1 hy) hy0)).elim
  obtain rfl : x = 8 := by
    rw [hs, nsmul_eq_mul] at h3
    push_cast at h3
    linear_combination -h3 / 4
  exact ⟨h1 hx hx0, fun y hy hy0 => h2 hx hx0 hy hy0⟩

/-- An injective operator that an automorphism multiplies by the imaginary unit lives on a space
whose dimension is a multiple of four. -/
private theorem four_dvd_finrank {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {f : End ℂ W} (hf : LinearMap.ker f = ⊥) {e : W ≃ₗ[ℂ] W}
    (he : ∀ x, e (f x) = Complex.I • f (e x)) : 4 ∣ finrank ℂ W := by
  have h1 := LinearMap.det_conj f e
  have h2 : (e : W →ₗ[ℂ] W) ∘ₗ f ∘ₗ (e.symm : W →ₗ[ℂ] W) = Complex.I • f :=
    LinearMap.ext fun x => (he _).trans (by simp)
  have h3 : LinearMap.det f ≠ 0 := fun h => (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' hf
  rw [h2, LinearMap.det_smul, mul_eq_right₀ h3, ← Nat.div_add_mod (finrank ℂ W) 4, pow_add, pow_mul,
    Complex.I_pow_four, one_pow, one_mul] at h1
  have h4 := Nat.mod_lt (finrank ℂ W) four_pos
  refine Nat.dvd_of_mod_eq_zero ?_
  interval_cases finrank ℂ W % 4
  · rfl
  · simp [Complex.ext_iff] at h1
  · rw [Complex.I_sq] at h1
    norm_num at h1
  · rw [Complex.I_pow_three] at h1
    simp [Complex.ext_iff] at h1

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {R P : End ℂ V} {T : V ≃ₗ[ℂ] V}

/-- An automorphism that multiplies an operator by the imaginary unit turns its eigenspaces. -/
private theorem finrank_maxGenEigenspace_turn (hT : ∀ x, T (R x) = Complex.I • R (T x)) (z : ℂ) :
    finrank ℂ ↥(End.maxGenEigenspace R (-Complex.I * z)) =
      finrank ℂ ↥(End.maxGenEigenspace R z) := by
  have h1 (n : ℕ) (x : V) : T (((R - z • (1 : End ℂ V)) ^ n) x) =
      Complex.I ^ n • ((R - (-Complex.I * z) • (1 : End ℂ V)) ^ n) (T x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have h2 : T ((R - z • (1 : End ℂ V)) x) =
          Complex.I • (R - (-Complex.I * z) • (1 : End ℂ V)) (T x) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, hT,
          map_smul, smul_sub, smul_smul]
        congr 2
        linear_combination z * Complex.I_mul_I
      rw [pow_succ, Module.End.mul_apply, ih, h2, map_smul, smul_smul, ← pow_succ,
        ← Module.End.mul_apply, ← pow_succ]
  have h2 : End.maxGenEigenspace R (-Complex.I * z) =
      (End.maxGenEigenspace R z).map (T : V →ₗ[ℂ] V) := by
    ext x
    obtain ⟨x, rfl⟩ := T.surjective x
    rw [Submodule.mem_map_equiv, T.symm_apply_apply, End.mem_maxGenEigenspace,
      End.mem_maxGenEigenspace]
    refine exists_congr fun n => ?_
    rw [← T.map_eq_zero_iff (x := ((R - z • (1 : End ℂ V)) ^ n) x), h1,
      smul_eq_zero_iff_right (pow_ne_zero n Complex.I_ne_zero)]
  rw [h2, T.finrank_map_eq]

variable [FiniteDimensional ℂ V]

/-- The value `2` occurs as often as each of its turns. -/
private theorem finrank_add_le (hT : ∀ x, T (R x) = Complex.I • R (T x)) :
    finrank ℂ ↥(End.maxGenEigenspace R 0) + 4 * finrank ℂ ↥(End.maxGenEigenspace R 2) ≤
      finrank ℂ V := by
  have h1 := (sum_count_le_card R.charpoly.roots
    {0, 2, -(2 * Complex.I), -2, 2 * Complex.I}).trans ((Polynomial.card_roots' R.charpoly).trans
      (LinearMap.charpoly_natDegree _).le)
  have h2 (z : ℂ) := finrank_maxGenEigenspace_turn hT z
  have h3 := h2 2
  have h4 := h2 (-(2 * Complex.I))
  have h5 := h2 (-2)
  rw [show -Complex.I * 2 = -(2 * Complex.I) by ring] at h3
  rw [show -Complex.I * -(2 * Complex.I) = -2 by linear_combination 2 * Complex.I_mul_I] at h4
  rw [show -Complex.I * -2 = 2 * Complex.I by ring] at h5
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair] at h1
  · simp only [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq] at h1
    omega
  all_goals simp [Complex.ext_iff]
  all_goals norm_num

/-- An operator which the automorphism keeps, and which vanishes where `R` does, has every value but
zero a multiple of four times. -/
private theorem four_dvd_finrank_maxGenEigenspace {X : End ℂ V} (h : Commute R X)
    (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hX : ∀ x, T (X x) = X (T x))
    (h0 : ∀ x, R x = 0 → X x = 0) {μ : ℂ} (hμ : μ ≠ 0) :
    4 ∣ finrank ℂ ↥(End.maxGenEigenspace X μ) := by
  have hM : (End.maxGenEigenspace X μ).map (T : V →ₗ[ℂ] V) = End.maxGenEigenspace X μ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx =>
      apply_mem_maxGenEigenspace (a := (T : V →ₗ[ℂ] V)) hX hx) fun x hx => ?_
    refine (Submodule.mem_map_equiv _).2 (apply_mem_maxGenEigenspace (a := (T.symm : V →ₗ[ℂ] V))
      (fun y => T.injective ?_) hx)
    simp [hX]
  refine four_dvd_finrank (f := R.restrict (End.mapsTo_maxGenEigenspace_of_comm h.symm μ))
    (e := T.ofSubmodules _ _ hM) ?_ fun x => Subtype.ext (hT x)
  refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
  have h1 : X x = 0 := h0 x (congrArg Subtype.val hx)
  have h2 : (x : V) ∈ End.genEigenspace X 0 1 :=
    End.mem_eigenspace_iff.2 (h1.trans (zero_smul ℂ _).symm)
  exact Submodule.disjoint_def.1 (End.disjoint_genEigenspace X hμ.symm 1 ⊤) x h2 x.2

/-- **The values of a surface of genus two.**  Let the homology have dimension at most eight, let
the operator `R` of the surface not be injective and let the degrees modulo eight turn it.  If
`P ^ 2 = 4` for the operator `P` of the point, then the trace of `R ^ 2 P` determines the values. -/
theorem hasValues_two (h : Commute R P) (hP : ∀ x, P (P x) = (4 : ℂ) • x)
    (hT : ∀ x, T (R x) = Complex.I • R (T x)) (hT' : ∀ x, T (P x) = -P (T x))
    (h8 : finrank ℂ V ≤ 8) (h0 : LinearMap.ker R ≠ ⊥)
    (ht : LinearMap.trace ℂ V (R * R * P) = 32) :
    HasValues R P 2 ∧ finrank ℂ ↥(topEigenspace R P (2 : ℕ)) = 1 := by
  obtain ⟨X, hX⟩ : ∃ X, X = R * R * P := ⟨_, rfl⟩
  have hX' (x : V) : X x = R (R (P x)) := by rw [hX, Module.End.mul_apply, Module.End.mul_apply]
  have hR : Commute R X := hX ▸ ((Commute.refl R).mul_right (.refl R)).mul_right h
  have hTX (x : V) : T (X x) = X (T x) := by
    simp only [hX', hT, hT', map_smul, map_neg, smul_neg, smul_smul, Complex.I_mul_I, neg_smul,
      one_smul, neg_neg]
  have hX₀ (x : V) (hx : R x = 0) : X x = 0 := by
    rw [hX, (h.mul_left h).eq, Module.End.mul_apply, Module.End.mul_apply, hx, map_zero, map_zero]
  have hroot {μ : ℂ} {x : V} (hx : x ≠ 0) (hμ : X x = μ • x) : μ ∈ X.charpoly.roots :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).2
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).1
        (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 hμ, hx⟩))
  obtain ⟨x₀, hx₀, hx₀'⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨h5, h6⟩ := eq_eight_of_sum (m := X.charpoly.roots)
    ((Polynomial.card_roots' _).trans ((LinearMap.charpoly_natDegree _).trans_le h8))
    (hroot hx₀' (by rw [hX₀ _ hx₀, zero_smul])) (fun μ hμ => by
      rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
      exact four_dvd_finrank_maxGenEigenspace hR hT hTX hX₀ hμ)
    (by rw [← End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), hX, ht])
  have hval {z p : ℂ} {x : V} (hx : x ≠ 0) (hz : R x = z • x) (hp : P x = p • x) :
      (p = 2 ∨ p = -2) ∧ (z = 0 ∨ z * z * p = 8) := by
    have h7 : p * p = 4 := by
      have h7 := hP x
      rw [hp, map_smul, hp, smul_smul] at h7
      exact smul_left_injective ℂ hx h7
    refine ⟨sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination h7),
      or_iff_not_imp_left.2 fun h8 => ?_⟩
    refine h6 _ (hroot hx ?_) (mul_ne_zero (mul_ne_zero h8 h8) fun h9 => ?_)
    · rw [hX', hp, map_smul, hz, map_smul, map_smul, hz, smul_smul, smul_smul]
      congr 1
      ring
    · rw [h9, mul_zero] at h7
      norm_num at h7
  have hcases {z p : ℂ} {x : V} (hx : x ≠ 0) (hz : R x = z • x) (hp : P x = p • x) (hz0 : z ≠ 0) :
      (z = 2 ∨ z = -2) ∧ p = 2 ∨ (z = 2 * Complex.I ∨ z = -(2 * Complex.I)) ∧ p = -2 := by
    obtain ⟨rfl | rfl, hz0' | h7⟩ := hval hx hz hp
    · exact (hz0 hz0').elim
    · exact .inl ⟨sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination h7 / 2), rfl⟩
    · exact (hz0 hz0').elim
    · exact .inr ⟨sq_eq_sq_iff_eq_or_eq_neg.1
        (by linear_combination -h7 / 2 - 4 * Complex.I_mul_I), rfl⟩
  refine ⟨fun z p hzp => ?_, ?_⟩
  · obtain ⟨x, hx, hz, hp⟩ := exists_eigenvector h hzp
    by_cases hz0 : z = 0
    · exact ⟨0, by norm_num, by simpa [hz0] using (hval hx hz hp).1⟩
    · obtain ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ := hcases hx hz hp hz0
      · exact ⟨1, by norm_num, .inl ⟨by norm_num, rfl⟩⟩
      · exact ⟨-1, by norm_num, .inl ⟨by norm_num, rfl⟩⟩
      · exact ⟨1, by norm_num, .inr ⟨by norm_num, rfl⟩⟩
      · exact ⟨-1, by norm_num, .inr ⟨by norm_num, rfl⟩⟩
  · have hturn {z p : ℂ} {x : V} (hz : R x = z • x) (hp : P x = p • x) :
        R (T x) = (-Complex.I * z) • T x ∧ P (T x) = (-p) • T x := by
      have h7 := hT x
      have h8 := hT' x
      rw [hz, map_smul] at h7
      rw [hp, map_smul] at h8
      rw [mul_smul, h7, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, h8,
        neg_neg]
      exact ⟨rfl, rfl⟩
    have hle : finrank ℂ ↥(End.maxGenEigenspace R 2) ≤ 1 := by
      have h7 := finrank_add_le hT
      have h8 : 1 ≤ finrank ℂ ↥(End.maxGenEigenspace R 0) :=
        Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨x₀,
          (End.genEigenspace R 0).monotone le_top
            (End.mem_eigenspace_iff.2 (hx₀.trans (zero_smul ℂ _).symm)), hx₀'⟩)
      omega
    obtain ⟨x, hx, hz, hp⟩ : ∃ x ≠ 0, R x = (2 : ℂ) • x ∧ P x = (2 : ℂ) • x := by
      have h7 : End.maxGenEigenspace X 8 ≠ ⊥ := fun h7 => by
        rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, h7, finrank_bot] at h5
        norm_num at h5
      obtain ⟨z, hz⟩ := exists_jointEigenspace_ne_bot hR h7
      obtain ⟨x, hx, hz, hx8⟩ := exists_eigenvector hR hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [hX₀ x (hz.trans (zero_smul ℂ x))] at hx8
        exact hx ((smul_eq_zero.1 hx8.symm).resolve_left (by norm_num))
      have hp : P x = (8 / (z * z)) • x := by
        rw [hX, (h.mul_left h).eq, Module.End.mul_apply, Module.End.mul_apply, hz, map_smul, hz,
          map_smul, map_smul, smul_smul] at hx8
        rw [div_eq_inv_mul, mul_smul, ← hx8, smul_smul, inv_mul_cancel₀ (mul_ne_zero hz0 hz0),
          one_smul]
      obtain ⟨hz' | hz', hp'⟩ | ⟨hz' | hz', hp'⟩ := hcases hx hz hp hz0 <;> rw [hz'] at hz <;>
        rw [hp'] at hp
      · exact ⟨x, hx, hz, hp⟩
      · obtain ⟨hz, hp⟩ := hturn hz hp
        obtain ⟨hz, hp⟩ := hturn hz hp
        refine ⟨T (T x), by simpa using hx, ?_, ?_⟩
        · rw [hz]
          congr 1
          linear_combination -2 * Complex.I_mul_I
        · rw [hp]
          congr 1
          ring
      · obtain ⟨hz, hp⟩ := hturn hz hp
        refine ⟨T x, by simpa using hx, ?_, ?_⟩
        · rw [hz]
          congr 1
          linear_combination -2 * Complex.I_mul_I
        · rw [hp]
          congr 1
          ring
      · obtain ⟨hz, hp⟩ := hturn hz hp
        obtain ⟨hz, hp⟩ := hturn hz hp
        obtain ⟨hz, hp⟩ := hturn hz hp
        refine ⟨T (T (T x)), by simpa using hx, ?_, ?_⟩
        · rw [hz]
          congr 1
          linear_combination (2 * Complex.I * Complex.I - 2) * Complex.I_mul_I
        · rw [hp]
          congr 1
          ring
    have h7 : jointEigenspace R P (2 * (2 : ℕ) - 2) 2 = jointEigenspace R P 2 2 := by
      norm_num
    rw [topEigenspace_natCast, h7]
    exact le_antisymm ((Submodule.finrank_mono inf_le_left).trans hle)
      (Submodule.one_le_finrank_iff.2 (jointEigenspace_ne_bot_of_apply_eq hx hz hp))

omit [FiniteDimensional ℂ V] in
/-- **Actions keep the square of the point.** -/
theorem apply_apply_eq_of_action {W : Type*} [AddCommGroup W] [Module ℂ W] {Q : End ℂ W}
    {m : W →ₗ[ℂ] V →ₗ[ℂ] V} {y : W} (hy : ∀ x, m y x = x) (hm : ∀ y x, m (Q y) x = m y (P x))
    (hQ : ∀ y, Q (Q y) = (4 : ℂ) • y) (x : V) : P (P x) = (4 : ℂ) • x := by
  rw [← hy (P (P x)), ← hm, ← hm, hQ, map_smul, LinearMap.smul_apply, hy]

end

end FurtherProofs.InstantonKnot
