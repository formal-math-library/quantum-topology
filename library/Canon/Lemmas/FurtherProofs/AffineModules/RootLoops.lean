/-
The loops of root vectors act locally nilpotently on integrable modules.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Conjugates
import Canon.Lemmas.FurtherProofs.AffineModules.ContentNorm
import Canon.Lemmas.FurtherProofs.AffineModules.Irreducible

/-!
# Locally nilpotent loops

On an integrable module of an affine Lie algebra all loops `t ^ m ⊗ x` of a root vector `x` act
locally nilpotently, since the weights of the module are not longer than the highest weight.  The
elements of `g` with this property are stable under the exponentials of the generators, so they
span `g`.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.exists_pow_mono`: the loops of a root vector.
* `LieAlgebra.AffineDatum.exists_span_nilpotent`: a spanning set of such elements.
-/

noncomputable section

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent LaurentSeries

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}

/-- Half the square lengths of the simple roots. -/
def halfLength (D : AffineDatum ι g) : Option ι → ℚ
  | none => 1
  | some i => (D.ratio i : ℚ)⁻¹

theorem halfLength_nonneg (D : AffineDatum ι g) (o : Option ι) : 0 ≤ D.halfLength o := by
  cases o <;> simp [halfLength]

/-- The matrix of the finite-dimensional algebra is symmetrizable. -/
theorem ratio_mul_A (D : AffineDatum ι g) (i j : ι) :
    D.gen.A j i * (D.ratio j : ℤ) = D.gen.A i j * D.ratio i := by
  have h := D.form_symm.eq (D.gen.h i) (D.gen.h j)
  rw [D.form_h_h, D.form_h_h] at h
  exact_mod_cast h

/-- The coefficients of the highest root. -/
theorem mark_eq' (D : AffineDatum ι g) (i : ι) :
    D.mark i = ∑ j, D.comark j * D.ratio j * D.gen.A j i := by
  exact_mod_cast D.mark_eq i

/-- The matrix of the affine algebra is symmetrizable. -/
theorem halfLength_mul_matrix (D : AffineDatum ι g) (o p : Option ι) :
    D.halfLength o * D.matrix p o = D.halfLength p * D.matrix o p := by
  have hr : ∀ j, (D.ratio j : ℚ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (D.ratio_pos j).ne'
  have h1 : ∀ i j, (D.gen.A j i : ℚ) * D.ratio j = D.gen.A i j * D.ratio i := fun i j => by
    exact_mod_cast D.ratio_mul_A i j
  have h2 : ∀ i, (D.ratio i : ℚ)⁻¹ * (D.mark i : ℚ) = ∑ j, (D.comark j : ℚ) * D.gen.A i j :=
    fun i => by
      rw [mark_eq']
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc (D.comark j : ℚ), mul_comm (D.ratio j : ℚ), h1]
      have := hr i
      field_simp
  cases o <;> cases p
  · rfl
  · rename_i i
    simp only [halfLength, matrix]
    push_cast
    linear_combination h2 i
  · rename_i i
    simp only [halfLength, matrix]
    push_cast
    linear_combination -h2 i
  · rename_i i j
    simp only [halfLength, matrix]
    have := hr i
    have := hr j
    field_simp
    linear_combination h1 i j

/-- A combination of the rows of the matrix vanishes for zero coefficients only. -/
theorem eq_zero_of_sum_mul_A {y : ι → ℤ} (h : ∀ i, ∑ j, y j * D.gen.A j i = 0) : y = 0 := by
  classical
  exact Matrix.eq_zero_of_vecMul_eq_zero D.gen.nondegen.det_ne_zero (funext h)

/-- The square length of the weight of a power of a root loop. -/
theorem contentNorm_root {γ z : ι → ℤ} (hz : ∀ i, z i = ∑ j, γ j * D.gen.A j i) (m n : ℤ)
    (a : Option ι → ℤ) :
    contentNorm (fun o p => D.matrix p o) D.halfLength a
        (fun o => o.elim (-(n * m)) fun j => -(n * (m * (D.comark j * D.ratio j) + γ j))) =
      -(n * (n * ∑ i, (γ i * z i : ℚ) / D.ratio i + 2 * (m * a none +
        ∑ i, (m * (D.comark i * D.ratio i) + γ i : ℚ) * a (some i) / D.ratio i))) := by
  have h1 : ∀ i, ∑ j, (m * (D.comark j * D.ratio j) + γ j) * D.gen.A j i = m * D.mark i + z i :=
    fun i => by
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hz, mark_eq']
  have h2 : ∀ i, ∑ p : Option ι, D.matrix p (some i) *
      (p.elim (-(n * m)) fun j => -(n * (m * (D.comark j * D.ratio j) + γ j))) = -(n * z i) := by
    intro i
    rw [Fintype.sum_option]
    simp only [matrix, Option.elim]
    have : ∑ j, D.gen.A j i * -(n * (m * (D.comark j * D.ratio j) + γ j)) =
        -(n * (m * D.mark i + z i)) := by
      rw [← h1, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  have h3 : ∑ p : Option ι, D.matrix p none *
      (p.elim (-(n * m)) fun j => -(n * (m * (D.comark j * D.ratio j) + γ j))) =
        n * ∑ i, D.comark i * z i := by
    rw [Fintype.sum_option]
    simp only [matrix, Option.elim]
    have : ∑ j, -(∑ l, D.comark l * D.gen.A j l) *
        -(n * (m * (D.comark j * D.ratio j) + γ j)) = n * (m * 2 + ∑ i, D.comark i * z i) := by
      rw [← D.sum_comark_mul_mark, mul_sum, ← sum_add_distrib, mul_sum]
      simp only [neg_mul_neg, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [show m * (D.comark i * D.mark i) + D.comark i * z i =
        D.comark i * (m * D.mark i + z i) by ring, ← h1, mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  have hr : ∀ j, (D.ratio j : ℚ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (D.ratio_pos j).ne'
  have h4 : ∀ i, (D.ratio i : ℚ)⁻¹ * (-(n * (m * (D.comark i * D.ratio i) + γ i))) *
      (2 * a (some i) - -(n * z i)) = -n * (n * ((γ i * z i) / D.ratio i) +
        2 * ((m * (D.comark i * D.ratio i) + γ i) * a (some i) / D.ratio i) +
          n * m * (D.comark i * z i)) := fun i => by
    have := hr i
    field_simp
    ring
  rw [contentNorm, Fintype.sum_option]
  simp only [h2, h3]
  simp only [halfLength, Option.elim_none, Option.elim_some]
  push_cast
  rw [sum_congr rfl fun i _ => h4 i, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum]
  ring

variable [DecidableEq ι] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
  {K : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {w : ι → ℂ}
  {u v : M}

/-- The eigenvalues of a common eigenvector of the energy operator and the coroots are those of a
content. -/
theorem IsIntegrable.exists_content (h : D.IsIntegrable ρ w v) {hρ : IsSmoothModule ρ} {Δ r : ℂ}
    (hΔ : energy ρ hρ v = Δ • v) (hu : u ≠ 0) (hE : energy ρ hρ u = (Δ + r) • u) {z : ι → ℂ}
    (hz : ∀ i, ρ.toLieHom (D.h (some i)) u = z i • u) :
    ∃ c : Option ι → ℕ, loweredSpace ρ.toLieHom D.f v c ≠ ⊥ ∧ (c none : ℂ) = r ∧
      ∀ i, contentWeight (fun o p => D.matrix p o) (D.value K w) c (some i) = z i := by
  let S : Submodule ℂ M := (energy ρ hρ).eigenspace (Δ + r) ⊓
    ⨅ i, (ρ.toLieHom (D.h (some i))).eigenspace (z i)
  have hS : ∀ u, u ∈ S ↔ energy ρ hρ u = (Δ + r) • u ∧
      ∀ i, ρ.toLieHom (D.h (some i)) u = z i • u := fun u => by
    simp [S]
  obtain ⟨x, hx, hxu⟩ := h.exists_finsupp (hρ := hρ) (S := S)
    (fun u hu => by rw [((hS u).1 hu).1]; exact S.smul_mem _ hu)
    (fun i u hu => by rw [((hS u).1 hu).2 i]; exact S.smul_mem _ hu) ((hS u).2 ⟨hE, hz⟩)
  obtain ⟨c, hc⟩ : x.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hu (by simpa using hxu.symm)
  have hc0 := Finsupp.mem_support_iff.1 hc
  obtain ⟨h1, h2⟩ := (hS _).1 (hx c).2
  refine ⟨c, fun h0 => hc0 ?_, ?_, fun i => ?_⟩
  · have := (hx c).1
    rwa [h0, Submodule.mem_bot] at this
  · rw [energy_loweredSpace (D.add_coxeter_ne_zero K) hΔ (hx c).1] at h1
    exact add_left_cancel (smul_left_injective ℂ hc0 h1)
  · have := coroot_apply_loweredSpace D.isChevalley (a := D.value K w)
      (fun o => by rw [e_lie_f, h.h_apply]) (hx c).1 (some i)
    rw [e_lie_f, h2] at this
    exact (smul_left_injective ℂ hc0 this).symm

omit [DecidableEq ι] in
/-- The powers of a root loop at the generator are common eigenvectors. -/
theorem IsHighest.pow_mono_apply (h : D.IsHighest ρ w v) {hρ : IsSmoothModule ρ} {Δ : ℂ}
    (hΔ : energy ρ hρ v = Δ • v) {x : g} {z : ι → ℤ} (hx : ∀ i, ⁅D.gen.h i, x⁆ = z i • x) (m : ℤ)
    (n : ℕ) :
    energy ρ hρ ((ρ.toLieHom (D.mono m x) ^ n) v) =
        (Δ + -(n * m)) • (ρ.toLieHom (D.mono m x) ^ n) v ∧
      ∀ i, ρ.toLieHom (D.h (some i)) ((ρ.toLieHom (D.mono m x) ^ n) v) =
        (w i + n * z i) • (ρ.toLieHom (D.mono m x) ^ n) v := by
  induction n with
  | zero => exact ⟨by simpa using hΔ, fun i => by simpa [value] using h.h_apply (some i)⟩
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨?_, fun i => ?_⟩
    · rw [energy_mono (D.add_coxeter_ne_zero K), ih.1, map_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    · have : ⁅D.h (some i), D.mono m x⁆ = (z i : ℂ) • D.mono m x := by
        rw [← mono_smul, Int.cast_smul_eq_zsmul, ← hx, ← mono_zero_lie_mono]
        rfl
      rw [rep_apply_apply, ih.2, map_smul, this, map_smul, LinearMap.smul_apply, ← add_smul]
      congr 1
      push_cast
      ring

/-- The loops of a root vector act nilpotently on the generator of an integrable module. -/
theorem IsIntegrable.exists_pow_mono_generator (h : D.IsIntegrable ρ w v) {x : g} {γ z : ι → ℤ}
    (hz : ∀ i, z i = ∑ j, γ j * D.gen.A j i) (hx : ∀ i, ⁅D.gen.h i, x⁆ = z i • x)
    (hq : 0 < ∑ i, (γ i * z i : ℚ) / D.ratio i) (m : ℤ) :
    ∃ k, (ρ.toLieHom (D.mono m x) ^ k) v = 0 := by
  have hρ := isSmoothModule_of_cyclic h.pos h.gen
  obtain ⟨Δ, hΔ⟩ := h.toIsHighest.exists_energy (hρ := hρ)
  choose a ha using h.toIsHighest.exists_natCast h.ne_zero h.nil
  set q := ∑ i, (γ i * z i : ℚ) / D.ratio i
  set s := 2 * ((m : ℚ) * (a none : ℤ) +
    ∑ i, (m * (D.comark i * D.ratio i) + γ i : ℚ) * (a (some i) : ℤ) / D.ratio i) with hs
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (-s / q))
  have hn0 : (0 : ℚ) < n := (le_max_left _ _).trans_lt hn
  have hns : 0 < n * q + s := by
    have := (div_lt_iff₀ hq).1 ((le_max_right _ _).trans_lt hn)
    linarith
  refine ⟨n, by_contra fun hu => ?_⟩
  obtain ⟨hE, hH⟩ := h.toIsHighest.pow_mono_apply hΔ hx m n
  obtain ⟨c, hc, hc0, hcw⟩ := h.exists_content hΔ hu hE hH
  have h0 : (c none : ℤ) = -(n * m) := by exact_mod_cast hc0
  have h1 : (fun j => (c (some j) : ℤ) + n * (m * (D.comark j * D.ratio j) + γ j)) = 0 := by
    refine eq_zero_of_sum_mul_A (D := D) fun i => ?_
    have h2 := hcw i
    rw [contentWeight_some, value, sub_eq_iff_eq_add, add_assoc, left_eq_add] at h2
    have h3 : (n : ℤ) * z i + ∑ j, ((c (some j) : ℤ) - c none * (D.comark j * D.ratio j)) *
        D.gen.A j i = 0 := by exact_mod_cast h2
    rw [← h3, hz, mul_sum, ← sum_add_distrib, h0]
    exact sum_congr rfl fun j _ => by ring
  have h2 : (fun o => (c o : ℤ)) =
      fun o => o.elim (-(n * m)) fun j => -(n * (m * (D.comark j * D.ratio j) + γ j)) := by
    refine funext fun o => ?_
    cases o with
    | none => exact h0
    | some j => exact eq_neg_of_add_eq_zero_left (congrFun h1 j)
  have h3 := contentNorm_nonneg D.isChevalley D.halfLength_nonneg D.halfLength_mul_matrix
    h.e_apply (a := a) (fun o => by rw [e_lie_f, h.h_apply, ha]) h.exists_pow_f hc
  rw [h2, contentNorm_root hz, Int.cast_natCast] at h3
  have := mul_pos hn0 hns
  linarith

/-- **The loops of a root vector act locally nilpotently on an integrable module.** -/
theorem IsIntegrable.exists_pow_mono (h : D.IsIntegrable ρ w v) {x : g} {γ z : ι → ℤ}
    (hz : ∀ i, z i = ∑ j, γ j * D.gen.A j i) (hx : ∀ i, ⁅D.gen.h i, x⁆ = z i • x)
    (hq : 0 < ∑ i, (γ i * z i : ℚ) / D.ratio i) (m : ℤ) (u : M) :
    ∃ k, (ρ.toLieHom (D.mono m x) ^ k) u = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h0
    simp [h0] at hq
  obtain ⟨k, hk⟩ := h.exists_pow_mono_generator hz hx hq m
  exact exists_pow_apply_eq_zero_of_cyclic ρ.toLieHom (exists_iterate_mono_lie_eq_zero
    (isNilpotent_ad_of_lie_eq_smul (Int.cast_ne_zero (α := ℂ).2 hi)
      (by rw [hx, Int.cast_smul_eq_zsmul])) m) hk h.gen u

omit [DecidableEq ι] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] in
/-- The exponential of a constant loop acts on the coefficients of a monomial one. -/
theorem expSum_mono_zero (y x : g) {r : ℕ} (hr : (LieAlgebra.ad ℂ g y ^ r) x = 0) (m : ℤ) :
    (LieAlgebra.ad ℂ D.Affine (D.mono 0 y) ^ r) (D.mono m x) = 0 ∧
      expSum (LieAlgebra.ad ℂ D.Affine (D.mono 0 y)) (D.mono m x) =
        D.mono m (expSum (LieAlgebra.ad ℂ g y) x) :=
  expSum_ad_map { toFun := D.mono m, map_add' := mono_add m, map_smul' := mono_smul m }
    (mono_zero_lie_mono m y) hr

/-- **Elements of `g` that span it and whose loops act locally nilpotently on all integrable
modules.** -/
theorem exists_span_nilpotent.{v} (D : AffineDatum ι g) : ∃ S : Set g, Submodule.span ℂ S = ⊤ ∧
    D.E ∈ S ∧ D.F ∈ S ∧ (∀ i, D.gen.e i ∈ S ∧ D.gen.f i ∈ S) ∧
    ∀ {K : ℕ} {M : Type v} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {w : ι → ℂ}
      {v : M}, D.IsIntegrable ρ w v → ∀ x ∈ S, ∀ (m : ℤ) (u : M),
        ∃ k, (ρ.toLieHom (D.mono m x) ^ k) u = 0 := by
  let S : Set g := {x | ∀ (K : ℕ) (M : Type v) [AddCommGroup M] [Module ℂ M]
    (ρ : D.LevelModule (K : ℂ) M) (w : ι → ℂ) (v : M), D.IsIntegrable ρ w v → ∀ (m : ℤ) (u : M),
      ∃ k, (ρ.toLieHom (D.mono m x) ^ k) u = 0}
  have hr : ∀ j, (D.ratio j : ℚ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (D.ratio_pos j).ne'
  have hθ : ∑ i, (((D.comark i * D.ratio i : ℤ) * D.mark i : ℚ) / D.ratio i) = 2 := by
    have h : ∑ i, (D.comark i : ℚ) * D.mark i = 2 := by exact_mod_cast D.sum_comark_mul_mark
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    have := hr i
    push_cast
    field_simp
  have hα : ∀ i, 0 < ∑ j, (((Pi.single i 1 : ι → ℤ) j : ℚ) * D.gen.A i j) / D.ratio j := fun i => by
    have := IsAddTorsionFree.of_isTorsionFree ℂ g
    have := hr i
    rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), D.gen.A_diag_eq_two]
    have := D.ratio_pos i
    simp only [Pi.single_eq_same]
    positivity
  have hF : D.F ∈ S := fun K M _ _ ρ w v h => h.exists_pow_mono
    (γ := fun i => -(D.comark i * D.ratio i)) (z := fun i => -D.mark i)
    (fun i => by simp [D.mark_eq']) (fun i => by rw [D.h_lie_F, neg_smul]) (by
      push_cast at hθ ⊢
      simp [hθ])
  have he : ∀ i, D.gen.e i ∈ S := fun i K M _ _ ρ w v h => h.exists_pow_mono
    (γ := Pi.single i 1) (fun j => by simp [Pi.single_apply]) (D.gen.lie_h_e i) (hα i)
  refine ⟨S, eq_top_of_lie_e_mem D.gen F_ne_zero D.f_lie_F (a := -D.mark)
    (fun i => by rw [D.h_lie_F, Pi.neg_apply, neg_smul]) (Submodule.subset_span hF) ?_, ?_, hF,
    fun i => ⟨he i, ?_⟩, fun h x hx => hx _ _ _ _ _ h⟩
  · intro i y hy
    obtain ⟨r, hr⟩ := isNilpotent_ad_of_lie_eq_smul (k := ℂ) two_ne_zero
      ((D.gen.sl2 i).lie_h_e_smul ℂ)
    induction hy using Submodule.span_induction with
    | mem x hx =>
      refine lie_mem_of_forall_expSum_mem ⟨r, by rw [hr, LinearMap.zero_apply]⟩ fun s =>
        Submodule.subset_span fun K M _ _ ρ w v h m u => ?_
      obtain ⟨h1, h2⟩ := expSum_mono_zero (D := D) (s • D.gen.e i) x (r := r)
        (by rw [map_smul, smul_pow, hr, smul_zero, LinearMap.zero_apply]) m
      rw [← h2]
      refine exists_pow_expSum_apply_eq_zero ρ.toLieHom ⟨r, h1⟩ (fun u => ?_) (hx K M ρ w v h m) u
      rw [mono_smul]
      exact exists_pow_apply_eq_zero_smul ρ.toLieHom s (h.exists_pow_e (some i)) u
    | zero => rw [lie_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ a hx
  · exact fun K M _ _ ρ w v h => h.exists_pow_mono (γ := fun i => D.comark i * D.ratio i)
      D.mark_eq' D.h_lie_E (by push_cast at hθ ⊢; simp [hθ])
  · exact fun K M _ _ ρ w v h => h.exists_pow_mono (γ := -Pi.single i 1)
      (z := fun j => -D.gen.A i j) (fun j => by simp [Pi.single_apply])
      (fun j => D.gen.lie_h_f i j) (by
        have := hα i
        push_cast
        simpa using this)

end LieAlgebra.AffineDatum

end
