import Canon.Lemmas.Hecke.Index.CosetSum
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Sequences with the Hecke relations and a Markov trace

Let `u 0, u 1, …` have the Hecke relations with parameter `q` in a complex algebra, and let `tr`
be a trace with `tr (w * u n) = z * tr w` for `w` in the algebra of the indices below `n`.

## Main results

* `HeckeAlgebraB.Sequence.tr_mul`: the trace is multiplicative on the algebras of the indices
  below `j` and of those from `j` on.
* `HeckeAlgebraB.Sequence.tr_mul_left`: the Markov rule from below.
* `HeckeAlgebraB.Sequence.exists_shift`: a product of generators conjugates the algebra of the
  indices below `k` into that of the indices from `j` on.
* `HeckeAlgebraB.Sequence.exists_fg`: the algebra of a finite interval of indices lies in a
  finitely generated subspace.
-/

namespace HeckeAlgebraB

namespace Sequence

open Set SignStep

variable {A : Type*} [Ring A] [Algebra ℂ A] {u : ℕ → A} {q : ℂ}

/-- The algebras of two sets of indices commute when their generators do. -/
theorem commute_adjoin {S T : Set ℕ} (h : ∀ i ∈ S, ∀ j ∈ T, Commute (u i) (u j)) {x y : A}
    (hx : x ∈ Algebra.adjoin ℂ (u '' S)) (hy : y ∈ Algebra.adjoin ℂ (u '' T)) : Commute x y := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_
  rintro _ ⟨j, hj, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm
  rintro _ ⟨i, hi, rfl⟩
  exact (h i hi j hj).symm

/-- An element of the algebra of a set of indices lies in that of a bounded part of it. -/
theorem exists_mem_adjoin_inter_Iio {S : Set ℕ} {x : A}
    (hx : x ∈ Algebra.adjoin ℂ (u '' S)) : ∃ m, x ∈ Algebra.adjoin ℂ (u '' (S ∩ Iio m)) := by
  have hmono : ∀ {m m' : ℕ}, m ≤ m' →
      Algebra.adjoin ℂ (u '' (S ∩ Iio m)) ≤ Algebra.adjoin ℂ (u '' (S ∩ Iio m')) := fun h =>
    Algebra.adjoin_mono (image_mono (inter_subset_inter_right S (Iio_subset_Iio h)))
  induction hx using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨i, hi, rfl⟩ := hb
    exact ⟨i + 1, Algebra.subset_adjoin ⟨i, ⟨hi, Nat.lt_succ_self i⟩, rfl⟩⟩
  | algebraMap c => exact ⟨0, Subalgebra.algebraMap_mem _ c⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := hb
    exact ⟨max m m', add_mem (hmono (le_max_left _ _) hm) (hmono (le_max_right _ _) hm')⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := hb
    exact ⟨max m m', mul_mem (hmono (le_max_left _ _) hm) (hmono (le_max_right _ _) hm')⟩

variable (hq : ∀ i, u i * u i = (q - 1) • u i + q • 1)
  (hb : ∀ i, u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1))
  (hc : ∀ i j, i + 2 ≤ j → u i * u j = u j * u i)

include hq hb hc

/-- **Finite dimension.** The algebra of a finite interval of indices lies in a finitely
generated subspace. -/
theorem exists_fg (n a : ℕ) :
    ∃ F : Submodule ℂ A, F.FG ∧ ∀ x ∈ Algebra.adjoin ℂ (u '' Ico a (a + n)), x ∈ F := by
  induction n generalizing a with
  | zero =>
    refine ⟨Submodule.span ℂ {1}, Submodule.fg_span_singleton 1, fun x hx => ?_⟩
    simp only [Nat.add_zero, Ico_self, image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    exact Submodule.mem_span_singleton.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  | succ n ih =>
    obtain ⟨F, hF, hle⟩ := ih (a + 1)
    refine ⟨F * Submodule.span ℂ {1, u a} * F,
      (hF.mul (Submodule.fg_span (toFinite _))).mul hF, fun x hx => ?_⟩
    refine mem_of_interval hq hb hc n a (V := F * Submodule.span ℂ {1, u a} * F)
      (fun s hs t ht => ?_) x (by rwa [show a + 1 + n = a + (n + 1) by omega])
    have h1 := Submodule.mul_mem_mul (Submodule.mul_mem_mul (hle s hs)
      (Submodule.subset_span (mem_insert (1 : A) {u a}))) (hle t ht)
    rw [mul_one] at h1
    exact ⟨h1, Submodule.mul_mem_mul (Submodule.mul_mem_mul (hle s hs)
      (Submodule.subset_span (Or.inr (mem_singleton _)))) (hle t ht)⟩

/-- The algebra of the indices below `n` is finite-dimensional. -/
theorem finiteDimensional_adjoin_Iio (n : ℕ) :
    FiniteDimensional ℂ (Algebra.adjoin ℂ (u '' Iio n)) := by
  obtain ⟨F, hF, hle⟩ := exists_fg hq hb hc n 0
  have : FiniteDimensional ℂ F := Module.Finite.iff_fg.2 hF
  refine Submodule.finiteDimensional_of_le (S₂ := F)
    (S₁ := Subalgebra.toSubmodule (Algebra.adjoin ℂ (u '' Iio n))) fun x hx => hle x ?_
  exact Algebra.adjoin_mono (image_mono fun i hi =>
    (⟨Nat.zero_le i, by simpa using hi⟩ : i ∈ Ico 0 (0 + n))) hx

section Markov

variable (tr : A →ₗ[ℂ] ℂ) {z : ℂ} (htr1 : tr 1 = 1) (htr : ∀ x y, tr (x * y) = tr (y * x))
  (hright : ∀ n, ∀ w ∈ Algebra.adjoin ℂ (u '' Iio n), tr (w * u n) = z * tr w)

include htr1 htr hright

/-- **The trace is multiplicative** on the algebra of the indices below `j` and that of the
indices from `j` on. -/
theorem tr_mul {j : ℕ} {a b : A} (ha : a ∈ Algebra.adjoin ℂ (u '' Iio j))
    (hb' : b ∈ Algebra.adjoin ℂ (u '' Ici j)) : tr (a * b) = tr a * tr b := by
  suffices h : ∀ (n j : ℕ) (w : A), w ∈ Algebra.adjoin ℂ (u '' Ico j (j + n)) →
      ∀ a ∈ Algebra.adjoin ℂ (u '' Iio j), tr (a * w) = tr a * tr w by
    obtain ⟨m, hm⟩ := exists_mem_adjoin_inter_Iio hb'
    refine h m j b (Algebra.adjoin_mono (image_mono ?_) hm) a ha
    exact fun i hi => ⟨hi.1, lt_of_lt_of_le hi.2 (Nat.le_add_left m j)⟩
  clear ha hb' a b j
  intro n
  induction n with
  | zero =>
    intro j w hw a _
    simp only [Nat.add_zero, Ico_self, image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hw
    obtain ⟨c, rfl⟩ := hw
    simp [Algebra.algebraMap_eq_smul_one, htr1, mul_comm]
  | succ n ih =>
    intro j w hw
    let V : Submodule ℂ A := ⨅ a ∈ Algebra.adjoin ℂ (u '' Iio j),
      LinearMap.ker (tr.comp (LinearMap.mulLeft ℂ a) - tr a • tr)
    have hV : ∀ {w}, w ∈ V ↔ ∀ a ∈ Algebra.adjoin ℂ (u '' Iio j),
        tr (a * w) = tr a * tr w := fun {w} => by
      simp [V, Submodule.mem_iInf, sub_eq_zero]
    refine hV.1 (mem_of_interval hq hb hc n j (V := V) (fun x hx y hy => ?_) w
      (by rwa [show j + 1 + n = j + (n + 1) by omega]))
    have hle : Algebra.adjoin ℂ (u '' Iio j) ≤ Algebra.adjoin ℂ (u '' Iio (j + 1)) :=
      Algebra.adjoin_mono (image_mono (Iio_subset_Iio (Nat.le_succ j)))
    have hju : u j ∈ Algebra.adjoin ℂ (u '' Iio (j + 1)) :=
      Algebra.subset_adjoin ⟨j, Nat.lt_succ_self j, rfl⟩
    refine ⟨hV.2 fun a ha => ih (j + 1) (x * y) (mul_mem hx hy) a (hle ha), hV.2 fun a ha => ?_⟩
    have key : ∀ a ∈ Algebra.adjoin ℂ (u '' Iio j),
        tr (a * (x * u j * y)) = z * tr a * tr (y * x) := by
      intro a ha
      have e : Commute a x := commute_adjoin
        (fun i hi k hk => hc i k (by simp only [mem_Iio, mem_Ico] at hi hk; omega)) ha hx
      calc tr (a * (x * u j * y)) = tr (a * u j * (y * x)) := by
            rw [← mul_assoc, ← mul_assoc, e.eq, mul_assoc x, mul_assoc x, htr x, mul_assoc]
        _ = z * tr a * tr (y * x) := by
            rw [ih (j + 1) (y * x) (mul_mem hy hx) _ (mul_mem (hle ha) hju), hright j a ha]
    have h1 := key 1 (one_mem _)
    rw [one_mul, htr1, mul_one] at h1
    rw [key a ha, h1, mul_left_comm, mul_assoc]

/-- **The Markov rule from below.** -/
theorem tr_mul_left {a : ℕ} {y : A} (hy : y ∈ Algebra.adjoin ℂ (u '' Ici (a + 1))) :
    tr (u a * y) = z * tr y := by
  have h := hright a 1 (one_mem _)
  rw [one_mul, htr1, mul_one] at h
  rw [tr_mul hq hb hc tr htr1 htr hright
    (Algebra.subset_adjoin ⟨a, Nat.lt_succ_self a, rfl⟩) hy, h]

end Markov

section shift

variable (hq0 : q ≠ 0)

include hq0

omit hb hc in
/-- A generator is a unit, with the inverse `q⁻¹ (u i - (q - 1))`. -/
theorem exists_unit (i : ℕ) :
    ∃ U : Aˣ, (U : A) = u i ∧ ((U⁻¹ : Aˣ) : A) = q⁻¹ • (u i - (q - 1) • 1) := by
  refine ⟨⟨u i, q⁻¹ • (u i - (q - 1) • 1), ?_, ?_⟩, rfl, rfl⟩
  · rw [mul_smul_comm, mul_sub, hq, mul_smul_comm, mul_one, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hq0, one_smul]
  · rw [smul_mul_assoc, sub_mul, hq, smul_mul_assoc, one_mul, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hq0, one_smul]

/-- The product `u 0 ⋯ u (m - 1)` raises the indices below `m - 1` by one. -/
theorem exists_shift_one (m : ℕ) :
    ∃ w : Aˣ, (w : A) ∈ Algebra.adjoin ℂ (range u) ∧
      ((w⁻¹ : Aˣ) : A) ∈ Algebra.adjoin ℂ (range u) ∧
      (w : A) ∈ Submonoid.closure (range u) ∧
      ∀ i, i + 1 < m → (w : A) * u i = u (i + 1) * w := by
  choose U hU hU' using exists_unit hq hq0
  let V : ℕ → Aˣ := fun m => ((List.range m).map U).prod
  have hV : ∀ m, (V (m + 1) : A) = (V m : A) * u m := fun m => by
    simp [V, List.range_succ, hU]
  have hgen : ∀ i, u i ∈ Algebra.adjoin ℂ (range u) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hmem : ∀ m, (V m : A) ∈ Algebra.adjoin ℂ (u '' Iio m) ∧
      ((V m)⁻¹ : Aˣ).val ∈ Algebra.adjoin ℂ (range u) ∧
      (V m : A) ∈ Submonoid.closure (range u) := by
    intro m
    induction m with
    | zero => simp [V, one_mem]
    | succ m ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [hV]
        exact mul_mem (Algebra.adjoin_mono (image_mono (Iio_subset_Iio (Nat.le_succ m))) ih.1)
          (Algebra.subset_adjoin ⟨m, Nat.lt_succ_self m, rfl⟩)
      · have e : V (m + 1) = V m * U m := by simp [V, List.range_succ]
        rw [e, mul_inv_rev, Units.val_mul, hU']
        exact mul_mem (Subalgebra.smul_mem _
          (sub_mem (hgen m) (Subalgebra.smul_mem _ (one_mem _) _)) _) ih.2.1
      · rw [hV]; exact mul_mem ih.2.2 (Submonoid.subset_closure ⟨m, rfl⟩)
  refine ⟨V m, Algebra.adjoin_mono (image_subset_range _ _) (hmem m).1, (hmem m).2.1,
    (hmem m).2.2, fun i hi => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  induction d with
  | zero =>
    have hcomm : Commute (V i : A) (u (i + 1)) := commute_adjoin (T := {i + 1})
      (fun a ha b hb' => by
        rw [mem_singleton_iff] at hb'
        subst hb'
        exact hc a (i + 1) (by simp only [mem_Iio] at ha; omega))
      (hmem i).1 (Algebra.subset_adjoin ⟨i + 1, rfl, rfl⟩)
    simp only [Nat.add_zero, hV]
    rw [mul_assoc, mul_assoc, ← mul_assoc (u i), hb, ← mul_assoc, ← mul_assoc, hcomm.eq]
    simp only [mul_assoc]
  | succ d ih =>
    have he : i + 1 + (d + 1) + 1 = i + 1 + d + 1 + 1 := by omega
    rw [he, hV, mul_assoc, ← hc i (i + 1 + d + 1) (by omega), ← mul_assoc, ih (by omega),
      mul_assoc]

/-- **The shift.** A product of generators conjugates the algebra of the indices below `k` into
that of the indices from `j` on. -/
theorem exists_shift (k j : ℕ) :
    ∃ w : Aˣ, (w : A) ∈ Algebra.adjoin ℂ (range u) ∧
      ((w⁻¹ : Aˣ) : A) ∈ Algebra.adjoin ℂ (range u) ∧
      (w : A) ∈ Submonoid.closure (range u) ∧
      ∀ x ∈ Algebra.adjoin ℂ (u '' Iio k),
        (w : A) * x * ((w⁻¹ : Aˣ) : A) ∈ Algebra.adjoin ℂ (u '' Ici j) := by
  suffices h : ∃ w : Aˣ, (w : A) ∈ Algebra.adjoin ℂ (range u) ∧
      ((w⁻¹ : Aˣ) : A) ∈ Algebra.adjoin ℂ (range u) ∧
      (w : A) ∈ Submonoid.closure (range u) ∧ ∀ i < k, (w : A) * u i = u (i + j) * w by
    obtain ⟨w, h1, h2, h3, h4⟩ := h
    refine ⟨w, h1, h2, h3, fun x hx => ?_⟩
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, hi, rfl⟩ := ha
      rw [h4 i hi, Units.mul_inv_cancel_right]
      exact Algebra.subset_adjoin ⟨i + j, Nat.le_add_left j i, rfl⟩
    | algebraMap c =>
      rw [← Algebra.commutes c (w : A), Units.mul_inv_cancel_right]
      exact Subalgebra.algebraMap_mem _ c
    | add a b _ _ ha hb' => rw [mul_add, add_mul]; exact add_mem ha hb'
    | mul a b _ _ ha hb' =>
      have h := mul_mem ha hb'
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using h
  induction j with
  | zero => exact ⟨1, one_mem _, by simp, one_mem _, fun i _ => by simp⟩
  | succ j ih =>
    obtain ⟨w, h1, h2, h3, h4⟩ := ih
    obtain ⟨v, g1, g2, g3, g4⟩ := exists_shift_one hq hb hc hq0 (k + j + 1)
    refine ⟨v * w, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [Units.val_mul]; exact mul_mem g1 h1
    · rw [mul_inv_rev, Units.val_mul]; exact mul_mem h2 g2
    · rw [Units.val_mul]; exact mul_mem g3 h3
    · rw [Units.val_mul, ← Nat.add_assoc, mul_assoc, h4 i hi, ← mul_assoc, g4 (i + j) (by omega),
        mul_assoc]

end shift

section star

variable [StarRing A] [StarModule ℂ A]
  (hstar : ∀ i, star (u i) = q⁻¹ • (u i - (q - 1) • 1))

omit hq hb hc

include hstar

variable (hq0 : q ≠ 0)

include hq hq0

omit [StarModule ℂ A] in
/-- A product of generators is unitary. -/
theorem star_mul_self {w : A} (hw : w ∈ Submonoid.closure (range u)) : star w * w = 1 := by
  induction hw using Submonoid.closure_induction with
  | mem b hb' =>
    obtain ⟨i, rfl⟩ := hb'
    obtain ⟨U, hU, hU'⟩ := exists_unit hq hq0 i
    rw [hstar, ← hU', ← hU, Units.inv_mul]
  | one => simp
  | mul v w _ _ hv hw =>
    rw [star_mul, mul_assoc, ← mul_assoc (star v), hv, one_mul, hw]

end star

end Sequence

end HeckeAlgebraB
