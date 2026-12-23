/-
The tops of the towers of a subcomplex against the bottoms of the towers of the quotient.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Linarith

/-!
# The ends of two towers

Let `A → B → C → A` be an exact triangle of modules over the polynomials, like that of the
homologies of the flavours `-`, `∞` and `+`, with the variable invertible on `B` and nilpotent on
each element of `C`, and with compatible maps `q` on the three modules.  Then what is asked of `A`
after the localisation at the variable, and of `C` in terms of the images of high powers of the
variable, is read in `B`.  If moreover the modules are graded, `q` is exact on `B`, and its values
are at most one other than zero in each degree, all of one parity, then each of the two towers
starts in `C` two degrees above the degree where it ends in `A`.

## Main results

* `HeegaardFloer.InvolutiveCone.exists_pow_smul_eq_zero_iff`,
  `HeegaardFloer.InvolutiveCone.exists_pow_smul_eq_iff`: the localisation of `A`.
* `HeegaardFloer.InvolutiveCone.exists_forall_ge`: the images of the high powers on `C`.
* `HeegaardFloer.InvolutiveCone.isGreatest_iff_isLeast_lower`,
  `HeegaardFloer.InvolutiveCone.isGreatest_iff_isLeast_upper`: the ends of the two towers.
-/

open Filter Polynomial
open scoped Polynomial

namespace HeegaardFloer.InvolutiveCone

/-- A set of degrees of one parity that is closed under lowering by two ends two below the start of
its complement in the degrees of that parity. -/
theorem isGreatest_iff_isLeast {S S' E : ℤ → Prop} (h : ∀ k, S' k ↔ E k ∧ ¬ S k)
    (hS : ∀ k, S k → E k) (hX : ∀ k, S k → S (k - 2)) (hE : ∀ k, E k ↔ E (k - 2))
    (h₂ : ∀ k l, E k → E l → 2 ∣ l - k) {a b d d' : ℚ} (hd : d' - b = d - a + 2) :
    IsGreatest {q : ℚ | ∃ k : ℤ, S k ∧ q = k + a} d ↔
      IsLeast {q : ℚ | ∃ k : ℤ, S' k ∧ q = k + b} d' := by
  have down : ∀ {k l : ℤ}, S l → E k → k ≤ l → S k := fun {k l} hl hk hkl => by
    obtain ⟨n, hn⟩ := h₂ k l hk (hS l hl)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    obtain rfl : k = l - 2 * n := by omega
    clear hk hkl hn
    induction n with
    | zero => simpa using hl
    | succ n ih =>
      exact (by push_cast; ring : l - 2 * (n : ℤ) - 2 = l - 2 * ((n + 1 : ℕ) : ℤ)) ▸ hX _ ih
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hmax⟩
    have hm' : ¬ S (m + 2) := fun hS' => by
      have := hmax ⟨m + 2, hS', rfl⟩
      push_cast at this
      linarith
    refine ⟨⟨m + 2, (h _).2 ⟨(hE _).2 (by simpa using hS m hm), hm'⟩, by push_cast; linarith⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hk, hk'⟩ := (h k).1 hk
    have : m + 2 ≤ k := by
      obtain ⟨n, hn⟩ := h₂ k m hk (hS m hm)
      by_contra hlt
      exact hk' (down hm hk (by omega))
    have : (m : ℚ) + 2 ≤ k := by exact_mod_cast this
    linarith
  · rintro ⟨⟨m, hm, hm'⟩, hmin⟩
    obtain ⟨hm₁, hm₂⟩ := (h m).1 hm
    have hS' : S (m - 2) := by
      by_contra hS'
      have := hmin ⟨m - 2, (h _).2 ⟨(hE m).1 hm₁, hS'⟩, rfl⟩
      push_cast at this
      linarith
    refine ⟨⟨m - 2, hS', by push_cast; linarith⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have : k ≤ m - 2 := by
      obtain ⟨n, hn⟩ := h₂ k m (hS k hk) hm₁
      by_contra hlt
      exact hm₂ (down hk hm₁ (by omega))
    have : (k : ℚ) ≤ m - 2 := by exact_mod_cast this
    linarith

section Localization

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R[X] A] [AddCommGroup B]
  [Module R[X] B] [AddCommGroup C] [Module R[X] C] {i : A →ₗ[R[X]] B} {p : B →ₗ[R[X]] C}
  {k : C →ₗ[R[X]] A} {q : A →ₗ[R[X]] A} {q' : B →ₗ[R[X]] B} {q'' : C →ₗ[R[X]] C}
  (h₁ : Function.Exact i p) (h₂ : Function.Exact p k) (h₃ : Function.Exact k i)
  (hB : Function.Bijective fun b : B => (X : R[X]) • b)
  (hC : ∀ v : C, ∃ n : ℕ, (X ^ n : R[X]) • v = 0)

include hB in
/-- The powers of the variable are invertible where the variable is. -/
theorem bijective_pow_smul (n : ℕ) : Function.Bijective fun b : B => (X ^ n : R[X]) • b := by
  induction n with
  | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
  | succ n ih => simp only [pow_succ, mul_smul]; exact ih.comp hB

include h₃ hB hC in
/-- An element is killed by a power of the variable exactly when its image in `B` is zero. -/
theorem exists_pow_smul_eq_zero_iff (a : A) : (∃ n : ℕ, (X ^ n : R[X]) • a = 0) ↔ i a = 0 := by
  refine ⟨fun ⟨n, hn⟩ => (bijective_pow_smul hB n).1 ?_, fun h => ?_⟩
  · simp only [← map_smul, hn, map_zero, smul_zero]
  · obtain ⟨v, rfl⟩ := (h₃ a).1 h
    obtain ⟨n, hn⟩ := hC v
    exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

include h₁ h₃ hB hC in
/-- A power of the variable times an element is a value of `q` exactly when its image in `B` is
one. -/
theorem exists_pow_smul_eq_iff (hi : ∀ a, i (q a) = q' (i a)) (a : A) :
    (∃ (n : ℕ) (w : A), (X ^ n : R[X]) • a = q w) ↔ ∃ b, q' b = i a := by
  constructor
  · rintro ⟨n, w, h⟩
    obtain ⟨b, hb⟩ := (bijective_pow_smul hB n).2 (i w)
    refine ⟨b, (bijective_pow_smul hB n).1 ?_⟩
    simp only [← map_smul, h, hi, ← hb]
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := hC (p b)
    obtain ⟨w, hw⟩ := (h₁ ((X ^ n : R[X]) • b)).1 (by rw [map_smul, hn])
    obtain ⟨m, hm⟩ := (exists_pow_smul_eq_zero_iff h₃ hB hC ((X ^ n : R[X]) • a - q w)).2
      (by rw [map_sub, hi, hw, map_smul, map_smul, hb, sub_self])
    refine ⟨m + n, (X ^ m : R[X]) • w, ?_⟩
    rw [smul_sub, sub_eq_zero] at hm
    rw [pow_add, mul_smul, hm, map_smul]

include h₂ hB hC in
/-- **The images of the high powers of the variable** on `C`, and on the values of `q`, are the
images of `B` and of the values of `q` there. -/
theorem exists_forall_ge [IsNoetherian R[X] A] (hp : ∀ b, p (q' b) = q'' (p b)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v, ((∃ w, v = (X ^ n : R[X]) • w) ↔ ∃ b, p b = v) ∧
      ((∃ w, v = (X ^ n : R[X]) • q'' w) ↔ ∃ b, p (q' b) = v) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (LinearMap.eventually_iSup_ker_pow_eq (algebraMap R[X] (Module.End R[X] A) X))
  have key : ∀ n ≥ N, ∀ w, ∃ b, p b = (X ^ n : R[X]) • w := fun n hn w => by
    refine (h₂ _).1 ?_
    obtain ⟨m, hm⟩ := hC w
    have h : k w ∈ LinearMap.ker ((algebraMap R[X] (Module.End R[X] A) X) ^ n) := by
      rw [← hN n hn]
      refine Submodule.mem_iSup_of_mem m ?_
      rw [LinearMap.mem_ker, ← map_pow, Module.algebraMap_end_apply, ← map_smul, hm, map_zero]
    rw [LinearMap.mem_ker, ← map_pow, Module.algebraMap_end_apply] at h
    rw [map_smul, h]
  refine ⟨N, fun n hn v => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    exact key n hn w
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := (bijective_pow_smul hB n).2 b
    exact ⟨p b, map_smul p _ b⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨b, hb⟩ := key n hn w
    exact ⟨b, by rw [hp, hb, map_smul]⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := (bijective_pow_smul hB n).2 b
    exact ⟨p b, by simp only [map_smul, hp]⟩

end Localization

section Graded

/-- A homogeneous element in the image of a homogeneous map is the image of a homogeneous
element. -/
theorem exists_mem_map_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B] {𝒜 : ℤ → AddSubgroup A}
    {ℬ : ℤ → AddSubgroup B} (hA : DirectSum.IsInternal 𝒜) (hB : DirectSum.IsInternal ℬ) {s : ℤ}
    (f : A →+ B) (hf : ∀ k, ∀ a ∈ 𝒜 k, f a ∈ ℬ (k + s)) {k : ℤ} {a : A} (h : f a ∈ ℬ (k + s)) :
    ∃ a' ∈ 𝒜 k, f a' = f a := by
  classical
  let _ := hA.chooseDecomposition
  let _ := hB.chooseDecomposition
  refine ⟨DirectSum.decompose 𝒜 a k, SetLike.coe_mem _, ?_⟩
  rw [← DirectSum.decompose_of_mem_same ℬ h]
  clear h
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j m =>
    by_cases hj : j = k
    · subst hj
      rw [DirectSum.decompose_of_mem_same 𝒜 m.2, DirectSum.decompose_of_mem_same ℬ (hf _ _ m.2)]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 hj, map_zero,
        DirectSum.decompose_of_mem_ne ℬ (hf _ _ m.2) fun h => hj (add_right_cancel h)]
  | add m m' hm hm' => simp [DirectSum.decompose_add, map_add, hm, hm']

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R[X] A] [AddCommGroup B]
  [Module R[X] B] [AddCommGroup C] [Module R[X] C] {i : A →ₗ[R[X]] B} {p : B →ₗ[R[X]] C}
  {q : B →ₗ[R[X]] B} (h₁ : Function.Exact i p) (hq : Function.Exact q q)
  {𝒜 : ℤ → AddSubgroup A} {ℬ : ℤ → AddSubgroup B} {𝒞 : ℤ → AddSubgroup C}
  (hA : DirectSum.IsInternal 𝒜) (hB : DirectSum.IsInternal ℬ) (hC : DirectSum.IsInternal 𝒞)
  (hiA : ∀ k, ∀ a ∈ 𝒜 k, i a ∈ ℬ k) (hpB : ∀ k, ∀ b ∈ ℬ k, p b ∈ 𝒞 k)
  (hqB : ∀ k, ∀ b ∈ ℬ k, q b ∈ ℬ (k - 1))
  (hone : ∀ k, ∀ b ∈ ℬ k, ∀ b' ∈ ℬ k, q b ≠ 0 → q b' ≠ 0 → q b = q b')

include h₁ hq hA hB hC hiA hpB hqB hone in
/-- **The first tower**: `C` has a class from `B`, but from no value of `q`, in the degrees in which
`B` has a class not killed by `q` and `A` has none. -/
theorem exists_lower_iff (k : ℤ) :
    (∃ v ∈ 𝒞 k, (∃ b, p b = v) ∧ ¬ ∃ b, p (q b) = v) ↔
      (∃ b ∈ ℬ k, q b ≠ 0) ∧ ¬ ∃ a ∈ 𝒜 k, ¬ ∃ b, q b = i a := by
  constructor
  · rintro ⟨_, hv, ⟨b, rfl⟩, hn⟩
    obtain ⟨b', hb', e⟩ := exists_mem_map_eq hB hC (s := 0) p.toAddMonoidHom (by simpa using hpB)
      (a := b) (by simpa using hv)
    simp only [LinearMap.toAddMonoidHom_coe] at e
    rw [← e] at hn
    have h0 : q b' ≠ 0 := fun h => hn (by
      obtain ⟨b, rfl⟩ := (hq b').1 h
      exact ⟨b, rfl⟩)
    refine ⟨⟨b', hb', h0⟩, fun ⟨a, ha, hna⟩ => hn ?_⟩
    have h1 : q (b' - i a) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hone k _ hb' _ (hiA k a ha) h0 fun h => hna ((hq _).1 h)
    obtain ⟨c, hc⟩ := (hq _).1 h1
    exact ⟨c, by rw [hc, map_sub, h₁.apply_apply_eq_zero, sub_zero]⟩
  · rintro ⟨⟨b, hb, h0⟩, hn⟩
    refine ⟨p b, hpB k b hb, ⟨b, rfl⟩, fun ⟨b', hb'⟩ => hn ?_⟩
    obtain ⟨a, ha⟩ := (h₁ (b - q b')).1 (by rw [map_sub, hb', sub_self])
    have h1 : q (i a) = q b := by rw [ha, map_sub, hq.apply_apply_eq_zero, sub_zero]
    obtain ⟨a', ha', e⟩ := exists_mem_map_eq hA hB (s := -1) (q ∘ₗ i).toAddMonoidHom
      (fun j a ha => hqB j _ (hiA j a ha)) (k := k) (a := a) (by
        simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, h1]
        exact hqB k b hb)
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply] at e
    exact ⟨a', ha', fun ⟨c, hc⟩ => h0 (by rw [← h1, ← e, ← hc, hq.apply_apply_eq_zero])⟩

include h₁ hA hB hC hiA hpB hqB hone in
/-- **The second tower**: `C` has a class other than zero from a value of `q` in the degrees in
which `B` has a value of `q` other than zero and `A` has none. -/
theorem exists_upper_iff (k : ℤ) :
    (∃ v ∈ 𝒞 k, v ≠ 0 ∧ ∃ b, p (q b) = v) ↔
      (∃ b ∈ ℬ (k + 1), q b ≠ 0) ∧ ¬ ∃ a ∈ 𝒜 k, i a ≠ 0 ∧ ∃ b, q b = i a := by
  have hqB' : ∀ b ∈ ℬ (k + 1), q b ∈ ℬ k := fun b hb => by simpa using hqB (k + 1) b hb
  constructor
  · rintro ⟨_, hv, h0, b, rfl⟩
    obtain ⟨b', hb', e⟩ := exists_mem_map_eq hB hC (s := -1) (p ∘ₗ q).toAddMonoidHom
      (fun j b hb => hpB _ _ (hqB j b hb)) (k := k + 1) (a := b) (by simpa using hv)
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply] at e
    rw [← e] at h0
    have h1 : q b' ≠ 0 := fun h => h0 (by rw [h, map_zero])
    refine ⟨⟨b', hb', h1⟩, fun ⟨a, ha, hia, c, hc⟩ => h0 ?_⟩
    obtain ⟨c', hc', e'⟩ := exists_mem_map_eq hB hB (s := -1) q.toAddMonoidHom hqB (k := k + 1)
      (a := c) (by simpa [hc] using hiA k a ha)
    simp only [LinearMap.toAddMonoidHom_coe] at e'
    rw [hone (k + 1) _ hb' _ hc' h1 (by rwa [e', hc]), e', hc, h₁.apply_apply_eq_zero]
  · rintro ⟨⟨b, hb, h0⟩, hn⟩
    refine ⟨p (q b), hpB k _ (hqB' b hb), fun h => hn ?_, b, rfl⟩
    obtain ⟨a, ha⟩ := (h₁ _).1 h
    obtain ⟨a', ha', e⟩ := exists_mem_map_eq hA hB (s := 0) i.toAddMonoidHom (by simpa using hiA)
      (k := k) (a := a) (by simpa [ha] using hqB' b hb)
    simp only [LinearMap.toAddMonoidHom_coe] at e
    exact ⟨a', ha', by rwa [e, ha], b, by rw [e, ha]⟩

variable (hX : Function.Bijective fun b : B => (X : R[X]) • b)
  (hXA : ∀ k, ∀ a ∈ 𝒜 k, (X : R[X]) • a ∈ 𝒜 (k - 2))
  (hXB : ∀ k, ∀ b ∈ ℬ k, (X : R[X]) • b ∈ ℬ (k - 2))
  (h₂ : ∀ k l, ∀ b ∈ ℬ k, ∀ b' ∈ ℬ l, q b ≠ 0 → q b' ≠ 0 → 2 ∣ l - k)

include hB hX hXB in
/-- The degrees in which `B` has a class not killed by `q` are closed under shifts by two. -/
theorem exists_map_ne_zero_iff (k : ℤ) :
    (∃ b ∈ ℬ k, q b ≠ 0) ↔ ∃ b ∈ ℬ (k - 2), q b ≠ 0 := by
  constructor
  · rintro ⟨b, hb, h0⟩
    refine ⟨(X : R[X]) • b, hXB k b hb, fun h => h0 (hX.1 ?_)⟩
    simp only [← map_smul, h, smul_zero]
  · rintro ⟨b, hb, h0⟩
    obtain ⟨b, rfl⟩ := hX.2 b
    obtain ⟨b', hb', e⟩ := exists_mem_map_eq hB hB (s := -2)
      (DistribSMul.toAddMonoidHom B (X : R[X])) hXB (k := k) (a := b) hb
    refine ⟨b', hb', fun h => h0 ?_⟩
    change q ((X : R[X]) • b) = 0
    rw [← show (X : R[X]) • b' = (X : R[X]) • b from e, map_smul, h, smul_zero]

include h₁ hq hA hB hC hiA hpB hqB hone hX hXA hXB h₂ in
/-- **The ends of the first tower**: it starts in `C` two above the degree where it ends in `A`. -/
theorem isGreatest_iff_isLeast_lower {a b d d' : ℚ} (hd : d' - b = d - a + 2) :
    IsGreatest {x : ℚ | ∃ (k : ℤ) (v : A), v ∈ 𝒜 k ∧ (¬ ∃ e, q e = i v) ∧ x = k + a} d ↔
      IsLeast {x : ℚ | ∃ (k : ℤ) (v : C), v ∈ 𝒞 k ∧
        ((∃ e, p e = v) ∧ ¬ ∃ e, p (q e) = v) ∧ x = k + b} d' := by
  have h := isGreatest_iff_isLeast (S := fun k => ∃ v ∈ 𝒜 k, ¬ ∃ e, q e = i v)
    (exists_lower_iff h₁ hq hA hB hC hiA hpB hqB hone)
    (fun k ⟨v, hv, hn⟩ => ⟨i v, hiA k v hv, fun h => hn ((hq _).1 h)⟩)
    (fun k ⟨v, hv, hn⟩ => ⟨(X : R[X]) • v, hXA k v hv, fun h => hn ((hq _).1 (hX.1 ?_))⟩)
    (exists_map_ne_zero_iff hB hX hXB)
    (fun k l ⟨b, hb, h⟩ ⟨b', hb', h'⟩ => h₂ k l b hb b' hb' h h') hd
  · simpa only [← exists_and_right, and_assoc] using h
  · simp only [← map_smul, smul_zero]
    exact (hq _).2 h

include h₁ hA hB hC hiA hpB hqB hone hX hXA hXB h₂ in
/-- **The ends of the second tower**: it starts in `C` two above the degree where it ends in `A`. -/
theorem isGreatest_iff_isLeast_upper {a b d d' : ℚ} (hd : d' - b = d - a + 2) :
    IsGreatest {x : ℚ | ∃ (k : ℤ) (v : A), v ∈ 𝒜 k ∧ i v ≠ 0 ∧ (∃ e, q e = i v) ∧ x = k + a} d ↔
      IsLeast {x : ℚ | ∃ (k : ℤ) (v : C), v ∈ 𝒞 k ∧ v ≠ 0 ∧ (∃ e, p (q e) = v) ∧ x = k + b} d' := by
  have h := isGreatest_iff_isLeast (S := fun k => ∃ v ∈ 𝒜 k, i v ≠ 0 ∧ ∃ e, q e = i v)
    (exists_upper_iff h₁ hA hB hC hiA hpB hqB hone) (fun k ⟨v, hv, h0, e, he⟩ => ?_)
    (fun k ⟨v, hv, h0, e, he⟩ => ⟨(X : R[X]) • v, hXA k v hv, fun h => h0 (hX.1 ?_),
      (X : R[X]) • e, by rw [map_smul, map_smul, he]⟩)
    (fun k => (exists_map_ne_zero_iff hB hX hXB (k + 1)).trans (by rw [add_sub_right_comm]))
    (fun k l ⟨b, hb, h⟩ ⟨b', hb', h'⟩ => by simpa using h₂ (k + 1) (l + 1) b hb b' hb' h h') hd
  · simpa only [← exists_and_right, and_assoc] using h
  · obtain ⟨e', he', h⟩ := exists_mem_map_eq hB hB (s := -1) q.toAddMonoidHom hqB (k := k + 1)
      (a := e) (by simpa [he] using hiA k v hv)
    exact ⟨e', he', by rwa [show q e' = q e from h, he]⟩
  · simp only [← map_smul, h, smul_zero]

end Graded

end HeegaardFloer.InvolutiveCone
