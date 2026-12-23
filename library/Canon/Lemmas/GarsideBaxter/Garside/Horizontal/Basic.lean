import Canon.Lemmas.GarsideBaxter.Artin.Affine.HorizontalOrder
import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit

/-!
# Horizontal roots of an affine Coxeter element

The form `x ↦ E δ x` of an ordering of an irreducible affine matrix is invariant under the
Coxeter element `c`. A root on which it is positive is made negative by some power of `c⁻¹`, one
on which it is negative by some power of `c`, and the positive roots on which it vanishes, the
horizontal ones, are permuted periodically by `c`.

* `GarsideBaxter.nullForm`, `GarsideBaxter.IsHorizontalRoot`, `GarsideBaxter.IsPeriodicPos`.
* `GarsideBaxter.IsHorizontalRoot.apply_coxeter_pow`: `c` permutes the horizontal roots.
* `GarsideBaxter.exists_transvection`: a power of `c` is a transvection along `δ`.
* `GarsideBaxter.nullForm_eq_zero_of_compatible`: compatible roots of a positive periodic vector
  are horizontal.
-/

namespace GarsideBaxter

open Module

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (l : List B)

/-- The form `x ↦ E δ x` of an irreducible affine matrix. -/
noncomputable abbrev nullForm : (B → ℝ) →ₗ[ℝ] ℝ :=
  eulerForm M l (nullVector M)

/-- A horizontal root: a positive root on which the null form vanishes. -/
def IsHorizontalRoot (α : B → ℝ) : Prop :=
  IsRoot M α ∧ 0 ≤ α ∧ nullForm M l α = 0

/-- A vector all whose translates by powers of the Coxeter element are nonnegative and on which
the null form vanishes. -/
def IsPeriodicPos (y : B → ℝ) : Prop :=
  nullForm M l y = 0 ∧
    ∀ n : ℤ, 0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) y

variable {M l} {α y : B → ℝ} (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- The powers of the Coxeter element permute the horizontal roots. -/
theorem IsHorizontalRoot.apply_coxeter_pow (h : IsHorizontalRoot M l α) (n : ℤ) :
    IsHorizontalRoot M l (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) α) :=
  ⟨h.1.apply _, nonneg_coxeter_zpow_apply hM hl hmem h.1 h.2.1 h.2.2 n,
    (defect_coxeter_zpow hl hmem n α).trans h.2.2⟩

include hM hl hmem in
/-- A horizontal root is positive periodic. -/
theorem IsHorizontalRoot.isPeriodicPos (h : IsHorizontalRoot M l α) : IsPeriodicPos M l α :=
  ⟨h.2.2, fun n => (h.apply_coxeter_pow hM hl hmem n).2.1⟩

omit hM hl hmem in
/-- A root on which the null form vanishes is horizontal or opposite to a horizontal root. -/
theorem IsRoot.isHorizontalRoot_or_neg (h : IsRoot M α) (hd : nullForm M l α = 0) :
    IsHorizontalRoot M l α ∨ IsHorizontalRoot M l (-α) :=
  h.nonneg_or_nonpos.imp (fun hp => ⟨h, hp, hd⟩)
    fun hn => ⟨h.neg, neg_nonneg.2 hn, by rw [map_neg, hd, neg_zero]⟩

/-- Positive periodic vectors are closed under nonnegative combinations. -/
theorem IsPeriodicPos.sum {ι : Type*} {S : Finset ι} {f : ι → ℝ}
    {v : ι → B → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) (hv : ∀ i ∈ S, IsPeriodicPos M l (v i)) :
    IsPeriodicPos M l (∑ i ∈ S, f i • v i) := by
  refine ⟨?_, fun n => ?_⟩
  · simpa using Finset.sum_eq_zero fun i hi => by rw [(hv i hi).1, mul_zero]
  · simpa using Finset.sum_nonneg fun i hi => smul_nonneg (hf i hi) ((hv i hi).2 n)

include hl hmem in
/-- The translates of a positive periodic vector are positive periodic. -/
theorem IsPeriodicPos.apply_coxeter_pow (h : IsPeriodicPos M l y) (m : ℤ) :
    IsPeriodicPos M l (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ m) y) :=
  ⟨(defect_coxeter_zpow hl hmem m y).trans h.1, fun n => by
    rw [← End.mul_apply, ← map_mul, ← zpow_add]; exact h.2 _⟩

include hM hl hmem in
/-- Some power of the Coxeter element is a transvection along `δ` by a positive multiple of the
null form. -/
theorem exists_transvection : ∃ (p : ℕ) (κ : ℝ), 0 < p ∧ 0 < κ ∧ ∀ (n : ℤ) (x : B → ℝ),
    M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ ((p : ℤ) * n)) x =
      x + ((n : ℝ) * (κ * nullForm M l x)) • nullVector M := by
  set c := M.toCoxeterSystem.wordProd l
  obtain ⟨p, hp, hmv⟩ := exists_pow_sub_mem hM c
  obtain ⟨s⟩ := hM.1.nonempty
  have hδs := nullVector_pos hM s
  choose k hk using fun x => Submodule.mem_span_singleton.1 (hmv x)
  have hk' : ∀ x, M.titsRepresentation (c ^ p) x = x + k x • nullVector M := fun x =>
    eq_add_of_sub_eq' (hk x).symm
  have hδδ := eulerForm_nullVector_self (M := M) (l := l) hmem
  have hright : ∀ x, eulerForm M l x (nullVector M) = -nullForm M l x :=
    eulerForm_nullVector_right hmem
  have hcross : ∀ x y, k x * nullForm M l y = k y * nullForm M l x := fun x y => by
    have h := eulerForm_coxeter_zpow (M := M) hl hmem (p : ℤ) x y
    rw [zpow_natCast, hk', hk'] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [hδδ, hright x] at h
    linarith
  -- the sign is read off from the sum of a projective root over a period
  set β := projectiveRoot M l s
  set S : B → ℝ := ∑ n ∈ Finset.range p, M.titsRepresentation (c ^ n) β with hS
  have hcS : M.titsRepresentation c S - S = k β • nullVector M := by
    have hterm : ∀ n : ℕ, M.titsRepresentation c (M.titsRepresentation (c ^ n) β) =
        M.titsRepresentation (c ^ (n + 1)) β := fun n => by
      rw [pow_succ', map_mul, End.mul_apply]
    rw [hS, map_sum, Finset.sum_congr rfl fun n _ => hterm n, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub fun n => M.titsRepresentation (c ^ n) β, hk' β]
    simp
  have hdS : nullForm M l S = p * nullVector M s := by
    rw [hS, map_sum, Finset.sum_congr rfl fun n _ => show
      nullForm M l (M.titsRepresentation (c ^ n) β) = nullVector M s by
        rw [← zpow_natCast, defect_coxeter_zpow hl hmem, eulerForm_projectiveRoot M hl hmem]]
    simp
  have hd0 : 0 < (p : ℝ) * nullVector M s := mul_pos (Nat.cast_pos.2 hp) hδs
  have hE := eulerForm_coxeter_sub M hl hmem S S
  rw [hcS, map_smul, hright, hdS, smul_eq_mul] at hE
  have hkβ : 0 < k β := by
    by_contra hneg
    obtain ⟨t, ht⟩ := (cartanForm_self_eq_zero_iff hM (x := S)).1 (by
      nlinarith [cartanForm_self_nonneg hM S])
    have : nullForm M l S = 0 := by
      rw [ht, map_smul, nullForm, hδδ, smul_zero]
    linarith
  have hform : ∀ x, k x = k β / nullVector M s * nullForm M l x := fun x => by
    have := hcross x β
    rw [eulerForm_projectiveRoot M hl hmem] at this
    field_simp
    linarith
  refine ⟨p, k β / nullVector M s, hp, div_pos hkβ hδs, fun n x => ?_⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, zpow_add, zpow_natCast c p, map_mul, End.mul_apply, hk', map_add,
      map_smul, titsRepresentation_nullVector, ih, hform x]
    push_cast
    module
  | pred n ih =>
    have hback : M.titsRepresentation (c ^ p)⁻¹ x = x - k x • nullVector M := by
      conv_lhs => rw [eq_sub_of_add_eq (hk' x).symm]
      rw [map_sub, map_smul, titsRepresentation_nullVector, Representation.inv_self_apply]
    rw [mul_sub, mul_one, zpow_sub, zpow_natCast c p, map_mul, End.mul_apply, hback, map_sub,
      map_smul, titsRepresentation_nullVector, ih, hform x]
    push_cast
    module

include hM hl hmem in
/-- A translate of a root with positive null form by a negative power of the Coxeter element is
negative. -/
theorem exists_pow_apply_nonpos (h : IsRoot M α) :
    (0 < nullForm M l α → ∃ n : ℕ,
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (-(n : ℤ))) α ≤ 0) ∧
    (nullForm M l α < 0 → ∃ n : ℕ,
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (n : ℤ)) α ≤ 0) := by
  obtain ⟨p, κ, -, hκ, ht⟩ := exists_transvection hM hl hmem
  obtain ⟨s⟩ := hM.1.nonempty
  have key : ∀ m : ℤ, (m : ℝ) * (κ * nullForm M l α) * nullVector M s < -α s →
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ ((p : ℤ) * m)) α ≤ 0 := fun m hm => by
    refine (h.apply _).nonneg_or_nonpos.resolve_left fun hpos => ?_
    have := hpos s
    simp [ht] at this
    linarith
  constructor <;> intro hd
  · obtain ⟨n, hn⟩ := exists_nat_gt (α s / (κ * nullForm M l α * nullVector M s))
    rw [div_lt_iff₀ (mul_pos (mul_pos hκ hd) (nullVector_pos hM s))] at hn
    exact ⟨p * n, by simpa using key (-n) (by push_cast; linarith)⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (α s / (κ * -nullForm M l α * nullVector M s))
    rw [div_lt_iff₀ (mul_pos (mul_pos hκ (neg_pos.2 hd)) (nullVector_pos hM s))] at hn
    exact ⟨p * n, by simpa using key n (by push_cast; linarith)⟩

include hl hmem in
/-- The Euler form of a projective root against a positive periodic vector is not positive. -/
theorem IsPeriodicPos.eulerForm_projectiveRoot_le (hy : IsPeriodicPos M l y) (s : B) :
    eulerForm M l (projectiveRoot M l s) y ≤ 0 := by
  have h := eulerForm_coxeter_right M hl hmem (projectiveRoot M l s)
    (M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ y)
  rw [Representation.self_inv_apply, eulerForm_projectiveRoot M hl hmem] at h
  have h2 : 0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l)⁻¹ y s := by
    simpa using hy.2 (-1) s
  linarith

include hM hl hmem in
/-- A positive root of positive null form pairs nonpositively on the left with positive periodic
vectors. -/
theorem IsPeriodicPos.eulerForm_le_of_pos (hy : IsPeriodicPos M l y) (h : IsRoot M α) (hp : 0 ≤ α)
    (hd : 0 < nullForm M l α) : eulerForm M l α y ≤ 0 := by
  obtain ⟨n, hn⟩ := (exists_pow_apply_nonpos hM hl hmem h).1 hd
  induction n generalizing α y with
  | zero => exact absurd (by simpa using hn) (h.not_nonpos hp)
  | succ n ih =>
    rcases (h.apply (M.toCoxeterSystem.wordProd l)⁻¹).nonneg_or_nonpos with h1 | h1
    · rw [← zpow_neg_one] at h1
      rw [← eulerForm_coxeter_zpow hl hmem (-1)]
      refine ih (hy.apply_coxeter_pow hl hmem _) (h.apply _) h1
        (by rwa [defect_coxeter_zpow hl hmem]) ?_
      rwa [← End.mul_apply, ← map_mul, ← zpow_add,
        show -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
    · obtain ⟨s, rfl⟩ := exists_eq_projectiveRoot M hl h hp h1
      exact hy.eulerForm_projectiveRoot_le hl hmem s

include hM hl hmem in
/-- A positive root of negative null form pairs nonpositively on the right with positive periodic
vectors. -/
theorem IsPeriodicPos.eulerForm_le_of_neg (hy : IsPeriodicPos M l y) (h : IsRoot M α) (hp : 0 ≤ α)
    (hd : nullForm M l α < 0) : eulerForm M l y α ≤ 0 := by
  obtain ⟨n, hn⟩ := (exists_pow_apply_nonpos hM hl hmem h).2 hd
  induction n generalizing α y with
  | zero => exact absurd (by simpa using hn) (h.not_nonpos hp)
  | succ n ih =>
    rw [← eulerForm_coxeter_zpow hl hmem 1]
    rcases (h.apply (M.toCoxeterSystem.wordProd l ^ (1 : ℤ))).nonneg_or_nonpos with h1 | h1
    · refine ih (hy.apply_coxeter_pow hl hmem _) (h.apply _) h1
        (by rwa [defect_coxeter_zpow hl hmem]) ?_
      rwa [← End.mul_apply, ← map_mul, ← zpow_add,
        show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    · obtain ⟨s, hs⟩ := exists_eq_projectiveRoot M hl (h.apply _).neg (neg_nonneg.2 h1) (by
        rw [map_neg, zpow_one, Representation.inv_self_apply]; exact neg_nonpos.2 hp)
      rw [← neg_neg (M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ (1 : ℤ)) α), hs, map_neg,
        eulerForm_projectiveRoot M hl hmem]
      exact neg_nonpos.2 (hy.2 1 s)

include hM hl hmem in
/-- The roots of a compatible combination that is positive periodic are horizontal. -/
theorem nullForm_eq_zero_of_compatible {S : Finset (B → ℝ)} {f : (B → ℝ) → ℝ}
    (hroot : ∀ b ∈ S, IsRoot M b ∧ 0 ≤ b) (hcompat : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ eulerForm M l a b)
    (hpos : ∀ b ∈ S, 0 < f b) (hy : IsPeriodicPos M l (∑ b ∈ S, f b • b)) (ha : α ∈ S) :
    nullForm M l α = 0 := by
  have hone := (hroot α ha).1.eulerForm_self M hmem (l := l)
  rcases lt_trichotomy (nullForm M l α) 0 with hd | hd | hd
  · have h := hy.eulerForm_le_of_neg hM hl hmem (hroot α ha).1 (hroot α ha).2 hd
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    have := Finset.single_le_sum (f := fun b => f b * eulerForm M l b α)
      (fun b hb => mul_nonneg (hpos b hb).le (hcompat b hb α ha)) ha
    simp only [hone, mul_one] at this
    linarith [hpos α ha]
  · exact hd
  · have h := hy.eulerForm_le_of_pos hM hl hmem (hroot α ha).1 (hroot α ha).2 hd
    simp only [map_sum, map_smul, smul_eq_mul] at h
    have := Finset.single_le_sum (f := fun b => f b * eulerForm M l α b)
      (fun b hb => mul_nonneg (hpos b hb).le (hcompat α ha b hb)) ha
    simp only [hone, mul_one] at this
    linarith [hpos α ha]

end GarsideBaxter
