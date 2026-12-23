import Canon.Lemmas.GarsideBaxter.Artin.Affine.EllipticSubspace
import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.Interval
import Canon.Lemmas.GarsideBaxter.DualArtin.SkewForm

/-!
# The roots that change sign under a Coxeter element

In irreducible affine type a word without repeated letters that misses some index makes every
positive root supported on it negative by some power. A Coxeter element does so to the roots of
nonzero defect, and every shortest factorisation of it has such a root.

* `GarsideBaxter.exists_zpow_not_nonneg_of_notMem`: the proper words.
* `GarsideBaxter.exists_zpow_not_nonneg_of_defect_ne_zero`: the Coxeter element.
* `GarsideBaxter.exists_defect_ne_zero`: a root of nonzero defect in a factorisation.
-/

namespace GarsideBaxter

open Module CoxeterSystem

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {l : List B}

/-- A word without repeated letters fixes only vectors orthogonal to all its letters. -/
theorem cartanForm_single_eq_zero_of_fixed (hl : l.Nodup) {x : B → ℝ}
    (h : M.titsRepresentation (M.toCoxeterSystem.wordProd l) x = x) {s : B} (hs : s ∈ l) :
    cartanForm M (Pi.single s 1) x = 0 := by
  induction l generalizing s with
  | nil => simp at hs
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [wordProd_cons, map_mul, End.mul_apply, M.toCoxeterSystem_simple,
      titsRepresentation_simple, rootReflection_apply] at h
    set y := M.titsRepresentation (M.toCoxeterSystem.wordProd l) x with hy
    have hya : y a = x a := titsRepresentation_wordProd_apply_of_notMem ha x
    have h0 : cartanForm M (Pi.single a 1) y = 0 := by
      have := congrFun h a
      simp [hya] at this
      exact this
    rw [h0, zero_smul, sub_zero] at h
    rcases List.mem_cons.1 hs with rfl | hs
    · rwa [h] at h0
    · exact ih hl h hs

/-- **A word that misses an index makes every positive root supported on it negative by some
power**: it has finite order, and the sum over the orbit is fixed, hence zero. -/
theorem exists_zpow_not_nonneg_of_notMem (hM : M.IsIrreducibleAffine) (hl : l.Nodup) {b : B}
    (hb : b ∉ l) {β : B → ℝ} (hβ : IsRoot M β) (hsupp : IsSupported l β) :
    ∃ k : ℤ, ¬0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ k) β := by
  set c := M.toCoxeterSystem.wordProd l with hc
  set P := M.toCoxeterSystem.parabolicSubgroup {i | i ∈ l}
  have : Finite P := finite_parabolicSubgroup hM fun h => hb (h.ge (Set.mem_univ b))
  have hcP : c ∈ P := by
    refine list_prod_mem fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  obtain ⟨n, hn, hcn⟩ :=
    (isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨c, hcP⟩ : P)))
  replace hcn : c ^ n = 1 := by simpa using congrArg Subtype.val hcn
  by_contra hall
  push Not at hall
  set g : ℕ → B → ℝ := fun k => M.titsRepresentation (c ^ k) β with hg
  set z := ∑ k ∈ Finset.range n, g k with hz
  have hsucc : ∀ k, g (k + 1) = M.titsRepresentation c (g k) := fun k => by
    simp only [hg, pow_succ', map_mul, End.mul_apply]
  have hfix : M.titsRepresentation c z = z := by
    have h1 : g n = g 0 := by simp only [hg, hcn, pow_zero]
    have h2 := (Finset.sum_range_succ' g n).symm.trans (Finset.sum_range_succ g n)
    rw [h1, add_left_inj] at h2
    rw [hz, map_sum]
    simpa only [← hsucc] using h2
  have hgs : ∀ k, ∀ r, r ∉ l → g k r = 0 := fun k r hr => by
    induction k with
    | zero => simpa [hg] using hsupp r hr
    | succ k ih => rw [hsucc, hc, titsRepresentation_wordProd_apply_of_notMem hr, ih]
  have hzs : ∀ r, r ∉ l → z r = 0 := fun r hr => by
    rw [hz, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => hgs k r hr
  have hzz : cartanForm M z z = 0 := by
    nth_rewrite 1 [pi_eq_sum_univ' z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ l
    · rw [cartanForm_single_eq_zero_of_fixed hl hfix hs, mul_zero]
    · rw [hzs s hs, zero_mul]
  refine hβ.ne_zero ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by simpa [hg] using hall (k : ℤ)).1
    (eq_zero_of_cartanForm_self_eq_zero hM hzz (hzs b hb)) 0 (Finset.mem_range.2 hn)
  simpa [hg] using this

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem

/-- **A root of nonzero defect changes sign in its orbit.** -/
theorem exists_zpow_not_nonneg_of_defect_ne_zero {β : B → ℝ} (hβ : IsRoot M β)
    (hd : eulerForm M l (nullVector M) β ≠ 0) :
    ∃ k : ℤ, ¬0 ≤ M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ k) β := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · obtain ⟨m, s, hms⟩ := exists_orbitRoot_eq hM hl hmem hβ.neg (by rw [map_neg]; linarith)
    refine ⟨-m, fun h => (hβ.apply _).not_nonpos h (neg_nonneg.1 ?_)⟩
    rw [← map_neg, ← hms, titsRepresentation_zpow_orbitRoot, neg_add_cancel]
    exact (orbitRoot_nonneg_iff hM hl hmem).2 le_rfl
  · obtain ⟨m, s, hms⟩ := exists_orbitRoot_eq hM hl hmem hβ hd
    refine ⟨-m - 1, ?_⟩
    rw [← hms, titsRepresentation_zpow_orbitRoot, orbitRoot_nonneg_iff hM hl hmem]
    omega

/-- Some root of a factorisation of the Coxeter element has nonzero defect. -/
theorem exists_defect_ne_zero {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a)
    (hprod : rootProd M as = M.toCoxeterSystem.wordProd l) :
    ∃ a ∈ as, eulerForm M l (nullVector M) a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hzero : eulerForm M l (nullVector M) = 0 :=
    LinearMap.ext_on (span_eq_top_of_rootProd_eq hl hmem
      (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) has hprod)
      (fun a (ha : a ∈ as) => by simpa using hcon a ha)
  have hδ : nullVector M = 0 := eulerForm_eq_zero_of_forall hl hmem fun x => by
    have := eulerForm_add_flip M hmem x (nullVector M)
    rw [cartanForm_nullVector_right, hzero] at this
    simpa using this
  obtain ⟨s⟩ := hM.1.nonempty
  simpa [hδ] using nullVector_pos hM s

end GarsideBaxter
