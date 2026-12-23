import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Basic
import Canon.Lemmas.GarsideBaxter.NonCrossing.Meet

/-!
# Decompositions of horizontal vectors

A nonnegative vector with a zero coordinate lies in a finite subsystem, so it is a positive
combination of compatible positive roots. When it is positive periodic these roots are horizontal.
A positive periodic vector is a multiple of `δ` plus a vector that has a zero coordinate in some
rotation.

* `GarsideBaxter.exists_compatible_decomposition`: the compatible combination.
* `GarsideBaxter.IsPeriodicPos.exists_eq_smul_add`: splitting off the multiple of `δ`.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  {x y : B → ℝ} (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- A nonnegative vector with a zero coordinate is a positive combination of compatible positive
roots with that coordinate zero. -/
theorem exists_compatible_decomposition {s : B} (hx : 0 ≤ x) (hxs : x s = 0) :
    ∃ (S : Finset (B → ℝ)) (f : (B → ℝ) → ℝ), (∀ b ∈ S, IsRoot M b ∧ 0 ≤ b ∧ b s = 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, 0 ≤ eulerForm M l a b) ∧ (∀ b ∈ S, 0 < f b) ∧
      ∑ b ∈ S, f b • b = x := by
  classical
  set T : Set B := {s}ᶜ
  have : Finite (M.restrict T).Group :=
    finite_restrict_group hM ((Set.ne_univ_iff_exists_notMem _).2 ⟨s, by simp [T]⟩)
  set l' := restrictList T l
  have hl' : l'.Nodup := nodup_restrictList T hl
  have hmem' : ∀ a, a ∈ l' := fun a => (mem_restrictList T).2 (hmem a)
  obtain ⟨L, -, -, ⟨f, hd⟩, -⟩ := (NonCrossing.isPositiveSystem_roots
    (M := M.restrict T)).hasUniqueDecomposition (x := fun t : T => x t) hl'
      (fun k hk => absurd (hmem' k) hk) fun t => hx t
  have hinj := extendRoot_injective T
  refine ⟨L.toFinset.image (extendRoot T), fun b => f fun t : T => b t, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    intro b hb
    refine ⟨(isRoot_extendRoot_iff M T).2 (hd.mem b hb).1, fun r => ?_,
      extendRoot_of_notMem T b (by simp [T])⟩
    by_cases hr : r ∈ T
    · exact le_of_le_of_eq ((hd.mem b hb).2 ⟨r, hr⟩) (extendRoot_coe T b ⟨r, hr⟩).symm
    · exact (extendRoot_of_notMem T b hr).ge
  · simp only [Finset.forall_mem_image]
    intro a ha b hb
    rw [eulerForm_extendRoot M T hmem]
    exact (hd.compatible a ha b hb).trans_eq (NonCrossing.wordForm_eq hl' hmem' a b)
  · simp only [Finset.forall_mem_image, extendRoot_coe]
    exact hd.pos
  · rw [Finset.sum_image fun a _ b _ h => hinj h]
    simp only [extendRoot_coe, ← map_smul, ← map_sum, hd.sum_eq]
    exact extendRoot_restrict T fun b hb => by rw [show b = s by simpa [T] using hb, hxs]

include hM hl hmem in
/-- A positive periodic vector is a nonnegative multiple of `δ` plus a positive combination of
horizontal roots with a common zero coordinate in some rotation; the multiple is read off there. -/
theorem IsPeriodicPos.exists_eq_smul_add (hy : IsPeriodicPos M l y) :
    ∃ (m : ℝ) (n : ℤ) (s : B) (S : Finset (B → ℝ)) (f : (B → ℝ) → ℝ), 0 ≤ m ∧
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) y s = m * nullVector M s ∧
      (∀ g ∈ S, IsHorizontalRoot M l g ∧ 0 < f g ∧
        M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ n) g s = 0) ∧
      y = m • nullVector M + ∑ g ∈ S, f g • g := by
  classical
  set c := M.toCoxeterSystem.wordProd l
  obtain ⟨p, κ, hp, -, ht⟩ := exists_transvection hM hl hmem
  have hmod : ∀ n : ℤ, M.titsRepresentation (c ^ n) y =
      M.titsRepresentation (c ^ ((n % (p : ℤ)).toNat : ℤ)) y := fun n => by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
    conv_lhs => rw [← Int.emod_add_mul_ediv n p, zpow_add, map_mul, Module.End.mul_apply, ht, hy.1]
    simp
  obtain ⟨s₀⟩ := hM.1.nonempty
  obtain ⟨⟨k, s⟩, -, hmin⟩ := Finset.exists_min_image (Finset.range p ×ˢ Finset.univ)
    (fun q : ℕ × B => M.titsRepresentation (c ^ (q.1 : ℤ)) y q.2 / nullVector M q.2)
    ⟨(0, s₀), by simp [hp]⟩
  set m := M.titsRepresentation (c ^ (k : ℤ)) y s / nullVector M s
  have hm : M.titsRepresentation (c ^ (k : ℤ)) y s = m * nullVector M s :=
    (div_mul_cancel₀ _ (nullVector_pos hM s).ne').symm
  set z := y - m • nullVector M
  have hcz : ∀ n : ℤ, M.titsRepresentation (c ^ n) z =
      M.titsRepresentation (c ^ n) y - m • nullVector M := fun n => by
    rw [map_sub, map_smul, titsRepresentation_nullVector]
  have hz : IsPeriodicPos M l z := by
    refine ⟨?_, fun n r => ?_⟩
    · rw [map_sub, map_smul, hy.1, show nullForm M l (nullVector M) = 0 from
        eulerForm_nullVector_self hmem, smul_zero, sub_zero]
    · rw [hcz, hmod]
      have := hmin ((n % (p : ℤ)).toNat, r) (by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        have := Int.emod_lt_of_pos n (Int.natCast_pos.2 hp)
        omega)
      rw [le_div_iff₀ (nullVector_pos hM r)] at this
      simpa using this
  obtain ⟨S, f, hroot, hcompat, hpos, hsum⟩ := exists_compatible_decomposition hM hl hmem
    (hz.2 k) (show M.titsRepresentation (c ^ (k : ℤ)) z s = 0 by
      rw [hcz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm, sub_self])
  have hper : IsPeriodicPos M l (∑ b ∈ S, f b • b) := hsum ▸ hz.apply_coxeter_pow hl hmem k
  have hback : ∀ v, M.titsRepresentation (c ^ (k : ℤ))
      (M.titsRepresentation (c ^ (-(k : ℤ))) v) = v := fun v => by
    rw [zpow_neg, Representation.self_inv_apply]
  have hinj : Function.Injective (M.titsRepresentation (c ^ (-(k : ℤ)))) :=
    Function.LeftInverse.injective hback
  refine ⟨m, k, s, S.image (M.titsRepresentation (c ^ (-(k : ℤ)))),
    fun g => f (M.titsRepresentation (c ^ (k : ℤ)) g), ?_, hm, ?_, ?_⟩
  · exact div_nonneg (hy.2 k s) (nullVector_pos hM s).le
  · simp only [Finset.forall_mem_image, hback]
    exact fun b hb => ⟨IsHorizontalRoot.apply_coxeter_pow hM hl hmem ⟨(hroot b hb).1,
      (hroot b hb).2.1, nullForm_eq_zero_of_compatible hM hl hmem
        (fun g hg => ⟨(hroot g hg).1, (hroot g hg).2.1⟩) hcompat hpos hper hb⟩ _, hpos b hb,
      (hroot b hb).2.2⟩
  · rw [Finset.sum_image fun a _ b _ h => hinj h]
    simp only [hback, ← map_smul, ← map_sum, hsum]
    rw [← Module.End.mul_apply, ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one,
      Module.End.one_apply, add_sub_cancel]

end GarsideBaxter
