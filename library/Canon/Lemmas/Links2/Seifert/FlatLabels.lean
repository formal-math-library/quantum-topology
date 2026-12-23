/-
Irreducible representations in SU(2) of the fundamental group of a Seifert fibration, and labels.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Triangle
import Canon.Lemmas.Gauge.SeifertRigid.Classes
import Canon.Lemmas.Links2.Seifert.SpecialUnitary
import Canon.Published2.Seifert.FlatConnections

/-!
# The labels classify the irreducible representations

The group of a Seifert fibration over the sphere with three exceptional fibres has one conjugacy
class of irreducible representations in `SU(2)` for every label.

## Main results

* `Published2.Seifert.triangle_iff`: the spherical triangle inequality.
* `Published2.Seifert.existsUnique_hasLabel`: every irreducible representation has exactly one
  label.
* `Published2.Seifert.exists_hasLabel`: every label is that of a representation.
* `Published2.Seifert.HasLabel.exists_conj_eq`: representations with the same label are conjugate.
-/

open Gauge Real
open scoped Quaternion

namespace Published2.Seifert

/-- **The spherical triangle inequality** from the Gram determinant. -/
theorem triangle_iff {x y z : ℝ} (hx : 0 < x ∧ x < 1 / 2) (hy : 0 < y ∧ y < 1 / 2)
    (hz : 0 < z ∧ z < 1 / 2) :
    cos (2 * π * x) ^ 2 + cos (2 * π * y) ^ 2 + cos (2 * π * z) ^ 2 <
        1 + 2 * (cos (2 * π * x) * cos (2 * π * y) * cos (2 * π * z)) ↔
      x + y + z < 1 ∧ x < y + z ∧ y < x + z ∧ z < x + y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  have hpos : ∀ t : ℝ, 0 < t → t < 1 → 0 < sin (π * t) := fun t h0 h1 =>
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hneg : ∀ t : ℝ, -1 < t → t ≤ 0 → sin (π * t) ≤ 0 := fun t h0 h1 =>
    sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [← sub_pos, SeifertLeadingTerm.gram_eq]
  constructor
  · refine fun h => ⟨?_, ?_, ?_, ?_⟩ <;> refine lt_of_not_ge fun h' => h.not_ge ?_
    · have h1 : sin (π * (x + y + z)) ≤ 0 := by
        rw [← neg_nonneg, ← sin_sub_pi]
        exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg h1 (hpos _ (by linarith) (by linarith)).le))
        (mul_nonneg (hpos _ (by linarith) (by linarith)).le
          (hpos _ (by linarith) (by linarith)).le)
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (hpos _ (by linarith) (by linarith)).le
          (hneg _ (by linarith) (by linarith))))
        (mul_nonneg (hpos _ (by linarith) (by linarith)).le
          (hpos _ (by linarith) (by linarith)).le)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
        (mul_nonneg (hpos _ (by linarith) (by linarith)).le
          (hpos _ (by linarith) (by linarith)).le))
        (mul_nonpos_of_nonpos_of_nonneg (hneg _ (by linarith) (by linarith))
          (hpos _ (by linarith) (by linarith)).le)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
        (mul_nonneg (hpos _ (by linarith) (by linarith)).le
          (hpos _ (by linarith) (by linarith)).le))
        (mul_nonpos_of_nonneg_of_nonpos (hpos _ (by linarith) (by linarith)).le
          (hneg _ (by linarith) (by linarith)))
  · rintro ⟨h0, h1, h2, h3⟩
    exact mul_pos (mul_pos (by norm_num) (mul_pos (hpos _ (by linarith) (by linarith))
      (hpos _ (by linarith) (by linarith))))
      (mul_pos (hpos _ (by linarith) (by linarith)) (hpos _ (by linarith) (by linarith)))

variable {G : Type*} [Group G] {p : Fin 3 → ℕ} {q : Fin 3 → ℤ} {x : Fin 3 → G} {h : G}
  {α : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {c : Fin 2 × (Fin 3 → ℕ)}

/-- A homomorphism of the group of the fibration to another group has an abelian image if the images
of two of the loops commute. -/
theorem IsPresentation.commute_map (hG : IsPresentation 0 (fun k ↦ (p k, q k)) x ![] ![] h)
    {K : Type*} [Group K] (φ : G →* K) (hc : Commute (φ (x 0)) (φ (x 1))) (g g' : G) :
    Commute (φ g) (φ g') := by
  have hx : φ (x 0) * φ (x 1) * φ (x 2) = 1 := by
    have := congrArg φ hG.prod_mul_prod
    simpa [List.ofFn_succ, mul_assoc] using this
  have hS (i j : Fin 3) : Commute (φ (x i)) (φ (x j)) := by
    have h2 : φ (x 2) = (φ (x 0) * φ (x 1))⁻¹ := (inv_eq_of_mul_eq_one_right hx).symm
    have h0 : Commute (φ (x 0)) (φ (x 2)) := h2 ▸ ((Commute.refl _).mul_right hc).inv_right
    have h1 : Commute (φ (x 1)) (φ (x 2)) := h2 ▸ (hc.symm.mul_right (Commute.refl _)).inv_right
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | assumption | exact Commute.symm ‹_›
  have hh (i : Fin 3) : Commute (φ h) (φ (x i)) := (hG.commute_a i).map φ
  have hgen {y : G} (hy : y = h ∨ ∃ i, x i = y) (z : G) : Commute (φ y) (φ z) := by
    have hz : z ∈ Subgroup.closure ({h} ∪ Set.range x ∪ Set.range ![] ∪ Set.range ![]) :=
      hG.closure_eq_top ▸ Subgroup.mem_top z
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ((hz | ⟨j, rfl⟩) | ⟨j, -⟩) | ⟨j, -⟩ := hz
      · obtain rfl : z = h := hz
        obtain rfl | ⟨i, rfl⟩ := hy
        · exact Commute.refl _
        · exact (hh i).symm
      · obtain rfl | ⟨i, rfl⟩ := hy
        · exact hh j
        · exact hS i j
      · exact j.elim0
      · exact j.elim0
    | one => exact map_one φ ▸ Commute.one_right _
    | mul a b _ _ ha hb => exact map_mul φ a b ▸ ha.mul_right hb
    | inv a _ ha => exact map_inv φ a ▸ ha.inv_right
  have hg : g ∈ Subgroup.closure ({h} ∪ Set.range x ∪ Set.range ![] ∪ Set.range ![]) :=
    hG.closure_eq_top ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem z hz =>
    obtain ((hz | hz) | ⟨j, -⟩) | ⟨j, -⟩ := hz
    · exact hgen (.inl hz) g'
    · exact hgen (.inr hz) g'
    · exact j.elim0
    · exact j.elim0
  | one => exact map_one φ ▸ Commute.one_left _
  | mul a b _ _ ha hb => exact map_mul φ a b ▸ ha.mul_left hb
  | inv a _ ha => exact map_inv φ a ▸ ha.inv_left

/-- The label in terms of quaternions. -/
theorem hasLabel_iff : HasLabel p q x h α c ↔ IsPresentation 0 (fun k ↦ (p k, q k)) x ![] ![] h ∧
    ¬Commute (α (x 0)) (α (x 1)) ∧ c ∈ flatLabels p q ∧
      specialUnitaryToQuaternion (α h) = (((-1) ^ (c.1 : ℕ) : ℝ) : ℍ[ℝ]) ∧
        ∀ k, (specialUnitaryToQuaternion (α (x k))).re = cos (π * (p k - c.2 k) / p k) := by
  have hk (k : Fin 3) : (∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, (g * α (x k) * g⁻¹).1 =
      Matrix.diagonal ![Complex.exp (π * (p k - c.2 k) / p k * Complex.I),
        Complex.exp (-(π * (p k - c.2 k) / p k * Complex.I))]) ↔
      (specialUnitaryToQuaternion (α (x k))).re = cos (π * (p k - c.2 k) / p k) := by
    rw [← exists_conj_eq_diagonal_iff]
    push_cast
    rfl
  constructor
  · rintro ⟨hG, hi, hc, hh, hx⟩
    refine ⟨hG, fun h01 => ?_, hc, (coe_eq_neg_one_pow_iff _ _).1 hh, fun k => (hk k).1 (hx k)⟩
    obtain ⟨g, g', hgg⟩ := (forall_eigenvector_eq_zero_iff α).1 hi
    exact hgg (hG.commute_map α h01 g g')
  · rintro ⟨hG, h01, hc, hh, hx⟩
    exact ⟨hG, (forall_eigenvector_eq_zero_iff α).2 ⟨_, _, h01⟩, hc,
      (coe_eq_neg_one_pow_iff _ _).2 hh, fun k => (hk k).2 (hx k)⟩

/-- The labels in terms of half traces. -/
theorem mem_flatLabels_iff {c : Fin 2 × (Fin 3 → ℕ)} : c ∈ flatLabels p q ↔
    (∀ k, 0 < c.2 k ∧ c.2 k < p k ∧ Even ((p k : ℤ) - c.2 k - (c.1 : ℕ) * q k)) ∧
      cos (π * (p 0 - c.2 0) / p 0) ^ 2 + cos (π * (p 1 - c.2 1) / p 1) ^ 2 +
          cos (π * (p 2 - c.2 2) / p 2) ^ 2 <
        1 + 2 * (cos (π * (p 0 - c.2 0) / p 0) * cos (π * (p 1 - c.2 1) / p 1) *
          cos (π * (p 2 - c.2 2) / p 2)) := by
  have key (hl : ∀ k, 0 < c.2 k ∧ c.2 k < p k) : (1 < ∑ k, (c.2 k / p k : ℚ) ∧
      ∑ k, (c.2 k / p k : ℚ) < 3 ∧ ∀ k, |∑ j, (c.2 j / p j : ℚ) - 2 * (c.2 k / p k)| < 1) ↔
      cos (π * (p 0 - c.2 0) / p 0) ^ 2 + cos (π * (p 1 - c.2 1) / p 1) ^ 2 +
          cos (π * (p 2 - c.2 2) / p 2) ^ 2 <
        1 + 2 * (cos (π * (p 0 - c.2 0) / p 0) * cos (π * (p 1 - c.2 1) / p 1) *
          cos (π * (p 2 - c.2 2) / p 2)) := by
    let a (k : Fin 3) : ℚ := c.2 k / p k
    have hp (k : Fin 3) : (0 : ℚ) < p k := by exact_mod_cast (hl k).1.trans (hl k).2
    have ha (k : Fin 3) : 0 < a k ∧ a k < 1 :=
      ⟨div_pos (by exact_mod_cast (hl k).1) (hp k),
        (div_lt_one (hp k)).2 (by exact_mod_cast (hl k).2)⟩
    have hθ (k : Fin 3) : π * (p k - c.2 k) / p k = 2 * π * ((1 - (a k : ℝ)) / 2) := by
      have : (p k : ℝ) ≠ 0 := by exact_mod_cast (hp k).ne'
      simp only [a]
      push_cast
      field_simp
    have hx (k : Fin 3) : 0 < (1 - (a k : ℝ)) / 2 ∧ (1 - (a k : ℝ)) / 2 < 1 / 2 := by
      have h1 : (0 : ℝ) < a k := by exact_mod_cast (ha k).1
      have h2 : (a k : ℝ) < 1 := by exact_mod_cast (ha k).2
      constructor <;> linarith
    rw [hθ 0, hθ 1, hθ 2, triangle_iff (hx 0) (hx 1) (hx 2)]
    change (1 < ∑ k, a k ∧ ∑ k, a k < 3 ∧ ∀ k, |∑ j, a j - 2 * a k| < 1) ↔ _
    norm_cast
    simp only [Fin.sum_univ_three, abs_lt]
    obtain ⟨h0, h0'⟩ := ha 0
    obtain ⟨h1, h1'⟩ := ha 1
    obtain ⟨h2, h2'⟩ := ha 2
    constructor
    · rintro ⟨h, -, h3⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [(h3 0).2, (h3 1).2, (h3 2).2]
    · rintro ⟨h, h3, h4, h5⟩
      refine ⟨by linarith, by linarith, fun k => ?_⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals constructor <;> linarith
  rw [flatLabels, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, Finset.mem_Ioo]
  constructor
  · rintro ⟨hl, he, h⟩
    exact ⟨fun k => ⟨(hl k).1, (hl k).2, he k⟩, (key hl).1 h⟩
  · rintro ⟨hl, ht⟩
    exact ⟨fun k => ⟨(hl k).1, (hl k).2.1⟩, fun k => (hl k).2.2,
      (key fun k => ⟨(hl k).1, (hl k).2.1⟩).2 ht⟩

/-- **Every irreducible representation has exactly one label.** -/
theorem existsUnique_hasLabel (hG : IsPresentation 0 (fun k ↦ (p k, q k)) x ![] ![] h)
    (hp : ∀ k, p k ≠ 0)
    (hα : ∀ v : Fin 2 → ℂ, (∀ g, ∃ a : ℂ, (α g).1.mulVec v = a • v) → v = 0) :
    ∃! c, HasLabel p q x h α c := by
  let f := specialUnitaryToQuaternion
  obtain ⟨g, g', hgg⟩ := (forall_eigenvector_eq_zero_iff α).1 hα
  have hnc : ¬Commute (α (x 0)) (α (x 1)) := fun hc => hgg (hG.commute_map α hc g g')
  have hncf : ¬Commute (f (α (x 0))) (f (α (x 1))) := fun hc => hnc
    (injective_specialUnitaryToQuaternion
      ((map_mul f _ _).trans (hc.eq.trans (map_mul f _ _).symm)))
  have hn (u) : Quaternion.normSq (f u) = 1 := normSq_specialUnitaryToQuaternion u
  have hcomm (i : Fin 3) : Commute (f (α h)) (f (α (x i))) := ((hG.commute_a i).map α).map f
  have h012 : f (α (x 0)) * f (α (x 1)) * f (α (x 2)) = 1 := by
    have := congrArg (f ∘ α) hG.prod_mul_prod
    simpa [List.ofFn_succ, mul_assoc] using this
  obtain ⟨m, hm⟩ : ∃ m : Fin 2, f (α h) = (((-1) ^ (m : ℕ) : ℝ) : ℍ[ℝ]) := by
    rcases Quaternion.eq_one_or_neg_one_of_commute (hn _) hncf (hcomm 0) (hcomm 1) with e | e
    · exact ⟨0, by rw [e]; simp⟩
    · exact ⟨1, by rw [e]; simp⟩
  have hang (i : Fin 3) : ∃ l : ℕ, 0 < l ∧ l < p i ∧ Even ((p i : ℤ) - l - (m : ℕ) * q i) ∧
      (f (α (x i))).re = cos (π * (p i - l) / p i) := by
    have hrel : f (α (x i)) ^ p i = (-1) ^ (-((m : ℕ) * q i) : ℤ) := by
      have h1 := congrArg (f ∘ α) (hG.pow_mul_zpow i)
      simp only [Function.comp_apply, map_mul, map_pow, map_zpow, map_one] at h1
      rw [eq_inv_of_mul_eq_one_left h1, hm,
        show (((-1) ^ (m : ℕ) : ℝ) : ℍ[ℝ]) = (-1) ^ ((m : ℕ) : ℤ) by simp, ← zpow_mul, zpow_neg]
    obtain ⟨k, hk, hpar, hre⟩ := Quaternion.exists_re_eq_cos_of_pow_eq (hn _) (hp i) hrel
    have hnot (c : ℝ) (hc : c = 1 ∨ c = -1) (hrc : (f (α (x i))).re = c) : False := by
      have hreal : f (α (x i)) = (c : ℍ[ℝ]) := by
        have h2 := hn (α (x i))
        rw [Quaternion.normSq_def', hrc] at h2
        have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
        apply Quaternion.ext <;> simp [hrc] <;>
          nlinarith [sq_nonneg (f (α (x i))).imI, sq_nonneg (f (α (x i))).imJ,
            sq_nonneg (f (α (x i))).imK]
      have hc' (u) : Commute (f (α (x i))) u := hreal ▸ Quaternion.coe_commutes c u
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact hncf (hc' _)
      · exact hncf (hc' _).symm
      · have h0 : f (α (x 0)) ≠ 0 := fun h0 => by simp [h0] at h012
        have h1 : f (α (x 1)) = (f (α (x 0)))⁻¹ * (f (α (x 2)))⁻¹ := by
          rw [eq_inv_mul_iff_mul_eq₀ h0]
          exact eq_inv_of_mul_eq_one_left h012
        exact hncf (h1 ▸ (Commute.refl _).inv_right₀.mul_right (hc' _).symm.inv_right₀)
    have hp' : (p i : ℝ) ≠ 0 := by exact_mod_cast hp i
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hnot 1 (.inl rfl) (by simp [hre, h0])
    have hkp : k < p i := lt_of_le_of_ne hk fun h0 => hnot (-1) (.inr rfl) (by
      rw [hre, h0, mul_div_assoc, mul_div_cancel₀ _ hp', cos_pi])
    refine ⟨p i - k, by omega, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hk, sub_sub_cancel, Int.even_sub, Int.even_coe_nat, hpar, even_neg]
    · rw [hre]
      congr 1
      rw [Nat.cast_sub hk]
      ring
  choose l hl0 hlp he hre using hang
  refine ⟨(m, l), hasLabel_iff.2 ⟨hG, hnc, mem_flatLabels_iff.2
    ⟨fun k => ⟨hl0 k, hlp k, he k⟩, ?_⟩, hm, hre⟩, fun c hc => ?_⟩
  · have hsq (u) : (f u).re ^ 2 ≤ 1 := by
      have := hn u
      rw [Quaternion.normSq_def'] at this
      nlinarith
    have hlt := (Quaternion.exists_triple_iff_triangle_lt (.inl rfl) (hsq _) (hsq _)).1
      ⟨_, _, _, hn (α (x 0)), hn (α (x 1)), hn (α (x 2)), rfl, rfl, rfl, h012.trans (by simp), hncf⟩
    rw [hre 0, hre 1, hre 2] at hlt
    linarith
  · obtain ⟨-, -, hcl, hcm, hcre⟩ := hasLabel_iff.1 hc
    refine Prod.ext ?_ (funext fun k => ?_)
    · have key (a b : Fin 2) : (-1 : ℝ) ^ (a : ℕ) = (-1) ^ (b : ℕ) → a = b := by
        fin_cases a <;> fin_cases b <;> norm_num
      exact key _ _ (Quaternion.coe_injective (hcm.symm.trans hm))
    · obtain ⟨h0, h1, -⟩ := (mem_flatLabels_iff.1 hcl).1 k
      have hp' : (0 : ℝ) < p k := by exact_mod_cast (hp k).bot_lt
      have hmem {n : ℕ} (hn0 : 0 < n) (hn1 : n < p k) : π * (p k - n) / p k ∈ Set.Icc 0 π := by
        have h2 : (n : ℝ) < p k := by exact_mod_cast hn1
        have h3 : (0 : ℝ) < n := by exact_mod_cast hn0
        constructor
        · exact div_nonneg (mul_nonneg pi_pos.le (by linarith)) hp'.le
        · rw [div_le_iff₀ hp']
          exact mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
      have h2 := injOn_cos (hmem h0 h1) (hmem (hl0 k) (hlp k)) ((hcre k).symm.trans (hre k))
      have h3 : (c.2 k : ℝ) = l k := by
        field_simp at h2
        linarith
      exact_mod_cast h3

/-- **Every label is the label of a representation.** -/
theorem exists_hasLabel (hG : IsPresentation 0 (fun k ↦ (p k, q k)) x ![] ![] h)
    (hc : c ∈ flatLabels p q) : ∃ α, HasLabel p q x h α c := by
  obtain ⟨hl, htri⟩ := mem_flatLabels_iff.1 hc
  have hrel (i : Fin 3) (X : ℍ[ℝ]) (hX : Quaternion.normSq X = 1)
      (hre : X.re = cos (π * (p i - c.2 i) / p i)) :
      X ^ p i * (((-1) ^ (c.1 : ℕ) : ℝ) : ℍ[ℝ]) ^ q i = 1 := by
    obtain ⟨h0, h1, he⟩ := hl i
    have h2 : X ^ p i = (-1) ^ (p i - c.2 i) :=
      Quaternion.pow_eq_neg_one_pow_of_re_eq_cos hX (by omega) (hre.trans (by
        rw [Nat.cast_sub h1.le, mul_comm]))
    have h3 : (((-1) ^ (c.1 : ℕ) : ℝ) : ℍ[ℝ]) ^ q i = (-1) ^ ((c.1 : ℕ) * q i) := by
      rw [zpow_mul]
      simp
    rw [h2, h3, ← zpow_natCast, Nat.cast_sub h1.le, ← zpow_add₀ (by simp)]
    exact Even.neg_one_zpow (by simpa only [Int.even_sub, Int.even_add] using he)
  obtain ⟨φ, hnc, hH, h0, h1, h2⟩ := exists_representation_of_triangle_lt
    (y₀ := (p 0, q 0)) (y₁ := (p 1, q 1)) (y₂ := (p 2, q 2)) (b := 0)
    (h := h) (x₀ := x 0) (x₁ := x 1) (x₂ := x 2)
    (fun H Xs hXs hprod => by
      obtain ⟨X₀, _, h0, hr0, rfl⟩ := List.forall₂_cons_right_iff.1 hXs
      obtain ⟨X₁, _, h1, hr1, rfl⟩ := List.forall₂_cons_right_iff.1 hr0
      obtain ⟨X₂, _, h2, hr2, rfl⟩ := List.forall₂_cons_right_iff.1 hr1
      obtain rfl := List.forall₂_nil_right_iff.1 hr2
      obtain ⟨φ, hφh, hφx, -, -⟩ := hG.exists_hom (a' := ![X₀, X₁, X₂]) (u' := ![]) (v' := ![])
        (h' := H) ⟨by simpa [Fin.forall_fin_succ] using ⟨h0.1, h1.1, h2.1⟩, nofun, nofun,
          by simpa [Fin.forall_fin_succ] using ⟨h0.2, h1.2, h2.2⟩,
          by simpa [List.ofFn_succ] using hprod⟩
      exact ⟨φ, hφh, by simp [hφx]⟩)
    (neg_one_pow_eq_or ℝ c.1) (cos_sq_le_one _) (cos_sq_le_one _) (hrel 0) (hrel 1) (hrel 2)
    (by rw [zpow_zero, one_mul]; linarith)
  refine ⟨φ, hasLabel_iff.2 ⟨hG, hnc, hc, hH, fun i => ?_⟩⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals assumption

/-- **Representations with the same label are conjugate.** -/
theorem HasLabel.exists_conj_eq {β : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hα : HasLabel p q x h α c) (hβ : HasLabel p q x h β c) : ∃ g, ∀ a, β a = g * α a * g⁻¹ := by
  obtain ⟨hG, hnc, -, hm, hre⟩ := hasLabel_iff.1 hα
  obtain ⟨-, -, -, hm', hre'⟩ := hasLabel_iff.1 hβ
  have hh : α h = β h := injective_specialUnitaryToQuaternion (hm.trans hm'.symm)
  refine exists_conj_of_re_eq (h := h) (x₀ := x 0) (x₁ := x 1) (x₂ := x 2) (b := 0)
    (L := [(p 0, q 0), (p 1, q 1), (p 2, q 2)]) (top_unique ?_)
    (.cons ⟨hG.commute_a 0, hG.pow_mul_zpow 0⟩ (.cons ⟨hG.commute_a 1, hG.pow_mul_zpow 1⟩
      (.cons ⟨hG.commute_a 2, hG.pow_mul_zpow 2⟩ .nil)))
    (by simpa [List.ofFn_succ] using hG.prod_mul_prod) ⟨_, _, hnc⟩ ?_ hh
  · rw [← hG.closure_eq_top]
    refine Subgroup.closure_mono ?_
    rintro _ (((rfl | ⟨i, rfl⟩) | ⟨i, -⟩) | ⟨i, -⟩)
    · exact .inl rfl
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp
    · exact i.elim0
    · exact i.elim0
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl | rfl | rfl)
    · rw [hh]
    all_goals rw [hre, hre']

end Published2.Seifert
