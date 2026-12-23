/-
An isotopy of the plane that moves segments as fans to segments with nearby ends.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FloerLinks.SmallMove.FanHat
import Canon.Lemmas.FloerLinks.SmallMove.Hat
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Fan motions

When the ends of a segment system have two nearby targets, the segments are carried affinely to
the first ones and follow from there to the second ones by one isotopy of the plane, standing still
up to the height `1/3` and from `2/3` on, whose trace over each segment consists of fans of four
flat triangles; at the end every segment is carried affinely.

* `FloerLinks.SmallMove.MovesAsFan`: how a segment is moved.
* `FloerLinks.SmallMove.IsSegmentSystem.exists_fanMotion`: the isotopy.
* `FloerLinks.SmallMove.IsSegmentSystem.exists_fanMotion_fixing`: the same, fixing a set.
-/

noncomputable section

open Set AffineMap FoamCat

open scoped NNReal

namespace FloerLinks.SmallMove

/-- The isotopy moves the segment from `a` to `b` as a fan, the ends going to `a'` and `b'`. -/
def MovesAsFan (ψ : PlaneIsotopy) (a b a' b' : ℝ × ℝ) : Prop :=
  ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, ψ.toFun z (lineMap a b s) =
    lineMap a b s + fanHat (fanTime z) (1 - s) • (a' - a) + fanHat (fanTime z) s • (b' - b)

/-- At the end a segment moved as a fan is carried affinely. -/
theorem MovesAsFan.apply_one {ψ : PlaneIsotopy} {a b a' b' : ℝ × ℝ} (h : MovesAsFan ψ a b a' b')
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ψ.toFun 1 (lineMap a b s) = lineMap a' b' s := by
  rw [h 1 s hs, fanTime_of_ge (by norm_num),
    fanHat_one_left ⟨by linarith [hs.2], by linarith [hs.1]⟩, fanHat_one_left hs]
  simp only [lineMap_apply_module]
  module

/-- At the end a segment moved as a fan covers the segment between the new ends. -/
theorem MovesAsFan.image_segment {ψ : PlaneIsotopy} {a b a' b' : ℝ × ℝ}
    (h : MovesAsFan ψ a b a' b') : ψ.toFun 1 '' segment ℝ a b = segment ℝ a' b' := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
  exact image_congr fun s hs => h.apply_one hs

variable {T : Type*} [Finite T] {a b : T → ℝ × ℝ}

/-- The weight of an end: it vanishes where the cut-off does and is linear on the segments. -/
theorem IsSegmentSystem.exists_cutoff_interpolation (h : IsSegmentSystem a b) {X : Set (ℝ × ℝ)}
    {δ : ℝ × ℝ → ℝ} {K : ℝ≥0} (hδ : LipschitzWith K δ) (hX : ∀ x ∈ X, δ x = 0)
    (hseg : ∀ i, (a i ∉ X → 0 < δ (a i) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * δ (a i) ≤ δ (lineMap (a i) (b i) s)) ∧
      (b i ∉ X → 0 < δ (b i) ∧ ∀ s ∈ Icc (0 : ℝ) 1, s * δ (b i) ≤ δ (lineMap (a i) (b i) s)))
    (v : ℝ × ℝ) :
    ∃ (L : ℝ≥0) (P : ℝ × ℝ → ℝ), LipschitzWith L P ∧ (∀ x, P x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, P (lineMap (a i) (b i) s) =
        (1 - s) * (if a i = v then 1 else 0) + s * (if b i = v then 1 else 0)) ∧
      (v ∉ X → (∃ i, v = a i ∨ v = b i) → ∀ x ∈ X, P x = 0) := by
  classical
  obtain ⟨L, P, hL, hP01, hP⟩ := h.exists_interpolation (w := fun p => if p = v then 1 else 0)
    fun p => by by_cases hp : p = v <;> simp [hp]
  by_cases hv : v ∉ X ∧ ∃ i, v = a i ∨ v = b i
  swap
  · exact ⟨L, P, hL, hP01, hP, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hv⟩
  obtain ⟨hvX, i₀, hi₀⟩ := hv
  have hδv : 0 < δ v := by
    rcases hi₀ with rfl | rfl
    exacts [((hseg i₀).1 hvX).1, ((hseg i₀).2 hvX).1]
  have hC : LipschitzWith ((δ v).toNNReal⁻¹ * K) fun x => δ x / δ v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hδv, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ hδv.le, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hδ.dist_le_mul x y) (inv_pos.2 hδv).le
  refine ⟨_, fun x => min (P x) (max 0 (δ x / δ v)), hL.min (hC.const_max 0),
    fun x => ⟨le_min (hP01 x).1 (le_max_left _ _), (min_le_left _ _).trans (hP01 x).2⟩,
    fun i s hs => ?_, fun _ _ x hx => by simp [hX x hx, (hP01 x).1]⟩
  refine (min_eq_left ?_).trans (hP i s hs)
  rw [hP i s hs]
  by_cases h₁ : a i = v <;> by_cases h₂ : b i = v <;>
    simp only [h₁, h₂, if_true, if_false, mul_one, mul_zero, add_zero, zero_add]
  · refine le_max_of_le_right ((le_div_iff₀ hδv).2 ?_)
    rw [lineMap_same_apply, sub_add_cancel, one_mul]
  · refine le_max_of_le_right ((le_div_iff₀ hδv).2 ?_)
    have := ((hseg i).1 (h₁ ▸ hvX)).2 s hs
    rwa [h₁] at this
  · refine le_max_of_le_right ((le_div_iff₀ hδv).2 ?_)
    have := ((hseg i).2 (h₂ ▸ hvX)).2 s hs
    rwa [h₂] at this
  · exact le_max_left _ _

/-- **Fan motions fixing a set.**  Where ends in the set on which a cut-off vanishes are their own
targets, the fan motion fixes the whole set. -/
theorem IsSegmentSystem.exists_fanMotion_fixing (h : IsSegmentSystem a b) {X : Set (ℝ × ℝ)}
    {δ : ℝ × ℝ → ℝ} {K₀ : ℝ≥0} (hδ : LipschitzWith K₀ δ) (hX : ∀ x ∈ X, δ x = 0)
    (hδseg : ∀ i, (a i ∉ X → 0 < δ (a i) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * δ (a i) ≤ δ (lineMap (a i) (b i) s)) ∧
      (b i ∉ X → 0 < δ (b i) ∧ ∀ s ∈ Icc (0 : ℝ) 1, s * δ (b i) ≤ δ (lineMap (a i) (b i) s))) :
    ∃ η > 0, ∀ g₁ g₂ : ℝ × ℝ → ℝ × ℝ,
      (∀ i, ‖g₁ (a i) - a i‖ < η ∧ ‖g₁ (b i) - b i‖ < η) →
      (∀ i, ‖g₂ (a i) - a i‖ < η ∧ ‖g₂ (b i) - b i‖ < η) →
      (∀ i, (a i ∈ X → g₁ (a i) = a i ∧ g₂ (a i) = a i) ∧
        (b i ∈ X → g₁ (b i) = b i ∧ g₂ (b i) = b i)) →
      ∃ (π : (ℝ × ℝ) ≃ₜ ℝ × ℝ) (ψ : PlaneIsotopy), (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) ∧
        (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) ∧
        (∀ i, π (a i) = g₁ (a i) ∧ π (b i) = g₁ (b i) ∧
          ψ.toFun 1 (g₁ (a i)) = g₂ (a i) ∧ ψ.toFun 1 (g₁ (b i)) = g₂ (b i)) ∧
        (∀ i, a i ≠ b i → MovesAsFan ψ (g₁ (a i)) (g₁ (b i)) (g₂ (a i)) (g₂ (b i)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (a i) (b i) s) = lineMap (g₁ (a i)) (g₁ (b i)) s) ∧
        ∀ x ∈ X, π x = x ∧ ∀ z, ψ.toFun z x = x := by
  classical
  let _ := Fintype.ofFinite T
  set V : Finset (ℝ × ℝ) := Finset.univ.image a ∪ Finset.univ.image b with hV
  have hva : ∀ i, a i ∈ V := fun i => by simp [V]
  have hvb : ∀ i, b i ∈ V := fun i => by simp [V]
  choose L P hL hP01 hP hPX using h.exists_cutoff_interpolation hδ hX hδseg
  have hS0 : (0 : ℝ) ≤ ∑ v ∈ V, (L v : ℝ) := Finset.sum_nonneg fun v _ => (L v).2
  refine ⟨1 / (6 * (1 + ∑ v ∈ V, (L v : ℝ))), by positivity, fun g₁ g₂ h₁ h₂ hfix => ?_⟩
  set η : ℝ := 1 / (6 * (1 + ∑ v ∈ V, (L v : ℝ))) with hη
  have hη0 : 0 < η := by positivity
  have hg : ∀ v ∈ V, ‖g₁ v - v‖ ≤ η ∧ ‖g₂ v - g₁ v‖ ≤ 2 * η := by
    intro v hv
    simp only [V, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨(h₁ i).1.le, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub (g₂ (a i)) (a i) (g₁ (a i))
      rw [norm_sub_rev (a i) (g₁ (a i))] at this
      linarith [(h₁ i).1, (h₂ i).1]
    · refine ⟨(h₁ i).2.le, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub (g₂ (b i)) (b i) (g₁ (b i))
      rw [norm_sub_rev (b i) (g₁ (b i))] at this
      linarith [(h₁ i).2, (h₂ i).2]
  set u : ℝ → ℝ × ℝ → ℝ × ℝ := fun z x =>
    ∑ v ∈ V, (P v x • (g₁ v - v) + fanHat (fanTime z) (P v x) • (g₂ v - g₁ v)) with hu
  let K : ℝ≥0 := ⟨3 * η * ∑ v ∈ V, (L v : ℝ), mul_nonneg (by linarith) hS0⟩
  have hK : K < 1 := by
    refine NNReal.coe_lt_coe.1 (show 3 * η * ∑ v ∈ V, (L v : ℝ) < 1 from ?_)
    rw [hη, mul_one_div, div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  have hlip : ∀ z x y, ‖u z x - u z y‖ ≤ K * ‖x - y‖ := fun z x y => by
    rw [hu, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_sum (g := fun v =>
      (L v : ℝ) * ‖x - y‖ * (3 * η)) fun v hv => ?_) ?_)
    · have hd : |P v x - P v y| ≤ L v * ‖x - y‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using (hL v).dist_le_mul x y
      rw [add_sub_add_comm, ← sub_smul, ← sub_smul,
        show (L v : ℝ) * ‖x - y‖ * (3 * η) = L v * ‖x - y‖ * η + L v * ‖x - y‖ * (2 * η) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_mul hd (hg v hv).1 (norm_nonneg _) (mul_nonneg (L v).2 (norm_nonneg _))
      · exact mul_le_mul ((abs_fanHat_sub_le _ _ _).trans hd) (hg v hv).2 (norm_nonneg _)
          (mul_nonneg (L v).2 (norm_nonneg _))
    · show _ = 3 * η * (∑ v ∈ V, (L v : ℝ)) * ‖x - y‖
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
  have happ : ∀ z, ApproximatesLinearOn (fun x => x + u z x)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) univ K :=
    fun z x _ y _ => by
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
      rw [show x + u z x - (y + u z y) - (x - y) = u z x - u z y by abel]
      exact hlip z x y
  have hc : Subsingleton (ℝ × ℝ) ∨
      K < ‖((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖₊⁻¹ :=
    Or.inr (lt_of_lt_of_le hK (by simp))
  let A : ℝ → (ℝ × ℝ) ≃ₜ ℝ × ℝ := fun z => ApproximatesLinearOn.toHomeomorph _ (happ z) hc
  have hA : ∀ z x, A z x = x + u z x := fun _ _ => rfl
  have hcont : Continuous fun p : ℝ × (ℝ × ℝ) => p.2 + u p.1 p.2 := by
    refine continuous_snd.add (continuous_finsetSum _ fun v _ => Continuous.add ?_ ?_)
    · exact ((hL v).continuous.comp continuous_snd).smul continuous_const
    · exact (continuous_fanHat.comp ((continuous_fanTime.comp continuous_fst).prodMk
        ((hL v).continuous.comp continuous_snd))).smul continuous_const
  have hu₀ : ∀ z ≤ (1 / 3 : ℝ), ∀ x, A z x = A 0 x := fun z hz x => by
    simp [hA, hu, fanTime_of_le hz, fanTime_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  let ψ : PlaneIsotopy :=
    ⟨fun z => (A 0).symm.trans (A z),
      hcont.comp (continuous_fst.prodMk ((A 0).symm.continuous.comp continuous_snd)),
      fun x => (A 0).apply_symm_apply x⟩
  have hψ : ∀ z x, ψ.toFun z x = A z ((A 0).symm x) := fun _ _ => rfl
  have hseg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, a i ≠ b i → A z (lineMap (a i) (b i) s) =
      lineMap (g₁ (a i)) (g₁ (b i)) s + fanHat (fanTime z) (1 - s) • (g₂ (a i) - g₁ (a i)) +
        fanHat (fanTime z) s • (g₂ (b i) - g₁ (b i)) := by
    intro i s hs z hne
    rw [hA, hu]
    dsimp only
    rw [← Finset.sum_subset (s₁ := {a i, b i}) (by simp [Finset.insert_subset_iff, hva, hvb])
      fun v _ hv => ?_, Finset.sum_pair hne]
    · rw [hP (a i) i s hs, hP (b i) i s hs]
      simp [hne, hne.symm, lineMap_apply_module]
      module
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [hP v i s hs, if_neg (Ne.symm hv.1), if_neg (Ne.symm hv.2)]
      simp [fanHat_zero_right (fanTime_mem z)]
  have hseg₀ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, a i ≠ b i →
      A 0 (lineMap (a i) (b i) s) = lineMap (g₁ (a i)) (g₁ (b i)) s := fun i s hs hne => by
    rw [hseg i s hs 0 hne, fanTime_of_le (by norm_num),
      fanHat_zero_left ⟨by linarith [hs.2], by linarith [hs.1]⟩, fanHat_zero_left hs]
    simp
  have hends : ∀ i z, A z (a i) = g₁ (a i) + fanTime z • (g₂ (a i) - g₁ (a i)) ∧
      A z (b i) = g₁ (b i) + fanTime z • (g₂ (b i) - g₁ (b i)) := by
    intro i z
    rcases eq_or_ne (a i) (b i) with he | hne
    · have hone : A z (a i) = g₁ (a i) + fanTime z • (g₂ (a i) - g₁ (a i)) := by
        rw [hA, hu]
        dsimp only
        rw [Finset.sum_eq_single (a i) (fun v _ hv => ?_) fun hv => absurd (hva i) hv]
        · have := hP (a i) i 0 ⟨le_rfl, zero_le_one⟩
          rw [lineMap_apply_zero] at this
          rw [this]
          simp [fanHat_one_right (fanTime_mem z)]
          abel
        · have := hP v i 0 ⟨le_rfl, zero_le_one⟩
          rw [lineMap_apply_zero] at this
          rw [this]
          simp [Ne.symm hv, fanHat_zero_right (fanTime_mem z)]
      rw [← he]
      exact ⟨hone, hone⟩
    · have e₀ := hseg i 0 ⟨le_rfl, zero_le_one⟩ z hne
      have e₁ := hseg i 1 ⟨zero_le_one, le_rfl⟩ z hne
      simp only [lineMap_apply_zero, lineMap_apply_one, sub_zero, sub_self,
        fanHat_one_right (fanTime_mem z), fanHat_zero_right (fanTime_mem z), zero_smul,
        add_zero] at e₀ e₁
      exact ⟨e₀, e₁⟩
  have hzero : ∀ i, A 0 (a i) = g₁ (a i) ∧ A 0 (b i) = g₁ (b i) := fun i => by
    simpa [fanTime_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using hends i 0
  refine ⟨A 0, ψ, fun z hz x => ?_, fun z hz x => ?_,
    fun i => ⟨(hzero i).1, (hzero i).2, ?_, ?_⟩,
    fun i hne => ⟨fun z s hs => ?_, fun s hs => hseg₀ i s hs hne⟩, fun x hx => ?_⟩
  · rw [hψ, hu₀ z hz, (A 0).apply_symm_apply]
  · rw [hψ, hψ, hA, hA, hu]
    simp only [fanTime_of_ge hz, fanTime_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
  · rw [hψ, ← (hzero i).1, (A 0).symm_apply_apply, (hends i 1).1,
      fanTime_of_ge (by norm_num), one_smul, add_sub_cancel]
  · rw [hψ, ← (hzero i).2, (A 0).symm_apply_apply, (hends i 1).2,
      fanTime_of_ge (by norm_num), one_smul, add_sub_cancel]
  · rw [hψ, ← hseg₀ i s hs hne, (A 0).symm_apply_apply, hseg i s hs z hne, hseg₀ i s hs hne]
  · have hstand : ∀ z, A z x = x := fun z => by
      rw [hA, hu]
      refine add_eq_left.2 (Finset.sum_eq_zero fun v hv => ?_)
      simp only [V, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨i, hi⟩ : ∃ i, v = a i ∨ v = b i :=
        hv.elim (fun ⟨i, e⟩ => ⟨i, .inl e.symm⟩) fun ⟨i, e⟩ => ⟨i, .inr e.symm⟩
      by_cases hvX : v ∈ X
      · obtain ⟨e₁, e₂⟩ : g₁ v = v ∧ g₂ v = v := by
          rcases hi with rfl | rfl
          exacts [(hfix i).1 hvX, (hfix i).2 hvX]
        simp [e₁, e₂]
      · simp [hPX v hvX ⟨i, hi⟩ x hx, fanHat_zero_right (fanTime_mem z)]
    refine ⟨hstand 0, fun z => ?_⟩
    rw [hψ, (A 0).symm_apply_eq.2 (hstand 0).symm, hstand z]

/-- **Fan motions.**  For two targets of the ends of a segment system, both near the ends, a
homeomorphism carries each segment affinely to the first target and an isotopy moves the carried
segment as a fan to the second. -/
theorem IsSegmentSystem.exists_fanMotion (h : IsSegmentSystem a b) :
    ∃ η > 0, ∀ g₁ g₂ : ℝ × ℝ → ℝ × ℝ,
      (∀ i, ‖g₁ (a i) - a i‖ < η ∧ ‖g₁ (b i) - b i‖ < η) →
      (∀ i, ‖g₂ (a i) - a i‖ < η ∧ ‖g₂ (b i) - b i‖ < η) →
      ∃ (π : (ℝ × ℝ) ≃ₜ ℝ × ℝ) (ψ : PlaneIsotopy), (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) ∧
        (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) ∧
        (∀ i, π (a i) = g₁ (a i) ∧ π (b i) = g₁ (b i) ∧
          ψ.toFun 1 (g₁ (a i)) = g₂ (a i) ∧ ψ.toFun 1 (g₁ (b i)) = g₂ (b i)) ∧
        ∀ i, a i ≠ b i → MovesAsFan ψ (g₁ (a i)) (g₁ (b i)) (g₂ (a i)) (g₂ (b i)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, π (lineMap (a i) (b i) s) = lineMap (g₁ (a i)) (g₁ (b i)) s := by
  obtain ⟨η, hη, hmove⟩ := h.exists_fanMotion_fixing (X := ∅) (δ := fun _ => 1)
    (LipschitzWith.const 1) (fun x hx => hx.elim) fun i =>
      ⟨fun _ => ⟨one_pos, fun s hs => by linarith [hs.1]⟩,
        fun _ => ⟨one_pos, fun s hs => by linarith [hs.2]⟩⟩
  refine ⟨η, hη, fun g₁ g₂ h₁ h₂ => ?_⟩
  obtain ⟨π, ψ, hlow, hhigh, hpt, hseg, -⟩ :=
    hmove g₁ g₂ h₁ h₂ fun i => ⟨fun hx => hx.elim, fun hx => hx.elim⟩
  exact ⟨π, ψ, hlow, hhigh, hpt, hseg⟩

end FloerLinks.SmallMove
