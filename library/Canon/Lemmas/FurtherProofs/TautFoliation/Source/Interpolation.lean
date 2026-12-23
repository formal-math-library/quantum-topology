/-
Lipschitz families of increasing functions of one variable whose inverses are Lipschitz.
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Bilipschitz families of functions

The leaves in a tube are the graphs of a family of functions, increasing in a label.  The families
with Lipschitz bounds from above and below are stable under composition, interpolation and
inversion.

## Main definitions

* `FurtherProofs.TautFoliation.IsBilipschitzFamily u`: the family `u` is Lipschitz in all
  variables and its members increase at a rate bounded from below.

## Main results

* `IsBilipschitzFamily.comp`, `IsBilipschitzFamily.interpolate`: composition and interpolation.
* `IsBilipschitzFamily.exists_inverse`: the inverse functions are a Lipschitz family.
-/

open Set Filter
open scoped NNReal Topology

namespace FurtherProofs.TautFoliation

variable {P Q : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Q]

/-- A family of functions of one variable is *bilipschitz* if it is Lipschitz in all variables and
its members increase at a rate bounded from below. -/
def IsBilipschitzFamily (u : P → ℝ → ℝ) : Prop :=
  ∃ C : ℝ≥0, LipschitzWith C (fun q : P × ℝ => u q.1 q.2) ∧
    ∀ p l l', l ≤ l' → l' - l ≤ C * (u p l' - u p l)

namespace IsBilipschitzFamily

variable {u v : P → ℝ → ℝ}

/-- The members of a bilipschitz family are increasing. -/
theorem strictMono (hu : IsBilipschitzFamily u) (p : P) : StrictMono (u p) := fun l l' h => by
  obtain ⟨C, -, hC⟩ := hu
  have h1 := hC p l l' h.le
  have h2 : (0 : ℝ) ≤ C := C.coe_nonneg
  by_contra h3
  nlinarith

/-- A bilipschitz family is continuous. -/
theorem continuous (hu : IsBilipschitzFamily u) : Continuous fun q : P × ℝ => u q.1 q.2 :=
  hu.choose_spec.1.continuous

/-- One constant for all estimates of two families. -/
theorem exists_common (hu : IsBilipschitzFamily u) {v : Q → ℝ → ℝ} (hv : IsBilipschitzFamily v) :
    ∃ C : ℝ≥0, (LipschitzWith C (fun q : P × ℝ => u q.1 q.2) ∧
      ∀ p l l', l ≤ l' → l' - l ≤ C * (u p l' - u p l)) ∧
      LipschitzWith C (fun q : Q × ℝ => v q.1 q.2) ∧
      ∀ p l l', l ≤ l' → l' - l ≤ C * (v p l' - v p l) := by
  have hum := hu.strictMono
  have hvm := hv.strictMono
  obtain ⟨C, hC, hC'⟩ := hu
  obtain ⟨D, hD, hD'⟩ := hv
  refine ⟨max C D, ⟨hC.weaken (le_max_left _ _), fun p l l' h => (hC' p l l' h).trans ?_⟩,
    hD.weaken (le_max_right _ _), fun p l l' h => (hD' p l l' h).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left C D))
      (sub_nonneg.2 ((hum p).monotone h))
  · exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right C D))
      (sub_nonneg.2 ((hvm p).monotone h))

/-- A bilipschitz family with new parameters. -/
theorem comp_left (hu : IsBilipschitzFamily u) {w : Q → P} {D : ℝ≥0} (hw : LipschitzWith D w) :
    IsBilipschitzFamily fun q => u (w q) := by
  have hum := hu.strictMono
  obtain ⟨C, hC, hC'⟩ := hu
  refine ⟨max C (C * max (D * 1) 1), (hC.comp ((hw.comp LipschitzWith.prod_fst).prodMk
    LipschitzWith.prod_snd)).weaken (le_max_right _ _),
    fun p l l' h => (hC' (w p) l l' h).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left _ _))
    (sub_nonneg.2 ((hum _).monotone h))

/-- The composition of bilipschitz families. -/
theorem comp (hu : IsBilipschitzFamily u) (hv : IsBilipschitzFamily v) :
    IsBilipschitzFamily fun p l => u p (v p l) := by
  have hum := hu.strictMono
  have hvm := hv.strictMono
  obtain ⟨C, ⟨hC, hC'⟩, hD, hD'⟩ := hu.exists_common hv
  refine ⟨max (C * max 1 C) (C * C), (hC.comp (LipschitzWith.prod_fst.prodMk hD)).weaken
    (le_max_left _ _), fun p l l' h => ?_⟩
  have h1 := hD' p l l' h
  have h2 := hC' p _ _ ((hvm p).monotone h)
  have h3 : (0 : ℝ) ≤ u p (v p l') - u p (v p l) :=
    sub_nonneg.2 ((hum p).monotone ((hvm p).monotone h))
  calc l' - l ≤ C * (C * (u p (v p l') - u p (v p l))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
    _ = (C * C : ℝ≥0) * (u p (v p l') - u p (v p l)) := by
        rw [NNReal.coe_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right _ _)) h3

/-- The interpolation between two bilipschitz families at bounded distance. -/
theorem interpolate (hu : IsBilipschitzFamily u) (hv : IsBilipschitzFamily v) {w : P → ℝ}
    {D : ℝ≥0} (hw : LipschitzWith D w) (hw1 : ∀ p, w p ∈ Icc (0 : ℝ) 1) {B : ℝ≥0}
    (hB : ∀ p l, |v p l - u p l| ≤ B) :
    IsBilipschitzFamily fun p l => (1 - w p) * u p l + w p * v p l := by
  have hum := hu.strictMono
  have hvm := hv.strictMono
  obtain ⟨C, ⟨hC, hC'⟩, hD, hD'⟩ := hu.exists_common hv
  refine ⟨C + D * B, LipschitzWith.of_dist_le_mul fun q q' => ?_, fun p l l' h => ?_⟩
  · have h1 : |u q.1 q.2 - u q'.1 q'.2| ≤ C * dist q q' := hC.dist_le_mul q q'
    have h2 : |v q.1 q.2 - v q'.1 q'.2| ≤ C * dist q q' := hD.dist_le_mul q q'
    have h3 : |w q.1 - w q'.1| ≤ D * dist q q' :=
      (hw.dist_le_mul q.1 q'.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) D.coe_nonneg)
    obtain ⟨h4, h5⟩ := hw1 q.1
    have h6 : |(1 - w q.1) * (u q.1 q.2 - u q'.1 q'.2) + w q.1 * (v q.1 q.2 - v q'.1 q'.2)| ≤
        C * dist q q' := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h4, abs_of_nonneg (sub_nonneg.2 h5)]
      nlinarith
    have h7 : |(w q.1 - w q'.1) * (v q'.1 q'.2 - u q'.1 q'.2)| ≤ D * dist q q' * B := by
      rw [abs_mul]
      exact mul_le_mul h3 (hB _ _) (abs_nonneg _) (by positivity)
    rw [Real.dist_eq, show (1 - w q.1) * u q.1 q.2 + w q.1 * v q.1 q.2 -
      ((1 - w q'.1) * u q'.1 q'.2 + w q'.1 * v q'.1 q'.2) =
      ((1 - w q.1) * (u q.1 q.2 - u q'.1 q'.2) + w q.1 * (v q.1 q.2 - v q'.1 q'.2)) +
        (w q.1 - w q'.1) * (v q'.1 q'.2 - u q'.1 q'.2) by ring, NNReal.coe_add, NNReal.coe_mul]
    exact (abs_add_le _ _).trans ((add_le_add h6 h7).trans_eq (by ring))
  · obtain ⟨h4, h5⟩ := hw1 p
    have h1 := hC' p l l' h
    have h2 := hD' p l l' h
    have h3 : 0 ≤ (1 - w p) * (u p l' - u p l) + w p * (v p l' - v p l) :=
      add_nonneg (mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 ((hum p).monotone h)))
        (mul_nonneg h4 (sub_nonneg.2 ((hvm p).monotone h)))
    rw [show (1 - w p) * u p l' + w p * v p l' - ((1 - w p) * u p l + w p * v p l) =
      (1 - w p) * (u p l' - u p l) + w p * (v p l' - v p l) by ring, NNReal.coe_add, add_mul]
    have h6 : 0 ≤ (D * B : ℝ≥0) * ((1 - w p) * (u p l' - u p l) + w p * (v p l' - v p l)) :=
      mul_nonneg (NNReal.coe_nonneg _) h3
    nlinarith

/-- The inverse functions of a bilipschitz family are a Lipschitz family. -/
theorem exists_inverse (hu : IsBilipschitzFamily u) :
    ∃ V : P → ℝ → ℝ, (∀ p s, u p (V p s) = s) ∧ (∀ p l, V p (u p l) = l) ∧
      ∃ C : ℝ≥0, LipschitzWith C fun q : P × ℝ => V q.1 q.2 := by
  have hinj := fun p => (hu.strictMono p).injective
  have hcont := hu.continuous
  obtain ⟨C, hC, hl⟩ := hu
  have hsurj : ∀ p, Function.Surjective (u p) := fun p s => by
    have hC : (0 : ℝ) < C := by
      refine C.coe_nonneg.lt_of_ne' fun h0 => ?_
      have := hl p 0 1 zero_le_one
      rw [h0] at this
      norm_num at this
    refine mem_range_of_exists_le_of_exists_ge (hcont.comp (Continuous.prodMk_right p))
      ⟨-(C * |s - u p 0|), ?_⟩ ⟨C * |s - u p 0|, ?_⟩
    · have h := hl p (-(C * |s - u p 0|)) 0 (neg_nonpos.2 (by positivity))
      have h1 : |s - u p 0| ≤ u p 0 - u p (-(C * |s - u p 0|)) :=
        le_of_mul_le_mul_left (by linarith) hC
      exact (by linarith [neg_abs_le (s - u p 0)] : u p (-(C * |s - u p 0|)) ≤ s)
    · have h := hl p 0 (C * |s - u p 0|) (by positivity)
      have h1 : |s - u p 0| ≤ u p (C * |s - u p 0|) - u p 0 :=
        le_of_mul_le_mul_left (by linarith) hC
      exact (by linarith [le_abs_self (s - u p 0)] : s ≤ u p (C * |s - u p 0|))
  have habs : ∀ p l l', |l' - l| ≤ C * |u p l' - u p l| := fun p l l' => by
    rcases le_total l l' with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hl p l l' h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) C.coe_nonneg)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact (hl p l' l h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) C.coe_nonneg)
  choose V hV using hsurj
  refine ⟨V, hV, fun p l => hinj p (hV p _), C + C * C,
    LipschitzWith.of_dist_le_mul fun q q' => ?_⟩
  have h1 := habs q.1 (V q'.1 q'.2) (V q.1 q.2)
  have h2 : |u q.1 (V q.1 q.2) - u q.1 (V q'.1 q'.2)| ≤ dist q q' + C * dist q q' := by
    have h3 := hC.dist_le_mul (q'.1, V q'.1 q'.2) (q.1, V q'.1 q'.2)
    have h4 : |q.2 - q'.2| ≤ dist q q' := le_max_right _ _
    have h5 : dist (q'.1, V q'.1 q'.2) (q.1, V q'.1 q'.2) ≤ dist q q' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact le_max_left _ _
    rw [Real.dist_eq, hV] at h3
    rw [hV]
    exact (abs_sub_le _ q'.2 _).trans (add_le_add h4
      (h3.trans (mul_le_mul_of_nonneg_left h5 C.coe_nonneg)))
  rw [Real.dist_eq]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 C.coe_nonneg).trans (le_of_eq ?_))
  rw [NNReal.coe_add, NNReal.coe_mul]
  ring

/-- The inverse functions of a bilipschitz family. -/
noncomputable def inverse (hu : IsBilipschitzFamily u) : P → ℝ → ℝ := hu.exists_inverse.choose

theorem apply_inverse (hu : IsBilipschitzFamily u) (p : P) (s : ℝ) : u p (hu.inverse p s) = s :=
  hu.exists_inverse.choose_spec.1 p s

theorem inverse_apply (hu : IsBilipschitzFamily u) (p : P) (l : ℝ) : hu.inverse p (u p l) = l :=
  hu.exists_inverse.choose_spec.2.1 p l

theorem exists_lipschitzWith_inverse (hu : IsBilipschitzFamily u) :
    ∃ C : ℝ≥0, LipschitzWith C fun q : P × ℝ => hu.inverse q.1 q.2 :=
  hu.exists_inverse.choose_spec.2.2

/-- A homeomorphism of the line that is Lipschitz with its inverse, as a constant family. -/
theorem of_orderIso {e : ℝ ≃o ℝ} {C : ℝ≥0} (h : LipschitzWith C e) (h' : LipschitzWith C e.symm) :
    IsBilipschitzFamily fun _ : P => (e : ℝ → ℝ) := by
  refine ⟨C, (h.comp (LipschitzWith.prod_snd (α := P))).weaken (by simp), fun _ l l' hl => ?_⟩
  have h1 := h'.dist_le_mul (e l') (e l)
  rw [e.symm_apply_apply, e.symm_apply_apply, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.2 hl), abs_of_nonneg (sub_nonneg.2 (e.monotone hl))] at h1
  exact h1

end IsBilipschitzFamily

/-- A family on a box that is Lipschitz and increases at a positive rate extends to a bilipschitz
family, by translations beyond the box. -/
theorem exists_isBilipschitzFamily {h : ℝ → ℝ → ℝ → ℝ} {L : ℝ≥0} {a b r : ℝ} (hab : a ≤ b)
    (hr : -r ≤ r) (h1 : LipschitzOnWith L (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ Icc (-r) r ×ˢ Icc (-r) r))
    (h2 : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-r) r, ∀ l ∈ Icc (-r) r, ∀ l' ∈ Icc (-r) r, l ≤ l' →
      l' - l ≤ L * (h t y l' - h t y l)) :
    ∃ (H : ℝ × ℝ → ℝ → ℝ) (d : ℝ → ℝ), IsBilipschitzFamily H ∧ (∀ l, d l ∈ Icc (-r) r) ∧
      (∀ l ∈ Icc (-r) r, d l = l) ∧
      ∀ t ∈ Icc a b, ∀ y ∈ Icc (-r) r, ∀ l, H (t, y) l = h t y (d l) + (l - d l) := by
  set c : ℝ → Icc a b := projIcc a b hab
  set d : ℝ → Icc (-r) r := projIcc (-r) r hr
  have hc : LipschitzWith 1 fun t => (c t : ℝ) := LipschitzWith.subtype_val _ |>.comp (.projIcc hab)
    |>.weaken (by simp)
  have hd : LipschitzWith 1 fun t => (d t : ℝ) := LipschitzWith.subtype_val _ |>.comp (.projIcc hr)
    |>.weaken (by simp)
  have hbox : LipschitzWith 1 fun q : (ℝ × ℝ) × ℝ =>
      ((c q.1.1 : ℝ), (d q.1.2 : ℝ), (d q.2 : ℝ)) := by
    refine ((hc.comp (LipschitzWith.prod_fst.comp .prod_fst)).prodMk
      ((hd.comp (LipschitzWith.prod_snd.comp .prod_fst)).prodMk (hd.comp .prod_snd))).weaken ?_
    simp
  have hdm : ∀ l l', l ≤ l' → (d l : ℝ) ≤ d l' ∧ l - d l ≤ l' - d l' := fun l l' h => by
    simp only [d, coe_projIcc]
    refine ⟨by gcongr, ?_⟩
    rcases max_cases (-r) (min r l) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (-r) (min r l') with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases r l with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases min_cases r l' with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> linarith
  refine ⟨fun p l => h (c p.1) (d p.2) (d l) + (l - d l), fun l => d l,
    ⟨L + 1 + 1, ?_, fun p l l' hl => ?_⟩, fun l => (d l).2,
    fun l hl => by simp only [d, projIcc_of_mem hr hl], fun t ht y hy l => ?_⟩
  · have h3 : LipschitzWith L fun q : (ℝ × ℝ) × ℝ => h (c q.1.1) (d q.1.2) (d q.2) :=
      ((lipschitzOnWith_univ.1 (h1.comp (lipschitzOnWith_univ.2 hbox) fun q _ =>
        ⟨(c q.1.1).2, (d q.1.2).2, (d q.2).2⟩))).weaken (by simp)
    have h4 : LipschitzWith 1 fun q : (ℝ × ℝ) × ℝ => (d q.2 : ℝ) :=
      (hd.comp (LipschitzWith.prod_snd (α := ℝ × ℝ))).weaken (by simp)
    have h5 : LipschitzWith 1 fun q : (ℝ × ℝ) × ℝ => q.2 := LipschitzWith.prod_snd
    have h6 := LipschitzWith.add (E := ℝ) h3 (LipschitzWith.sub (E := ℝ) h5 h4)
    rwa [← add_assoc] at h6
  · obtain ⟨h3, h4⟩ := hdm l l' hl
    have h5 := h2 _ (c p.1).2 _ (d p.2).2 _ (d l).2 _ (d l').2 h3
    have h6 : 0 ≤ h (c p.1) (d p.2) (d l') - h (c p.1) (d p.2) (d l) := by
      by_contra h7
      have h8 : (d l' : ℝ) = d l := le_antisymm (sub_nonpos.1 (h5.trans
        (mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg (not_le.1 h7).le))) h3
      exact h7 (by rw [h8, sub_self])
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_one]
    nlinarith [L.coe_nonneg]
  · simp only [c, d, projIcc_of_mem hab ht, projIcc_of_mem hr hy]

end FurtherProofs.TautFoliation
