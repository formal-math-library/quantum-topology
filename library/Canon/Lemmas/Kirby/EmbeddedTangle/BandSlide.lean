/-
Slides along long bands.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ClosedComponents
import Canon.Lemmas.Kirby.EmbeddedTangle.Finger
import Canon.Lemmas.Kirby.EmbeddedTangle.SlideInPiece

/-!
# Slides of Kirby tangles along long bands

A component of a Kirby tangle slides over another one, which is closed, along any band to which the
blackboard framing is normal.  Near the component that slides the band may pass through disks.  Such
a slide is a composition of 2-deformations: the component first follows the band, by isotopies and
by pushes through the disks, until it is close to a parallel of the closed component.

## Main definitions

* `Kirby.CubeTangle.IsBandSlide`: slides along bands.

## Main results

* `Kirby.CubeTangle.IsBandSlide.twoEquivalent`: they are compositions of 2-deformations.
-/

open Set Function Filter Metric Topology Manifold TangleB
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K K' M : CubeTangle X Y} {a b : ℝ × ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ}

/-- A part of a flat piece is flat. -/
theorem IsFlatPiece.mono {p : ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : Set (ℝ × ℝ)} (h : IsFlatPiece p R)
    (hR : R' ⊆ R) : IsFlatPiece p R' :=
  ⟨h.1, h.2.1.mono hR, h.2.2.1.mono_left hR, fun q hq => h.2.2.2 q (hR hq)⟩

/-- **Slides along bands**, the 2-deformation (d).  The band `b`, to which the blackboard framing is
normal, leads from a parallel of a closed component of `K`, which is the line `x = -1`, to the
component that slides, which is the line `x = 6`.  The line `x = -3` belongs to the closed
component.  Near the component that slides the band may pass through disks.  In `K'` this component
follows the band, along the curve `x = f y`, and it is joined to the parallel by a maximum and a
minimum. -/
structure IsBandSlide (K K' : CubeTangle X Y) (a b : ℝ × ℝ → ℝ × ℝ × ℝ) (f : ℝ → ℝ) : Prop where
  isParallel : K.IsParallel a
  isFlatPiece : IsFlatPiece b (Icc (-5, -3) (7, 3))
  disjoint_dotted : Disjoint K.dotted (b '' Icc (-5, -3) (7, 3))
  mem_undotted_iff : ∀ q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3), b q ∈ K.undotted ↔ q.1 = -3 ∨ q.1 = 6
  of_mem_disk : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ q ∈ Icc (-5, -3) (7, 3),
    K.toKirbyTangle.disk i w = b q → q.1 ∈ Ioo 5 6 ∧
      fderiv ℝ b q (1, 0) ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w) ∧
        ∀ y ∈ Icc (-3 : ℝ) 3, b (q.1, y) ∈ K.toKirbyTangle.disk i '' closedBall 0 1
  apply_eq : ∀ t, |t| ≤ 3 / 2 → ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) = b (2 * u - 3, 2 * t)
  apply_notMem : ∀ t ∈ Ioo (3 / 2 : ℝ) (5 / 2), ∀ u ∈ Icc (0 : ℝ) 1,
    a (t, u) ∉ b '' Icc (-5, -3) (7, 3)
  contDiff : ContDiff ℝ ∞ f
  eq_one : ∀ y, |y| ≤ 2 → f y = 1
  eq_six : ∀ y, 5 / 2 ≤ |y| → f y = 6
  deriv_pos : ∀ y, |y| ∈ Ioo 2 (5 / 2) → 0 < y * deriv f y
  disks_eq : K'.disks = K.disks
  undotted_eq : K'.undotted =
    (K.undotted ∪ range fun t => a (t, 1)) \ b '' Icc (-5, -3) (7, 3) ∪
      b '' {q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3) |
        q.1 = -3 ∨ q ∈ turns ∨ 2 ≤ |q.2| ∧ (q.1 = -1 ∨ q.1 = f q.2)}

namespace IsBandSlide

/-- The edges of the band lie between its ends. -/
theorem apply_mem_Icc (h : IsBandSlide K K' a b f) (y : ℝ) : f y ∈ Icc 1 6 := by
  have key : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ y, |y| ≤ 2 → g y = 1) →
      (∀ y, 5 / 2 ≤ |y| → g y = 6) → (∀ y, |y| ∈ Ioo 2 (5 / 2) → 0 < y * deriv g y) →
      ∀ y, 0 ≤ y → g y ∈ Icc 1 6 := fun {g} hg hg1 hg6 hg' y hy => by
    have h1 : MonotoneOn g (Icc 2 (5 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      hg.continuous.continuousOn (hg.differentiable (by simp)).differentiableOn fun y hy => by
        rw [interior_Icc] at hy
        have h0 : 0 < y := two_pos.trans hy.1
        exact (pos_of_mul_pos_right (hg' y (by rwa [abs_of_pos h0])) h0.le).le
    have h2 : g 2 = 1 := hg1 2 (by norm_num)
    have h5 : g (5 / 2) = 6 := hg6 _ (by norm_num)
    rcases le_or_gt y 2 with h3 | h3
    · rw [hg1 y (by rwa [abs_of_nonneg hy])]
      norm_num
    rcases le_or_gt (5 / 2) y with h4 | h4
    · rw [hg6 y (by rwa [abs_of_nonneg hy])]
      norm_num
    · rw [← h2, ← h5]
      exact ⟨h1 (by norm_num) ⟨h3.le, h4.le⟩ h3.le, h1 ⟨h3.le, h4.le⟩ (by norm_num) h4.le⟩
  rcases le_total 0 y with hy | hy
  · exact key h.contDiff h.eq_one h.eq_six h.deriv_pos y hy
  · have h1 := key (g := fun y => f (-y)) (h.contDiff.comp contDiff_neg)
      (fun y hy => h.eq_one _ (by rwa [abs_neg])) (fun y hy => h.eq_six _ (by rwa [abs_neg]))
      (fun y hy => by
        rw [deriv_comp_neg, mul_neg, ← neg_mul]
        exact h.deriv_pos _ (by rwa [abs_neg])) (-y) (neg_nonneg.2 hy)
    simpa using h1

/-- The annulus of the parallel meets the band between the lines `x = -3` and `x = -1`. -/
theorem fst_eq_of_apply_eq (h : IsBandSlide K K' a b f) {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ} (hq : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3)) (e : a (t, u) = b q) :
    q.1 = 2 * u - 3 := by
  obtain ⟨t', ht', e'⟩ := Function.Periodic.exists_mem_Ico (f := fun t => a (t, u))
    (fun t => h.isParallel.2.1 t u) four_pos t (-(3 / 2))
  rcases le_or_gt t' (3 / 2) with h1 | h1
  · have h2 := h.apply_eq t' (abs_le.2 ⟨ht'.1, h1⟩) u hu
    have h3 : q = (2 * u - 3, 2 * t') := by
      refine h.isFlatPiece.2.1 hq ?_ (by rw [← e, e', h2])
      constructor <;> constructor <;> simp only <;> linarith [hu.1, hu.2, ht'.1]
    rw [h3]
  · exact absurd ⟨q, hq, by rw [← e, e']⟩ (h.apply_notMem t' ⟨h1, by linarith [ht'.2]⟩ u hu)

/-- In the band the parallel is the line `x = -1`. -/
theorem mem_range_iff (h : IsBandSlide K K' a b f) {q : ℝ × ℝ}
    (hq : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3)) : b q ∈ (range fun t => a (t, 1)) ↔ q.1 = -1 := by
  constructor
  · rintro ⟨t, e⟩
    rw [h.fst_eq_of_apply_eq (by simp) hq e]
    norm_num
  · intro h1
    refine ⟨q.2 / 2, (h.apply_eq _ ?_ 1 (by simp)).trans (congrArg b (Prod.ext ?_ ?_))⟩
    · rw [abs_div, abs_two]
      linarith [abs_le.2 ⟨hq.1.2, hq.2.2⟩]
    · rw [h1]
      norm_num
    · exact mul_div_cancel₀ _ two_ne_zero

/-! ### The component that slides follows the band -/

/-- Outside of the band the component that slides does not move. -/
theorem mem_undotted_iff_of_notMem {R : Set (ℝ × ℝ)}
    (hM : M.undotted = K.undotted \ b '' R ∪ b '' {q ∈ R | q.1 = f q.2}) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ b '' R) : p ∈ M.undotted ↔ p ∈ K.undotted := by
  rw [hM, mem_union, or_iff_left fun h => hp (image_mono (fun q hq => hq.1) h)]
  exact and_iff_left hp

/-- The component that slides follows the band. -/
theorem mem_undotted_iff' (h : IsBandSlide K K' a b f)
    (hM : M.undotted = K.undotted \ b '' Icc (0, -3) (7, 3) ∪
      b '' {q ∈ Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) | q.1 = f q.2}) {q : ℝ × ℝ}
    (hq : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3)) : b q ∈ M.undotted ↔ q.1 = -3 ∨ q.1 = f q.2 := by
  have hR : Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) ⊆ Icc (-5, -3) (7, 3) :=
    Icc_subset_Icc_left (by constructor <;> norm_num)
  have hi := h.isFlatPiece.2.1
  have h1 := (h.apply_mem_Icc q.2).1
  by_cases h0 : 0 ≤ q.1
  · have hq' : q ∈ Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) := ⟨⟨h0, hq.1.2⟩, hq.2⟩
    rw [hM, mem_union, or_iff_right fun h2 => h2.2 ⟨q, hq', rfl⟩,
      hi.mem_image_iff (fun q hq => hR hq.1) hq, or_iff_right (by linarith)]
    exact and_iff_right hq'
  · rw [mem_undotted_iff_of_notMem hM, h.mem_undotted_iff q hq, or_iff_left (by linarith),
      or_iff_left (by linarith)]
    rintro ⟨q', hq', e⟩
    exact h0 (hi (hR hq') hq e ▸ hq'.1.1)

/-- When the component that slides follows the band, the annulus of the parallel is not touched. -/
theorem isParallel' (h : IsBandSlide K K' a b f) (hMd : M.disks = K.disks)
    (hM : M.undotted = K.undotted \ b '' Icc (0, -3) (7, 3) ∪
      b '' {q ∈ Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) | q.1 = f q.2}) : M.IsParallel a := by
  have ha : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∉ b '' Icc (0, -3) (7, 3) := by
    rintro t u hu ⟨q, hq, e⟩
    linarith [h.fst_eq_of_apply_eq hu ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩ e.symm, hq.1.1, hu.2]
  have hK := h.isParallel.2.2.2.1
  refine h.isParallel.carried (.refl _) (fun t u hu => ⟨1, one_ne_zero, ?_⟩) ?_ ?_ ?_
  · rw [fderiv_fun_id]
    rfl
  · rw [image_id', image_id', ← hK]
    ext p
    refine and_congr_left ?_
    rintro ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
    exact mem_undotted_iff_of_notMem hM (ha t u hu)
  · simpa only [image_id'] using hMd
  · rw [image_id']
    refine mem_closedComponents_of_isClosed h.isParallel.2.2.1 ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact (mem_undotted_iff_of_notMem hM (ha t 0 (by simp))).2 (hK.superset ⟨t, rfl⟩).1
    · obtain ⟨-, -, -, U, hU, hC⟩ :=
        K.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.1 h.isParallel.2.2.1
      have hR : IsClosed (b '' Icc (0, -3) (7, 3)) :=
        (isCompact_Icc.image h.isFlatPiece.1.continuous).isClosed
      convert M.isCompact_undotted.isClosed.sdiff (hU.sdiff hR) using 1
      ext p
      refine and_congr_right fun hp => not_congr ?_
      by_cases h1 : p ∈ b '' Icc (0, -3) (7, 3)
      · refine iff_of_false ?_ fun h2 => h2.2 h1
        rintro ⟨t, rfl⟩
        exact ha t 0 (by simp) h1
      · rw [← hC]
        exact ⟨fun h2 => ⟨h2.2, h1⟩, fun h2 => ⟨(mem_undotted_iff_of_notMem hM h1).1 hp, h2.1⟩⟩

/-- Near the interior of the left part of the band the tangle lies in the band. -/
theorem isClosed_diff (h : IsBandSlide K K' a b f)
    (hM : M.undotted = K.undotted \ b '' Icc (0, -3) (7, 3) ∪
      b '' {q ∈ Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) | q.1 = f q.2}) :
    IsClosed (M.undotted \ b '' (Ioo (-5) 5 ×ˢ Ioo (-3) 3)) := by
  have hi := h.isFlatPiece.2.1
  have hb := h.isFlatPiece.1.continuous
  have key : ∀ g : ℝ → ℝ, Continuous g → (∀ y ∈ Icc (-3 : ℝ) 3, g y ∈ Icc (-5) 7 ∧
      (g y = -3 ∨ g y = f y)) → IsClosed (M.undotted \ (fun y => b (g y, y)) '' Ioo (-3) 3) :=
      fun g hg hgI => by
    have h1 : ∀ y ∈ Icc (-3 : ℝ) 3, (g y, y) ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3) := fun y hy =>
      ⟨⟨(hgI y hy).1.1, hy.1⟩, (hgI y hy).1.2, hy.2⟩
    refine M.toKirbyTangle.toTangleB.isClosed_carrier_sdiff (by norm_num)
      (hb.comp (hg.prodMk continuous_id)).continuousOn (fun y hy y' hy' e =>
        congrArg Prod.snd (hi (h1 y hy) (h1 y' hy') e)) ?_ fun y hy => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (h.mem_undotted_iff' hM (h1 y hy)).2 (hgI y hy).2
    · rw [M.width_eq, M.height_eq]
      exact h.isFlatPiece.2.2.1 (h1 y hy)
  have hf : ∀ y ∈ Icc (-3 : ℝ) 3, (f y, y) ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3) := fun y hy =>
    ⟨⟨by linarith [(h.apply_mem_Icc y).1], hy.1⟩, by linarith [(h.apply_mem_Icc y).2], hy.2⟩
  have h1 := key (fun _ => -3) continuous_const fun y hy => ⟨by norm_num, Or.inl rfl⟩
  have h2 := key f h.contDiff.continuous fun y hy =>
    ⟨⟨(hf y hy).1.1, (hf y hy).2.1⟩, Or.inr rfl⟩
  have h3 : IsClosed ((fun y => b (f y, y)) '' (Icc (-3) 3 ∩ {y | 5 ≤ f y})) :=
    ((isCompact_Icc.inter_right (isClosed_le continuous_const h.contDiff.continuous)).image
      (hb.comp (h.contDiff.continuous.prodMk continuous_id))).isClosed
  convert h1.inter (h2.union h3) using 1
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact hn ⟨(-3, y), ⟨by norm_num, hy⟩, rfl⟩
    · by_cases h4 : p ∈ (fun y => b (f y, y)) '' Ioo (-3) 3
      · obtain ⟨y, hy, rfl⟩ := h4
        refine Or.inr ⟨y, ⟨Ioo_subset_Icc_self hy, ?_⟩, rfl⟩
        by_contra h5
        exact hn ⟨(f y, y), ⟨⟨by linarith [(h.apply_mem_Icc y).1], not_le.1 h5⟩, hy⟩, rfl⟩
      · exact Or.inl ⟨hp, h4⟩
  · rintro ⟨⟨hp, h4⟩, h5⟩
    refine ⟨hp, ?_⟩
    rintro ⟨q, hq, rfl⟩
    have hqR : q ∈ Icc ((-5 : ℝ), (-3 : ℝ)) (7, 3) :=
      ⟨⟨hq.1.1.le, hq.2.1.le⟩, by linarith [hq.1.2], hq.2.2.le⟩
    rcases (h.mem_undotted_iff' hM hqR).1 hp with h6 | h6
    · exact h4 ⟨q.2, hq.2, by simp only [← h6]⟩
    · rcases h5 with h5 | ⟨y, ⟨hy, hy'⟩, e⟩
      · exact h5.2 ⟨q.2, hq.2, by simp only [← h6]⟩
      · obtain rfl := hi (hf y hy) hqR e
        exact hy'.not_gt hq.1.2

/-- When the component that slides has followed the band, a slide in a flat piece remains. -/
theorem undotted_eq' (h : IsBandSlide K K' a b f)
    (hM : M.undotted = K.undotted \ b '' Icc (0, -3) (7, 3) ∪
      b '' {q ∈ Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) | q.1 = f q.2}) :
    K'.undotted = (M.undotted ∪ range fun t => a (t, 1)) \ b '' Icc (-4, -2) (4, 2) ∪
      b '' {q ∈ Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2) | q.1 = -3 ∨ q ∈ turns} := by
  have hR : Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) ⊆ Icc (-5, -3) (7, 3) :=
    Icc_subset_Icc_left (by constructor <;> norm_num)
  have hS : Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2) ⊆ Icc (-5, -3) (7, 3) :=
    Icc_subset_Icc (by constructor <;> norm_num) (by constructor <;> norm_num)
  rw [h.undotted_eq]
  ext p
  by_cases hp : p ∈ b '' Icc (-5, -3) (7, 3)
  · obtain ⟨q, hq, rfl⟩ := hp
    have him : ∀ {T : Set (ℝ × ℝ)}, T ⊆ Icc (-5, -3) (7, 3) → (b q ∈ b '' T ↔ q ∈ T) :=
      fun hT => h.isFlatPiece.2.1.mem_image_iff hT hq
    rw [mem_union, mem_union, Set.mem_sdiff, Set.mem_sdiff, him Subset.rfl, him (sep_subset _ _),
      him hS, him ((sep_subset _ _).trans hS), mem_union, mem_union, h.mem_undotted_iff' hM hq,
      h.mem_range_iff hq]
    refine (or_iff_right fun h => h.2 hq).trans ((and_iff_right hq).trans ?_)
    by_cases hqS : q ∈ Icc ((-4 : ℝ), (-2 : ℝ)) (4, 2)
    · refine Iff.trans ?_ ((or_iff_right fun h => h.2 hqS).trans (and_iff_right hqS)).symm
      have h3 : |q.2| ≤ 2 := abs_le.2 ⟨hqS.1.2, hqS.2.2⟩
      rw [h.eq_one _ h3]
      refine or_congr_right (or_iff_left_of_imp ?_)
      rintro ⟨h4, h5⟩
      rw [← Prod.mk.eta (p := q), mem_turns_iff (by linarith)]
      exact ⟨h3, h5⟩
    · refine Iff.trans ?_ ((or_iff_left fun h => hqS h.1).trans (and_iff_left hqS)).symm
      rcases lt_or_ge 2 |q.2| with h3 | h3
      · have h4 : q ∉ turns := fun h4 => (mem_Icc_of_mem_turns h4).2.1.not_gt h3
        simp only [h4, h3.le, true_and, false_or]
        rw [or_assoc, or_comm (a := q.1 = -1)]
      · have h4 : ¬|q.1| ≤ 4 := fun h4 => hqS
          ⟨⟨(abs_le.1 h4).1, (abs_le.1 h3).1⟩, (abs_le.1 h4).2, (abs_le.1 h3).2⟩
        have h5 : ∀ {c : ℝ}, |c| ≤ 4 → q.1 ≠ c := fun hc h5 => h4 (h5 ▸ hc)
        have h6 : q ∉ turns := fun h6 =>
          h4 ((abs_le.2 (mem_Icc_of_mem_turns h6).1).trans (by norm_num))
        simp only [h.eq_one _ h3, h6, h5 (c := -3) (by norm_num), h5 (c := -1) (by norm_num),
          h5 (c := 1) (by norm_num), or_false, and_false]
  · have h2 : p ∉ b '' Icc (-4, -2) (4, 2) := fun h => hp (image_mono hS h)
    rw [mem_union, mem_union, or_iff_left fun h => hp (image_mono (fun q hq => hq.1) h),
      or_iff_left fun h => h2 (image_mono (fun q hq => hq.1) h), Set.mem_sdiff, Set.mem_sdiff,
      and_iff_left hp, and_iff_left h2, mem_union, mem_union,
      mem_undotted_iff_of_notMem hM fun h => hp (image_mono hR h)]

/-- The component that slides follows the band, by isotopies and by pushes through disks. -/
theorem exists_isSlideIn (h : IsBandSlide K K' a b f) :
    ∃ M : CubeTangle X Y, K.TwoEquivalent M ∧ IsSlideIn M K' a b := by
  have hR : Icc ((0 : ℝ), (-3 : ℝ)) (7, 3) ⊆ Icc (-5, -3) (7, 3) :=
    Icc_subset_Icc_left (by constructor <;> norm_num)
  have hR' : Icc ((-5 : ℝ), (-3 : ℝ)) (5, 3) ⊆ Icc (-5, -3) (7, 3) :=
    Icc_subset_Icc_right (by constructor <;> norm_num)
  obtain ⟨M, hKM, hMd, hMu⟩ := exists_finger (K := K) rfl (h.isFlatPiece.mono hR)
    (h.disjoint_dotted.mono_right (image_mono hR)) (by
      ext p
      constructor
      · rintro ⟨hp, q, hq, rfl⟩
        exact ⟨q, ⟨hq, ((h.mem_undotted_iff q (hR hq)).1 hp).resolve_left (by linarith [hq.1.1])⟩,
          rfl⟩
      · rintro ⟨q, ⟨hq, h1⟩, rfl⟩
        exact ⟨(h.mem_undotted_iff q (hR hq)).2 (Or.inr h1), q, hq, rfl⟩)
    (fun i w hw q hq e => h.of_mem_disk i w hw q (hR hq) e) h.contDiff h.eq_one h.eq_six h.deriv_pos
  refine ⟨M, hKM, h.isParallel' hMd hMu, h.isFlatPiece.mono hR', fun Δ hΔ => ?_,
    h.isClosed_diff hMu, fun q hq => ?_, h.apply_eq,
    fun t ht u hu h1 => h.apply_notMem t ht u hu (image_mono hR' h1), h.disks_eq.trans hMd.symm,
    h.undotted_eq' hMu⟩
  · rw [hMd] at hΔ
    obtain ⟨i, rfl⟩ := hΔ
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨q, hq, e⟩
    exact (h.of_mem_disk i w hw q (hR' hq) e.symm).1.1.not_ge hq.2.1
  · rw [h.mem_undotted_iff' hMu (Icc_subset_Icc (by constructor <;> norm_num)
      (by constructor <;> norm_num) hq), h.eq_one _ (abs_le.2 ⟨hq.1.2, hq.2.2⟩)]

/-- **Slides along bands** are compositions of 2-deformations. -/
theorem twoEquivalent (h : IsBandSlide K K' a b f) : K.TwoEquivalent K' := by
  obtain ⟨M, hKM, hM⟩ := h.exists_isSlideIn
  obtain ⟨L, L', hL, hL', hs⟩ := hM.exists_isSlide
  have h1 : L.TwoEquivalent L' := .rel _ _ (Or.inr (Or.inr (Or.inr hs)))
  exact hKM.trans _ _ _ (hL.twoEquivalent.trans _ _ _ (h1.trans _ _ _ (hL'.twoEquivalent.symm _ _)))

end IsBandSlide

end Kirby.CubeTangle

end
