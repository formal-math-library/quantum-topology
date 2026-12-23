/-
Lipschitz functions of the plane that are linear on segments meeting in common ends.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# Interpolation along segments

Finitely many segments of the plane, some of which may be points, are a segment system if two of
them meet only in common ends and a point lies on no other one.  Values in `[0, 1]` at their ends
extend to a Lipschitz function of the plane with values in `[0, 1]` that is linear on each segment.

* `FloerLinks.SmallMove.IsSegmentSystem`: the condition.
* `FloerLinks.SmallMove.IsSegmentSystem.exists_interpolation`: the function.
-/

noncomputable section

open Set AffineMap

open scoped NNReal

namespace FloerLinks.SmallMove

/-- Segments from `a i` to `b i`, some maybe points, that meet only in common ends; a point lies
on no other segment. -/
structure IsSegmentSystem {T : Type*} (a b : T → ℝ × ℝ) : Prop where
  /-- Two segments meet only in common ends. -/
  meet : ∀ i j, i ≠ j → segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆
    ({a i, b i} : Set (ℝ × ℝ)) ∩ {a j, b j}
  /-- A point is on no other segment. -/
  point : ∀ i j, i ≠ j → a i = b i → a i ∉ segment ℝ (a j) (b j)

/-- A segment read from either of its ends. -/
theorem exists_from_end {a b p : ℝ × ℝ} (w : ℝ × ℝ → ℝ) (hp : p = a ∨ p = b) :
    ∃ q, ({p, q} : Set (ℝ × ℝ)) = {a, b} ∧ segment ℝ p q = segment ℝ a b ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, lineMap a b s = lineMap p q s' ∧
        (1 - s) * w a + s * w b = (1 - s') * w p + s' * w q := by
  rcases hp with rfl | rfl
  · exact ⟨b, rfl, rfl, fun s hs => ⟨s, hs, rfl, rfl⟩⟩
  · refine ⟨a, pair_comm _ _, segment_symm ℝ _ _, fun s hs =>
      ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, (lineMap_apply_one_sub p a s).symm,
        by ring⟩⟩

/-- Two segments from one point that meet in common ends only part linearly from it. -/
theorem exists_parting {p q r : ℝ × ℝ} (hq : p ≠ q) (hr : p ≠ r)
    (h : segment ℝ p q ∩ segment ℝ p r ⊆ ({p, q} : Set (ℝ × ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c * (s + t) ≤ ‖lineMap p q s - lineMap p r t‖ := by
  set f : ℝ → ℝ := fun l => ‖l • (q - p) - (1 - l) • (r - p)‖ with hf
  have hc : ContinuousOn f (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    simp only [hf]
    fun_prop
  obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hc
  have hpos : 0 < f l := by
    rw [hf, norm_pos_iff, ne_eq, sub_eq_zero]
    intro he
    have hx : lineMap p q l = lineMap p r (1 - l) := by
      simp only [lineMap_apply_module']
      rw [he]
    have hmem : lineMap p q l ∈ ({p, q} : Set (ℝ × ℝ)) :=
      h ⟨segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hl,
        hx ▸ segment_eq_image_lineMap ℝ p r ▸
          mem_image_of_mem _ ⟨by linarith [hl.2], by linarith [hl.1]⟩⟩
    rcases hmem with e | e
    · obtain rfl := lineMap_injective ℝ hq (e.trans (lineMap_apply_zero p q).symm)
      exact hr (by simpa [eq_comm, sub_eq_zero] using he)
    · obtain rfl := lineMap_injective ℝ hq (e.trans (lineMap_apply_one p q).symm)
      simp [sub_eq_zero, hq.symm] at he
  refine ⟨f l, hpos, fun s hs t ht => ?_⟩
  rcases (add_nonneg hs.1 ht.1).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  have hu : s / (s + t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 (by linarith [ht.1])⟩
  calc f l * (s + t) ≤ f (s / (s + t)) * (s + t) := mul_le_mul_of_nonneg_right (hmin hu) h0.le
    _ = ‖lineMap p q s - lineMap p r t‖ := by
      rw [hf, mul_comm]
      nth_rw 1 [← abs_of_pos h0, ← Real.norm_eq_abs]
      rw [← norm_smul, lineMap_apply_module', lineMap_apply_module', smul_sub, smul_smul,
        smul_smul, mul_div_cancel₀ _ h0.ne', mul_one_sub, mul_div_cancel₀ _ h0.ne']
      congr 1
      module

variable {T : Type*} {a b : T → ℝ × ℝ}

/-- The values of two segments differ by at most a multiple of the distance. -/
theorem IsSegmentSystem.exists_bound (h : IsSegmentSystem a b) {w : ℝ × ℝ → ℝ}
    (hw : ∀ p, w p ∈ Icc (0 : ℝ) 1) (i j : T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |((1 - s) * w (a i) + s * w (b i)) - ((1 - t) * w (a j) + t * w (b j))| ≤
        L * ‖lineMap (a i) (b i) s - lineMap (a j) (b j) t‖ := by
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne (a i) (b i) with e | e
    · exact ⟨0, le_rfl, fun s _ t _ => by rw [← e, zero_mul, show (1 - s) * w (a i) + s * w (a i) -
        ((1 - t) * w (a i) + t * w (a i)) = 0 by ring, abs_zero]⟩
    · have hpos : 0 < ‖b i - a i‖ := norm_pos_iff.2 (sub_ne_zero.2 e.symm)
      refine ⟨‖b i - a i‖⁻¹, (inv_pos.2 hpos).le, fun s _ t _ => ?_⟩
      rw [show lineMap (a i) (b i) s - lineMap (a i) (b i) t = (s - t) • (b i - a i) by
        simp only [lineMap_apply_module']; module, norm_smul, Real.norm_eq_abs,
        mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one,
        show (1 - s) * w (a i) + s * w (b i) - ((1 - t) * w (a i) + t * w (b i)) =
          (s - t) * (w (b i) - w (a i)) by ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_iff.2
        ⟨by linarith [(hw (b i)).2, (hw (a i)).1], by linarith [(hw (a i)).2, (hw (b i)).1]⟩)
  by_cases hmeet : (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty
  · obtain ⟨p, hpi, hpj⟩ := hmeet
    obtain ⟨hi, hj⟩ := h.meet i j hij ⟨hpi, hpj⟩
    have hi' : a i ≠ b i := fun e => h.point i j hij e (by
      rw [← show p = a i from hi.elim id fun h' => h'.trans e.symm]
      exact hpj)
    have hj' : a j ≠ b j := fun e => h.point j i hij.symm e (by
      rw [← show p = a j from hj.elim id fun h' => h'.trans e.symm]
      exact hpi)
    obtain ⟨q, hq, hqs, hq'⟩ := exists_from_end w hi
    obtain ⟨r, hr, hrs, hr'⟩ := exists_from_end w hj
    have hpq : p ≠ q := by
      rintro rfl
      rw [pair_eq_singleton] at hq
      exact hi' ((eq_of_mem_singleton (hq.symm ▸ mem_insert _ _)).trans
        (eq_of_mem_singleton (hq.symm ▸ mem_insert_of_mem _ rfl)).symm)
    have hpr : p ≠ r := by
      rintro rfl
      rw [pair_eq_singleton] at hr
      exact hj' ((eq_of_mem_singleton (hr.symm ▸ mem_insert _ _)).trans
        (eq_of_mem_singleton (hr.symm ▸ mem_insert_of_mem _ rfl)).symm)
    obtain ⟨c, hc, hcb⟩ := exists_parting hpq hpr (by
      rw [hqs, hrs, hq]
      exact (h.meet i j hij).trans inter_subset_left)
    refine ⟨c⁻¹, (inv_pos.2 hc).le, fun s hs t ht => ?_⟩
    obtain ⟨s', hs', es, ev⟩ := hq' s hs
    obtain ⟨t', ht', et, ev'⟩ := hr' t ht
    rw [es, et, ev, ev', le_inv_mul_iff₀ hc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hcb s' hs' t' ht')
    rw [show (1 - s') * w p + s' * w q - ((1 - t') * w p + t' * w r) =
      s' * (w q - w p) - t' * (w r - w p) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      rw [abs_mul, abs_of_nonneg (by first | exact hs'.1 | exact ht'.1)] <;>
      refine mul_le_of_le_one_right (by first | exact hs'.1 | exact ht'.1)
        (abs_sub_le_iff.2 ⟨?_, ?_⟩) <;>
      linarith [(hw p).1, (hw p).2, (hw q).1, (hw q).2, (hw r).1, (hw r).2]
  · obtain ⟨x, hx, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ((nonempty_Icc.2 (zero_le_one' ℝ)).prod (nonempty_Icc.2 (zero_le_one' ℝ)))
      (f := fun x : ℝ × ℝ => ‖lineMap (a i) (b i) x.1 - lineMap (a j) (b j) x.2‖)
      (Continuous.continuousOn (by simp only [lineMap_apply_module]; fun_prop))
    have hpos : 0 < ‖lineMap (a i) (b i) x.1 - lineMap (a j) (b j) x.2‖ := by
      rw [norm_pos_iff, ne_eq, sub_eq_zero]
      exact fun e => hmeet ⟨_, segment_eq_image_lineMap ℝ (a i) (b i) ▸ mem_image_of_mem _ hx.1,
        e ▸ segment_eq_image_lineMap ℝ (a j) (b j) ▸ mem_image_of_mem _ hx.2⟩
    refine ⟨‖lineMap (a i) (b i) x.1 - lineMap (a j) (b j) x.2‖⁻¹, (inv_pos.2 hpos).le,
      fun s hs t ht => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmin (mk_mem_prod hs ht)) (inv_pos.2 hpos).le)
    rw [inv_mul_cancel₀ hpos.ne']
    obtain ⟨u₀, u₁⟩ := hw (a i)
    obtain ⟨v₀, v₁⟩ := hw (b i)
    obtain ⟨x₀, x₁⟩ := hw (a j)
    obtain ⟨y₀, y₁⟩ := hw (b j)
    have := hs.1; have := hs.2; have := ht.1; have := ht.2
    exact abs_sub_le_iff.2 ⟨by nlinarith, by nlinarith⟩

/-- **Interpolation.**  Values in `[0, 1]` at the ends extend to a Lipschitz function of the plane
with values in `[0, 1]`, linear on every segment. -/
theorem IsSegmentSystem.exists_interpolation [Finite T] (h : IsSegmentSystem a b)
    {w : ℝ × ℝ → ℝ} (hw : ∀ p, w p ∈ Icc (0 : ℝ) 1) :
    ∃ (L : ℝ≥0) (P : ℝ × ℝ → ℝ), LipschitzWith L P ∧ (∀ x, P x ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
        P (lineMap (a i) (b i) s) = (1 - s) * w (a i) + s * w (b i) := by
  let _ := Fintype.ofFinite T
  choose L hL0 hL using fun x : T × T => h.exists_bound hw x.1 x.2
  let q : T × Icc (0 : ℝ) 1 → ℝ × ℝ := fun x => lineMap (a x.1) (b x.1) (x.2 : ℝ)
  let F : T × Icc (0 : ℝ) 1 → ℝ := fun x => (1 - (x.2 : ℝ)) * w (a x.1) + x.2 * w (b x.1)
  let K : ℝ≥0 := ⟨∑ x, L x, Finset.sum_nonneg fun x _ => hL0 x⟩
  have hb : ∀ x y, dist (F x) (F y) ≤ K * dist (q x) (q y) := fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    exact (hL (x.1, y.1) _ x.2.2 _ y.2.2).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun z _ => hL0 z) (Finset.mem_univ (x.1, y.1))) (norm_nonneg _))
  have hf : Function.FactorsThrough F q := fun x y e => by
    have := hb x y
    rw [e, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  have hlip : LipschitzOnWith K (Function.extend q F 0) (range q) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hf.extend_apply, hf.extend_apply]
    exact hb x y
  obtain ⟨g, hg, hge⟩ := hlip.extend_real
  refine ⟨K, fun x => max 0 (min 1 (g x)), (hg.const_min 1).const_max 0,
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun i s hs => ?_⟩
  have hgs : g (q (i, ⟨s, hs⟩)) = F (i, ⟨s, hs⟩) :=
    (hge (mem_range_self _)).symm.trans (hf.extend_apply _ _)
  show max 0 (min 1 (g (q (i, ⟨s, hs⟩)))) = _
  obtain ⟨u₀, u₁⟩ := hw (a i)
  obtain ⟨v₀, v₁⟩ := hw (b i)
  have := hs.1; have := hs.2
  rw [hgs, min_eq_right, max_eq_right] <;> simp only [F] <;> nlinarith

end FloerLinks.SmallMove
