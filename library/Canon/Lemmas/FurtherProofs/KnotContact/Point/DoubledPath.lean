/-
Paths on the boundary of the half plane, doubled at a puncture.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Doubled paths

The map `z ↦ c - z ^ 2` takes the left half of the upper half plane to the upper half plane, its
negative half axis to the points left of `c`.  A path on these, cut at some points, is doubled to
one on the whole axis: on the other half it runs back.

## Main definitions

* `KnotContact.IsCutPath x f a b`: the path `f`, cut at `x`, runs from `a i` to `b i`.
* `KnotContact.doubledPoint`, `KnotContact.doubledPath`: the doubled points and path.

## Main results

* `KnotContact.strictMono_doubledPoint`
* `KnotContact.IsLeftPath.double`: the doubled path.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact

variable {E : Type*} [TopologicalSpace E]

/-- The path `f` on the line, cut at the points `t i`, runs on the arc `i` from `a i` to `b i`. -/
structure IsCutPath {k : ℕ} (t : Fin k → ℝ) (f : ℝ → E) (a b : Fin (k + 1) → E) : Prop where
  continuousAt : ∀ y, (∀ i, y ≠ t i) → ContinuousAt f y
  tendsto_atBot : Tendsto f atBot (𝓝 (a 0))
  tendsto_atTop : Tendsto f atTop (𝓝 (b (Fin.last k)))
  tendsto_left : ∀ i, Tendsto f (𝓝[<] t i) (𝓝 (b i.castSucc))
  tendsto_right : ∀ i, Tendsto f (𝓝[>] t i) (𝓝 (a i.succ))

/-- The path `f` runs on the arcs left of the last of the points `x i` from `a i` to `b i`. -/
structure IsLeftPath {l : ℕ} (x : Fin (l + 1) → ℝ) (f : ℝ → E) (a b : Fin (l + 1) → E) : Prop where
  continuousAt : ∀ y < x (Fin.last l), (∀ i, y ≠ x i) → ContinuousAt f y
  tendsto_atBot : Tendsto f atBot (𝓝 (a 0))
  tendsto_left : ∀ i, Tendsto f (𝓝[<] x i) (𝓝 (b i))
  tendsto_right : ∀ i : Fin l, Tendsto f (𝓝[>] x i.castSucc) (𝓝 (a i.succ))

variable {l : ℕ}

/-- The points over the points `x i`, on both sides of the last one. -/
def doubledPoint (x : Fin (l + 1) → ℝ) : Fin (l + 1 + l) → ℝ :=
  Fin.append (fun i => -√(x (Fin.last l) - x i)) fun i => √(x (Fin.last l) - x i.rev.castSucc)

/-- The path `f`, and on the other side the path `σ ∘ f` back. -/
def doubledPath (c : ℝ) (σ : E → E) (f : ℝ → E) (y : ℝ) : E :=
  if y < 0 then f (c - y ^ 2) else σ (f (c - y ^ 2))

theorem strictMono_doubledPoint {x : Fin (l + 1) → ℝ} (hx : StrictMono x) :
    StrictMono (doubledPoint x) := by
  have h0 (i : Fin (l + 1)) : 0 ≤ x (Fin.last l) - x i := sub_nonneg.2 (hx.monotone (Fin.le_last i))
  have h1 {i j : Fin (l + 1)} (h : i < j) : √(x (Fin.last l) - x j) < √(x (Fin.last l) - x i) :=
    Real.sqrt_lt_sqrt (h0 j) (by linarith [hx h])
  have h2 (i : Fin l) : 0 < √(x (Fin.last l) - x i.castSucc) :=
    Real.sqrt_pos.2 (sub_pos.2 (hx (Fin.castSucc_lt_last i)))
  intro i j hij
  rw [doubledPoint]
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact neg_lt_neg (h1 hij)
    | right j =>
      rw [Fin.append_right]
      exact (neg_nonpos.2 (Real.sqrt_nonneg _)).trans_lt (h2 _)
  | right i =>
    rw [Fin.append_right]
    induction j using Fin.addCases with
    | left j =>
      exfalso
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    | right j =>
      rw [Fin.append_right]
      refine h1 (Fin.lt_def.2 ?_)
      have h3 := Fin.lt_def.1 hij
      simp only [Fin.val_natAdd] at h3
      simp only [Fin.val_castSucc, Fin.val_rev]
      omega

/-- Off the doubled points one is off the points below, and off the middle. -/
theorem ne_of_ne_doubledPoint {x : Fin (l + 1) → ℝ} {y : ℝ} (hy : ∀ i, y ≠ doubledPoint x i) :
    y ≠ 0 ∧ ∀ i, x (Fin.last l) - y ^ 2 ≠ x i := by
  have hne (i : Fin (l + 1)) : x (Fin.last l) - y ^ 2 ≠ x i := fun h1 => by
    have h2 : √(x (Fin.last l) - x i) = |y| := by rw [← h1, sub_sub_cancel, Real.sqrt_sq_eq_abs]
    rcases le_or_gt y 0 with h3 | h3
    · refine hy (Fin.castAdd l i) ?_
      rw [doubledPoint, Fin.append_left, h2, abs_of_nonpos h3, neg_neg]
    · induction i using Fin.lastCases with
      | last => exact h3.ne' (abs_eq_zero.1 (by rw [← h2, sub_self, Real.sqrt_zero]))
      | cast i =>
        refine hy (Fin.natAdd (l + 1) i.rev) ?_
        rw [doubledPoint, Fin.append_right, Fin.rev_rev, h2, abs_of_pos h3]
  exact ⟨fun h1 => hne (Fin.last l) (by simp [h1]), hne⟩

/-- The doubled points lie over the points. -/
theorem exists_sub_doubledPoint_sq {x : Fin (l + 1) → ℝ} (hx : StrictMono x) (i : Fin (l + 1 + l)) :
    ∃ j, x (Fin.last l) - doubledPoint x i ^ 2 = x j := by
  have h1 (j : Fin (l + 1)) : x (Fin.last l) - √(x (Fin.last l) - x j) ^ 2 = x j := by
    rw [Real.sq_sqrt (sub_nonneg.2 (hx.monotone (Fin.le_last j))), sub_sub_cancel]
  rw [doubledPoint]
  induction i using Fin.addCases with
  | left i => exact ⟨i, by rw [Fin.append_left, neg_sq, h1]⟩
  | right i => exact ⟨i.rev.castSucc, by rw [Fin.append_right, h1]⟩

/-- The ends of the arcs of a doubled path. -/
def doubledEnd (σ : E → E) (a b : Fin (l + 1) → E) : Fin (l + 1 + l + 1) → E :=
  Fin.append (m := l + 1) (n := l + 1) a fun i => σ (b i.rev)

section Ends

variable {σ : E → E} {a b : Fin (l + 1) → E}

omit [TopologicalSpace E]

theorem doubledEnd_castAdd (i : Fin (l + 1)) : doubledEnd σ a b (Fin.castAdd (l + 1) i) = a i :=
  Fin.append_left _ _ _

theorem doubledEnd_natAdd (i : Fin (l + 1)) :
    doubledEnd σ a b (Fin.natAdd (l + 1) i) = σ (b i.rev) :=
  Fin.append_right _ _ _

end Ends

/-- **The doubled path.** -/
theorem IsLeftPath.double {x : Fin (l + 1) → ℝ} {f : ℝ → E} {a b : Fin (l + 1) → E}
    (hx : StrictMono x) (h : IsLeftPath x f a b) {σ : E → E} (hσ : Continuous σ) :
    IsCutPath (doubledPoint x) (doubledPath (x (Fin.last l)) σ f) (doubledEnd σ a b)
      (doubledEnd σ b a) := by
  set c := x (Fin.last l) with hc
  have hneg {F : Filter ℝ} {e : E} (hF : ∀ᶠ y in F, y < 0)
      (h1 : Tendsto (fun y => f (c - y ^ 2)) F (𝓝 e)) : Tendsto (doubledPath c σ f) F (𝓝 e) :=
    h1.congr' (hF.mono fun y hy => (if_pos hy).symm)
  have hpos {F : Filter ℝ} {e : E} (hF : ∀ᶠ y in F, 0 < y)
      (h1 : Tendsto (fun y => f (c - y ^ 2)) F (𝓝 e)) : Tendsto (doubledPath c σ f) F (𝓝 (σ e)) :=
    ((hσ.tendsto e).comp h1).congr' (hF.mono fun y hy => (if_neg hy.not_gt).symm)
  have hq (y : ℝ) : Tendsto (fun y : ℝ => c - y ^ 2) (𝓝 y) (𝓝 (c - y ^ 2)) :=
    Continuous.tendsto (by fun_prop) y
  have h0 (i : Fin (l + 1)) : 0 ≤ c - x i := sub_nonneg.2 (hx.monotone (Fin.le_last i))
  have hs (i : Fin (l + 1)) : c - √(c - x i) ^ 2 = x i := by
    rw [Real.sq_sqrt (h0 i)]
    ring
  have hp (i : Fin l) : 0 < √(c - x i.castSucc) :=
    Real.sqrt_pos.2 (sub_pos.2 (hx (Fin.castSucc_lt_last i)))
  -- the four sides
  have hll {t y : ℝ} (ht : t ≤ 0) (hy : c - t ^ 2 = y) :
      Tendsto (fun y : ℝ => c - y ^ 2) (𝓝[<] t) (𝓝[<] y) :=
    tendsto_nhdsWithin_iff.2 ⟨hy ▸ (hq t).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < t)
      rw [mem_Iio, ← hy]
      nlinarith⟩
  have hlr {t y : ℝ} (ht : t < 0) (hy : c - t ^ 2 = y) :
      Tendsto (fun y : ℝ => c - y ^ 2) (𝓝[>] t) (𝓝[>] y) :=
    tendsto_nhdsWithin_iff.2 ⟨hy ▸ (hq t).mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsGT ht] with z hz
      rw [mem_Ioi, ← hy]
      nlinarith [hz.1, hz.2]⟩
  have hrl {t y : ℝ} (ht : 0 < t) (hy : c - t ^ 2 = y) :
      Tendsto (fun y : ℝ => c - y ^ 2) (𝓝[<] t) (𝓝[>] y) :=
    tendsto_nhdsWithin_iff.2 ⟨hy ▸ (hq t).mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsLT ht] with z hz
      rw [mem_Ioi, ← hy]
      nlinarith [hz.1, hz.2]⟩
  have hrr {t y : ℝ} (ht : 0 ≤ t) (hy : c - t ^ 2 = y) :
      Tendsto (fun y : ℝ => c - y ^ 2) (𝓝[>] t) (𝓝[<] y) :=
    tendsto_nhdsWithin_iff.2 ⟨hy ▸ (hq t).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z (hz : t < z)
      rw [mem_Iio, ← hy]
      nlinarith⟩
  have hinf {F : Filter ℝ} (hF : Tendsto (fun y : ℝ => y ^ 2) F atTop) :
      Tendsto (fun y : ℝ => c - y ^ 2) F atBot :=
    tendsto_atBot_add_const_left F c (tendsto_neg_atTop_atBot.comp hF)
  refine ⟨fun y hy => ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨hy0, hne⟩ := ne_of_ne_doubledPoint hy
    have h1 := (h.continuousAt _ (sub_lt_self c (by positivity)) hne).tendsto.comp (hq y)
    rcases lt_or_gt_of_ne hy0 with h2 | h2
    · have h3 := hneg (eventually_lt_nhds h2) h1
      rwa [← show doubledPath c σ f y = f (c - y ^ 2) from if_pos h2] at h3
    · have h3 := hpos (eventually_gt_nhds h2) h1
      rwa [← show doubledPath c σ f y = σ (f (c - y ^ 2)) from if_neg h2.not_gt] at h3
  · exact hneg (eventually_lt_atBot 0) (h.tendsto_atBot.comp (hinf (by
      simpa only [Function.comp_def, sq_abs] using
        (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_abs_atBot_atTop)))
  · have h1 := hpos (eventually_gt_atTop 0) (h.tendsto_atBot.comp
      (hinf (tendsto_pow_atTop two_ne_zero)))
    have h2 : doubledEnd σ b a (Fin.last (l + 1 + l)) = σ (a 0) :=
      (doubledEnd_natAdd (Fin.last l)).trans (by rw [Fin.rev_last])
    rwa [h2]
  · induction i using Fin.addCases with
    | left i =>
      have h1 : doubledPoint x (Fin.castAdd l i) = -√(c - x i) := Fin.append_left _ _ _
      have h2 : doubledEnd σ b a (Fin.castAdd l i).castSucc = b i := doubledEnd_castAdd i
      rw [h1, h2]
      have h3 : -√(c - x i) ≤ 0 := neg_nonpos.2 (Real.sqrt_nonneg _)
      exact hneg (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < _)
        exact hy.trans_le h3) ((h.tendsto_left i).comp (hll h3 (by rw [neg_sq, hs])))
    | right i =>
      have h1 : doubledPoint x (Fin.natAdd (l + 1) i) = √(c - x i.rev.castSucc) :=
        Fin.append_right _ _ _
      have h2 : doubledEnd σ b a (Fin.natAdd (l + 1) i).castSucc = σ (a i.rev.succ) :=
        (doubledEnd_natAdd i.castSucc).trans (by rw [Fin.rev_castSucc])
      rw [h1, h2]
      exact hpos (nhdsWithin_le_nhds (eventually_gt_nhds (hp _)))
        ((h.tendsto_right _).comp (hrl (hp _) (hs _)))
  · induction i using Fin.addCases with
    | left i =>
      have h1 : doubledPoint x (Fin.castAdd l i) = -√(c - x i) := Fin.append_left _ _ _
      rw [h1]
      induction i using Fin.lastCases with
      | last =>
        have h2 : doubledEnd σ a b (Fin.castAdd l (Fin.last l)).succ = σ (b (Fin.last l)) :=
          (doubledEnd_natAdd 0).trans (by rw [Fin.rev_zero])
        rw [h2, ← hc, sub_self, Real.sqrt_zero, neg_zero]
        exact hpos self_mem_nhdsWithin ((h.tendsto_left _).comp (hrr le_rfl (by simp [hc])))
      | cast i =>
        have h2 : doubledEnd σ a b (Fin.castAdd l i.castSucc).succ = a i.succ :=
          doubledEnd_castAdd i.succ
        rw [h2]
        have h3 := neg_neg_iff_pos.2 (hp i)
        exact hneg (nhdsWithin_le_nhds (eventually_lt_nhds h3))
          ((h.tendsto_right _).comp (hlr h3 (by rw [neg_sq, hs])))
    | right i =>
      have h1 : doubledPoint x (Fin.natAdd (l + 1) i) = √(c - x i.rev.castSucc) :=
        Fin.append_right _ _ _
      have h2 : doubledEnd σ a b (Fin.natAdd (l + 1) i).succ = σ (b i.rev.castSucc) :=
        (doubledEnd_natAdd i.succ).trans (by rw [Fin.rev_succ])
      rw [h1, h2]
      exact hpos (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : _ < y)
        exact (hp _).trans hy) ((h.tendsto_left _).comp (hrr (hp _).le (hs _)))

end KnotContact
