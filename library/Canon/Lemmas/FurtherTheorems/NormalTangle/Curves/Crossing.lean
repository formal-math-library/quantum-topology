/-
Framed tangles that consist of two strands which change places.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Graphs
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Sides
import Canon.Lemmas.Tangle.Zigzag

/-!
# Crossings of framed curves

Two rising strands of a framed tangle change places, and in the direction of one depth one of them
passes behind the other.

## Main definitions

* `FurtherTheorems.FramedCurves.crossing`: the framed tangle.

## Main results

* `FurtherTheorems.FramedCurves.isFramedAt_normalPart`: graphs over the height with the normal parts of
  the standard bases.
* `FurtherTheorems.FramedCurves.isCrossing_crossing`, `FurtherTheorems.FramedCurves.isMirror_crossing`.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ}

section Graph

/-- The part of the standard basis orthogonal to the vector `v`. -/
def normalPart (v : EuclideanSpace ℝ (Fin (k + 2))) (s : Bool) (j : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  signFrame s j - (⟪v, signFrame s j⟫ / ⟪v, v⟫) • v

theorem normalPart_up (s : Bool) : normalPart (up k) s = signFrame s := by
  funext j
  have h : ⟪up k, signFrame s j⟫ = 0 := by
    rw [up, EuclideanSpace.inner_single_left, signFrame_height, mul_zero]
  rw [normalPart, h, zero_div, zero_smul, sub_zero]

variable {v : EuclideanSpace ℝ (Fin (k + 2))} {c : ℝ → EuclideanSpace ℝ (Fin (k + 2))}

theorem ne_zero_of_height (hv : v height = 1) : v ≠ 0 := fun h => by simp [h] at hv

theorem inner_normalPart (hv : v height = 1) (s : Bool) (j : Fin (k + 1)) :
    ⟪normalPart v s j, v⟫ = 0 := by
  have h : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 (ne_zero_of_height hv)
  rw [normalPart, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ h, real_inner_comm,
    sub_self]

theorem linearIndependent_normalPart (hv : v height = 1) (s : Bool) :
    LinearIndependent ℝ (normalPart v s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∑ j, g j • signFrame s j = (∑ j, g j * (⟪v, signFrame s j⟫ / ⟪v, v⟫)) • v := by
    simp only [normalPart, smul_sub, Finset.sum_sub_distrib, sub_eq_zero, smul_smul,
      ← Finset.sum_smul] at hg
    exact hg
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) h1
  simp only [PiLp.smul_apply, hv, smul_eq_mul, mul_one, WithLp.ofLp_sum, Finset.sum_apply,
    signFrame_height, mul_zero, Finset.sum_const_zero] at h2
  rw [← h2, zero_smul] at h1
  exact Fintype.linearIndependent_iff.1 (linearIndependent_signFrame s) g h1

/-- **Graphs** over the height are framed by the normal parts of the standard bases. -/
theorem isFramedAt_normalPart (hc : ContDiff ℝ ∞ c) (hh : ∀ t, c t height = t) (s : Bool)
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y.1 = c (y.1 height)) :
    IsFramedAt {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = c (z.1 height)}
      (fun z => normalPart (deriv c (z.1 height)) s) y := by
  have hv := deriv_height hc hh
  have h1 : Continuous (deriv c) := hc.continuous_deriv (by simp)
  have h2 : Continuous fun t => normalPart (deriv c t) s := continuous_pi fun j =>
    continuous_const.sub (((h1.inner (𝕜 := ℝ) continuous_const).div (h1.inner (𝕜 := ℝ) h1) fun t =>
      inner_self_ne_zero.2 (ne_zero_of_height (hv t))).smul h1)
  exact (isFramedAt_graph hc hh hy h2.continuousAt (linearIndependent_normalPart (hv _) s) fun j =>
    inner_normalPart (hv _) s j).1

end Graph

section Strand

open TangleB.Curve (smoothStep)

variable {j : Fin k} {r d e t : ℝ}

/-- A strand that starts at the position `r` of the row, moves to the right by `d`, and leaves the
middle of the depth `j` on its way. -/
def strand (j : Fin k) (r d e t : ℝ) : EuclideanSpace ℝ (Fin (k + 2)) :=
  place (r + d * smoothStep t) t +
    (e * (smoothStep t * (1 - smoothStep t))) • EuclideanSpace.single (depth j) 1

@[simp]
theorem strand_height : strand j r d e t height = t := by
  simp [strand, height, depth, Fin.castSucc_ne_last]

@[simp]
theorem strand_row : strand j r d e t row = r + d * smoothStep t := by
  have h : (row : Fin (k + 2)) ≠ depth j := fun h =>
    (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
  simp [strand, h]

theorem strand_depth (i : Fin k) : strand j r d e t (depth i) =
    1 / 2 + e * (smoothStep t * (1 - smoothStep t)) * if i = j then 1 else 0 := by
  simp [strand, depth]

theorem contDiff_strand : ContDiff ℝ ∞ (strand j r d e) := by
  have h := TangleB.Curve.smoothStep_contDiff
  have h1 : ContDiff ℝ ∞ fun t =>
      (place (r + d * smoothStep t) t : EuclideanSpace ℝ (Fin (k + 2))) := by
    have h2 : (fun t => (place (r + d * smoothStep t) t : EuclideanSpace ℝ (Fin (k + 2)))) =
        fun t => place 0 0 + (r + d * smoothStep t) • along k + t • up k :=
      funext fun t => place_eq _ _
    rw [h2]
    exact (contDiff_const.add ((contDiff_const.add (contDiff_const.mul h)).smul contDiff_const)).add
      (contDiff_id.smul contDiff_const)
  exact h1.add ((contDiff_const.mul (h.mul (contDiff_const.sub h))).smul contDiff_const)

theorem strand_of_le (ht : t < 1 / 3) :
    strand j r d e t = place r t ∧ deriv (strand j r d e) t = up k := by
  have h1 : ∀ t < 1 / 3, strand j r d e t = place r t := fun t ht => by
    simp [strand, TangleB.Curve.smoothStep_of_le ht.le]
  refine ⟨h1 t ht, ?_⟩
  have h2 : strand j r d e =ᶠ[𝓝 t] fun t => place 0 0 + r • along k + t • up k := by
    filter_upwards [Iio_mem_nhds ht] with t ht
    rw [h1 t ht, place_eq]
  rw [h2.deriv_eq]
  simpa using (((hasDerivAt_id t).smul_const (up k)).const_add (place 0 0 + r • along k)).deriv

theorem strand_of_ge (ht : 2 / 3 < t) :
    strand j r d e t = place (r + d) t ∧ deriv (strand j r d e) t = up k := by
  have h1 : ∀ t > 2 / 3, strand j r d e t = place (r + d) t := fun t ht => by
    simp [strand, TangleB.Curve.smoothStep_of_ge ht.le]
  refine ⟨h1 t ht, ?_⟩
  have h2 : strand j r d e =ᶠ[𝓝 t] fun t => place 0 0 + (r + d) • along k + t • up k := by
    filter_upwards [Ioi_mem_nhds ht] with t ht
    rw [h1 t ht, place_eq]
  rw [h2.deriv_eq]
  simpa using
    (((hasDerivAt_id t).smul_const (up k)).const_add (place 0 0 + (r + d) • along k)).deriv

theorem strand_eq_mapCoord :
    strand j r d e t = mapCoord height (1 - ·) (strand j (r + d) (-d) e (1 - t)) := by
  refine ext_coords (by simp) ?_ fun i => ?_
  · rw [mapCoord_of_ne (Fin.castSucc_ne_last _), strand_row, strand_row,
      TangleB.Curve.smoothStep_one_sub]
    ring
  · rw [mapCoord_of_ne (Fin.castSucc_ne_last _), strand_depth, strand_depth,
      TangleB.Curve.smoothStep_one_sub]
    ring

end Strand

section Crossing

variable (j : Fin k) (e : ℝ) (s t : Bool)

/-- The strand of a crossing that starts on the left. -/
def leftStrand : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := strand j (1 / 4) (1 / 2) e

/-- The strand of a crossing that starts on the right. -/
def rightStrand : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := strand j (3 / 4) (-(1 / 2)) (-e)

/-- The bases along a crossing. -/
def crossingFrame :
    EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  unionFrame {z | z.1 = leftStrand j e (z.1 height)}
    (fun z => normalPart (deriv (leftStrand j e) (z.1 height)) s)
    fun z => normalPart (deriv (rightStrand j e) (z.1 height)) t

variable {j e} {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}

theorem leftStrand_ne (he : e ≠ 0) (h : ℝ) : leftStrand j e h ≠ rightStrand j e h := by
  intro h0
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) h0
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x (depth j)) h0
  simp only [leftStrand, rightStrand, strand_row, strand_depth, if_true] at h1 h2
  have h3 : TangleB.Curve.smoothStep h = 1 / 2 := by linarith
  rw [h3] at h2
  exact he (by linarith)

theorem crossingFrame_left (hy : y.1 = leftStrand j e (y.1 height)) :
    crossingFrame j e s t y = normalPart (deriv (leftStrand j e) (y.1 height)) s := if_pos hy

theorem crossingFrame_right (he : e ≠ 0) (hy : y.1 = rightStrand j e (y.1 height)) :
    crossingFrame j e s t y = normalPart (deriv (rightStrand j e) (y.1 height)) t :=
  if_neg fun h => leftStrand_ne he _ (h.symm.trans hy)

theorem strand_mem_Ioo {r d : ℝ} (he : |e| ≤ 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hd : r + d ∈ Ioo (0 : ℝ) 1) (h : ℝ) (i : Fin (k + 1)) :
    strand j r d e h i.castSucc ∈ Ioo (0 : ℝ) 1 := by
  have h0 := TangleB.Curve.smoothStep_nonneg h
  have h1 := TangleB.Curve.smoothStep_le_one h
  induction i using Fin.lastCases with
  | last =>
    rw [show strand j r d e h (Fin.last k).castSucc = _ from strand_row]
    have h2 := convex_Ioo (0 : ℝ) 1 hr hd (sub_nonneg.2 h1) h0 (sub_add_cancel _ _)
    have h3 : (1 - TangleB.Curve.smoothStep h) • r + TangleB.Curve.smoothStep h • (r + d) =
        r + d * TangleB.Curve.smoothStep h := by
      simp only [smul_eq_mul]
      ring
    exact h3 ▸ h2
  | cast i =>
    rw [show strand j r d e h i.castSucc.castSucc = _ from strand_depth i]
    have h2 : TangleB.Curve.smoothStep h * (1 - TangleB.Curve.smoothStep h) ∈ Icc (0 : ℝ) (1 / 4) :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (TangleB.Curve.smoothStep h - 1 / 2)]⟩
    have h3 : |e * (TangleB.Curve.smoothStep h * (1 - TangleB.Curve.smoothStep h)) *
        if i = j then 1 else 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg h2.1]
      split_ifs <;> simp
      nlinarith [h2.1, h2.2, abs_nonneg e]
    constructor <;> linarith [(abs_le.1 h3).1, (abs_le.1 h3).2]

theorem isStandard_pair {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {c c' : ℝ → EuclideanSpace ℝ (Fin (k + 2))} {r : Set ℝ} {p q : ℝ} {a b : Bool}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (hpq : p < q) (hS : ∀ x, x ∈ S ↔ x = c (x height) ∨ x = c' (x height))
    (hc : ∀ h ∈ r, c h = place p h) (hc' : ∀ h ∈ r, c' h = place q h)
    (hg : ∀ x, x height ∈ r → x = c (x height) → g x = signFrame a)
    (hg' : ∀ x, x height ∈ r → x = c' (x height) → g x = signFrame b) :
    IsStandard S g r [a, b] := by
  refine ⟨[(p, a), (q, b)], rfl, by simpa using hpq, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hS, hc _ hx, hc' _ hx]
    simp
  · rintro _ hp e
    rcases List.mem_pair.1 hp with rfl | rfl
    · exact hg x hx (e.trans (hc _ hx).symm)
    · exact hg' x hx (e.trans (hc' _ hx).symm)

/-- **Two strands that change places** are framed curves. -/
theorem isFamily_crossing (he : e ≠ 0) (he' : |e| ≤ 1) :
    IsFamily [s, t] [t, s] ({z | z.1 = leftStrand j e (z.1 height)} ∪
      {z | z.1 = rightStrand j e (z.1 height)}) (crossingFrame j e s t) := by
  have hh : Continuous fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 height := by fun_prop
  have hcl : IsClosed {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ |
      z.1 = leftStrand j e (z.1 height)} :=
    isClosed_eq continuous_fst (contDiff_strand.continuous.comp hh)
  have hcr : IsClosed {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ |
      z.1 = rightStrand j e (z.1 height)} :=
    isClosed_eq continuous_fst (contDiff_strand.continuous.comp hh)
  have h0 : ∀ {h : ℝ}, h ∈ Iic 0 → h < 1 / 3 := fun h => lt_of_le_of_lt h (by norm_num)
  have h1 : ∀ {h : ℝ}, h ∈ Ici 1 → 2 / 3 < h := fun h => lt_of_lt_of_le (by norm_num) h
  refine ⟨hcl.union hcr, fun y hy i => ?_, fun y hy => ?_, fun u => ?_, fun u => ?_⟩
  · rcases hy with hy | hy
    · rw [show y.1 = _ from hy]
      exact strand_mem_Ioo he' (by norm_num) (by norm_num) _ i
    · rw [show y.1 = _ from hy]
      exact strand_mem_Ioo (by rwa [abs_neg]) (by norm_num) (by norm_num) _ i
  · rcases hy with hy | hy
    · refine (isFramedAt_normalPart contDiff_strand (fun t => strand_height) s hy).congr
        hcr.isOpen_compl (fun h => leftStrand_ne he _ (hy.symm.trans h)) ?_ fun z hz =>
          crossingFrame_left s t hz.1
      rw [union_inter_distrib_right, inter_compl_self, union_empty]
      rfl
    · refine (isFramedAt_normalPart contDiff_strand (fun t => strand_height) t hy).congr
        hcl.isOpen_compl (fun h => leftStrand_ne he _ (h.symm.trans hy)) ?_ fun z hz =>
          crossingFrame_right s t he hz.1
      rw [union_inter_distrib_right, inter_compl_self, empty_union]
      rfl
  · refine isStandard_pair (p := 1 / 4) (q := 3 / 4) (by norm_num) (fun x => Iff.rfl)
      (fun h hh => (strand_of_le (h0 hh)).1) (fun h hh => (strand_of_le (h0 hh)).1)
      (fun x hx e => ?_) fun x hx e => ?_
    · rw [crossingFrame_left s t e, leftStrand, (strand_of_le (h0 hx)).2, normalPart_up]
    · rw [crossingFrame_right s t he e, rightStrand, (strand_of_le (h0 hx)).2, normalPart_up]
  · refine isStandard_pair (p := 3 / 4 + -(1 / 2)) (q := 1 / 4 + 1 / 2) (by norm_num)
      (fun x => or_comm) (fun h hh => (strand_of_ge (h1 hh)).1)
      (fun h hh => (strand_of_ge (h1 hh)).1) (fun x hx e => ?_) fun x hx e => ?_
    · rw [crossingFrame_right s t he e, rightStrand, (strand_of_ge (h1 hx)).2, normalPart_up]
    · rw [crossingFrame_left s t e, leftStrand, (strand_of_ge (h1 hx)).2, normalPart_up]

/-- The crossing of two strands with the signs `s` and `t` whose depths `j` differ; for `p` the
strand from the left lies deeper. -/
def crossing (j : Fin k) (p s t : Bool) : FramedCurves k [s, t] [t, s] :=
  have he : -TangleB.crossSign p / 2 ≠ 0 := by cases p <;> norm_num [TangleB.crossSign]
  (isFamily_crossing (j := j) s t he (by cases p <;> norm_num [TangleB.crossSign, abs_le])).curves 0

variable {p : Bool}

theorem crossing_carrier : (crossing j p s t).carrier =
    range (leftStrand j (-TangleB.crossSign p / 2)) ∪
      range (rightStrand j (-TangleB.crossSign p / 2)) := by
  have h : ∀ {c : ℝ → EuclideanSpace ℝ (Fin (k + 2))}, (∀ t, c t height = t) →
      {x | x = c (x height)} = range c := fun hc => by
    ext x
    refine ⟨fun hx => ⟨_, hx.symm⟩, ?_⟩
    rintro ⟨t, rfl⟩
    exact congrArg _ (hc t).symm
  exact congrArg₂ (· ∪ ·) (h fun t => strand_height) (h fun t => strand_height)

theorem has_crossing : Has ({z | z.1 = leftStrand j (-TangleB.crossSign p / 2) (z.1 height)} ∪
    {z | z.1 = rightStrand j (-TangleB.crossSign p / 2) (z.1 height)})
    (crossingFrame j (-TangleB.crossSign p / 2) s t) 0 (crossing j p s t) :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

theorem crossing_frame (x : (crossing j p s t).carrier) :
    (crossing j p s t).framing.frame x =
      crossingFrame j (-TangleB.crossSign p / 2) s t (x.1, 0) := rfl

theorem crossSign_ne_zero (p : Bool) : -TangleB.crossSign p / 2 ≠ 0 := by
  cases p <;> norm_num [TangleB.crossSign]

/-- A crossing has the framing of the projection. -/
theorem isBlackboard_crossing : (crossing j p s t).IsBlackboard := by
  have key : ∀ {c : ℝ → EuclideanSpace ℝ (Fin (k + 2))} {x : EuclideanSpace ℝ (Fin (k + 2))}
      {a : Bool} {S : Set (EuclideanSpace ℝ (Fin (k + 2)))} (i : Fin k), ContDiff ℝ ∞ c →
      range c ⊆ S → x = c (x height) → EuclideanSpace.single (depth i) 1 -
        normalPart (deriv c (x height)) a i.castSucc ∈ tangentSpace S x := by
    intro c x a S i hc hS hx
    have h := (hc.differentiable (by simp) (x height)).hasDerivAt
    rw [normalPart, signFrame_depth, sub_sub_cancel]
    exact Submodule.smul_mem _ _ (mem_tangentSpace_of_hasDerivAt
      (HasDerivAt.comp_const_add (x height) 0 (by simpa using h)) (by rw [add_zero, ← hx])
      (.of_forall fun τ => hS (mem_range_self _)))
  rintro ⟨x, hx⟩ i
  rw [crossing_frame]
  rcases hx with hx | hx
  · rw [crossingFrame_left s t hx]
    exact key i contDiff_strand (subset_union_left.trans (crossing_carrier s t).ge) hx
  · rw [crossingFrame_right s t (crossSign_ne_zero p) hx]
    exact key i contDiff_strand (subset_union_right.trans (crossing_carrier s t).ge) hx

theorem isCrossing_crossing : (crossing j true s t).IsCrossing := by
  refine ⟨isBlackboard_crossing s t, leftStrand j _, rightStrand j _, j, crossing_carrier s t,
    contDiff_strand.continuous, contDiff_strand.continuous, fun t => ⟨strand_height, strand_height⟩,
    ?_, ?_, fun h hh => ?_⟩
  · rw [leftStrand, rightStrand, (strand_of_le (by norm_num)).1, (strand_of_le (by norm_num)).1]
    norm_num
  · rw [leftStrand, rightStrand, (strand_of_ge (by norm_num)).1, (strand_of_ge (by norm_num)).1]
    norm_num
  · simp only [leftStrand, rightStrand, strand_row, strand_depth, if_true] at hh ⊢
    have h3 : TangleB.Curve.smoothStep h = 1 / 2 := by linarith
    rw [h3]
    norm_num [TangleB.crossSign]

theorem leftStrand_neg (h : ℝ) :
    leftStrand j (-e) h = mapCoord height (1 - ·) (rightStrand j e (1 - h)) := by
  rw [leftStrand, strand_eq_mapCoord]
  norm_num [rightStrand]

theorem rightStrand_neg (h : ℝ) :
    rightStrand j (-e) h = mapCoord height (1 - ·) (leftStrand j e (1 - h)) := by
  rw [rightStrand, strand_eq_mapCoord]
  norm_num [leftStrand]

/-- The normal parts of the standard basis at a point and at its mirror image. -/
theorem normalPart_mirror {c c' : ℝ → EuclideanSpace ℝ (Fin (k + 2))} (hc' : ContDiff ℝ ∞ c')
    (hcc : ∀ h, c h = mapCoord height (1 - ·) (c' (1 - h))) (h : ℝ) (i : Fin (k + 1)) :
    normalPart (deriv c h) s i = coordReflection height (normalPart (deriv c' (1 - h)) s i) := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin (k + 2)),
      mapCoord height (1 - ·) x = coordReflection height x + up k := by
    intro x
    refine PiLp.ext fun i => ?_
    rw [coordReflection_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [mapCoord_self]
      simp [up]
      ring
    | cast i => simp [up, height, mapCoord_of_ne, Fin.castSucc_ne_last]
  have h2 : HasDerivAt c (coordReflection height (-deriv c' (1 - h))) h := by
    have h3 : HasDerivAt (fun h => c' (1 - h)) (-deriv c' (1 - h)) h := by
      simpa using (hc'.differentiable (by simp) (1 - h)).hasDerivAt.comp_const_sub 1 h
    let R : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
      (coordReflection height).toContinuousLinearEquiv
    exact ((R.hasFDerivAt.comp_hasDerivAt h h3).add_const (up k)).congr_of_eventuallyEq
      (.of_forall fun h => (hcc h).trans (h1 _))
  have h5 : coordReflection height (signFrame s i) =
      (signFrame s i : EuclideanSpace ℝ (Fin (k + 2))) := by
    rw [coordReflection_apply, signFrame_height, mul_zero, zero_smul, sub_zero]
  rw [h2.deriv, normalPart, normalPart, map_sub, map_smul, h5, ← h5,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, h5, map_neg,
    inner_neg_neg, inner_neg_left, neg_div, smul_neg, neg_smul, neg_neg]

/-- The mirror image of a crossing is the opposite one. -/
theorem isMirror_crossing : (crossing j (!p) t s).IsMirror (crossing j p s t) := by
  have hm : ∀ x : EuclideanSpace ℝ (Fin (k + 2)),
      mapCoord height (1 - ·) (mapCoord height (1 - ·) x) = x := fun x => by
    rw [mapCoord_mapCoord]
    simp [mapCoord]
  have key : ∀ {c c' : ℝ → EuclideanSpace ℝ (Fin (k + 2))} {x : EuclideanSpace ℝ (Fin (k + 2))},
      (∀ h, c h = mapCoord height (1 - ·) (c' (1 - h))) → (x = c (x height) ↔
        mapCoord height (1 - ·) x = c' (mapCoord height (1 - ·) x height)) := fun {c c' x} h => by
    rw [h, mapCoord_self]
    exact ⟨fun e => by rw [e, hm, ← e], fun e => by rw [← e, hm]⟩
  have he : -TangleB.crossSign (!p) / 2 = -(-TangleB.crossSign p / 2) := by
    cases p <;> norm_num [TangleB.crossSign]
  have hp := crossSign_ne_zero p
  have hl := fun h => he ▸ leftStrand_neg (j := j) (e := -TangleB.crossSign p / 2) h
  have hr := fun h => he ▸ rightStrand_neg (j := j) (e := -TangleB.crossSign p / 2) h
  refine ⟨Set.ext fun x => (or_congr (key hl) (key hr)).trans or_comm, fun x i => ?_⟩
  rw [crossing_frame, crossing_frame]
  rcases x.2 with hx | hx
  · rw [crossingFrame_left _ _ hx, crossingFrame_right _ _ hp ((key hl).1 hx),
      normalPart_mirror t contDiff_strand hl, mapCoord_self]
    rfl
  · rw [crossingFrame_right _ _ (crossSign_ne_zero _) hx, crossingFrame_left _ _ ((key hr).1 hx),
      normalPart_mirror s contDiff_strand hr, mapCoord_self]
    rfl

end Crossing

end FurtherTheorems.FramedCurves
