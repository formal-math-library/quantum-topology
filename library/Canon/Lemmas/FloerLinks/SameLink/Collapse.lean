/-
A thin quadrilateral about a triangle on a polygonal arc.
-/
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Collapsing a triangle

Let `a`, `v`, `b` be a triangle and let finitely many segments meet it in `a` and `b` alone.  A
thin quadrilateral with tips `a` and `b` then holds `v` and the middle of `[a, b]` inside and has
no point of the segments inside, so that a tent on it carries the two sides at `v` onto `[a, b]`.

## Main definitions

* `FloerLinks.SameLink.EarFrame`: affine coordinates of a triangle.

## Main results

* `FloerLinks.SameLink.EarFrame.le_of_mem_segment`: a segment that enters a triangle through
  one side alone is highest over this side at an end.
* `FloerLinks.SameLink.EarFrame.exists_quad`: the quadrilateral.
-/

open Set Filter Topology AffineMap
open GlFoam (planeCross)

namespace FloerLinks.SameLink

/-- The coordinates `α`, `β` of the plane about `v` in which `a` is `(1, 0)` and `b` is
`(0, 1)`. -/
structure EarFrame (a v b : ℝ × ℝ) where
  /-- The coordinate along `v a`. -/
  α : (ℝ × ℝ) →ᵃ[ℝ] ℝ
  /-- The coordinate along `v b`. -/
  β : (ℝ × ℝ) →ᵃ[ℝ] ℝ
  /-- A point has these coordinates. -/
  eq_add : ∀ x, x = v + α x • (a - v) + β x • (b - v)
  /-- The coordinates determine the point. -/
  coords : α a = 1 ∧ α v = 0 ∧ α b = 0 ∧ β a = 0 ∧ β v = 0 ∧ β b = 1

/-- Three points that are not on a line have coordinates. -/
theorem exists_earFrame {a v b : ℝ × ℝ} (h : planeCross (a - v) (b - v) ≠ 0) :
    Nonempty (EarFrame a v b) := by
  set D := planeCross (a - v) (b - v) with hD
  let lin : ℝ × ℝ → (ℝ × ℝ) →ᵃ[ℝ] ℝ := fun w =>
    (w.2 • LinearMap.fst ℝ ℝ ℝ - w.1 • LinearMap.snd ℝ ℝ ℝ).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) (-(planeCross v w))
  have hlin : ∀ w x, lin w x = planeCross (x - v) w := fun w x => by
    simp [lin, planeCross]
    ring
  let α := D⁻¹ • lin (b - v)
  let β := (-D⁻¹) • lin (a - v)
  have hα : ∀ x, α x = D⁻¹ * planeCross (x - v) (b - v) := fun x => by
    simp [α, hlin]
  have hβ : ∀ x, β x = -D⁻¹ * planeCross (x - v) (a - v) := fun x => by
    simp [β, hlin]
  refine ⟨⟨α, β, fun x => ?_, ?_⟩⟩
  · have hD' : D * D⁻¹ = 1 := mul_inv_cancel₀ h
    simp only [hD, planeCross, Prod.fst_sub, Prod.snd_sub] at hD'
    rw [hα, hβ]
    ext <;> simp only [hD, planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    · linear_combination (v.1 - x.1) * hD'
    · linear_combination (v.2 - x.2) * hD'
  · have h1 : planeCross (a - v) (a - v) = 0 := by simp [planeCross, mul_comm]
    have h2 : planeCross (b - v) (b - v) = 0 := by simp [planeCross, mul_comm]
    have h3 : planeCross (b - v) (a - v) = -D := by
      simp [hD, planeCross]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hα, ← hD, inv_mul_cancel₀ h]
    · simp [hα, planeCross]
    · rw [hα, h2, mul_zero]
    · rw [hβ, h1, mul_zero]
    · simp [hβ, planeCross]
    · rw [hβ, h3, neg_mul_neg, inv_mul_cancel₀ h]

namespace EarFrame

variable {a v b : ℝ × ℝ} (T : EarFrame a v b)

/-- The height over the side `a b`, one at `v`. -/
def height (x : ℝ × ℝ) : ℝ := 1 - T.α x - T.β x

/-- The closed triangle. -/
def tri : Set (ℝ × ℝ) := {x | 0 ≤ T.α x ∧ 0 ≤ T.β x ∧ T.α x + T.β x ≤ 1}

/-- The coordinates determine a point. -/
theorem ext_coords {x y : ℝ × ℝ} (hα : T.α x = T.α y) (hβ : T.β x = T.β y) : x = y := by
  rw [T.eq_add x, T.eq_add y, hα, hβ]

/-- A point of a segment has coordinates between those of its ends. -/
theorem height_lineMap (x y : ℝ × ℝ) (t : ℝ) :
    T.height (lineMap x y t) = (1 - t) * T.height x + t * T.height y := by
  simp only [height, apply_lineMap, lineMap_apply_ring']
  ring

/-- A point with `α = 0` between `v` and `b` is on the side `v b`. -/
theorem mem_right {x : ℝ × ℝ} (hα : T.α x = 0) (h0 : 0 ≤ T.β x) (h1 : T.β x ≤ 1) :
    x ∈ segment ℝ v b := by
  rw [segment_eq_image_lineMap]
  refine ⟨T.β x, ⟨h0, h1⟩, ?_⟩
  conv_rhs => rw [T.eq_add x, hα]
  rw [lineMap_apply_module']
  module

/-- A point with `β = 0` between `v` and `a` is on the side `a v`. -/
theorem mem_left {x : ℝ × ℝ} (hβ : T.β x = 0) (h0 : 0 ≤ T.α x) (h1 : T.α x ≤ 1) :
    x ∈ segment ℝ a v := by
  rw [segment_symm, segment_eq_image_lineMap]
  refine ⟨T.α x, ⟨h0, h1⟩, ?_⟩
  conv_rhs => rw [T.eq_add x, hβ]
  rw [lineMap_apply_module']
  module

/-- A segment that meets the sides at `v` in `a` and `b` alone is highest over `a b`, within the
triangle, at an end or on `a b`. -/
theorem le_of_mem_segment {x y z : ℝ × ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hmeet : ∀ u ∈ segment ℝ x y, u ∈ segment ℝ a v ∪ segment ℝ v b → u = a ∨ u = b)
    (hx : x ∈ T.tri → T.height x ≤ m) (hy : y ∈ T.tri → T.height y ≤ m)
    (hz : z ∈ segment ℝ x y) (hzT : z ∈ T.tri) : T.height z ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, hev, heh, heT⟩ : ∃ e, segment ℝ z e ⊆ segment ℝ x y ∧ T.height z ≤ T.height e ∧
      (e ∈ T.tri → T.height e ≤ m) := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hz : lineMap x y t ∈ segment ℝ x y := by
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    rcases le_total (T.height x) (T.height y) with h | h
    · refine ⟨y, (convex_segment x y).segment_subset hz (right_mem_segment ℝ x y), ?_, hy⟩
      rw [height_lineMap]
      nlinarith [ht.2]
    · refine ⟨x, (convex_segment x y).segment_subset hz (left_mem_segment ℝ x y), ?_, hx⟩
      rw [height_lineMap]
      nlinarith [ht.1]
  let g : ℝ → ℝ := fun t => min (T.α (lineMap z e t)) (T.β (lineMap z e t))
  have hg : Continuous g := (T.α.continuous_of_finiteDimensional.comp lineMap_continuous).min
    (T.β.continuous_of_finiteDimensional.comp lineMap_continuous)
  have h0 : 0 ≤ g 0 := by simpa [g] using And.intro hzT.1 hzT.2.1
  have hpos : 0 < T.height z := hm.trans_lt hlt
  have h1 : g 1 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    simp only [g, lineMap_apply_one, lt_min_iff] at hcon
    have := heT ⟨hcon.1.le, hcon.2.le, by simp only [height] at heh hpos; linarith⟩
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn ⟨h1, h0⟩
  set u := lineMap z e t with hu
  have hgu : min (T.α u) (T.β u) = 0 := hgt
  have humem : u ∈ segment ℝ x y := hev (by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩)
  have hhu : T.height z ≤ T.height u := by
    rw [hu, height_lineMap]
    nlinarith [ht.1, ht.2]
  have hα0 : 0 ≤ T.α u := hgu.ge.trans (min_le_left _ _)
  have hβ0 : 0 ≤ T.β u := hgu.ge.trans (min_le_right _ _)
  have hsum : T.α u + T.β u < 1 := by simp only [height] at hhu hpos; linarith
  obtain ⟨ha1, -, hb1, ha2, -, hb2⟩ := T.coords
  have hside : u ∈ segment ℝ a v ∪ segment ℝ v b := by
    rcases min_choice (T.α u) (T.β u) with hc | hc <;> rw [hgu] at hc
    · exact Or.inr (T.mem_right hc.symm hβ0 (by linarith))
    · exact Or.inl (T.mem_left hc.symm hα0 (by linarith))
  rcases hmeet u humem hside with rfl | rfl <;>
    simp_all [height]

/-- A segment meets the triangle in `a` and `b` alone if it meets the sides at `v` there alone
and has no end elsewhere in the triangle. -/
theorem eq_of_mem_segment {x y z : ℝ × ℝ}
    (hmeet : ∀ u ∈ segment ℝ x y, u ∈ segment ℝ a v ∪ segment ℝ v b → u = a ∨ u = b)
    (hx : x ∈ T.tri → x = a ∨ x = b) (hy : y ∈ T.tri → y = a ∨ y = b)
    (ha : a ∈ segment ℝ x y → a = x ∨ a = y) (hb : b ∈ segment ℝ x y → b = x ∨ b = y)
    (hxy : ¬(x = a ∧ y = b)) (hyx : ¬(x = b ∧ y = a))
    (hz : z ∈ segment ℝ x y) (hzT : z ∈ T.tri) : z = a ∨ z = b := by
  obtain ⟨ha1, -, hb1, ha2, -, hb2⟩ := T.coords
  have hab : a ≠ b := fun h => one_ne_zero ((ha1.symm.trans (congrArg T.α h)).trans hb1)
  have hend : ∀ w : ℝ × ℝ, (w = a ∨ w = b) → T.height w ≤ 0 := by
    rintro w (rfl | rfl) <;> simp [height, *]
  have hh : T.height z ≤ 0 :=
    T.le_of_mem_segment le_rfl hmeet (fun h => hend _ (hx h)) (fun h => hend _ (hy h)) hz hzT
  have hsum : T.α z + T.β z = 1 := le_antisymm hzT.2.2 (by simp only [height] at hh; linarith)
  rcases hzT.1.eq_or_lt with hα | hα
  · exact Or.inr (T.ext_coords (by rw [hb1, ← hα]) (by rw [hb2]; linarith))
  rcases hzT.2.1.eq_or_lt with hβ | hβ
  · exact Or.inl (T.ext_coords (by rw [ha1]; linarith) (by rw [ha2, ← hβ]))
  by_contra hne
  have hzne : z ≠ x ∧ z ≠ y :=
    ⟨fun h => hne (h ▸ hx (h ▸ hzT)), fun h => hne (h ▸ hy (h ▸ hzT))⟩
  have hop : z ∈ openSegment ℝ x y :=
    mem_openSegment_of_ne_left_right hzne.1.symm hzne.2.symm hz
  rw [openSegment_eq_image_lineMap] at hop
  obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hop
  -- neither end is above the side, so both are on its line
  have hnear : ∀ w, segment ℝ z w ⊆ segment ℝ x y → T.height w ≤ 0 := by
    intro w hsub
    by_contra hw
    push Not at hw
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < T.α (lineMap z w s) ∧ 0 < T.β (lineMap z w s) ∧
        s < 1 := by
      refine nhdsWithin_le_nhds (((IsOpen.eventually_mem
        (isOpen_lt continuous_const (T.α.continuous_of_finiteDimensional.comp lineMap_continuous))
        (show 0 < T.α (lineMap z w (0 : ℝ)) by rwa [lineMap_apply_zero])).and
        ((IsOpen.eventually_mem
        (isOpen_lt continuous_const (T.β.continuous_of_finiteDimensional.comp lineMap_continuous))
        (show 0 < T.β (lineMap z w (0 : ℝ)) by rwa [lineMap_apply_zero])).and
        (eventually_lt_nhds zero_lt_one))))
    obtain ⟨s, ⟨h1, h2, h3⟩, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
    replace hs0 : (0 : ℝ) < s := hs0
    set u := lineMap z w s with hu
    have hhu : 0 < T.height u := by
      rw [hu, height_lineMap, show T.height z = 0 by simp only [height]; linarith]
      nlinarith
    have huT : u ∈ T.tri := ⟨h1.le, h2.le, by simp only [height] at hhu; linarith⟩
    have := T.le_of_mem_segment le_rfl hmeet (fun h => hend _ (hx h)) (fun h => hend _ (hy h))
      (hsub (by rw [segment_eq_image_lineMap]; exact ⟨s, ⟨hs0.le, h3.le⟩, rfl⟩)) huT
    linarith
  have hx0 := hnear x ((convex_segment x y).segment_subset hz (left_mem_segment ℝ x y))
  have hy0 := hnear y ((convex_segment x y).segment_subset hz (right_mem_segment ℝ x y))
  have hzt : (1 - t) * T.height x + t * T.height y = 0 := by
    rw [← height_lineMap, htz]
    simp only [height]
    linarith
  have hxh : T.height x = 0 := le_antisymm hx0 (by nlinarith)
  have hyh : T.height y = 0 := le_antisymm hy0 (by nlinarith)
  have houter : ∀ w, T.height w = 0 → (w ∈ T.tri → w = a ∨ w = b) →
      T.β w ≤ 0 ∨ 1 ≤ T.β w := by
    intro w hw hwT
    by_contra hcon
    push Not at hcon
    simp only [height] at hw
    rcases hwT ⟨by linarith, hcon.1.le, by linarith⟩ with rfl | rfl <;> linarith
  have hβz : T.β z = (1 - t) * T.β x + t * T.β y := by
    rw [← htz, apply_lineMap, lineMap_apply_ring']
    ring
  -- the segment passes through both `a` and `b`
  have hcross : ∀ c : ℝ, min (T.β x) (T.β y) ≤ c → c ≤ max (T.β x) (T.β y) → ∀ w,
      T.height w = 0 → T.β w = c → w ∈ segment ℝ x y := by
    intro c hc1 hc2 w hw hwc
    have hseg : c ∈ segment ℝ (T.β x) (T.β y) := by
      rw [segment_eq_uIcc]
      exact ⟨hc1, hc2⟩
    rw [segment_eq_image_lineMap] at hseg ⊢
    obtain ⟨r, hr, hrc⟩ := hseg
    refine ⟨r, hr, T.ext_coords ?_ (by rw [apply_lineMap, hrc, hwc])⟩
    have h1 : T.height (lineMap x y r) = 0 := by rw [height_lineMap, hxh, hyh]; ring
    simp only [height] at h1 hw
    have h2 : T.β (lineMap x y r) = c := by rw [apply_lineMap, hrc]
    linarith
  have hβ1 : T.β z < 1 := by linarith
  have hspan : min (T.β x) (T.β y) ≤ 0 ∧ 1 ≤ max (T.β x) (T.β y) := by
    rcases houter x hxh hx with h | h <;> rcases houter y hyh hy with h' | h'
    · nlinarith
    · exact ⟨(min_le_left _ _).trans h, h'.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans h', h.trans (le_max_left _ _)⟩
    · nlinarith
  have haS := hcross 0 hspan.1 (zero_le_one.trans hspan.2) a (by simp [height, *]) ha2
  have hbS := hcross 1 (hspan.1.trans zero_le_one) hspan.2 b (by simp [height, *]) hb2
  rcases ha haS with h | h <;> rcases hb hbS with h' | h'
  · exact hab (h.trans h'.symm)
  · exact hxy ⟨h.symm, h'.symm⟩
  · exact hyx ⟨h'.symm, h.symm⟩
  · exact hab (h.trans h'.symm)

/-- The sides of the thin quadrilateral of width `ε`; at width zero they are those of the
triangle. -/
def quad (ε : ℝ) : Fin 4 → (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  let one := AffineMap.const ℝ (ℝ × ℝ) (1 : ℝ)
  ![(2 : ℝ) • T.α + ε • (one - T.β + T.α), (2 : ℝ) • T.β + ε • (one + T.β - T.α),
    one - T.α - T.β + ε • (one - T.β + T.α), one - T.α - T.β + ε • (one + T.β - T.α)]

/-- The values of the sides of the quadrilateral. -/
theorem quad_apply (ε : ℝ) (z : ℝ × ℝ) :
    T.quad ε 0 z = 2 * T.α z + ε * (1 - T.β z + T.α z) ∧
    T.quad ε 1 z = 2 * T.β z + ε * (1 + T.β z - T.α z) ∧
    T.quad ε 2 z = 1 - T.α z - T.β z + ε * (1 - T.β z + T.α z) ∧
    T.quad ε 3 z = 1 - T.α z - T.β z + ε * (1 + T.β z - T.α z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [quad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> rfl

/-- The sides depend continuously on the width and the point. -/
theorem continuous_quad (i : Fin 4) :
    Continuous fun p : ℝ × (ℝ × ℝ) => T.quad p.1 i p.2 := by
  have hα : Continuous fun p : ℝ × (ℝ × ℝ) => T.α p.2 :=
    T.α.continuous_of_finiteDimensional.comp continuous_snd
  have hβ : Continuous fun p : ℝ × (ℝ × ℝ) => T.β p.2 :=
    T.β.continuous_of_finiteDimensional.comp continuous_snd
  fin_cases i <;> simp only [quad_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

/-- At width zero three sides cut out the triangle. -/
theorem mem_tri_of_quad {z : ℝ × ℝ} (h0 : 0 ≤ T.quad 0 0 z) (h1 : 0 ≤ T.quad 0 1 z)
    (h2 : 0 ≤ T.quad 0 2 z) : z ∈ T.tri := by
  simp only [quad_apply, zero_mul, add_zero] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A segment from a tip that leaves the triangle stays out of the thin quadrilaterals. -/
theorem eventually_quad_tip {c w : ℝ × ℝ} (hcw : c ≠ w)
    (hout : ∀ z ∈ segment ℝ c w, z ∈ T.tri → z = a ∨ z = b) {i j : Fin 4}
    (hc : ∀ ε, T.quad ε i c = 0 ∧ T.quad ε j c = 0)
    (htri : ∀ z, (∀ l, 0 ≤ T.quad 0 l z) → z ∈ T.tri)
    (hpos : ∀ l, 0 < T.quad 0 l c ∨ ∃ m, (m = i ∨ m = j) ∧ ∀ z, T.quad 0 l z = T.quad 0 m z) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ segment ℝ c w, ∃ l, T.quad ε l z ≤ 0 := by
  have hlin : ∀ ε l, T.quad ε l c = 0 → ∀ s : ℝ,
      T.quad ε l (lineMap c w s) = s * T.quad ε l w := fun ε l h s => by
    rw [apply_lineMap, lineMap_apply_ring', h, sub_zero, add_zero]
  obtain ⟨l, hlc, hlw⟩ : ∃ l, (∀ ε, T.quad ε l c = 0) ∧ T.quad 0 l w < 0 := by
    by_contra hcon
    push Not at hcon
    have hi := hcon i fun ε => (hc ε).1
    have hj := hcon j fun ε => (hc ε).2
    have hne : ∀ d, ∀ᶠ s in 𝓝[>] (0 : ℝ), lineMap c w s ≠ d := by
      intro d
      by_cases hd : d = c
      · filter_upwards [self_mem_nhdsWithin] with s hs hsd
        rw [hd] at hsd
        exact (ne_of_gt (show (0 : ℝ) < s from hs))
          (lineMap_injective ℝ hcw (hsd.trans (lineMap_apply_zero c w).symm))
      · exact nhdsWithin_le_nhds ((isOpen_ne.preimage lineMap_continuous).eventually_mem
          (show lineMap c w (0 : ℝ) ≠ d by simpa using Ne.symm hd))
    have hl : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l, 0 ≤ T.quad 0 l (lineMap c w s) := by
      refine eventually_all.2 fun l => ?_
      rcases hpos l with hl | ⟨m, hm, hlm⟩
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
          ((T.quad 0 l).continuous_of_finiteDimensional.comp lineMap_continuous)).eventually_mem
          (show 0 < T.quad 0 l (lineMap c w (0 : ℝ)) by simpa using hl))] with s hs
        exact le_of_lt hs
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases hm with rfl | rfl
        · rw [hlm, hlin 0 _ (hc 0).1]
          exact mul_nonneg (le_of_lt hs) hi
        · rw [hlm, hlin 0 _ (hc 0).2]
          exact mul_nonneg (le_of_lt hs) hj
    obtain ⟨s, ⟨h1, h2, h3, h4⟩, hs⟩ := ((hl.and ((hne a).and ((hne b).and
      (nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one))))).and self_mem_nhdsWithin).exists
    replace h4 : s < 1 := h4
    exact (hout _ (by rw [segment_eq_image_lineMap]; exact ⟨s, ⟨le_of_lt hs, h4.le⟩, rfl⟩)
      (htri _ h1)).elim h2 h3
  filter_upwards [(isOpen_lt ((T.continuous_quad l).comp (continuous_id.prodMk continuous_const))
    continuous_const).eventually_mem hlw] with ε hε z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨l, ?_⟩
  rw [hlin ε l (hlc ε)]
  exact mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_lt hε)

/-- A segment that meets the triangle in `a` and `b` alone, and those as ends only, stays out of
the thin quadrilaterals. -/
theorem eventually_quad_segment {x y : ℝ × ℝ}
    (hout : ∀ z ∈ segment ℝ x y, z ∈ T.tri → z = a ∨ z = b)
    (ha : a ∈ segment ℝ x y → a = x ∨ a = y) (hb : b ∈ segment ℝ x y → b = x ∨ b = y) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ segment ℝ x y, ∃ l, T.quad ε l z ≤ 0 := by
  obtain ⟨ha1, hv1, hb1, ha2, hv2, hb2⟩ := T.coords
  have htri : ∀ z, (∀ l, 0 ≤ T.quad 0 l z) → z ∈ T.tri := fun z h =>
    T.mem_tri_of_quad (h 0) (h 1) (h 2)
  by_cases hmeet : ∃ z ∈ segment ℝ x y, z ∈ T.tri
  · obtain ⟨z, hz, hzT⟩ := hmeet
    rcases eq_or_ne x y with rfl | hxy
    · simp only [segment_same, mem_singleton_iff, forall_eq] at hout hz ⊢
      subst hz
      refine Eventually.of_forall fun ε => ?_
      rcases hout hzT with h | h <;> rw [h]
      · exact ⟨1, by simp [quad_apply, *]⟩
      · exact ⟨0, by simp [quad_apply, *]⟩
    have hout' : ∀ z ∈ segment ℝ y x, z ∈ T.tri → z = a ∨ z = b := by
      rwa [segment_symm]
    have hA : ∀ c w, a = c → c ≠ w → (∀ z ∈ segment ℝ c w, z ∈ T.tri → z = a ∨ z = b) →
        ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ segment ℝ c w, ∃ l, T.quad ε l z ≤ 0 := by
      intro c w hac hne hw
      subst hac
      exact T.eventually_quad_tip hne hw (i := 1) (j := 3) (fun ε => by simp [quad_apply, *]) htri
        fun l => by
          fin_cases l
          · exact Or.inl (by simp [quad_apply, *])
          · exact Or.inr ⟨1, Or.inl rfl, fun z => rfl⟩
          · exact Or.inr ⟨3, Or.inr rfl, fun z => by simp [quad_apply]⟩
          · exact Or.inr ⟨3, Or.inr rfl, fun z => rfl⟩
    have hB : ∀ c w, b = c → c ≠ w → (∀ z ∈ segment ℝ c w, z ∈ T.tri → z = a ∨ z = b) →
        ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ segment ℝ c w, ∃ l, T.quad ε l z ≤ 0 := by
      intro c w hbc hne hw
      subst hbc
      exact T.eventually_quad_tip hne hw (i := 0) (j := 2) (fun ε => by simp [quad_apply, *]) htri
        fun l => by
          fin_cases l
          · exact Or.inr ⟨0, Or.inl rfl, fun z => rfl⟩
          · exact Or.inl (by simp [quad_apply, *])
          · exact Or.inr ⟨2, Or.inr rfl, fun z => rfl⟩
          · exact Or.inr ⟨2, Or.inr rfl, fun z => by simp [quad_apply]⟩
    rcases hout z hz hzT with hza | hzb
    · rcases ha (hza ▸ hz) with h | h
      · exact hA x y h hxy hout
      · rw [segment_symm]
        exact hA y x h hxy.symm hout'
    · rcases hb (hzb ▸ hz) with h | h
      · exact hB x y h hxy hout
      · rw [segment_symm]
        exact hB y x h hxy.symm hout'
  · push Not at hmeet
    refine IsCompact.eventually_forall_of_forall_eventually ?_ fun z hz => ?_
    · rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image lineMap_continuous
    obtain ⟨i, hi⟩ : ∃ i, T.quad 0 i z < 0 := by
      by_contra hcon
      push Not at hcon
      exact hmeet z hz (htri _ hcon)
    filter_upwards [(isOpen_lt (T.continuous_quad i) continuous_const).eventually_mem
      (show (0, z) ∈ {p : ℝ × (ℝ × ℝ) | T.quad p.1 i p.2 < 0} from hi)] with p hp
    exact ⟨i, le_of_lt hp⟩

/-- A point inside the quadrilateral is between a tip and the axis. -/
theorem mem_interior_of_quad {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (haK : a ∈ closure K)
    (hbK : b ∈ closure K) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : lineMap (midpoint ℝ a b) v (-ε) ∈ interior K)
    (hε₂ : lineMap (midpoint ℝ a b) v (1 + ε) ∈ interior K) {z : ℝ × ℝ}
    (hz : ∀ i, 0 < T.quad ε i z) : z ∈ interior K := by
  obtain ⟨ha1, hv1, hb1, ha2, hv2, hb2⟩ := T.coords
  have hmid1 : T.α (midpoint ℝ a b) = 1 / 2 := by
    rw [AffineMap.map_midpoint, ha1, hb1, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
    norm_num
  have hmid2 : T.β (midpoint ℝ a b) = 1 / 2 := by
    rw [AffineMap.map_midpoint, ha2, hb2, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
    norm_num
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  simp only [quad_apply] at h0 h1 h2 h3
  set σ := T.β z - T.α z with hσdef
  set η := T.height z with hηdef
  have hσ : -1 < σ ∧ σ < 1 := by
    constructor <;> nlinarith
  have key : ∀ c, c ∈ closure K → ∀ τ, 0 ≤ τ → τ < 1 → -ε * (1 - τ) < η →
      η < (1 + ε) * (1 - τ) → lineMap (lineMap (midpoint ℝ a b) v (η / (1 - τ))) c τ = z →
      z ∈ interior K := by
    intro c hc τ hτ0 hτ1 hη0 hη1 heq
    have hτ : 0 < 1 - τ := sub_pos.2 hτ1
    have hP : lineMap (midpoint ℝ a b) v (η / (1 - τ)) ∈ interior K := by
      refine hK.interior.segment_subset hε₁ hε₂ ?_
      have hmem : η / (1 - τ) ∈ segment ℝ (-ε) (1 + ε) := by
        rw [segment_eq_Icc (by linarith)]
        exact ⟨(le_div_iff₀ hτ).2 hη0.le, (div_le_iff₀ hτ).2 hη1.le⟩
      rw [← image_segment]
      exact mem_image_of_mem _ hmem
    rcases hτ0.eq_or_lt with rfl | hτ0
    · rw [lineMap_apply_zero] at heq
      exact heq ▸ hP
    · refine hK.openSegment_interior_closure_subset_interior hP hc ?_
      rw [openSegment_eq_image_lineMap]
      exact ⟨τ, ⟨hτ0, hτ1⟩, heq⟩
  rcases le_total 0 σ with hσ0 | hσ0
  · refine key b hbK σ hσ0 hσ.2 (by simp only [hηdef, height, hσdef]; nlinarith)
      (by simp only [hηdef, height, hσdef]; nlinarith) (T.ext_coords ?_ ?_)
    all_goals
      have hne : (1 : ℝ) - σ ≠ 0 := by linarith
      simp only [apply_lineMap, lineMap_apply_ring', hmid1, hmid2, hv1, hv2, hb1, hb2]
      field_simp
      simp only [hηdef, height, hσdef]
      ring
  · refine key a haK (-σ) (by linarith) (by linarith)
      (by simp only [hηdef, height, hσdef]; nlinarith)
      (by simp only [hηdef, height, hσdef]; nlinarith) (T.ext_coords ?_ ?_)
    all_goals
      have hne : (1 : ℝ) + σ ≠ 0 := by linarith
      simp only [apply_lineMap, lineMap_apply_ring', hmid1, hmid2, hv1, hv2, ha1, ha2,
        sub_neg_eq_add]
      field_simp
      simp only [hηdef, height, hσdef]
      ring

/-- A thin quadrilateral with tips `a` and `b` about the triangle: `v` and the middle of `a b`
are inside, inside is within the interior of `K`, and finitely many segments that meet the
triangle in `a` and `b` alone, as ends only, stay out of the inside. -/
theorem exists_quad {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (haK : a ∈ closure K)
    (hbK : b ∈ closure K) (hvK : v ∈ interior K) (hab : openSegment ℝ a b ⊆ interior K)
    {ι : Type*} [Finite ι] (x y : ι → ℝ × ℝ)
    (hout : ∀ k, ∀ z ∈ segment ℝ (x k) (y k), z ∈ T.tri → z = a ∨ z = b)
    (hend : ∀ k, (a ∈ segment ℝ (x k) (y k) → a = x k ∨ a = y k) ∧
      (b ∈ segment ℝ (x k) (y k) → b = x k ∨ b = y k)) :
    ∃ ℓ : Fin 4 → (ℝ × ℝ) →ᵃ[ℝ] ℝ, (∀ i, 0 < ℓ i v) ∧ (∀ i, 0 < ℓ i (midpoint ℝ a b)) ∧
      ((∀ i, 0 ≤ ℓ i a) ∧ ∃ i, ℓ i a = 0) ∧ ((∀ i, 0 ≤ ℓ i b) ∧ ∃ i, ℓ i b = 0) ∧
      (∀ z, (∀ i, 0 < ℓ i z) → z ∈ interior K) ∧
      ∀ k, ∀ z ∈ segment ℝ (x k) (y k), ∃ i, ℓ i z ≤ 0 := by
  obtain ⟨ha1, hv1, hb1, ha2, hv2, hb2⟩ := T.coords
  have hMK : midpoint ℝ a b ∈ interior K := hab (by
    rw [openSegment_eq_image_lineMap]
    refine ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [midpoint, invOf_eq_inv])
  have hc : ∀ f : ℝ → ℝ, Continuous f → lineMap (midpoint ℝ a b) v (f 0) ∈ interior K →
      ∀ᶠ ε in 𝓝 (0 : ℝ), lineMap (midpoint ℝ a b) v (f ε) ∈ interior K := fun f hf h =>
    (isOpen_interior.preimage (lineMap_continuous.comp hf)).eventually_mem h
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), lineMap (midpoint ℝ a b) v (-ε) ∈ interior K ∧
      lineMap (midpoint ℝ a b) v (1 + ε) ∈ interior K ∧
      ∀ k, ∀ z ∈ segment ℝ (x k) (y k), ∃ l, T.quad ε l z ≤ 0 :=
    nhdsWithin_le_nhds ((hc _ continuous_neg (by simpa using hMK)).and
      ((hc _ (continuous_const_add 1) (by simpa using hvK)).and
        (eventually_all.2 fun k => T.eventually_quad_segment (hout k) (hend k).1 (hend k).2)))
  obtain ⟨ε, ⟨hε₁, hε₂, hεk⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hmid1 : T.α (midpoint ℝ a b) = 1 / 2 := by
    rw [AffineMap.map_midpoint, ha1, hb1, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
    norm_num
  have hmid2 : T.β (midpoint ℝ a b) = 1 / 2 := by
    rw [AffineMap.map_midpoint, ha2, hb2, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
    norm_num
  replace hε : (0 : ℝ) < ε := hε
  refine ⟨T.quad ε, fun i => ?_, fun i => ?_, ⟨fun i => ?_, 1, ?_⟩, ⟨fun i => ?_, 0, ?_⟩,
    fun z hz => T.mem_interior_of_quad hK haK hbK hε hε₁ hε₂ hz, hεk⟩
  · fin_cases i <;> simp [quad_apply, hv1, hv2] <;> linarith
  · fin_cases i <;> simp only [quad_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hmid1,
      hmid2] <;> linarith
  · fin_cases i <;> simp [quad_apply, ha1, ha2] <;> linarith
  · simp [quad_apply, ha1, ha2]
  · fin_cases i <;> simp [quad_apply, hb1, hb2] <;> linarith
  · simp [quad_apply, hb1, hb2]

end EarFrame

end FloerLinks.SameLink
