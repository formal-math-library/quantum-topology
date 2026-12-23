import Canon.Lemmas.FurtherNotions.FermionTwist.CoreSigns
import Canon.Lemmas.Supergeometry.Line.HalfLine
import Canon.Lemmas.Supergeometry.Line.LocalModel

/-!
# The sides of an object

In a chart the positive side of a point of the core of an object is that of positive or that of
negative time.

## Main definitions

* `FurtherNotions.sideSign Y y`: the sign of the time on the positive side of the point `y` of the core.

## Main results

* `FurtherNotions.eventually_mem_side_iff`: it is the same in every chart.
* `FurtherNotions.sideSign_eq`: maps of objects preserve it.
-/

open TopologicalSpace Set Filter Topology Supermanifold
open SuperCommAlgebra (LinePoint LineIsometry)

noncomputable section

namespace FurtherNotions

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S}

/-- In a chart the sides of an object are given by a sign of the time. -/
theorem exists_side (Y : LineObject S) {y : Y.total.space} (hy : y ∈ range Y.incl)
    {c : LineChart Y.total} (hc : c ∈ Y.atlas) (hyc : y ∈ c.domain) : ∃ ε : ℤˣ, ∀ᶠ z in 𝓝 y,
      ∀ h : z ∈ c.domain, (z ∈ Y.plus ↔ 0 < (ε : ℤ) * Y.total.evalAt ⟨z, h⟩ c.coords.time) ∧
        (z ∈ Y.minus ↔ (ε : ℤ) * Y.total.evalAt ⟨z, h⟩ c.coords.time < 0) := by
  obtain ⟨σ, hσ⟩ := Y.exists_mem_side_iff hc (y := ⟨y, hyc⟩) hy
  have hσ' : ∀ᶠ z in 𝓝 y, ∀ h : z ∈ c.domain,
      (z ∈ Y.plus ↔ 0 < σ * Y.total.evalAt ⟨z, h⟩ c.coords.time) ∧
        (z ∈ Y.minus ↔ σ * Y.total.evalAt ⟨z, h⟩ c.coords.time < 0) := by
    rw [← c.domain.isOpenEmbedding'.map_nhds_eq ⟨y, hyc⟩]
    exact hσ.mono fun x hx _ => hx
  obtain ⟨z, ⟨hz, hzc⟩, hzp⟩ := mem_closure_iff_nhds.1 (Y.core_subset_closure hy).1 _
    (inter_mem hσ' (c.domain.2.mem_nhds hyc))
  have hz' := (hz hzc).1.1 hzp
  rcases lt_trichotomy σ 0 with h | rfl | h
  · refine ⟨-1, hσ'.mono fun z hz hzc => ?_⟩
    rw [(hz hzc).1, (hz hzc).2, ← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.2 h), ← neg_mul_neg,
      ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (neg_pos.2 h)]
    simp
  · simp at hz'
  · refine ⟨1, hσ'.mono fun z hz hzc => ?_⟩
    rw [(hz hzc).1, (hz hzc).2, mul_pos_iff_of_pos_left h, ← neg_pos, ← mul_neg,
      mul_pos_iff_of_pos_left h]
    simp

/-- An isometry that maps the positive side of an object to that of another preserves its sign. -/
theorem side_unique {Y' : LineObject S'} {Y : LineObject S} {κ : LocalHom Y'.total Y.total}
    (hκ : LineFamily.IsIsometry f Y'.toLineFamily Y.toLineFamily κ)
    (hp : κ.image Y'.plus ⊆ Y.plus) {y : κ.domain} (hy : y.1 ∈ range Y'.incl)
    (hy' : κ.map y ∈ range Y.incl) {c' : LineChart Y'.total} (hc' : c' ∈ Y'.atlas)
    (hyc' : y.1 ∈ c'.domain) {c : LineChart Y.total} (hc : c ∈ Y.atlas) (hyc : κ.map y ∈ c.domain)
    {ε' ε : ℤˣ} (h' : ∀ᶠ z in 𝓝 y.1, ∀ h : z ∈ c'.domain,
      0 < (ε' : ℤ) * Y'.total.evalAt ⟨z, h⟩ c'.coords.time → z ∈ Y'.plus)
    (h : ∀ᶠ z in 𝓝 (κ.map y), ∀ h : z ∈ c.domain,
      z ∈ Y.plus → 0 < (ε : ℤ) * Y.total.evalAt ⟨z, h⟩ c.coords.time) : ε' = ε := by
  obtain ⟨W, h₁, h₂, hyW, hW⟩ := (hκ.2 c' hc' c hc y hyc' hyc).time_sub_time
  have hP : ∀ᶠ z in 𝓝 y.1, ∃ (hz : z ∈ κ.domain), (⟨z, hz⟩ : κ.domain) ∈ W ∧
      (∀ h : κ.map ⟨z, hz⟩ ∈ c.domain, κ.map ⟨z, hz⟩ ∈ Y.plus →
        0 < (ε : ℤ) * Y.total.evalAt ⟨_, h⟩ c.coords.time) := by
    rw [← κ.domain.isOpenEmbedding'.map_nhds_eq y]
    exact (Filter.Eventually.and (W.2.mem_nhds hyW)
      (κ.map.toContinuousMap.continuous.continuousAt.eventually h)).mono fun z hz => ⟨z.2, hz⟩
  have hf := (Y'.isOpenEmbedding c' hc').1
  have hO := hf.isOpenMap.image_mem_nhds (x := ⟨y.1, hyc'⟩)
    (continuous_subtype_val.continuousAt.eventually (h'.and hP))
  have hy₀ : c'.position Y'.proj ⟨y.1, hyc'⟩ = (Y'.proj y.1, (ε' : ℤ) * (0 : ℝ)) := by
    obtain ⟨_, _⟩ := y
    obtain ⟨y, rfl⟩ := hy
    exact Prod.ext rfl ((Y'.evalAt_time hc' hyc').trans (mul_zero _).symm)
  have hc₀ : Continuous fun t : ℝ => (Y'.proj y.1, (ε' : ℤ) * t) := by fun_prop
  rw [hy₀] at hO
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 (hc₀.continuousAt.preimage_mem_nhds hO)
  obtain ⟨z, ⟨hz, hzκ, hzW, hzc⟩, e⟩ := hB (show δ / 2 ∈ _ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ)
  have hzt : Y'.total.evalAt z c'.coords.time = (ε' : ℤ) * (δ / 2) := congrArg Prod.snd e
  have hε : ((ε' : ℤ) : ℝ) * (ε' : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε'
  have hzp : z.1 ∈ Y'.plus := hz z.2 (by
    rw [hzt, ← mul_assoc, hε, one_mul]
    exact half_pos hδ)
  have h₃ := hzc (h₂ hzW) (hp ⟨_, hzp, rfl⟩)
  have e₁ : Y.total.evalAt ⟨κ.map y, hyc⟩ c.coords.time = 0 := by
    obtain ⟨x, hx⟩ := hy'
    simp only [← hx]
    exact Y.evalAt_time hc (hx ▸ hyc)
  have e₂ : Y'.total.evalAt ⟨y.1, hyc'⟩ c'.coords.time = 0 :=
    (congrArg Prod.snd hy₀).trans (mul_zero _)
  have key := hW ⟨⟨z.1, hzκ⟩, hzW⟩ ⟨y, hyW⟩ (congrArg Prod.fst e)
  have k (x : W) : (Y'.total.sub κ.domain).evalAt ⟨x.1, h₂ x.2⟩ (c.pullback κ.map).coords.time =
      Y.total.evalAt ⟨κ.map x.1, h₂ x.2⟩ c.coords.time := evalAt_pullback κ.map _ _
  have k' (x : W) : (Y'.total.sub κ.domain).evalAt ⟨x.1, h₁ x.2⟩
      (c'.pullback (Y'.total.incl κ.domain)).coords.time =
        Y'.total.evalAt ⟨x.1.1, h₁ x.2⟩ c'.coords.time := evalAt_pullback (Y'.total.incl _) _ _
  rw [k, k, k', k', e₁, e₂, sub_zero, sub_zero, hzt] at key
  rw [key, ← mul_assoc, mul_pos_iff_of_pos_right (half_pos hδ)] at h₃
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    first | rfl | norm_num at h₃

/-- The sign of the time on the positive side of a point of the core of an object. -/
def sideSign (Y : LineObject S) (y : range Y.incl) : ℤˣ :=
  (exists_side Y y.2 (nearChart_mem Y.toLineFamily y.1) (mem_nearChart Y.toLineFamily y.1)).choose

/-- In every chart the sides of an object are given by the sign of the time. -/
theorem eventually_mem_side_iff (Y : LineObject S) (y : range Y.incl) {c : LineChart Y.total}
    (hc : c ∈ Y.atlas) (hy : y.1 ∈ c.domain) : ∀ᶠ z in 𝓝 y.1, ∀ h : z ∈ c.domain,
      (z ∈ Y.plus ↔ 0 < (sideSign Y y : ℤ) * Y.total.evalAt ⟨z, h⟩ c.coords.time) ∧
      (z ∈ Y.minus ↔ (sideSign Y y : ℤ) * Y.total.evalAt ⟨z, h⟩ c.coords.time < 0) := by
  obtain ⟨ε, hε⟩ := exists_side Y y.2 hc hy
  have h := (exists_side Y y.2 (nearChart_mem Y.toLineFamily y.1)
    (mem_nearChart Y.toLineFamily y.1)).choose_spec
  obtain rfl : ε = sideSign Y y := side_unique (κ := .ofHom (.id _)) (y := ⟨y.1, trivial⟩)
    Y.isIsometry_id (LocalHom.image_ofHom_id _).subset y.2 y.2 hc hy (nearChart_mem _ _)
    (mem_nearChart _ _) (hε.mono fun z hz h => (hz h).1.2) (h.mono fun z hz h => (hz h).1.1)
  exact hε

/-- Maps of objects preserve the sign of the time on the positive side. -/
theorem sideSign_eq {Y' : LineObject S'} {Y : LineObject S} (φ : LineObject.Map f Y' Y)
    (y : range Y'.incl) : sideSign Y (φ.germ.toFun y) = sideSign Y' y := by
  obtain ⟨⟨κ, hA, hB⟩, e, hκ⟩ := φ.exists_isMap
  obtain ⟨φ, _⟩ := φ
  obtain rfl := e
  exact (side_unique (y := ⟨y.1, hA y.2⟩) hκ.1 hκ.2.2.1 y.2 (hB ⟨_, y.2, rfl⟩)
    (nearChart_mem _ _) (mem_nearChart _ _) (nearChart_mem _ _) (mem_nearChart _ _)
    ((eventually_mem_side_iff Y' y (nearChart_mem _ _) (mem_nearChart _ _)).mono
      fun z hz h => (hz h).1.2)
    ((eventually_mem_side_iff Y ⟨_, hB ⟨⟨y.1, hA y.2⟩, y.2, rfl⟩⟩ (nearChart_mem _ _)
      (mem_nearChart _ _)).mono fun z hz h => (hz h).1.1)).symm

end FurtherNotions

end
