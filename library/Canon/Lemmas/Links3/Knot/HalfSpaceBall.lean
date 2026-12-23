import Canon.Knot.Sphere
import Canon.Lemmas.Knot.FlatDisc
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The half-space as the ball without a point of its boundary

The map `Published3.HalfSpaceBall.toBall` is the inversion of `ℝ³ × ℝ` that carries the half-space
of the points of height at most `1` onto the closed unit ball of `ℝ⁴` without the pole
`(0, 0, 0, 1)`.  On the boundary it is the inverse stereographic projection `Knot.stereoInv`.

## Main results

* `Published3.HalfSpaceBall.chart`: the inversion as a partial homeomorphism, smooth in both
  directions.
* `Published3.HalfSpaceBall.norm_toBall_le_one_iff`: the half-space goes to the ball.
* `Published3.HalfSpaceBall.toBall_one`: the values on the boundary.
* `Published3.HalfSpaceBall.exists_chart_iff`: charts adapted to the ball and to a surface in it
  correspond to charts adapted to the half-space and to a surface in it.
* `Published3.HalfSpaceBall.exists_chart_hemisphere`: such charts for a hemisphere.
-/

open scoped ContDiff Manifold
open Knot Set

noncomputable section

namespace Published3.HalfSpaceBall

/-- The denominator of the inversion. -/
def denom (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ := ‖p.1‖ ^ 2 + (2 - p.2) ^ 2

/-- The inversion that carries the half-space of the points of height at most `1` into the closed
unit ball: the point `(x, t)` goes to `(2x, ‖x‖² + (1 - t)² - 1) / (‖x‖² + (2 - t)²)`. -/
def toBall (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[2 * p.1 0 / denom p, 2 * p.1 1 / denom p, 2 * p.1 2 / denom p,
    (‖p.1‖ ^ 2 + (1 - p.2) ^ 2 - 1) / denom p]

/-- The denominator of the inverse of the inversion. -/
def codenom (y : EuclideanSpace ℝ (Fin 4)) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + (1 - y 3) ^ 2

/-- The inverse of the inversion. -/
def ofBall (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[2 * y 0 / codenom y, 2 * y 1 / codenom y, 2 * y 2 / codenom y],
    1 - (1 - ‖y‖ ^ 2) / codenom y)

theorem codenom_toBall {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : denom p ≠ 0) :
    codenom (toBall p) = 4 / denom p := by
  have h := norm_sq_eq_sum_three p.1
  have hd : denom p = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (2 - p.2) ^ 2 := by rw [denom, h]
  simp only [codenom, toBall, h, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  rw [hd]
  ring

theorem one_sub_norm_sq_toBall {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : denom p ≠ 0) :
    1 - ‖toBall p‖ ^ 2 = 4 * (1 - p.2) / denom p := by
  have h := norm_sq_eq_sum_three p.1
  have hd : denom p = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (2 - p.2) ^ 2 := by rw [denom, h]
  rw [norm_sq_eq_sum_four]
  simp only [toBall, h, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  rw [hd]
  ring

theorem denom_ofBall {y : EuclideanSpace ℝ (Fin 4)} (hy : codenom y ≠ 0) :
    denom (ofBall y) = 4 / codenom y := by
  have hd : codenom y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + (1 - y 3) ^ 2 := rfl
  simp only [denom, ofBall, norm_sq_eq_sum_three, norm_sq_eq_sum_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  rw [hd]
  ring

theorem ofBall_toBall {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : denom p ≠ 0) :
    ofBall (toBall p) = p := by
  refine Prod.ext ?_ ?_
  · ext i
    simp only [ofBall, codenom_toBall hp]
    fin_cases i <;> simp [toBall] <;> field_simp <;> ring
  · simp only [ofBall, codenom_toBall hp, one_sub_norm_sq_toBall hp]
    field_simp
    ring

theorem toBall_ofBall {y : EuclideanSpace ℝ (Fin 4)} (hy : codenom y ≠ 0) :
    toBall (ofBall y) = y := by
  have hd : codenom y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + (1 - y 3) ^ 2 := rfl
  ext i
  simp only [toBall, denom_ofBall hy]
  fin_cases i
  · simp [ofBall]; field_simp; ring
  · simp [ofBall]; field_simp; ring
  · simp [ofBall]; field_simp; ring
  · simp [ofBall, norm_sq_eq_sum_three, norm_sq_eq_sum_four]
    field_simp
    rw [hd]
    ring

theorem contDiff_denom : ContDiff ℝ ∞ denom := by
  unfold denom
  exact (contDiff_fst.norm_sq ℝ).add ((contDiff_const.sub contDiff_snd).pow 2)

theorem contDiff_codenom : ContDiff ℝ ∞ codenom := by
  unfold codenom
  fun_prop

theorem contDiffOn_toBall : ContDiffOn ℝ ∞ toBall {p | denom p ≠ 0} := by
  have hn : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ => ‖p.1‖ ^ 2 :=
    contDiff_fst.norm_sq ℝ
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact ContDiffOn.div (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ => 2 * p.1 0) (by fun_prop)
      contDiff_denom.contDiffOn fun p hp => hp
  · exact ContDiffOn.div (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ => 2 * p.1 1) (by fun_prop)
      contDiff_denom.contDiffOn fun p hp => hp
  · exact ContDiffOn.div (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ => 2 * p.1 2) (by fun_prop)
      contDiff_denom.contDiffOn fun p hp => hp
  · exact ContDiffOn.div
      (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ => ‖p.1‖ ^ 2 + (1 - p.2) ^ 2 - 1)
      (by fun_prop) contDiff_denom.contDiffOn fun p hp => hp

theorem contDiffOn_ofBall : ContDiffOn ℝ ∞ ofBall {y | codenom y ≠ 0} := by
  refine ContDiffOn.prodMk (contDiffOn_euclidean.2 fun i => ?_) (contDiffOn_const.sub
    (ContDiffOn.div (contDiff_const.sub (contDiff_id.norm_sq ℝ)).contDiffOn
      contDiff_codenom.contDiffOn fun p hp => hp))
  fin_cases i
  · exact ContDiffOn.div (f := fun y : EuclideanSpace ℝ (Fin 4) => 2 * y 0) (by fun_prop)
      contDiff_codenom.contDiffOn fun p hp => hp
  · exact ContDiffOn.div (f := fun y : EuclideanSpace ℝ (Fin 4) => 2 * y 1) (by fun_prop)
      contDiff_codenom.contDiffOn fun p hp => hp
  · exact ContDiffOn.div (f := fun y : EuclideanSpace ℝ (Fin 4) => 2 * y 2) (by fun_prop)
      contDiff_codenom.contDiffOn fun p hp => hp

/-- The inversion as a partial homeomorphism. -/
def chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)) where
  toFun := toBall
  invFun := ofBall
  source := {p | denom p ≠ 0}
  target := {y | codenom y ≠ 0}
  map_source' p hp := by
    simpa [codenom_toBall hp] using hp
  map_target' y hy := by
    simpa [denom_ofBall hy] using hy
  left_inv' p hp := ofBall_toBall hp
  right_inv' y hy := toBall_ofBall hy
  open_source := isOpen_ne_fun contDiff_denom.continuous continuous_const
  open_target := isOpen_ne_fun contDiff_codenom.continuous continuous_const
  continuousOn_toFun := contDiffOn_toBall.continuousOn
  continuousOn_invFun := contDiffOn_ofBall.continuousOn

/-- The half-space lies in the domain of the inversion. -/
theorem denom_pos {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 ≤ 1) : 0 < denom p := by
  have : 0 < (2 - p.2) ^ 2 := by nlinarith
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) this

/-- A point of the domain goes to the ball exactly when it lies in the half-space. -/
theorem norm_toBall_le_one_iff {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : denom p ≠ 0) :
    ‖toBall p‖ ≤ 1 ↔ p.2 ≤ 1 := by
  have h := one_sub_norm_sq_toBall hp
  have hp' : 0 < denom p := lt_of_le_of_ne (by unfold denom; positivity) hp.symm
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← sub_nonneg, h, le_div_iff₀ hp', zero_mul]
  constructor <;> intro h' <;> linarith

/-- A point of the domain goes to the unit sphere exactly when it has the height `1`. -/
theorem norm_toBall_eq_one_iff {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : denom p ≠ 0) :
    ‖toBall p‖ = 1 ↔ p.2 = 1 := by
  have h := one_sub_norm_sq_toBall hp
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, eq_comm, ← sub_eq_zero, h,
    div_eq_zero_iff, or_iff_left hp]
  constructor <;> intro h' <;> linarith

/-- On the boundary the inversion is the inverse stereographic projection. -/
theorem toBall_one (x : EuclideanSpace ℝ (Fin 3)) : toBall (x, 1) = stereoInv x := by
  have hd : denom (x, 1) = ‖x‖ ^ 2 + 1 := by norm_num [denom]
  rw [stereoInv_apply, toBall, hd]
  ext i
  fin_cases i <;> simp

/-- A chart that carries one set to another stays such a chart after a change of coordinates. -/
theorem image_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (ψ : OpenPartialHomeomorph X Y) (φ : OpenPartialHomeomorph Y Z) {s : Set X}
    {t : Set Y} {u : Set Z} (h : ∀ x ∈ ψ.source, ψ x ∈ t ↔ x ∈ s)
    (h' : φ '' (φ.source ∩ t) = φ.target ∩ u) :
    (ψ ≫ₕ φ) '' ((ψ ≫ₕ φ).source ∩ s) = (ψ ≫ₕ φ).target ∩ u := by
  refine OpenPartialHomeomorph.IsImage.image_eq fun x hx => ?_
  have h1 : φ.IsImage t u := .of_image_eq h'
  exact (h1 hx.2).trans (h x hx.1)

/-- The inversion carries a subset `S` of the half-space to a subset of the ball.  The first one has
charts adapted to it and to the half-space if and only if the second one has charts adapted to it
and to the ball. -/
theorem exists_chart_iff {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hS : S ⊆ {p | p.2 ≤ 1}) :
    (∀ y ∈ toBall '' S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)), y ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ toBall '' S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) ↔
    ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ)
      (EuclideanSpace ℝ (Fin 4)), p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ {q | q.2 ≤ 1}) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hsrc : S ⊆ chart.source := fun p hp => (denom_pos (hS hp)).ne'
  have hB (p) (hp : p ∈ chart.source) :
      chart p ∈ Metric.closedBall 0 1 ↔ p ∈ {q : EuclideanSpace ℝ (Fin 3) × ℝ | q.2 ≤ 1} := by
    rw [mem_closedBall_zero_iff]
    exact norm_toBall_le_one_iff hp
  have hSS (p) (hp : p ∈ chart.source) : chart p ∈ toBall '' S ↔ p ∈ S :=
    ⟨fun ⟨q, hq, hqp⟩ => chart.injOn (hsrc hq) hp hqp ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  constructor
  · intro h p hp
    obtain ⟨φ, hpφ, hφ, hφ', h1, h2⟩ := h _ ⟨p, hp, rfl⟩
    exact ⟨chart ≫ₕ φ, ⟨hsrc hp, hpφ⟩, hφ.comp (contDiffOn_toBall.mono fun q hq => hq.1)
      fun q hq => hq.2, contDiffOn_ofBall.comp (hφ'.mono fun q hq => hq.1) fun q hq => hq.2,
      image_trans chart φ hB h1, image_trans chart φ hSS h2⟩
  · rintro h _ ⟨p, hp, rfl⟩
    obtain ⟨φ, hpφ, hφ, hφ', h1, h2⟩ := h p hp
    have hpt : toBall p ∈ chart.target := chart.map_source (hsrc hp)
    refine ⟨chart.symm ≫ₕ φ, ⟨hpt, ?_⟩, hφ.comp (contDiffOn_ofBall.mono fun q hq => hq.1)
      fun q hq => hq.2, contDiffOn_toBall.comp (hφ'.mono fun q hq => hq.1) fun q hq => hq.2,
      image_trans chart.symm φ (fun y hy => ?_) h1, image_trans chart.symm φ (fun y hy => ?_) h2⟩
    · show ofBall (toBall p) ∈ φ.source
      rwa [ofBall_toBall (hsrc hp)]
    · rw [← hB _ (chart.map_target hy), chart.right_inv hy]
    · rw [← hSS _ (chart.map_target hy), chart.right_inv hy]

/-- The hemisphere of radius `1` below the unit circle of a plane at the height `1`. -/
def hemisphere : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.1 2 = 0 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 + (1 - p.2) ^ 2 = 1 ∧ p.2 ≤ 1}

/-- The inversion carries the hemisphere to a flat disc. -/
theorem toBall_image_hemisphere : toBall '' hemisphere = flatDisc := by
  have key {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : denom p ≠ 0) :
      toBall p ∈ flatDisc ↔ p ∈ hemisphere := by
    have h2 : toBall p 2 = 0 ↔ p.1 2 = 0 := by simp [toBall, hp]
    have h3 : toBall p 3 = 0 ↔ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (1 - p.2) ^ 2 = 1 := by
      simp [toBall, hp, norm_sq_eq_sum_three, sub_eq_zero]
    have h4 := norm_toBall_le_one_iff hp
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq_sum_four] at h4
    rw [mem_flatDisc, h2, h3]
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, by rw [a] at b; linarith, h4.1 ?_⟩
      rw [h2.2 a, h3.2 b]
      linarith
    · rintro ⟨a, b, c⟩
      have d : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + (1 - p.2) ^ 2 = 1 := by rw [a]; linarith
      refine ⟨a, d, ?_⟩
      have := h4.2 c
      rw [h2.2 a, h3.2 d] at this
      linarith
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (key (denom_pos hp.2.2).ne').2 hp
  · intro hy
    have hc : codenom y ≠ 0 := by
      unfold codenom
      rw [(mem_flatDisc.1 hy).2.1]
      positivity
    exact ⟨ofBall y, (key (chart.map_target hc)).1 ((toBall_ofBall hc).symm ▸ hy), toBall_ofBall hc⟩

/-- The hemisphere is compact. -/
theorem isCompact_hemisphere : IsCompact hemisphere := by
  have hsrc : hemisphere ⊆ chart.source := fun p hp => (denom_pos hp.2.2).ne'
  have e : hemisphere ≃ₜ flatDisc :=
    chart.homeomorphOfImageSubsetSource hsrc toBall_image_hemisphere
  have : CompactSpace flatDisc := flatDiscHomeomorph.compactSpace
  exact isCompact_iff_compactSpace.2 e.symm.compactSpace

/-- The hemisphere has charts adapted to it and to the half-space. -/
theorem exists_chart_hemisphere {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ hemisphere) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ {q | q.2 ≤ 1}) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ hemisphere) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  refine (exists_chart_iff fun q hq => hq.2.2).1 ?_ p hp
  rw [toBall_image_hemisphere]
  exact fun _ hy => exists_chart_flatDisc hy

end Published3.HalfSpaceBall
