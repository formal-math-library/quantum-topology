/-
A saddle of index one between two sections of a flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Transversal
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox

/-!
# A saddle of index one between two sections

A linear box of a flow at a zero with one contracting direction, and two sections crossing all
orbits but those leaving, respectively entering, the zero.  At a small scale the sides of the box
give on the lower section the points of a framed zero-sphere and on the upper one those of the
handle about its belt sphere.

## Main definitions

* `HandleCalculus.IsSaddleBetween`: the box and the two sections;
* `HandleCalculus.descent`, `HandleCalculus.beltSet`: the descent from the upper to the lower
  section, and the points where it is not defined;
* `HandleCalculus.footPoint`, `HandleCalculus.beltPoint`: the two sides of the box.
-/

open Set Function Filter Metric Module Manifold Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- The one-dimensional model space. -/
private abbrev V1 := EuclideanSpace ℝ (Fin (0 + 1))

/-- The three-dimensional model space. -/
private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The zero-sphere. -/
private abbrev S0 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)

/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace V3 N₀] [IsManifold (𝓡 3) ∞ N₀]
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁]

/-- A linear box of a flow at a zero with one contracting direction and two sections, given by
their orbit maps, which cross all the orbits but those leaving, respectively entering, the zero.
At the scale `δ` an orbit meets the box in one segment only. -/
structure IsSaddleBetween (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (c : ℝ × V3 → M)
    (Φ₀ : ℝ × N₀ → M) (Φ₁ : ℝ × N₁ → M) (δ : ℝ) (oM : Manifold.Orientation (𝓡 4) M)
    (o₀ : Manifold.Orientation (𝓡 3) N₀) (o₁ : Manifold.Orientation (𝓡 3) N₁) : Prop where
  /-- The flow. -/
  isFlow : IsFlowOf φ X
  /-- The box. -/
  isFlowBox : IsFlowBox φ c
  /-- The box is positive at its centre. -/
  preservesAt_zero : (lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt oM c 0
  /-- The orbits through the lower section. -/
  isLocalDiffeomorph_low : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ Φ₀
  /-- An orbit crosses the lower section once. -/
  injective_low : Injective Φ₀
  /-- The orbit map of the lower section is equivariant. -/
  flow_low : ∀ t s z, φ t (Φ₀ (s, z)) = Φ₀ (t + s, z)
  /-- The lower section is crossed upwards. -/
  preserves_low : (lineOrientation.prod o₀).Preserves oM Φ₀
  /-- The orbits through the upper section. -/
  isLocalDiffeomorph_high : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ Φ₁
  /-- An orbit crosses the upper section once. -/
  injective_high : Injective Φ₁
  /-- The orbit map of the upper section is equivariant. -/
  flow_high : ∀ t s y, φ t (Φ₁ (s, y)) = Φ₁ (t + s, y)
  /-- The upper section is crossed upwards. -/
  preserves_high : (lineOrientation.prod o₁).Preserves oM Φ₁
  /-- In the box the orbits crossing the lower section are those off the expanding plane. -/
  mem_low_iff : ∀ q ∈ boxDomain, c q ∈ range Φ₀ ↔ q.1 ≠ 0
  /-- In the box the orbits crossing the upper section are those off the contracting line. -/
  mem_high_iff : ∀ q ∈ boxDomain, c q ∈ range Φ₁ ↔ q.2 ≠ 0
  /-- The other orbits reach the box on the expanding plane. -/
  exists_of_notMem_low : ∀ x ∉ range Φ₀, ∃ t, ∃ q ∈ boxDomain, q.1 = 0 ∧ φ t x = c q
  /-- The other orbits reach the box on the contracting line. -/
  exists_of_notMem_high : ∀ x ∉ range Φ₁, ∃ t, ∃ q ∈ boxDomain, q.2 = 0 ∧ φ t x = c q
  /-- The scale is positive. -/
  pos : 0 < δ
  /-- The scale is at most one. -/
  le_one : δ ≤ 1
  /-- At this scale an orbit meets the box in one segment. -/
  eq_boxFlow : ∀ q q' : ℝ × V3, ∀ t, ‖q.1‖ ≤ δ → ‖q.2‖ ≤ δ → ‖q'.1‖ ≤ δ → ‖q'.2‖ ≤ δ →
    φ t (c q) = c q' → q' = boxFlow t q

/-- The crossing with the lower section of the orbit through a point of the upper one. -/
def descent [Nonempty N₀] (Φ₀ : ℝ × N₀ → M) (Φ₁ : ℝ × N₁ → M) (y : N₁) : N₀ :=
  crossing Φ₀ (Φ₁ (0, y))

/-- The points of the upper section whose orbits do not cross the lower one. -/
def beltSet (Φ₀ : ℝ × N₀ → M) (Φ₁ : ℝ × N₁ → M) : Set N₁ := {y | Φ₁ (0, y) ∉ range Φ₀}

/-- The point of the side of the box over a point of `S0 × ℝ³`. -/
def footPoint (δ : ℝ) (p : S0 × V3) : ℝ × V3 := (δ * (p.1 : V1) 0, δ • p.2)

/-- The point of the box over a point of `ℝ¹ × S2`. -/
def beltPoint (δ : ℝ) (p : V1 × S2) : ℝ × V3 := (δ * p.1 0, δ • (p.2 : V3))

/-- The coordinate of a point of the zero-sphere has absolute value one. -/
theorem abs_coord (u : S0) : |(u : V1) 0| = 1 := by
  rcases coe_sphere_zero_apply_eq_one_or u with e | e <;> simp [e]

/-- A point of the zero-sphere is known by its coordinate. -/
theorem eq_of_coord {u v : V1} (h : u 0 = v 0) : u = v :=
  PiLp.ext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; exact h

/-- Smoothness on a model space is smoothness on the product of the model spaces. -/
private theorem contMDiffAt_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {f : E × F → N} {q : E × F} (h : ContMDiffAt 𝓘(ℝ, E × F) J ∞ f q) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) J ∞ f q := by
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at *

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : ℝ × V3 → M}
  {Φ₀ : ℝ × N₀ → M} {Φ₁ : ℝ × N₁ → M} {δ : ℝ} {oM : Manifold.Orientation (𝓡 4) M}
  {o₀ : Manifold.Orientation (𝓡 3) N₀} {o₁ : Manifold.Orientation (𝓡 3) N₁}

namespace IsSaddleBetween

variable (h : IsSaddleBetween X φ c Φ₀ Φ₁ δ oM o₀ o₁)
include h

/-- The box is smooth. -/
theorem contMDiffAt_box {q : ℝ × V3} (hq : q ∈ boxDomain) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ c q :=
  contMDiffAt_prod (h.isFlowBox.isLocalDiffeomorphAt q hq).contMDiffAt

/-- The differential of the box is bijective. -/
theorem bijective_box {q : ℝ × V3} (hq : q ∈ boxDomain) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) c q) := by
  have hb := ((h.isFlowBox.isLocalDiffeomorphAt q hq).mfderivToContinuousLinearEquiv
    (by simp)).bijective
  have hd : Bijective (mfderiv 𝓘(ℝ, ℝ × V3) (𝓡 4) c q) := hb
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hd

/-- The box is positive. -/
theorem preservesAt_box {q : ℝ × V3} (hq : q ∈ boxDomain) :
    (lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt oM c q := by
  have e : (boxDomain : Set (ℝ × V3)) = ball 0 2 ×ˢ ball 0 2 := by
    ext p; simp [boxDomain]
  have hpre : IsPreconnected (boxDomain : Set (ℝ × V3)) := by
    rw [e]; exact ((convex_ball 0 2).prod (convex_ball 0 2)).isPreconnected
  set o := lineOrientation.prod (Manifold.Orientation.euclidean 3)
  by_contra hn
  have hopen : ∀ o' : Manifold.Orientation (𝓡 4) M,
      IsOpen {p : ℝ × V3 | p ∈ boxDomain ∧ o.PreservesAt o' c p} := fun o' =>
    isOpen_iff_eventually.2 fun p hp => (isOpen_boxDomain.eventually_mem hp.1).and
      (hp.2.eventually ((h.contMDiffAt_box hp.1).of_le (by simp)))
  have h0 : (0 : ℝ × V3) ∈ boxDomain := by simp [boxDomain]
  have hq' := (Manifold.Orientation.preservesAt_or_neg o oM (h.bijective_box hq)).resolve_left hn
  obtain ⟨p, -, hp, hp'⟩ := hpre _ _ (hopen oM) (hopen (-oM))
    (fun p hp => (Manifold.Orientation.preservesAt_or_neg o oM (h.bijective_box hp)).imp
      (fun h' => ⟨hp, h'⟩) fun h' => ⟨hp, h'⟩)
    ⟨0, h0, h0, h.preservesAt_zero⟩ ⟨q, hq, hq, hq'⟩
  exact hp.2.not_neg hp'.2

/-- The orbit map of a map into the box, read in the box. -/
theorem orbitMap_box {P : Type*} [TopologicalSpace P] {a : P → ℝ × V3} (ha : Continuous a)
    {p : P} (hp : a p ∈ boxDomain) :
    (fun q : ℝ × P => φ q.1 (c (a q.2))) =ᶠ[𝓝 (0, p)]
      c ∘ fun q : ℝ × P => (Real.exp (-q.1) * (a q.2).1, Real.exp q.1 • (a q.2).2) := by
  have hb : Continuous fun q : ℝ × P => boxFlow q.1 (a q.2) := by
    simp only [boxFlow_apply]
    fun_prop
  filter_upwards [(isOpen_boxDomain.preimage (ha.comp continuous_snd)).mem_nhds (x := ((0 : ℝ), p))
      hp,
    (isOpen_boxDomain.preimage hb).mem_nhds (x := ((0 : ℝ), p)) (by simpa using hp)] with q h1 h2
  rw [h.isFlowBox.flow_eq (a q.2) h1 q.1 h2]
  simp [smul_eq_mul]

/-- The foot points have the size of the scale. -/
theorem norm_footPoint (u : S0) (w : V3) :
    ‖(footPoint δ (u, w)).1‖ = δ ∧ ‖(footPoint δ (u, w)).2‖ = δ * ‖w‖ := by
  refine ⟨?_, by rw [footPoint, norm_smul, Real.norm_eq_abs, abs_of_pos h.pos]⟩
  rw [footPoint, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_coord, mul_one,
    abs_of_pos h.pos]

/-- The foot points lie in the box, off the expanding plane. -/
theorem footPoint_mem (u : S0) {w : V3} (hw : ‖w‖ < 2) :
    footPoint δ (u, w) ∈ boxDomain ∧ (footPoint δ (u, w)).1 ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := h.norm_footPoint u w
  refine ⟨⟨by rw [h₁]; linarith [h.le_one], ?_⟩, norm_pos_iff.1 (h₁.symm ▸ h.pos)⟩
  rw [h₂]
  nlinarith [h.le_one, h.pos, norm_nonneg w]

/-- The belt points have at most the size of the scale. -/
theorem norm_beltPoint {x : V1} (hx : ‖x‖ ≤ 1) (v : S2) :
    ‖(beltPoint δ (x, v)).1‖ ≤ δ ∧ ‖(beltPoint δ (x, v)).2‖ = δ := by
  refine ⟨?_, ?_⟩
  · rw [beltPoint, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.pos]
    exact mul_le_of_le_one_right h.pos.le
      ((Real.norm_eq_abs (x 0)).symm.trans_le ((PiLp.norm_apply_le x 0).trans hx))
  · rw [beltPoint, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_eq_abs,
      abs_of_pos h.pos]

/-- The belt points lie in the box, off the contracting line. -/
theorem beltPoint_mem {x : V1} (hx : ‖x‖ ≤ 1) (v : S2) :
    beltPoint δ (x, v) ∈ boxDomain ∧ (beltPoint δ (x, v)).2 ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := h.norm_beltPoint hx v
  exact ⟨⟨by linarith [h.le_one], by rw [h₂]; linarith [h.le_one]⟩,
    norm_pos_iff.1 (h₂.symm ▸ h.pos)⟩

/-- Points of the box at the scale with one crossing lie on one segment. -/
theorem exists_eq_boxFlow {N : Type*} [Nonempty N] {Φ : ℝ × N → M}
    (he : ∀ t s z, φ t (Φ (s, z)) = Φ (t + s, z)) {q q' : ℝ × V3}
    (hq : ‖q.1‖ ≤ δ ∧ ‖q.2‖ ≤ δ) (hq' : ‖q'.1‖ ≤ δ ∧ ‖q'.2‖ ≤ δ)
    (hm : c q ∈ range Φ) (hm' : c q' ∈ range Φ) (heq : crossing Φ (c q) = crossing Φ (c q')) :
    ∃ t, q' = boxFlow t q := by
  obtain ⟨s, hs⟩ := exists_eq_crossing hm
  obtain ⟨s', hs'⟩ := exists_eq_crossing hm'
  refine ⟨s' - s, h.eq_boxFlow q q' _ hq.1 hq.2 hq'.1 hq'.2 ?_⟩
  rw [← hs, ← hs', he, sub_add_cancel, heq]

variable [Nonempty N₀]

/-- Points of one orbit of the box have one crossing with the lower section. -/
theorem crossing_boxFlow {q : ℝ × V3} (hq : q ∈ boxDomain) {t : ℝ}
    (ht : boxFlow t q ∈ boxDomain) (h0 : q.1 ≠ 0) :
    crossing Φ₀ (c (boxFlow t q)) = crossing Φ₀ (c q) := by
  rw [← h.isFlowBox.flow_eq q hq t ht]
  exact crossing_flow h.injective_low h.flow_low ((h.mem_low_iff q hq).2 h0) t


end IsSaddleBetween

end HandleCalculus

end
