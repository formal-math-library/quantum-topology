/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Geometry.RoundCircle
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionDefs
import Canon.Lemmas.Skein.SLnCut.FramedPoints

/-!
# Pictures in space as unions of rays

The pictures of webs in standard position have upward framing.  Their oriented framed points at a
point are determined by the direction there, and smooth maps which keep the upward direction move
them by their differentials.

## Main definitions and results

* `FurtherTheorems.SLnInjective.upRay p d`: the oriented framed points at `p` with the direction `d`.
* `FurtherTheorems.SLnInjective.framedPoints_spaceCurve`: the points of a curve.
* `FurtherTheorems.SLnInjective.tangentPairMap_image_upRay`: their images.
* `FurtherTheorems.SLnInjective.exists_vertical`: above `1/8` the picture at the bottom of a face is
  vertical.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Three-dimensional space. -/
abbrev Space : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The upward vector. -/
abbrev upVector : Space :=
  EuclideanSpace.single 2 1

/-- The oriented framed points at `p` with the direction `d` and upward framing. -/
def upRay (p d : Space) : Set (TangentPair (𝓡 3) Space) :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨p, a • d, b • upVector + c • d⟩}

/-- The oriented framed points at a position lie over it. -/
theorem fst_of_mem_upRay {p d : Space} {x : TangentPair (𝓡 3) Space} (h : x ∈ upRay p d) :
    x.1 = p := by
  obtain ⟨a, b, c, -, -, rfl⟩ := h
  rfl

/-- Positive multiples of the direction give the same points. -/
theorem upRay_smul (p d : Space) {r : ℝ} (hr : 0 < r) : upRay p (r • d) = upRay p d := by
  ext x
  constructor
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a * r, b, c * r, mul_pos ha hr, hb, by rw [smul_smul, smul_smul]⟩
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a / r, b, c / r, div_pos ha hr, hb,
      by rw [smul_smul, smul_smul, div_mul_cancel₀ a hr.ne', div_mul_cancel₀ c hr.ne']⟩

/-- Reversing the direction negates it. -/
theorem reverseDirection_upRay (p d : Space) : reverseDirection (upRay p d) = upRay p (-d) := by
  ext ⟨q, u, w⟩
  constructor
  · rintro ⟨a, b, c, ha, hb, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (eq_of_heq h')
    refine ⟨a, b, -c, ha, hb, tangentPair_ext rfl ?_ ?_⟩
    · have h1' : -(show Space from u) = a • d := h1
      show (show Space from u) = a • -d
      rw [smul_neg, ← h1', neg_neg]
    · rw [neg_smul, smul_neg, neg_neg]
      exact h2
  · rintro ⟨a, b, c, ha, hb, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (eq_of_heq h')
    refine ⟨a, b, -c, ha, hb, tangentPair_ext rfl ?_ ?_⟩
    · have h1' : (show Space from u) = a • -d := h1
      show -(show Space from u) = a • d
      rw [h1', smul_neg, neg_neg]
    · have h2' : (show Space from w) = b • upVector + c • -d := h2
      show (show Space from w) = b • upVector + -c • d
      rw [h2', smul_neg, neg_smul]

/-- The sign of an orientation. -/
def dirSign (b : Bool) : ℝ :=
  bif b then 1 else -1

/-- The points of a position taken with an orientation. -/
theorem oriented_upRay (b : Bool) (p d : Space) :
    oriented b (upRay p d) = upRay p (dirSign b • d) := by
  cases b
  · simp [oriented, dirSign, reverseDirection_upRay]
  · simp [oriented, dirSign]

/-- A union taken with an orientation. -/
theorem oriented_iUnion {ι : Sort*} (b : Bool) (A : ι → Set (TangentPair (𝓡 3) Space)) :
    oriented b (⋃ i, A i) = ⋃ i, oriented b (A i) := by
  cases b
  · ext x
    show _ ∈ ⋃ i, A i ↔ x ∈ ⋃ i, reverseDirection (A i)
    rw [mem_iUnion, mem_iUnion]
    rfl
  · rfl

/-- The oriented framed points of a curve with upward framing. -/
theorem framedPoints_spaceCurve {γ : ℝ → Space} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t) :
    framedPoints (spaceCurve γ) s = ⋃ t : s, upRay (γ t) (deriv γ t) := by
  have hv : ∀ t ∈ s, @Eq Space (curveVelocity (spaceCurve γ) s t) (deriv γ t) := fun t ht => by
    rw [← (hγ t ht).derivWithin (hs t ht), curveVelocity, mfderivWithin_eq_fderivWithin]
    rfl
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨⟨t, ht⟩, a, b, c, ha, hb,
      tangentPair_ext rfl (congrArg (a • ·) (hv t ht)) (congrArg (b • upVector + c • ·) (hv t ht))⟩
  · rintro ⟨⟨t, ht⟩, a, b, c, ha, hb, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, tangentPair_ext rfl (congrArg (a • ·) (hv t ht).symm)
      (congrArg (b • upVector + c • ·) (hv t ht).symm)⟩

/-- The points of a picture that is given by rays, over a region. -/
theorem iUnion_upRay_inter_pairsOver {ι : Type*} (p d : ι → Space) (B : Set Space) :
    (⋃ i, upRay (p i) (d i)) ∩ pairsOver B = ⋃ i : {i // p i ∈ B}, upRay (p i) (d i) := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨⟨i, hi⟩, hB⟩
    exact ⟨i, (fst_of_mem_upRay hi) ▸ hB, hi⟩
  · rintro ⟨i, hB, hi⟩
    exact ⟨⟨i, hi⟩, show x.1 ∈ B from (fst_of_mem_upRay hi).symm ▸ hB⟩

/-- **Images of rays** under a map which keeps the upward direction up to the direction. -/
theorem tangentPairMap_image_upRay {F : Space → Space} {p d : Space} {b c : ℝ} (hb : 0 < b)
    (h : fderiv ℝ F p upVector = b • upVector + c • fderiv ℝ F p d) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) F '' upRay p d = upRay (F p) (fderiv ℝ F p d) := by
  have hF : ∀ v : Space, @Eq Space (mfderiv (𝓡 3) (𝓡 3) F p v) (fderiv ℝ F p v) := fun v => by
    rw [mfderiv_eq_fderiv]
    rfl
  ext x
  constructor
  · rintro ⟨_, ⟨a, b', c', ha, hb', rfl⟩, rfl⟩
    refine ⟨a, b' * b, b' * c + c', ha, mul_pos hb' hb, tangentPair_ext rfl ?_ ?_⟩
    · exact (hF _).trans (map_smul _ _ _)
    · refine (hF _).trans ?_
      rw [map_add, map_smul, map_smul, h]
      module
  · rintro ⟨a, b', c', ha, hb', rfl⟩
    refine ⟨⟨p, a • d, (b' / b) • upVector + (c' - b' / b * c) • d⟩,
      ⟨a, b' / b, _, ha, div_pos hb' hb, rfl⟩, tangentPair_ext rfl ?_ ?_⟩
    · exact (hF _).trans (map_smul _ _ _)
    · refine (hF _).trans ?_
      rw [map_add, map_smul, map_smul, h, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne']
      module

/-! ### The pictures of standard position -/

/-- A plane curve over the first coordinate has the derivative of its function. -/
theorem hasDerivAt_graph {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun t => (!₂[t, g t, 0] : Space)) !₂[1, g', 0] t :=
  EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_id t) h (hasDerivAt_const t 0)

/-- The picture of the graph of a function. -/
theorem framedPoints_graph {g : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hg : ∀ t ∈ s, DifferentiableAt ℝ g t) :
    framedPoints (spaceCurve fun t => !₂[t, g t, 0]) s =
      ⋃ t : s, upRay !₂[t, g t, 0] !₂[1, deriv g t, 0] := by
  rw [framedPoints_spaceCurve hs fun t ht =>
    (hasDerivAt_graph (hg t ht).hasDerivAt).differentiableAt]
  exact iUnion_congr fun t => by rw [(hasDerivAt_graph (hg t t.2).hasDerivAt).deriv]

/-- A straight strand consists of rays. -/
theorem upLine_eq (a : ℝ) : upLine a = ⋃ t : ℝ, upRay !₂[t, a, 0] !₂[1, 0, 0] := by
  rw [upLine, framedPoints_graph uniqueDiffOn_univ fun t _ => differentiableAt_const a]
  ext x
  simp

/-- The profile of the fans is smooth. -/
theorem contDiff_fan : ContDiff ℝ ∞ fan := by
  unfold fan
  have h : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (1 - u) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  exact contDiff_const.sub ((contDiff_const.sub contDiff_id).mul h)

/-- The profile of an edge of a standard vertex. -/
def fanGraph (n : ℕ) (a : ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  a + strandPos n j / 4 * fan (16 * t - 1)

theorem contDiff_fanGraph (n : ℕ) (a : ℝ) (j : Fin n) : ContDiff ℝ ∞ (fanGraph n a j) :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_fan.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- A standard vertex consists of rays. -/
theorem upFan_eq (n : ℕ) (a : ℝ) : upFan n a = ⋃ j : Fin n, ⋃ t : Ici (1 / 16 : ℝ),
    upRay !₂[t, fanGraph n a j t, 0] !₂[1, deriv (fanGraph n a j) t, 0] :=
  iUnion_congr fun j => framedPoints_graph (uniqueDiffOn_Ici _) fun t _ =>
    ((contDiff_fanGraph n a j).differentiable (by simp) t)

/-- Straight edges from the origin consist of rays. -/
theorem linearFan_eq (n : ℕ) : linearFan n = ⋃ j : Fin n, ⋃ t : Ici (0 : ℝ),
    upRay !₂[t, strandPos n j * t, 0] !₂[1, strandPos n j, 0] := by
  refine iUnion_congr fun j => ?_
  rw [framedPoints_graph (uniqueDiffOn_Ici _) fun t _ => by fun_prop]
  refine iUnion_congr fun t => ?_
  congr 2
  simp

/-- The rays of a straight strand with an orientation. -/
theorem oriented_upLine (b : Bool) (a : ℝ) :
    oriented b (upLine a) = ⋃ t : ℝ, upRay !₂[t, a, 0] (dirSign b • !₂[1, 0, 0]) := by
  simp only [upLine_eq, oriented_iUnion, oriented_upRay]

/-- The rays of a standard vertex with an orientation. -/
theorem oriented_upFan (b : Bool) (n : ℕ) (a : ℝ) :
    oriented b (upFan n a) = ⋃ j : Fin n, ⋃ t : Ici (1 / 16 : ℝ),
      upRay !₂[t, fanGraph n a j t, 0] (dirSign b • !₂[1, deriv (fanGraph n a j) t, 0]) := by
  simp only [upFan_eq, oriented_iUnion, oriented_upRay]

/-- The rays of straight edges from the origin with an orientation. -/
theorem oriented_linearFan (b : Bool) (n : ℕ) :
    oriented b (linearFan n) = ⋃ j : Fin n, ⋃ t : Ici (0 : ℝ),
      upRay !₂[t, strandPos n j * t, 0] (dirSign b • !₂[1, strandPos n j, 0]) := by
  simp only [linearFan_eq, oriented_iUnion, oriented_upRay]

/-- The profile of the fans is one from one on. -/
theorem fan_of_one_le {u : ℝ} (h : 1 ≤ u) : fan u = 1 := by
  simp [fan, Real.smoothTransition.zero_of_nonpos (show 1 - u ≤ 0 by linarith)]

/-- From `1/8` on the edges of a standard vertex are parallel. -/
theorem fanGraph_of_le {n : ℕ} {a : ℝ} {j : Fin n} {t : ℝ} (h : 1 / 8 ≤ t) :
    fanGraph n a j t = a + strandPos n j / 4 := by
  rw [fanGraph, fan_of_one_le (by linarith), mul_one]

/-- From `1/8` on the edges of a standard vertex are parallel. -/
theorem deriv_fanGraph_of_le {n : ℕ} {a : ℝ} {j : Fin n} {t : ℝ} (h : 1 / 8 ≤ t) :
    deriv (fanGraph n a j) t = 0 := by
  have h1 : EqOn (fanGraph n a j) (fun _ => a + strandPos n j / 4) (Ici (1 / 8)) :=
    fun t ht => fanGraph_of_le ht
  rw [← ((contDiff_fanGraph n a j).differentiable (by simp) t).derivWithin
    (uniqueDiffOn_Ici _ t h), derivWithin_congr h1 (h1 h)]
  exact congrFun (derivWithin_const _ _) t

/-- The picture at the bottom of a face consists of vertical strands above the height `1/8`, and
everywhere if there are no vertices. -/
theorem exists_vertical {n : ℕ} {w : Fin 3 → List Bool} {v : List Bool}
    {x : TangentPair (𝓡 3) Space} (hx : x ∈ bottomPicture n w v) (h : v = [] ∨ 1 / 8 ≤ x.1 0) :
    ∃ (a : ℝ) (b : Bool), x ∈ upRay !₂[x.1 0, a, 0] (dirSign b • !₂[1, 0, 0]) ∧
      ∀ t : ℝ, v = [] ∨ 1 / 8 ≤ t →
        upRay !₂[t, a, 0] (dirSign b • !₂[1, 0, 0]) ⊆ bottomPicture n w v := by
  rcases hx with hx | hx
  · obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    refine ⟨strandPlace k (w k).length j, (w k).get j, ?_, fun t _ y hy => .inl
      (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, ?_⟩⟩)⟩
    · rw [oriented_upLine] at hx
      obtain ⟨t, ht⟩ := mem_iUnion.1 hx
      have : x.1 0 = t := by rw [fst_of_mem_upRay ht]; simp
      rwa [this]
    · rw [oriented_upLine]
      exact mem_iUnion.2 ⟨t, hy⟩
  · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    have hv : v ≠ [] := fun hv => by subst hv; exact i.elim0
    rw [oriented_upFan] at hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨⟨t, ht'⟩, ht⟩ := mem_iUnion.1 hx
    have h0 : x.1 0 = t := by rw [fst_of_mem_upRay ht]; simp
    have h8 : 1 / 8 ≤ t := h0 ▸ h.resolve_left hv
    have key : ∀ t, 1 / 8 ≤ t → (!₂[t, fanGraph n (vertexPlace i) j t, 0] : Space) =
        !₂[t, vertexPlace i + strandPos n j / 4, 0] ∧
        (!₂[1, deriv (fanGraph n (vertexPlace i) j) t, 0] : Space) = !₂[1, 0, 0] := fun t ht => by
      rw [fanGraph_of_le ht, deriv_fanGraph_of_le ht]
      exact ⟨rfl, rfl⟩
    refine ⟨vertexPlace i + strandPos n j / 4, v.get i, ?_, fun t ht2 y hy => .inr
      (mem_iUnion.2 ⟨i, ?_⟩)⟩
    · rw [h0, ← (key t h8).1, ← (key t h8).2]
      exact ht
    · have ht3 := ht2.resolve_left hv
      rw [oriented_upFan]
      refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨t, show 1 / 16 ≤ t by linarith⟩, ?_⟩⟩
      rw [(key t ht3).1, (key t ht3).2]
      exact hy

end FurtherTheorems.SLnInjective
