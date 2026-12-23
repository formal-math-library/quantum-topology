/-
Maps of the model with given data along the spine.
-/
import Canon.Lemmas.Knot.RectSurface.SpineMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maps with given data along the spine

*Spine data* give on every circle of the model a closed curve `c` and a normal field `ν`, and at
every vertex a map in the vertex coordinate `t + i s = w (-i) ^ k`, affine up to a multiple of
`t ^ 2 - s ^ 2`.  If the circle
data agree with the vertex maps on windows about the vertices, `realise` is a smooth map near the
spine with these values and derivatives.

* `Knot.SpineModel.hasFDerivAt_realise_comp_loop`: the realisation has the given data.
* `Knot.SpineModel.spineIsotopic_realise_of_family`: homotopic embedded data give isotopic knots.
* `Knot.SpineModel.spineIsotopic_of_jets`: maps with the same data give isotopic knots.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k : ℕ} {δ : ℝ}

/-- Data along the spine. -/
structure SpineData where
  /-- The curve on every circle. -/
  c : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The normal field on every circle. -/
  ν : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The place of the vertex between the circles `k` and `k + 1`. -/
  p : ℕ → EuclideanSpace ℝ (Fin 3)
  /-- The direction of the circle `k` at that vertex. -/
  A : ℕ → EuclideanSpace ℝ (Fin 3)
  /-- The direction of the circle `k + 1` at that vertex. -/
  B : ℕ → EuclideanSpace ℝ (Fin 3)
  /-- The quadratic term at that vertex. -/
  D : ℕ → EuclideanSpace ℝ (Fin 3)

/-- The linear map of `ℂ` with the values `v` at `1` and `w` at `i`. -/
def tangentMap (v w : EuclideanSpace ℝ (Fin 3)) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    reCLM.smulRight v + imCLM.smulRight w

theorem tangentMap_apply (v w : EuclideanSpace ℝ (Fin 3)) (z : ℂ) : tangentMap v w z =
    z.re • v + z.im • w := rfl

theorem tangentMap_eq {L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)} {v w : EuclideanSpace ℝ (Fin 3)} (h1 :
    L 1 = v) (h2 : L I = w) :
    L = tangentMap v w := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [tangentMap_apply, ← h1, ← h2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  refine Complex.ext ?_ ?_ <;> simp

/-- The coordinate at the vertex between the circles `k` and `k + 1`. -/
def vertexCoord (k : ℕ) (q : ℂ × ℂ) : ℂ := q.2 * (-I) ^ k

/-- The map at a vertex: affine in the vertex coordinate `t + i s` up to the term
`(t ^ 2 - s ^ 2) • D`, whose sign changes once on every quadrant. -/
def vertexMap (p A B D : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  p + (vertexCoord k q).re • A + (vertexCoord k q).im • B +
    ((vertexCoord k q).re ^ 2 - (vertexCoord k q).im ^ 2) • D

/-- The map about a circle with given curve and normal field, in the coordinate `exp (i ζ)`. -/
def ring (c ν : ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℂ) : EuclideanSpace ℝ (Fin 3) := c η.arg +
    (-Real.log ‖η‖) • ν η.arg

/-- The windows about the vertices are disjoint. -/
def IsWindow (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ k < 2 * g, 2 * δ < a (k + 1) - a k

/-- The factor cutting off at the left end of a segment. -/
def leftCut (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else Real.smoothTransition ((x - a k) * 2 / δ - 1)

/-- The factor cutting off at the right end of a segment. -/
def rightCut (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k + 1 = 2 * g then 1 else Real.smoothTransition ((a (k + 1) - x) * 2 / δ - 1)

/-- The weight of a segment. -/
def edgeWeight (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  leftCut a δ k x * rightCut g a δ k x

/-- The weight of the vertex between the segments `k` and `k + 1`. -/
def vertexWeight (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  1 - leftCut a δ (k + 1) x - rightCut g a δ k x

/-- The map with given data. -/
def realise (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (∑ k ∈ Finset.range (2 * g), edgeWeight g a δ k q.1.re • ring (d.c k) (d.ν k) (eta g a k q)) +
    ∑ k ∈ Finset.range (2 * g - 1),
      vertexWeight g a δ k q.1.re • vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q

/-- The circle data agree with the vertex maps on the windows. -/
structure IsData (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) : Prop where
  smooth_c : ∀ k, ContDiff ℝ ∞ (d.c k)
  smooth_ν : ∀ k, ContDiff ℝ ∞ (d.ν k)
  periodic_c : ∀ k, Periodic (d.c k) (2 * π)
  periodic_ν : ∀ k, Periodic (d.ν k) (2 * π)
  compat_fst : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a k θ).re - a (k + 1)| ≤ δ →
    vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k (loop g a k θ) = d.c k θ ∧
      fderiv ℝ (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a k) θ =
        tangentMap (deriv (d.c k) θ) (d.ν k θ)
  compat_snd : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a (k + 1) θ).re - a (k + 1)| ≤ δ →
    vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k (loop g a (k + 1) θ) = d.c (k + 1) θ ∧
      fderiv ℝ (vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k ∘ loop g a (k + 1)) θ =
        tangentMap (deriv (d.c (k + 1)) θ) (d.ν (k + 1) θ)

/-- The data embed the spine and are immersed along it. -/
structure IsEmbedded (g : ℕ) (a : ℕ → ℝ) (d : SpineData) : Prop where
  inj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ, d.c k θ = d.c j φ →
    loop g a k θ = loop g a j φ
  independent : ∀ k < 2 * g, ∀ θ : ℝ, Injective (tangentMap (deriv (d.c k) θ) (d.ν k θ))

theorem periodic_apply_arg {E : Type*} {c : ℝ → E} (hc : Periodic c (2 * π)) {η : ℂ} {x : ℝ}
    (h : (η.arg : Real.Angle) = x) : c η.arg = c x := by
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show η.arg = x + m * (2 * π) by linarith]
  exact hc.int_mul m x

theorem contDiff_periodic_comp_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {c : T → ℝ → E}
    (hs : ContDiff ℝ ∞ (uncurry c)) (hc : ∀ t, Periodic (c t) (2 * π)) {η₀ : ℂ} (h0 : η₀ ≠ 0)
    (t₀ : T) : ContDiffAt ℝ ∞ (fun p : T × ℂ => c p.1 p.2.arg) (t₀, η₀) := by
  have h1 : η₀ * η₀⁻¹ ∈ slitPlane := by rw [mul_inv_cancel₀ h0]; exact one_mem_slitPlane
  have h2 : ContDiffAt ℝ ∞ (fun p : T × ℂ => (log (p.2 * η₀⁻¹)).im + η₀.arg) (t₀, η₀) := by
    have hl : ContDiffAt ℝ ∞ log (η₀ * η₀⁻¹) :=
      ((contDiffAt_log h1).restrict_scalars ℝ).of_le (le_refl _)
    exact (imCLM.contDiff.contDiffAt.comp _
      (hl.comp (t₀, η₀) (contDiffAt_snd.mul contDiffAt_const))).add contDiffAt_const
  refine (hs.contDiffAt.comp (t₀, η₀) (contDiffAt_fst.prodMk h2)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds h0)] with p hp
  refine periodic_apply_arg (hc p.1) ?_
  rw [Real.Angle.coe_add, log_im, ← arg_mul_coe_angle (mul_ne_zero hp (inv_ne_zero h0)) h0,
    mul_assoc, inv_mul_cancel₀ h0, mul_one]

theorem contDiffAt_ring {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {c ν : T → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ (uncurry c)) (hν : ContDiff ℝ ∞
      (uncurry ν))
    (hcp : ∀ t, Periodic (c t) (2 * π)) (hνp : ∀ t, Periodic (ν t) (2 * π)) {η₀ : ℂ}
    (h0 : η₀ ≠ 0) (t₀ : T) :
    ContDiffAt ℝ ∞ (fun p : T × ℂ => ring (c p.1) (ν p.1) p.2) (t₀, η₀) :=
  (contDiff_periodic_comp_arg hc hcp h0 t₀).add
    (((ContDiffAt.log (f := fun p : T × ℂ => ‖p.2‖)
      (ContDiffAt.norm ℝ contDiffAt_snd h0) (norm_ne_zero_iff.2 h0)).neg).smul
      (contDiff_periodic_comp_arg hν hνp h0 t₀))

theorem ring_exp (c ν : ℝ → EuclideanSpace ℝ (Fin 3)) (hc : Periodic c (2 * π)) (hν : Periodic ν
    (2 * π)) (ζ : ℂ) :
    ring c ν (exp (ζ * I)) = c ζ.re + ζ.im • ν ζ.re := by
  have h : ((exp (ζ * I)).arg : Real.Angle) = (ζ.re : ℝ) := by
    rw [arg_exp, Complex.mul_I_im]
    exact Real.Angle.coe_toIocMod _ _
  rw [ring, periodic_apply_arg hc h, periodic_apply_arg hν h, norm_exp, Real.log_exp,
    Complex.mul_I_re, neg_neg]

/-! ### The weights -/

theorem sum_weights (hr : IsRoots g a) (hδ : IsWindow g a δ) (x : ℝ) :
    (∑ k ∈ Finset.range (2 * g), edgeWeight g a δ k x) +
      ∑ k ∈ Finset.range (2 * g - 1), vertexWeight g a δ k x = 1 := by
  have he : ∀ k ∈ Finset.range (2 * g),
      edgeWeight g a δ k x = leftCut a δ k x + (rightCut g a δ k x - 1) := by
    intro k hk
    have hz : (1 - leftCut a δ k x) * (1 - rightCut g a δ k x) = 0 := by
      rw [mul_eq_zero, or_iff_not_imp_left]
      intro h
      simp only [leftCut] at h
      split_ifs at h with h0
      · simp at h
      simp only [rightCut]
      split_ifs
      · simp
      have h1 : (x - a k) * 2 / δ - 1 < 1 := by
        by_contra h'
        exact h (by rw [Real.smoothTransition.one_of_one_le (not_lt.1 h'), sub_self])
      rw [Real.smoothTransition.one_of_one_le, sub_self]
      have h2 : x - a k < δ := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ.1] at h1
        linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
      linarith [hδ.2 k (Finset.mem_range.1 hk), hδ.1]
    rw [edgeWeight]
    linear_combination hz
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  obtain ⟨N, hN⟩ : ∃ N, 2 * g = N + 1 := ⟨2 * g - 1, by have := hr.genus_pos; omega⟩
  have hlast : rightCut g a δ N x = 1 := by simp [rightCut, hN]
  rw [hN, Finset.sum_range_succ' (leftCut a δ · x), Finset.sum_range_succ,
    show N + 1 - 1 = N by omega, hlast]
  simp only [vertexWeight, Finset.sum_sub_distrib, leftCut, if_true]
  simp
  ring

theorem contDiff_edgeWeight (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (edgeWeight g a δ k) := by
  unfold edgeWeight leftCut rightCut
  split_ifs <;> fun_prop

theorem contDiff_vertexWeight (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (vertexWeight g a δ k) := by
  unfold vertexWeight leftCut rightCut
  split_ifs <;> fun_prop

/-- Where the weight of a segment can be positive. -/
def edgeSupport (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (k : ℕ) : Set ℝ :=
  {x | (k = 0 ∨ a k + δ / 2 ≤ x) ∧ (k + 1 = 2 * g ∨ x ≤ a (k + 1) - δ / 2)}

theorem edgeWeight_eq_zero (hδ : IsWindow g a δ) {x : ℝ} (hx : x ∉ edgeSupport g a δ k) :
    edgeWeight g a δ k x = 0 := by
  simp only [edgeSupport, mem_ofPred_eq, not_and_or, not_or, not_le] at hx
  rcases hx with ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [edgeWeight, leftCut, if_neg h0, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one hδ.1]
    linarith
  · rw [edgeWeight, rightCut, if_neg h0, Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, div_le_one hδ.1]
    linarith

theorem vertexWeight_eq_zero (hδ : IsWindow g a δ) (hk : k + 1 < 2 * g) {x : ℝ}
    (hx : δ ≤ |x - a (k + 1)|) : vertexWeight g a δ k x = 0 := by
  rw [vertexWeight, leftCut, rightCut, if_neg (Nat.succ_ne_zero k), if_neg hk.ne]
  rcases le_abs.1 hx with h | h
  · rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
    · ring
    · rw [sub_nonpos, div_le_one hδ.1]; linarith [hδ.1]
    · rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]; linarith
  · rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
    · ring
    · rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]; linarith
    · rw [sub_nonpos, div_le_one hδ.1]; linarith [hδ.1]

/-! ### The domain of the realisation -/

/-- A neighbourhood of the spine on which every term of the realisation is smooth. -/
def realiseDomain (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) : Set (ℂ × ℂ) :=
  {q | ∀ k < 2 * g, q.1.re ∈ edgeSupport g a δ k → q.1 ∈ domain g a k ∧ eta g a k q ≠ 0}

theorem contDiffAt_eta {q : ℂ × ℂ} (hr : IsRoots g a) (hk : k < 2 * g)
    (hq : q.1 ∈ domain g a k) : ContDiffAt ℂ ω (eta g a k) q := by
  unfold eta
  refine ((contDiffAt_const.sub contDiffAt_fst).div_const _).add
    (ContDiffAt.div (contDiffAt_const.mul contDiffAt_snd)
      (contDiffAt_const.mul ((contDiffAt_sheet hq).comp q contDiffAt_fst)) ?_)
  exact mul_ne_zero (ofReal_rad_ne_zero hr hk) (sheet_ne_zero g a k _)

theorem isOpen_realiseDomain (hr : IsRoots g a) : IsOpen (realiseDomain g a δ) := by
  have h : realiseDomain g a δ = ⋂ k ∈ Finset.range (2 * g),
      (((fun q : ℂ × ℂ => q.1.re) ⁻¹' edgeSupport g a δ k)ᶜ ∪
        {q | q.1 ∈ domain g a k ∧ eta g a k q ≠ 0}) := by
    ext q
    simp only [realiseDomain, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_union, mem_compl_iff,
      mem_preimage, imp_iff_not_or]
  rw [h]
  refine isOpen_biInter_finset fun k hk => IsOpen.union ?_ ?_
  · refine ((IsClosed.inter ?_ ?_).preimage (by fun_prop)).isOpen_compl
    · exact isClosed_const.union (isClosed_le continuous_const continuous_id)
    · exact isClosed_const.union (isClosed_le continuous_id continuous_const)
  · refine ContinuousOn.isOpen_inter_preimage ?_ ((isOpen_domain g a k).preimage continuous_fst)
      isOpen_compl_singleton
    exact fun q hq =>
      (contDiffAt_eta hr (Finset.mem_range.1 hk) hq).continuousAt.continuousWithinAt

theorem mem_Icc_of_mem_edgeSupport (hr : IsRoots g a) (hδ : IsWindow g a δ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h : x ∈ edgeSupport g a δ k) :
    x ∈ Icc (a k) (a (k + 1)) := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with rfl | h1
    exacts [hr.left ▸ hx.1, by linarith [hδ.1]]
  · rcases h.2 with h2 | h2
    exacts [h2 ▸ hr.right ▸ hx.2, by linarith [hδ.1]]

theorem spine_subset_realiseDomain (hr : IsRoots g a) (hδ : IsWindow g a δ) :
    spine g a ⊆ realiseDomain g a δ := by
  intro q hq k hk h
  have hx : q.1 ∈ domain g a k :=
    mem_domain_of_re hr hk (mem_Icc_of_mem_edgeSupport hr hδ hq.2.2 h)
  exact ⟨hx, (eta_ne_zero_and_loop_eq hr hk hq.1 hx).1⟩

theorem contDiff_vertexMap (k : ℕ) :
    ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ
      (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℂ × ℂ) =>
      vertexMap p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 k p.2 := by
  have h : ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ
      (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        (ℂ × ℂ) => vertexCoord k p.2 := by
    unfold vertexCoord
    fun_prop
  have hre : ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ
      (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℂ × ℂ) =>
        (vertexCoord k p.2).re :=
    reCLM.contDiff.comp h
  have him : ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ
      (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × (ℂ × ℂ) =>
        (vertexCoord k p.2).im :=
    imCLM.contDiff.comp h
  unfold vertexMap
  fun_prop

/-- A smooth family of data. -/
structure IsSmoothData (d : ℝ → SpineData) : Prop where
  smooth_c : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (d p.1).c k p.2
  smooth_ν : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (d p.1).ν k p.2
  periodic_c : ∀ k t, Periodic ((d t).c k) (2 * π)
  periodic_ν : ∀ k t, Periodic ((d t).ν k) (2 * π)
  smooth_p : ∀ k, ContDiff ℝ ∞ fun t => (d t).p k
  smooth_A : ∀ k, ContDiff ℝ ∞ fun t => (d t).A k
  smooth_B : ∀ k, ContDiff ℝ ∞ fun t => (d t).B k
  smooth_D : ∀ k, ContDiff ℝ ∞ fun t => (d t).D k

theorem contDiffOn_realise (hr : IsRoots g a) (hδ : IsWindow g a δ) {d : ℝ → SpineData}
    (hd : IsSmoothData d) :
    ContDiffOn ℝ ∞ (uncurry fun t => realise g a δ (d t)) (univ ×ˢ realiseDomain g a δ) := by
  rintro ⟨t, q⟩ ⟨-, hq⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hw : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiffAt ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => f z.2.1.re) (t, q) := fun hf =>
    (hf.comp (reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  refine (ContDiffAt.sum fun k hk => ?_).add (ContDiffAt.sum fun k _ => ?_)
  · by_cases h : q.1.re ∈ edgeSupport g a δ k
    · obtain ⟨h1, h2⟩ := hq k (Finset.mem_range.1 hk) h
      refine (hw (contDiff_edgeWeight g a δ k)).smul ?_
      have he : ContDiffAt ℝ ∞ (fun z : ℝ × (ℂ × ℂ) => (z.1, eta g a k z.2)) (t, q) :=
        contDiffAt_fst.prodMk ((((contDiffAt_eta hr (Finset.mem_range.1 hk) h1).restrict_scalars
          ℝ).of_le (by simp)).comp (t, q) contDiffAt_snd)
      exact ContDiffAt.comp (g := fun p : ℝ × ℂ => ring ((d p.1).c k) ((d p.1).ν k) p.2) (t, q)
        (contDiffAt_ring (c := fun t => (d t).c k) (ν := fun t => (d t).ν k)
          (hd.smooth_c k) (hd.smooth_ν k) (hd.periodic_c k) (hd.periodic_ν k) h2 t) he
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      have hopen : IsOpen ((fun z : ℝ × (ℂ × ℂ) => z.2.1.re) ⁻¹' edgeSupport g a δ k)ᶜ :=
        (((isClosed_const.union (isClosed_le continuous_const continuous_id)).inter
          (isClosed_const.union (isClosed_le continuous_id continuous_const))).preimage
          (by fun_prop)).isOpen_compl
      filter_upwards [hopen.mem_nhds h] with z hz
      rw [edgeWeight_eq_zero hδ hz, zero_smul]
  · refine (hw (contDiff_vertexWeight g a δ k)).smul ?_
    exact ((contDiff_vertexMap k).comp ((((hd.smooth_p k).comp contDiff_fst).prodMk
      (((hd.smooth_A k).comp contDiff_fst).prodMk (((hd.smooth_B k).comp contDiff_fst).prodMk
        ((hd.smooth_D k).comp contDiff_fst)))).prodMk contDiff_snd)).contDiffAt

/-! ### The data of the realisation -/

/-- A sum with weights of total one has the common value and derivative of its terms. -/
theorem hasFDerivAt_sum_weights {ι : Type*} {s : Finset ι} {w : ι → ℂ → ℝ} {f : ι → ℂ →
    EuclideanSpace ℝ (Fin 3)}
    {z : ℂ} {v : EuclideanSpace ℝ (Fin 3)} {L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hw :
      ∀ i ∈ s, DifferentiableAt ℝ (w i) z)
    (hsum : ∀ y, ∑ i ∈ s, w i y = 1)
    (h : ∀ i ∈ s, (∀ᶠ y in 𝓝 z, w i y = 0) ∨ f i z = v ∧ HasFDerivAt (f i) L z) :
    (∑ i ∈ s, w i z • f i z) = v ∧ HasFDerivAt (fun y => ∑ i ∈ s, w i y • f i y) L z := by
  have hfun : ∀ y, ∑ i ∈ s, w i y • f i y = v + ∑ i ∈ s, w i y • (f i y - v) := fun y => by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum y, one_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [hfun, Finset.sum_eq_zero, add_zero]
    intro i hi
    rcases h i hi with h0 | ⟨h0, -⟩
    · rw [h0.self_of_nhds, zero_smul]
    · rw [h0, sub_self, smul_zero]
  · simp only [hfun]
    have hterm : ∀ i ∈ s, HasFDerivAt (fun y => w i y • (f i y - v)) (w i z • L) z := by
      intro i hi
      rcases h i hi with h0 | ⟨h0, h1⟩
      · rw [h0.self_of_nhds, zero_smul ℝ L]
        refine (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) z).congr_of_eventuallyEq ?_
        filter_upwards [h0] with y hy
        rw [hy, zero_smul]
      · have h2 := (hw i hi).hasFDerivAt.smul (h1.sub_const v)
        rwa [h0, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at h2
    have h3 := (HasFDerivAt.fun_sum hterm).const_add v
    rwa [← Finset.sum_smul, hsum, one_smul] at h3

/-- **The realisation has the given values and derivatives along the circles.** -/
theorem hasFDerivAt_realise_comp_loop (hr : IsRoots g a) (hδ : IsWindow g a δ) {d : SpineData}
    (hd : IsData g a δ d) (hk : k < 2 * g) (θ : ℝ) :
    realise g a δ d (loop g a k θ) = d.c k θ ∧
      HasFDerivAt (realise g a δ d ∘ loop g a k) (tangentMap (deriv (d.c k) θ) (d.ν k θ)) θ := by
  set x := (loopX a k θ).re with hxdef
  have hx : x ∈ Icc (a k) (a (k + 1)) := re_loopX_mem hr hk θ
  have hcont : ContinuousAt (fun ζ : ℂ => (loopX a k ζ).re) θ := by
    unfold loopX
    fun_prop
  set w : ℕ ⊕ ℕ → ℂ → ℝ := Sum.elim (fun i ζ => edgeWeight g a δ i (loopX a k ζ).re)
    (fun i ζ => vertexWeight g a δ i (loopX a k ζ).re) with hwdef
  set f : ℕ ⊕ ℕ → ℂ → EuclideanSpace ℝ (Fin 3) := Sum.elim
    (fun i ζ => ring (d.c i) (d.ν i) (eta g a i (loop g a k ζ)))
    (fun i ζ => vertexMap (d.p i) (d.A i) (d.B i) (d.D i) i (loop g a k ζ)) with hfdef
  have key := hasFDerivAt_sum_weights
    (s := (Finset.range (2 * g)).disjSum (Finset.range (2 * g - 1))) (w := w) (f := f) (z := θ)
    (v := d.c k θ) (L := tangentMap (deriv (d.c k) θ) (d.ν k θ)) ?_ ?_ ?_
  · simp only [Finset.sum_disjSum, hwdef, hfdef, Sum.elim_inl, Sum.elim_inr] at key
    exact key
  · intro i _
    have hre : DifferentiableAt ℝ (fun ζ : ℂ => (loopX a k ζ).re) θ := by
      have h1 : DifferentiableAt ℂ (loopX a k) θ := by
        unfold loopX
        fun_prop
      exact reCLM.differentiableAt.comp _ (h1.restrictScalars ℝ)
    rcases i with i | i
    · exact (((contDiff_edgeWeight g a δ i).differentiable (by simp)) _).comp _ hre
    · exact (((contDiff_vertexWeight g a δ i).differentiable (by simp)) _).comp _ hre
  · intro ζ
    simp only [Finset.sum_disjSum, hwdef, Sum.elim_inl, Sum.elim_inr]
    exact sum_weights hr hδ _
  · intro i hi
    rcases i with i | i
    · have hi' : i < 2 * g := Finset.mem_range.1 (by simpa using hi)
      rcases lt_trichotomy i k with hik | rfl | hik
      · refine Or.inl ?_
        have h1 : a (i + 1) - δ / 2 < x := by
          linarith [hr.le (Nat.succ_le_of_lt hik) (by omega : k ≤ 2 * g), hx.1, hδ.1]
        filter_upwards [continuousAt_const.eventually_lt hcont h1] with ζ hζ
        refine edgeWeight_eq_zero hδ fun h => ?_
        rcases h.2 with h2 | h2
        · omega
        · linarith
      · refine Or.inr ?_
        have he : (fun ζ => f (Sum.inl i) ζ) =ᶠ[𝓝 (θ : ℂ)]
            fun ζ => d.c i ζ.re + ζ.im • d.ν i ζ.re := Eventually.of_forall fun ζ => by
          simp only [hfdef, Sum.elim_inl, eta_loop hr hi',
            ring_exp _ _ (hd.periodic_c i) (hd.periodic_ν i)]
        have he0 : f (Sum.inl i) θ = d.c i (θ : ℂ).re + (θ : ℂ).im • d.ν i (θ : ℂ).re :=
          he.eq_of_nhds
        refine ⟨by rw [he0]; simp, HasFDerivAt.congr_of_eventuallyEq ?_ he⟩
        have hre : HasFDerivAt (fun ζ : ℂ => ζ.re) reCLM (θ : ℂ) := reCLM.hasFDerivAt
        have h1 : HasFDerivAt (fun ζ : ℂ => d.c i ζ.re)
            (reCLM.smulRight (deriv (d.c i) θ)) θ := by
          refine (HasFDerivAt.comp (g := d.c i) (θ : ℂ)
            (((hd.smooth_c i).differentiable (by simp)) _).hasFDerivAt hre).congr_fderiv ?_
          ext z
          simp
        have h2 : HasFDerivAt (fun ζ : ℂ => ζ.im • d.ν i ζ.re)
            (imCLM.smulRight (d.ν i θ)) θ := by
          have hν : HasFDerivAt (fun ζ : ℂ => d.ν i ζ.re) _ (θ : ℂ) :=
            HasFDerivAt.comp (g := d.ν i) (θ : ℂ)
              (((hd.smooth_ν i).differentiable (by simp)) _).hasFDerivAt hre
          refine (imCLM.hasFDerivAt.smul hν).congr_fderiv ?_
          simp
        exact h1.add h2
      · refine Or.inl ?_
        have h1 : x < a i + δ / 2 := by
          linarith [hr.le (Nat.succ_le_of_lt hik) (by omega : i ≤ 2 * g), hx.2, hδ.1]
        filter_upwards [hcont.eventually_lt continuousAt_const h1] with ζ hζ
        refine edgeWeight_eq_zero hδ fun h => ?_
        rcases h.1 with h2 | h2
        · omega
        · linarith
    · have hi' : i + 1 < 2 * g := by
        have : i < 2 * g - 1 := Finset.mem_range.1 (by simpa using hi)
        omega
      by_cases hw : |x - a (i + 1)| ≤ δ
      swap
      · refine Or.inl ?_
        filter_upwards [continuousAt_const.eventually_lt
          ((hcont.sub continuousAt_const).abs) (not_le.1 hw)] with ζ hζ
        exact vertexWeight_eq_zero hδ hi' (le_of_lt hζ)
      refine Or.inr ?_
      have hik : k = i ∨ k = i + 1 := by
        rw [abs_le] at hw
        by_contra hne
        rcases lt_or_ge k i with h | h
        · linarith [hr.le h (by omega : i ≤ 2 * g), hδ.2 i (by omega), hx.2, hδ.1]
        · linarith [hr.le (show i + 2 ≤ k by omega) (by omega : k ≤ 2 * g),
            hδ.2 (i + 1) hi', hx.1, hδ.1]
      have hdiff : DifferentiableAt ℝ (fun ζ => f (Sum.inr i) ζ) (θ : ℂ) := by
        refine (((contDiff_vertexMap i).comp ((contDiff_const (c := (d.p i, d.A i, d.B i,
          d.D i))).prodMk contDiff_id)).differentiable (by simp) _).comp _ ?_
        exact ((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt
          (by simp)).restrictScalars ℝ
      rcases hik with rfl | rfl
      · obtain ⟨h1, h2⟩ := hd.compat_fst k hi' θ hw
        exact ⟨h1, h2 ▸ hdiff.hasFDerivAt⟩
      · obtain ⟨h1, h2⟩ := hd.compat_snd i hi' θ hw
        exact ⟨h1, h2 ▸ hdiff.hasFDerivAt⟩

theorem isSpineEmbedding_realise (hr : IsRoots g a) (hδ : IsWindow g a δ) {d : SpineData}
    (hd : IsData g a δ d) (he : IsEmbedded g a d) :
    IsSpineEmbedding g a (realise g a δ d) := by
  refine ⟨fun k hk j hj θ φ h => ?_, fun k hk θ => ?_⟩
  · rw [(hasFDerivAt_realise_comp_loop hr hδ hd hk θ).1,
      (hasFDerivAt_realise_comp_loop hr hδ hd hj φ).1] at h
    exact he.inj k hk j hj θ φ h
  · rw [(hasFDerivAt_realise_comp_loop hr hδ hd hk θ).2.fderiv]
    exact he.independent k hk θ

/-- **Homotopic embedded data give isotopic knots.** -/
theorem spineIsotopic_realise_of_family (hr : IsRoots g a) (hδ : IsWindow g a δ)
    {d : ℝ → SpineData} (hd : IsSmoothData d)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsData g a δ (d t) ∧ IsEmbedded g a (d t)) :
    SpineIsotopic g a (realise g a δ (d 0)) (realise g a δ (d 1)) :=
  spineIsotopic_of_family hr (isOpen_realiseDomain hr) (spine_subset_realiseDomain hr hδ)
    (contDiffOn_realise hr hδ hd) fun t ht =>
      isSpineEmbedding_realise hr hδ (h t ht).1 (h t ht).2

/-- Two maps with the same values and derivatives along the circles, one an embedding of the
spine, give isotopic knots. -/
theorem spineIsotopic_of_jets (hr : IsRoots g a) {f f' : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set
    (ℂ × ℂ)}
    (hO : IsOpen O) (hsO : spine g a ⊆ O) (hf : ContDiffOn ℝ ∞ f O) (hf' : ContDiffOn ℝ ∞ f' O)
    (he : IsSpineEmbedding g a f)
    (hjet : ∀ k < 2 * g, ∀ θ : ℝ, f' (loop g a k θ) = f (loop g a k θ) ∧
      fderiv ℝ (f' ∘ loop g a k) θ = fderiv ℝ (f ∘ loop g a k) θ) :
    SpineIsotopic g a f f' := by
  have hsm : ContDiffOn ℝ ∞ (uncurry fun (t : ℝ) q => f q + t • (f' q - f q)) (univ ×ˢ O) :=
    (hf.comp contDiffOn_snd fun z hz => hz.2).add
      (contDiffOn_fst.smul ((hf'.comp contDiffOn_snd fun z hz => hz.2).sub
        (hf.comp contDiffOn_snd fun z hz => hz.2)))
  have h := spineIsotopic_of_family hr hO hsO hsm fun t _ =>
    ⟨fun k hk j hj θ φ h => ?_, fun k hk θ => ?_⟩
  · simpa using h
  · simp only [(hjet k hk θ).1, (hjet j hj φ).1, sub_self, smul_zero, add_zero] at h
    exact he.inj k hk j hj θ φ h
  · have hq : loop g a k θ ∈ O := hsO (loop_mem_spine hr hk θ)
    have hl : DifferentiableAt ℝ (loop g a k) (θ : ℂ) :=
      ((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt
        (by simp)).restrictScalars ℝ
    have h1 : DifferentiableAt ℝ (f ∘ loop g a k) (θ : ℂ) :=
      ((hf.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).comp _ hl
    have h2 : DifferentiableAt ℝ (f' ∘ loop g a k) (θ : ℂ) :=
      ((hf'.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).comp _ hl
    have h3 : HasFDerivAt ((fun q => f q + t • (f' q - f q)) ∘ loop g a k)
        (fderiv ℝ (f ∘ loop g a k) θ) (θ : ℂ) := by
      refine (h1.hasFDerivAt.add ((h2.hasFDerivAt.sub h1.hasFDerivAt).const_smul t)).congr_fderiv ?_
      rw [(hjet k hk θ).2, sub_self, smul_zero, add_zero]
    rw [h3.fderiv]
    exact he.immersive k hk θ

end Knot.SpineModel

end
