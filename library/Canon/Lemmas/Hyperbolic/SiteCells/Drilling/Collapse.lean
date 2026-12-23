/-
The maps of the pieces of a drilling to the orbit space without the axes.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Gluing
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Connected

/-!
# Collapsing the cones

In the orbit space without the images of the axes a kept tetrahedron is sent along rays through
the origin and a cone over a boundary face along the rays from the axes, its apex going to
infinity. These maps are continuous into the one-point compactification.

## Main results

* `Drilling.continuous_keptMap`, `Drilling.continuous_coneMap`
* `Drilling.keptMap_smulFlag`, `Drilling.coneMap_smulFlag`: they only depend on the orbit.
-/

noncomputable section

open Filter Set
open SingularSubdivision (Splx)
open scoped Topology Pointwise OnePoint

namespace Hyperbolic.SiteCells.Sites.Action

variable {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G}

/-- The hyperboloid is locally compact. -/
instance : LocallyCompactSpace ρ.Point := by
  have hrange : range (Point.vec : ρ.Point → Space) = {x | 0 ≤ x.1 ∧ quad x = 1} := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨x.vec_mem_future.1.le, x.quad_vec⟩) ?_
    intro x hx
    refine ⟨⟨x, ⟨lt_of_le_of_ne hx.1 fun h => ?_, by rw [hx.2]; exact one_pos⟩, hx.2⟩, rfl⟩
    have h2 := hx.2
    simp only [quad, ← h, zero_mul, zero_sub] at h2
    linarith [Complex.normSq_nonneg x.2.2]
  refine Topology.IsClosedEmbedding.locallyCompactSpace (f := (Point.vec : ρ.Point → Space))
    ⟨⟨⟨rfl⟩, Point.vec_injective⟩, ?_⟩
  rw [hrange]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq continuous_quad continuous_const)

/-- Vectors on one ray have one point. -/
theorem normalise_smul {c : ℝ} (hc : 0 < c) {v : Space} (hv : v ∈ future) :
    ρ.normalise (c • v) (smul_mem_future hc hv) = ρ.normalise v hv := by
  refine Point.vec_injective ?_
  simp only [vec_normalise, quad_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Points with one normalised point lie on one ray. -/
theorem exists_smul_eq_of_normalise_eq {v w : Space} {hv : v ∈ future} {hw : w ∈ future}
    (h : ρ.normalise v hv = ρ.normalise w hw) : ∃ c : ℝ, 0 < c ∧ v = c • w := by
  refine ⟨√(quad v) * (√(quad w))⁻¹,
    mul_pos (Real.sqrt_pos.2 hv.2) (inv_pos.2 (Real.sqrt_pos.2 hw.2)), ?_⟩
  have := congrArg Point.vec h
  rw [vec_normalise, vec_normalise] at this
  rw [← smul_smul, ← this, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hv.2).ne', one_smul]

/-- Translates are normalised to translates. -/
theorem normalise_rep (g : G) {v : Space} (hv : v ∈ future) :
    ρ.normalise (ρ.rep g v) (ρ.rep_mem_future g v hv) = g • ρ.normalise v hv :=
  Point.vec_injective (by simp [ρ.quad_rep])

/-- The combination of a translate is the translate of the combination. -/
theorem comb_smulFlag [DecidableEq ι] {C : S.Centres} (hC : ρ.IsEquivariant C) (g : G) {k : ℕ}
    (f : S.Flag k) (t : Fin (k + 1) → ℝ) :
    (ρ.smulFlag g f).comb C t = ρ.rep g (f.comb C t) := by
  simp only [Flag.comb, map_sum, map_smul, smulFlag_vertex, hC g _ (f.isCell_vertex _)]

namespace Drilling

open Tetrahedron

variable (D : Drilling ρ)

/-- Being kept depends only on the ray through the origin. -/
theorem isKept_smul {c : ℝ} (hc : 0 < c) {x : Space} : D.IsKept (c • x) ↔ D.IsKept x := by
  simp [IsKept, IsMin, mul_le_mul_iff_right₀ hc]

/-- Being deep depends only on the ray through the origin. -/
theorem isDeep_smul {c : ℝ} (hc : 0 < c) {x : Space} : D.IsDeep (c • x) ↔ D.IsDeep x := by
  simp [IsDeep, IsMin, mul_le_mul_iff_right₀ hc]

/-- The points of the hyperboloid on the axes. -/
def axis : Set ρ.Point := {u | u.vec ∈ D.region ∧ D.base u.vec = u.vec}

/-- A point is on an axis when its vector is. -/
theorem normalise_mem_axis {v : Space} (hv : v ∈ future) :
    ρ.normalise v hv ∈ D.axis ↔ v ∈ D.region ∧ D.base v = v := by
  have hc : 0 < (√(quad v))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hv.2)
  simp only [axis, mem_ofPred_eq, vec_normalise]
  constructor
  · rintro ⟨h1, h2⟩
    have h := D.smul_mem_region _ (inv_pos.2 hc) _ h1
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    rw [D.base_smul _ hc v h] at h2
    exact ⟨h, smul_right_injective Space hc.ne' h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨D.smul_mem_region _ hc v h1, by rw [D.base_smul _ hc v h1, h2]⟩

/-- The axes are invariant. -/
theorem smul_mem_axis {g : G} {u : ρ.Point} : g • u ∈ D.axis ↔ u ∈ D.axis := by
  have h : ∀ (g : G) {u : ρ.Point}, u ∈ D.axis → g • u ∈ D.axis := fun g u ⟨h1, h2⟩ =>
    ⟨D.rep_mem_region g _ h1, by simp [D.base_rep g _ h1, h2]⟩
  exact ⟨fun hu => by simpa using h g⁻¹ hu, h g⟩

/-- The axes form a closed set. -/
theorem isClosed_axis : IsClosed D.axis := by
  refine isClosed_of_closure_subset fun u hu => ?_
  have hd : D.IsDeep u.vec := by_contra fun hn => by
    have hev : ∀ᶠ v : ρ.Point in 𝓝 u, ¬ D.IsDeep v.vec := by
      filter_upwards [Point.continuous_vec.continuousAt.eventually
        (S.eventually_minimisers_subset u.vec_mem_future)] with v hv ⟨w, hw, hmin⟩
      exact hn ⟨w, hw, (S.mem_minimisers u.vec_mem_future).1
        (hv ((S.mem_minimisers v.vec_mem_future).2 hmin))⟩
    obtain ⟨v, hv, hv1, hv2⟩ := mem_closure_iff_nhds.1 hu _ hev
    exact hv ((D.isKept_or_isDeep v.vec_mem_future).resolve_left
      fun hk => D.base_ne_of_isKept hv1 hk hv2)
  have hreg := hd.mem_region u.vec_mem_future
  refine ⟨hreg, ?_⟩
  have hne := fun hne : D.base u.vec - u.vec ≠ 0 =>
    let f := fun v : ρ.Point => D.base v.vec - v.vec
    have hc : ContinuousAt f u :=
      (((D.continuousOn_base.continuousAt (D.isOpen_region.mem_nhds hreg)).comp
        Point.continuous_vec.continuousAt).sub Point.continuous_vec.continuousAt)
    let ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hu _ (hc.eventually_ne hne)
    hv (sub_eq_zero.2 hv'.2)
  exact sub_eq_zero.1 (not_not.1 hne)

variable {X : Type*} [TopologicalSpace X] (p : ρ.Point → X)

/-- The point of the orbit space on the ray of a vector, or infinity. -/
def toTarget (v : Space) : OnePoint ↥(p '' D.axis)ᶜ :=
  open Classical in
  if h : ∃ hv : v ∈ future, p (ρ.normalise v hv) ∉ p '' D.axis then
    some ⟨p (ρ.normalise v h.1), h.2⟩
  else ∞

variable {p}

omit [TopologicalSpace X] in
/-- A vector with a point off the image of the axes goes to it. -/
theorem toTarget_pos {v : Space} (h : ∃ hv : v ∈ future, p (ρ.normalise v hv) ∉ p '' D.axis) :
    D.toTarget p v = some ⟨p (ρ.normalise v h.1), h.2⟩ :=
  dif_pos h

omit [TopologicalSpace X] in
/-- The other vectors go to infinity. -/
theorem toTarget_neg {v : Space} (h : ¬∃ hv : v ∈ future, p (ρ.normalise v hv) ∉ p '' D.axis) :
    D.toTarget p v = ∞ :=
  dif_neg h

omit [TopologicalSpace X] in
/-- A vector outside the open cone goes to infinity. -/
theorem toTarget_of_notMem {v : Space} (hv : v ∉ future) : D.toTarget p v = ∞ :=
  D.toTarget_neg fun h => hv h.1

section Fibres

variable (hfib : ∀ u u' : ρ.Point, p u = p u' ↔ ∃ g : G, g • u = u')

omit [TopologicalSpace X] in
include hfib in
/-- The image of the axes is that of no other point. -/
theorem mem_image_axis {u : ρ.Point} : p u ∈ p '' D.axis ↔ u ∈ D.axis := by
  refine ⟨fun ⟨u', hu', he⟩ => ?_, mem_image_of_mem p⟩
  obtain ⟨g, rfl⟩ := (hfib u' u).1 he
  exact D.smul_mem_axis.2 hu'

omit [TopologicalSpace X] in
include hfib in
/-- A vector off the axes goes to the image of its point. -/
theorem toTarget_of_mem {v : Space} (hv : v ∈ future) (h : ¬(v ∈ D.region ∧ D.base v = v)) :
    D.toTarget p v = some ⟨p (ρ.normalise v hv),
      fun hm => h ((D.normalise_mem_axis hv).1 ((D.mem_image_axis hfib).1 hm))⟩ :=
  dif_pos ⟨hv, fun hm => h ((D.normalise_mem_axis hv).1 ((D.mem_image_axis hfib).1 hm))⟩

omit [TopologicalSpace X] in
include hfib in
/-- Vectors with one target lie on translated rays. -/
theorem exists_smul_eq_of_toTarget_eq {v w : Space} (hv : v ∈ future)
    (hv' : ¬(v ∈ D.region ∧ D.base v = v)) (h : D.toTarget p v = D.toTarget p w) :
    ∃ (g : G) (c : ℝ), 0 < c ∧ w ∈ future ∧ ρ.rep g v = c • w := by
  by_cases hw : ∃ hw : w ∈ future, p (ρ.normalise w hw) ∉ p '' D.axis
  swap
  · rw [D.toTarget_of_mem hfib hv hv', D.toTarget_neg hw] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  obtain ⟨hw, hw'⟩ := hw
  rw [D.toTarget_of_mem hfib hv hv', D.toTarget_of_mem hfib hw
    (fun h => hw' (mem_image_of_mem p ((D.normalise_mem_axis hw).2 h)))] at h
  obtain ⟨g, hg⟩ := (hfib _ _).1 (congrArg Subtype.val (OnePoint.coe_injective h))
  rw [← normalise_rep g hv] at hg
  obtain ⟨c, hc, he⟩ := exists_smul_eq_of_normalise_eq hg
  exact ⟨g, c, hc, hw, he⟩

omit [TopologicalSpace X] in
include hfib in
/-- Translates go to one point. -/
theorem toTarget_rep (g : G) (v : Space) : D.toTarget p (ρ.rep g v) = D.toTarget p v := by
  by_cases hv : v ∈ future
  swap
  · refine (D.toTarget_of_notMem fun h => hv ?_).trans (D.toTarget_of_notMem hv).symm
    have := ρ.rep_mem_future g⁻¹ _ h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
  have hp : p (ρ.normalise (ρ.rep g v) (ρ.rep_mem_future g v hv)) = p (ρ.normalise v hv) :=
    ((hfib _ _).2 ⟨g, (normalise_rep g hv).symm⟩).symm
  by_cases h : p (ρ.normalise v hv) ∈ p '' D.axis
  · rw [D.toTarget_neg (v := v) fun h' => h'.2 h, D.toTarget_neg fun h' => h'.2 (hp ▸ h)]
  · rw [D.toTarget_pos (v := v) ⟨hv, h⟩, D.toTarget_pos ⟨ρ.rep_mem_future g v hv, hp ▸ h⟩]
    exact congrArg some (Subtype.ext hp)

end Fibres

omit [TopologicalSpace X] in
/-- Rays through the origin go to one point. -/
theorem toTarget_smul {c : ℝ} (hc : 0 < c) (v : Space) :
    D.toTarget p (c • v) = D.toTarget p v := by
  by_cases hv : v ∈ future
  swap
  · refine (D.toTarget_of_notMem fun h => hv ?_).trans (D.toTarget_of_notMem hv).symm
    have := smul_mem_future (inv_pos.2 hc) h
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have hp : p (ρ.normalise (c • v) (smul_mem_future hc hv)) = p (ρ.normalise v hv) :=
    congrArg p (normalise_smul hc hv)
  by_cases h : p (ρ.normalise v hv) ∈ p '' D.axis
  · rw [D.toTarget_neg (v := v) fun h' => h'.2 h, D.toTarget_neg fun h' => h'.2 (hp ▸ h)]
  · rw [D.toTarget_pos (v := v) ⟨hv, h⟩, D.toTarget_pos ⟨smul_mem_future hc hv, hp ▸ h⟩]
    exact congrArg some (Subtype.ext hp)

variable (C : S.Centres)

variable (p) in
/-- The map of a kept tetrahedron. -/
def keptMap (T : S.Tetrahedron) (x : Splx 3) : OnePoint ↥(p '' D.axis)ᶜ :=
  D.toTarget p (T.comb C x)

/-- The combination of the centres after the first. -/
def faceVec (T : S.Tetrahedron) (x : Fin 4 → ℝ) : Space := T.comb C (Function.update x 0 0)

/-- The point on the ray from the axis to the combination, as far as the first weight says. -/
def coneVec (T : S.Tetrahedron) (x : Fin 4 → ℝ) : Space :=
  D.ray (faceVec C T x) (1 - x 0)

variable (p) in
/-- The map of a cone over a boundary face. -/
def coneMap (T : S.Tetrahedron) (x : Splx 3) : OnePoint ↥(p '' D.axis)ᶜ :=
  open Classical in
  if x 0 = 1 then ∞ else D.toTarget p (D.coneVec C T x)

/-- The barycentric point opposite to the first vertex on the line from it. -/
def facePoint (x : Splx 3) (hx : x 0 ≠ 1) : Splx 3 :=
  ⟨(1 - x 0)⁻¹ • Function.update (x : Fin 4 → ℝ) 0 0, by
    have h1 : x 0 < 1 := lt_of_le_of_ne (stdSimplex.le_one x 0) hx
    refine ⟨fun j => mul_nonneg (inv_nonneg.2 (by linarith)) ?_, ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      · simp [hj]
    · have hs : ∑ j, Function.update (x : Fin 4 → ℝ) 0 0 j = 1 - x 0 := by
        have := stdSimplex.sum_eq_one x
        rw [Fin.sum_univ_succ] at this ⊢
        simp [Fin.succ_ne_zero]
        linarith
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs]
      exact inv_mul_cancel₀ (by linarith)⟩

/-- The first weight of the face point vanishes. -/
@[simp]
theorem facePoint_zero (x : Splx 3) (hx : x 0 ≠ 1) : facePoint x hx 0 = 0 := by
  show (1 - x 0)⁻¹ * Function.update (x : Fin 4 → ℝ) 0 0 0 = 0
  simp

/-- The other weights of the face point. -/
theorem facePoint_apply (x : Splx 3) (hx : x 0 ≠ 1) {j : Fin 4} (hj : j ≠ 0) :
    facePoint x hx j = (1 - x 0)⁻¹ * x j := by
  show (1 - x 0)⁻¹ * Function.update (x : Fin 4 → ℝ) 0 0 j = _
  simp [hj]

/-- The combination after the first is a multiple of that of the face point. -/
theorem faceVec_eq (T : S.Tetrahedron) (x : Splx 3) (hx : x 0 ≠ 1) :
    faceVec C T x = (1 - x 0) • T.comb C (facePoint x hx) := by
  have h0 : 1 - x 0 ≠ 0 := sub_ne_zero.2 hx.symm
  simp only [faceVec, Flag.comb, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • C.centre (T.vertex j)) ?_
  show Function.update (x : Fin 4 → ℝ) 0 0 j =
    (1 - x 0) * ((1 - x 0)⁻¹ * Function.update (x : Fin 4 → ℝ) 0 0 j)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- A combination on a boundary face has both kinds of minimisers. -/
theorem comb_spec_of_isBoundaryFlag {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {s : Splx 3}
    (hs : s 0 = 0) :
    T.comb C s ∈ future ∧ D.IsKept (T.comb C s) ∧ D.IsDeep (T.comb C s) ∧
      T.comb C s ∈ D.region := by
  classical
  have hf : T.comb C s ∈ future := by_contra fun hn => by
    obtain ⟨h0, -⟩ := T.eq_of_comb_notMem_future C s hn
    have := stdSimplex.sum_eq_one s
    rw [Finset.sum_eq_zero fun j _ => ?_] at this
    · exact zero_ne_one this
    rcases eq_or_ne j 0 with rfl | hj
    exacts [hs, h0 j hj]
  obtain ⟨w, -, hr⟩ := Flag.exists_isRep_comb C T s one_pos hf
  rw [one_smul] at hr
  obtain ⟨A, hA, hle⟩ := Centres.exists_least hr.nonempty hr.chain
  have hmin := hr.minimisers_eq hf hA hle
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hA
  have hj0 : j ≠ 0 := fun e => (Finset.mem_filter.1 hj).2.ne' (e ▸ hs)
  obtain ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ :=
    hT.2.mono (T.strictMono_vertex.monotone (Fin.one_le_of_ne_zero hj0))
  have hd : D.IsDeep (T.comb C s) := ⟨w, hwo, (S.mem_minimisers hf).1 (hmin.symm ▸ hw)⟩
  exact ⟨hf, ⟨q, hqo, (S.mem_minimisers hf).1 (hmin.symm ▸ hq)⟩, hd, hd.mem_region hf⟩

/-- The combination after the first has both kinds of minimisers. -/
theorem faceVec_spec {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (x : Splx 3) (hx : x 0 ≠ 1) :
    D.IsKept (faceVec C T x) ∧ D.IsDeep (faceVec C T x) ∧ faceVec C T x ∈ D.region := by
  obtain ⟨-, h2, h3, h4⟩ := D.comb_spec_of_isBoundaryFlag C hT (facePoint_zero x hx)
  have hc : 0 < 1 - x 0 := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one x 0) hx)
  rw [faceVec_eq C T x hx]
  exact ⟨(D.isKept_smul hc).2 h2, (D.isDeep_smul hc).2 h3, D.smul_mem_region _ hc _ h4⟩

/-- A point of a cone below its apex lies in the region off the axes. -/
theorem coneVec_spec {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (x : Splx 3) (hx : x 0 ≠ 1) :
    D.coneVec C T x ∈ D.region ∧ D.base (D.coneVec C T x) = D.base (faceVec C T x) ∧
      D.base (D.coneVec C T x) ≠ D.coneVec C T x := by
  obtain ⟨hk, -, hreg⟩ := D.faceVec_spec C hT x hx
  have hε : 0 < 1 - x 0 := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one x 0) hx)
  have hmem := D.segment_mem_region _ hreg (1 - x 0)
    ⟨hε.le, by linarith [stdSimplex.zero_le x 0]⟩
  have hseg := D.base_segment _ hreg (1 - x 0) ⟨hε.le, by linarith [stdSimplex.zero_le x 0]⟩
  refine ⟨hmem, hseg, fun h => ?_⟩
  rw [coneVec, ray, hseg, left_eq_add, smul_eq_zero] at h
  exact D.base_ne_of_isKept hreg hk (sub_eq_zero.1 (h.resolve_left hε.ne')).symm

section Maps

variable [DecidableEq ι] {C} (hC : ρ.IsEquivariant C)
  (hfib : ∀ u u' : ρ.Point, p u = p u' ↔ ∃ g : G, g • u = u')

omit [TopologicalSpace X] in
include hC hfib in
/-- The map of a kept tetrahedron depends only on its orbit. -/
theorem keptMap_smulFlag (g : G) (T : S.Tetrahedron) (x : Splx 3) :
    D.keptMap p C (ρ.smulFlag g T) x = D.keptMap p C T x := by
  rw [keptMap, comb_smulFlag hC, D.toTarget_rep hfib, keptMap]

omit [TopologicalSpace X] in
include hC hfib in
/-- The map of a cone depends only on its orbit. -/
theorem coneMap_smulFlag (g : G) {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (x : Splx 3) :
    D.coneMap p C (ρ.smulFlag g T) x = D.coneMap p C T x := by
  by_cases hx : x 0 = 1
  · simp [coneMap, hx]
  obtain ⟨-, -, hreg⟩ := D.faceVec_spec C hT x hx
  have h : D.coneVec C (ρ.smulFlag g T) x = ρ.rep g (D.coneVec C T x) := by
    have e : faceVec C (ρ.smulFlag g T) x = ρ.rep g (faceVec C T x) := comb_smulFlag hC g T _
    rw [coneVec, e, D.ray_rep g hreg, coneVec]
  rw [coneMap, coneMap, if_neg hx, if_neg hx, h, D.toTarget_rep hfib]

end Maps

section Continuity

variable [T2Space X] (hpc : Continuous p) (hpo : IsOpenMap p) (hps : Function.Surjective p)
  (hfib : ∀ u u' : ρ.Point, p u = p u' ↔ ∃ g : G, g • u = u')

omit [T2Space X] in
include hfib hpc in
/-- The target depends continuously on a vector off the axes. -/
theorem continuousAt_toTarget {v : Space} (hv : v ∈ future)
    (h : ¬(v ∈ D.region ∧ D.base v = v)) (hZ : IsClosed (p '' D.axis)) :
    ContinuousAt (D.toTarget p) v := by
  classical
  set O := {w : Space | ∃ hw : w ∈ future, p (ρ.normalise w hw) ∉ p '' D.axis}
  have hn : ContinuousOn (fun w => if hw : w ∈ future then p (ρ.normalise w hw)
      else p (ρ.normalise v hv)) future := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : future => ρ.normalise w.1 w.2 := by
      refine continuous_induced_rng.2 ?_
      show Continuous fun w : future => (√(quad w.1))⁻¹ • w.1
      exact ((Real.continuous_sqrt.comp (continuous_quad.comp continuous_subtype_val)).inv₀
        fun w => (Real.sqrt_pos.2 w.2.2).ne').smul continuous_subtype_val
    exact (hpc.comp hc).congr fun w => by simp
  have hO : IsOpen O := by
    have : O = future ∩ (fun w => if hw : w ∈ future then p (ρ.normalise w hw)
        else p (ρ.normalise v hv)) ⁻¹' (p '' D.axis)ᶜ := by
      ext w
      exact ⟨fun ⟨hw, h'⟩ => ⟨hw, by simpa [hw] using h'⟩,
        fun ⟨hw, h'⟩ => ⟨hw, by simpa [hw] using h'⟩⟩
    rw [this]
    exact hn.isOpen_inter_preimage isOpen_future hZ.isOpen_compl
  have hvO : v ∈ O :=
    ⟨hv, fun hm => h ((D.normalise_mem_axis hv).1 ((D.mem_image_axis hfib).1 hm))⟩
  refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hvO)
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun w : O => (⟨p (ρ.normalise w.1 w.2.1), w.2.2⟩ : ↥(p '' D.axis)ᶜ) := by
    refine Continuous.subtype_mk ?_ _
    exact (hn.comp_continuous continuous_subtype_val fun w => w.2.1).congr fun w => by simp [w.2.1]
  exact (OnePoint.continuous_coe.comp hc).congr fun w => by
    show _ = D.toTarget p w.1
    rw [D.toTarget_pos w.2]
    rfl

omit [T2Space X] in
include hpo hps in
/-- Compact sets of the orbit space come from compact sets of points. -/
theorem exists_isCompact_subset_image {K : Set X} (hK : IsCompact K) :
    ∃ L : Set ρ.Point, IsCompact L ∧ K ⊆ p '' L := by
  classical
  choose u hu using hps
  choose L hL hLn using fun x => exists_compact_mem_nhds (u x)
  obtain ⟨s, -, hcov⟩ := hK.elim_nhds_subcover (fun x => p '' L x)
    fun x _ => (hu x).subst (motive := fun y => p '' L x ∈ 𝓝 y) (hpo.image_mem_nhds (hLn x))
  exact ⟨⋃ x ∈ s, L x, s.isCompact_biUnion fun x _ => hL x, by rwa [image_iUnion₂]⟩

omit [T2Space X] in
include hpc hpo hps hfib in
/-- **The map of a kept tetrahedron is continuous.** -/
theorem continuous_keptMap (hZ : IsClosed (p '' D.axis)) {T : S.Tetrahedron}
    (hT : D.IsKeptFlag T) : Continuous (D.keptMap p C T) := by
  classical
  have hc : Continuous fun s : Splx 3 => T.comb C s :=
    (T.continuous_comb C).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨a, hao, ha⟩ := hT
  by_cases hf : T.comb C t ∈ future
  · refine (D.continuousAt_toTarget hpc hfib hf (fun h => ?_) hZ).comp_of_eq hc.continuousAt rfl
    obtain ⟨w, -, hr⟩ := Flag.exists_isRep_comb C T t one_pos hf
    rw [one_smul] at hr
    obtain ⟨A, hA, hle⟩ := Centres.exists_least hr.nonempty hr.chain
    have hmin := hr.minimisers_eq hf hA hle
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hA
    exact D.not_isMin_of_base_eq _ h.1 h.2 a hao ((S.mem_minimisers hf).1 (hmin.symm ▸
      T.strictMono_vertex.monotone (Fin.zero_le j) (ha ▸ Finset.mem_singleton_self a)))
  obtain ⟨-, b, hb, hq, -⟩ := T.eq_of_comb_notMem_future C t hf
  obtain rfl : a = b := Finset.singleton_injective (ha.symm.trans hb)
  rw [ContinuousAt, keptMap, D.toTarget_of_notMem hf,
    OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro K ⟨-, hKc⟩
  obtain ⟨L, hL, hKL⟩ := exists_isCompact_subset_image hpo hps
    (hKc.image continuous_subtype_val)
  have hLc : IsCompact (Point.vec '' L) := hL.image Point.continuous_vec
  have hLf : Point.vec '' L ⊆ future := image_subset_iff.2 fun u _ => u.vec_mem_future
  have hF := S.finite_le _ hLc hLf 1
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ b ∈ hF.toFinset, ∀ v ∈ Point.vec '' L,
      δ < S.value b v := by
    refine (Finset.eventually_all _).2 fun b _ => ?_
    obtain ⟨m, hm, hle⟩ := hLc.exists_forall_le' (f := fun v => S.value b v)
      (continuous_polar _).continuousOn (a := 0) fun v hv => by
        show 0 < polar (S.site b) v
        rw [polar_comm]
        exact polar_pos (hLf hv) (S.site_mem b) (S.site_ne b)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hm)] with δ hδ v hv
    exact lt_of_lt_of_le hδ (hle v hv)
  obtain ⟨δ, ⟨hδ, hδ1⟩, hδ0⟩ :=
    ((hδ.and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_value_lt (ρ := ρ) T hf ha hq hδ0] with s hs
  by_cases hsm : ∃ hsf : T.comb C s ∈ future, p (ρ.normalise _ hsf) ∉ p '' D.axis
  swap
  · exact Or.inr (D.toTarget_neg hsm)
  refine Or.inl ⟨⟨p (ρ.normalise _ hsm.1), hsm.2⟩, fun hmem => ?_, (D.toTarget_pos hsm).symm⟩
  obtain ⟨l, hl, hle⟩ := hKL (mem_image_of_mem Subtype.val hmem)
  obtain ⟨g, hg⟩ := (hfib _ _).1 hle
  have hval : S.value (g⁻¹ • a) l.vec < δ := by
    rw [← ρ.value_rep g, smul_inv_smul, ← Point.vec_smul, hg]
    exact hs hsm.1
  exact (hδ _ (hF.mem_toFinset.2 ⟨_, mem_image_of_mem _ hl, (hval.trans hδ1).le⟩) _
    (mem_image_of_mem _ hl)).not_gt hval

include hpc hfib in
/-- **The map of a cone is continuous.** -/
theorem continuous_coneMap (hZ : IsClosed (p '' D.axis)) {T : S.Tetrahedron}
    (hT : D.IsBoundaryFlag T) : Continuous (D.coneMap p C T) := by
  classical
  have hfv : Continuous fun s : Splx 3 => faceVec C T s :=
    (T.continuous_comb C).comp ((continuous_update (0 : Fin 4)).comp
      (continuous_subtype_val.prodMk continuous_const))
  have h0 : Continuous fun s : Splx 3 => s 0 := (continuous_apply 0).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t 0 = 1
  · rw [ContinuousAt, coneMap, if_pos ht, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hKc⟩
    have hclosed : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
    set face := {s : Splx 3 | s 0 = 0}
    have hface : IsCompact face := (isClosed_eq h0 continuous_const).isCompact
    set P : ℝ → Splx 3 → Prop := fun ε s => ∀ hv : D.ray (T.comb C s) ε ∈ future,
      p (ρ.normalise _ hv) ∉ Subtype.val '' K
    have hP : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s ∈ face, P ε s := by
      refine hface.eventually_forall_of_forall_eventually fun s hs => ?_
      obtain ⟨-, -, -, hreg⟩ := D.comb_spec_of_isBoundaryFlag C hT hs
      have hb : D.base (T.comb C s) ∈ D.region := by
        simpa using D.segment_mem_region _ hreg 0 ⟨le_rfl, zero_le_one⟩
      have hbb : D.base (D.base (T.comb C s)) = D.base (T.comb C s) := by
        simpa using D.base_segment _ hreg 0 ⟨le_rfl, zero_le_one⟩
      have hbf := D.region_subset hb
      have hbase : ContinuousAt (fun z : ℝ × Splx 3 => D.base (T.comb C z.2)) (0, s) :=
        (D.continuousOn_base.continuousAt (D.isOpen_region.mem_nhds hreg)).comp_of_eq
          (((T.continuous_comb C).comp continuous_subtype_val).comp continuous_snd).continuousAt
          rfl
      have hray : ContinuousAt (fun z : ℝ × Splx 3 => D.ray (T.comb C z.2) z.1) (0, s) :=
        hbase.add (continuousAt_fst.smul
          ((((T.continuous_comb C).comp continuous_subtype_val).comp
            continuous_snd).continuousAt.sub hbase))
      have hO : {v : Space | ∀ hv : v ∈ future, p (ρ.normalise v hv) ∉ Subtype.val '' K} ∈
          𝓝 (D.base (T.comb C s)) := by
        have hn : Continuous fun w : future => p (ρ.normalise w.1 w.2) := by
          refine hpc.comp (continuous_induced_rng.2 ?_)
          show Continuous fun w : future => (√(quad w.1))⁻¹ • w.1
          exact ((Real.continuous_sqrt.comp (continuous_quad.comp continuous_subtype_val)).inv₀
            fun w => (Real.sqrt_pos.2 w.2.2).ne').smul continuous_subtype_val
        have hopen := isOpen_future.isOpenMap_subtype_val _ (hclosed.isOpen_compl.preimage hn)
        refine mem_of_superset (hopen.mem_nhds ⟨⟨_, hbf⟩, ?_, rfl⟩) ?_
        · rintro ⟨k, -, hk⟩
          exact k.2 (hk ▸ mem_image_of_mem p ((D.normalise_mem_axis hbf).2 ⟨hb, hbb⟩))
        · rintro _ ⟨w, hw, rfl⟩ hv
          exact hw
      refine (hray.eventually_mem (s := {v : Space | ∀ hv : v ∈ future,
        p (ρ.normalise v hv) ∉ Subtype.val '' K}) ?_).mono fun z hz => hz
      show _ ∈ 𝓝 (D.ray (T.comb C s) 0)
      rwa [D.ray_zero]
    have h1 : Tendsto (fun s : Splx 3 => 1 - s 0) (𝓝 t) (𝓝 0) := by
      have hc : Continuous fun s : Splx 3 => 1 - s 0 := continuous_const.sub h0
      simpa [ht] using hc.tendsto t
    filter_upwards [h1.eventually hP] with s hs
    by_cases hs1 : s 0 = 1
    · exact Or.inr (by rw [coneMap, if_pos hs1]; rfl)
    have hc : 0 < 1 - s 0 := sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one s 0) hs1)
    have hne := (D.coneVec_spec C hT s hs1)
    have hvec : D.coneVec C T s = (1 - s 0) • D.ray (T.comb C (facePoint s hs1)) (1 - s 0) := by
      rw [coneVec, faceVec_eq C T s hs1, ray, ray,
        D.base_smul _ hc _ (D.comb_spec_of_isBoundaryFlag C hT (facePoint_zero s hs1)).2.2.2]
      module
    have hrf : D.ray (T.comb C (facePoint s hs1)) (1 - s 0) ∈ future := by
      have := smul_mem_future (inv_pos.2 hc) (D.region_subset hne.1)
      rwa [hvec, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
    have hrax : ¬(D.ray (T.comb C (facePoint s hs1)) (1 - s 0) ∈ D.region ∧
        D.base (D.ray (T.comb C (facePoint s hs1)) (1 - s 0)) =
          D.ray (T.comb C (facePoint s hs1)) (1 - s 0)) := fun h =>
      hne.2.2 (by rw [hvec, D.base_smul _ hc _ h.1, h.2])
    refine Or.inl ⟨⟨p (ρ.normalise _ hrf), fun hm =>
      hrax ((D.normalise_mem_axis hrf).1 ((D.mem_image_axis hfib).1 hm))⟩,
      fun hmem => hs _ (facePoint_zero s hs1) hrf (mem_image_of_mem Subtype.val hmem), ?_⟩
    rw [coneMap, if_neg hs1, hvec, D.toTarget_smul hc, D.toTarget_of_mem hfib hrf hrax]
    rfl
  obtain ⟨hreg, -, hne⟩ := D.coneVec_spec C hT t ht
  have hev : ∀ᶠ s : Splx 3 in 𝓝 t, s 0 ≠ 1 := h0.continuousAt.eventually_ne ht
  refine ContinuousAt.congr ?_ (hev.mono fun s hs =>
    (show D.toTarget p (D.coneVec C T s) = D.coneMap p C T s by rw [coneMap, if_neg hs]))
  refine (D.continuousAt_toTarget hpc hfib (D.region_subset hreg) (fun h => hne h.2) hZ).comp_of_eq
    ?_ rfl
  have hbase : ContinuousAt (fun s : Splx 3 => D.base (faceVec C T s)) t :=
    (D.continuousOn_base.continuousAt
      (D.isOpen_region.mem_nhds (D.faceVec_spec C hT t ht).2.2)).comp_of_eq hfv.continuousAt rfl
  exact hbase.add ((continuous_const.sub h0).continuousAt.smul (hfv.continuousAt.sub hbase))

end Continuity

end Drilling

end Hyperbolic.SiteCells.Sites.Action
