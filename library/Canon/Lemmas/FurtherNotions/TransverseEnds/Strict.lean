/-
Rectangles that leave the boundary of a region strictly inwards are transverse to it.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Push
import Canon.Lemmas.Skein.HalfPlaneBand
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Rectangles that leave the boundary strictly inwards

A rectangle leaves the boundary of a region `N` strictly inwards when every function that supports
`N` at a point of its end grows with positive speed along it
(`FurtherNotions.TransverseEnds.LeavesInwards`).  It is transverse to the boundary when no path inside
the boundary has the velocity of the rectangle.  The first condition implies the second wherever `N`
has enough supporting functions to tell which directions lead off the boundary.  This is so at every
point of a manifold, with or without corners, of a convex region of a vector space, and of every
region which looks like a convex set near the point.

## Main definitions

* `FurtherNotions.TransverseEnds.DetectsBoundaryAt I N p`: a path from `p` along which all functions
  that support `N` at `p` grow with positive speed leaves the boundary of `N`.

## Main results

* `FurtherNotions.TransverseEnds.detectsBoundaryAt_of_map`: the functions that support a region at a
  point detect the boundary if the region looks like a convex set near the point.
* `FurtherNotions.TransverseEnds.detectsBoundaryAt_univ`: the case of a manifold with corners.
* `FurtherNotions.TransverseEnds.detectsBoundaryAt_of_convex`: the case of a convex region of a vector
  space.
* `FurtherNotions.TransverseEnds.LeavesInwards.velocity_ne`: a rectangle which leaves the boundary
  strictly inwards is transverse to it.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Directions into a convex set -/

/-- Let `z` be a point of a convex set with interior points.  A vector on which every nonzero linear
form is positive that takes its least value on the set at `z` points from `z` into the interior. -/
theorem exists_add_smul_mem_interior {C : Set E} (hC : Convex ℝ C) (hCi : (interior C).Nonempty)
    {z : E} (hz : z ∈ C) {v : E}
    (hv : ∀ D : E →L[ℝ] ℝ, D ≠ 0 → (∀ y ∈ C, D z ≤ D y) → 0 < D v) :
    ∃ r > (0 : ℝ), z + r • v ∈ interior C := by
  set K : Set E := ⋃ r : Ioi (0 : ℝ), (fun w => z + (r : ℝ) • w) ⁻¹' interior C with hK
  have hmem : ∀ w, w ∈ K ↔ ∃ r > (0 : ℝ), z + r • w ∈ interior C := fun w => by simp [hK]
  by_contra hvK
  rw [← hmem] at hvK
  have hKo : IsOpen K := isOpen_iUnion fun r => isOpen_interior.preimage (by fun_prop)
  have hle : ∀ {w : E} {r r' : ℝ}, z + r • w ∈ interior C → 0 < r' → r' ≤ r →
      z + r' • w ∈ interior C := fun {w r r'} h h0 h1 => by
    have h2 := hC.add_smul_mem_interior hz h (t := r' / r)
      ⟨div_pos h0 (h0.trans_le h1), (div_le_one (h0.trans_le h1)).2 h1⟩
    rwa [smul_smul, div_mul_cancel₀ _ (h0.trans_le h1).ne'] at h2
  have hKc : Convex ℝ K := by
    intro w hw w' hw' s t hs ht hst
    obtain ⟨r, hr, h⟩ := (hmem w).1 hw
    obtain ⟨r', hr', h'⟩ := (hmem w').1 hw'
    have h0 := lt_min hr hr'
    refine (hmem _).2 ⟨min r r', h0, ?_⟩
    have h1 := hC.interior (hle h h0 (min_le_left _ _)) (hle h' h0 (min_le_right _ _)) hs ht hst
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul, smul_comm s, smul_comm t,
      ← smul_add] at h1
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKc hKo hvK
  have hcone : ∀ y ∈ interior C, ∀ t > (0 : ℝ), t * f (y - z) < f v := fun y hy t ht => by
    rw [← smul_eq_mul, ← map_smul]
    exact hf _ ((hmem _).2 ⟨t⁻¹, inv_pos.2 ht, by rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      add_sub_cancel]⟩)
  obtain ⟨c, hc⟩ := hCi
  have hfv : 0 ≤ f v := by
    have h1 : Tendsto (fun t : ℝ => t * f (c - z)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht => (hcone c hc t ht).le)
  have hfC : ∀ y ∈ interior C, f y ≤ f z := fun y hy => by
    by_contra! h
    have h1 : 0 < f (y - z) := by rwa [map_sub, sub_pos]
    have h2 := hcone y hy ((f v + 1) / f (y - z)) (div_pos (by linarith) h1)
    rw [div_mul_cancel₀ _ h1.ne'] at h2
    linarith
  refine (hv (-f) (neg_ne_zero.2 ?_) fun y hy => neg_le_neg ?_).not_ge (neg_nonpos.2 hfv)
  · rintro rfl
    simpa using hcone c hc 1 one_pos
  · exact closure_minimal (s := interior C) (t := {y | f y ≤ f z}) hfC
      (isClosed_le f.continuous continuous_const)
      (hC.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩ ▸ subset_closure hy)

/-- For a path that sets out from a point in a direction which points into the interior of a set,
the chords at small positive times point into the interior too. -/
theorem eventually_add_smul_slope_mem_interior {C : Set E} {g : ℝ → E} {v : E}
    (hg : HasDerivWithinAt g v (Icc 0 1) 0) {r : ℝ} (hv : g 0 + r • v ∈ interior C) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), g 0 + r • slope g 0 s ∈ interior C := by
  have h1 : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 v) := by
    rwa [hasDerivWithinAt_iff_tendsto_slope, Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT one_pos] at hg
  exact ((h1.const_smul r).const_add _).eventually (isOpen_interior.mem_nhds hv)

/-- A path that sets out from a point of a convex set in a direction which points into the interior
lies in the interior for small positive times. -/
theorem eventually_mem_interior {C : Set E} (hC : Convex ℝ C) {g : ℝ → E} (hz : g 0 ∈ C) {v : E}
    (hg : HasDerivWithinAt g v (Icc 0 1) 0) {r : ℝ} (hr : 0 < r) (hv : g 0 + r • v ∈ interior C) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ interior C := by
  filter_upwards [eventually_add_smul_slope_mem_interior hg hv, Ioc_mem_nhdsGT hr] with s hs hs'
  have h3 := hC.add_smul_mem_interior hz hs (t := s / r)
    ⟨div_pos hs'.1 hr, (div_le_one hr).2 hs'.2⟩
  rwa [smul_smul, div_mul_cancel₀ _ hr.ne', slope_def_module, sub_zero, smul_smul,
    mul_inv_cancel₀ hs'.1.ne', one_smul, add_sub_cancel] at h3

/-! ### Supporting functions detect the boundary -/

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {W : Type*}
  [TopologicalSpace W] [ChartedSpace H W]

/-- The functions that support the region `N` at the point `p` *detect the boundary* of `N`: a
smooth path from `p` along which all of them grow with positive speed is off the boundary for small
positive times. -/
def DetectsBoundaryAt (N : Set W) (p : W) : Prop :=
  ∀ c : ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c (Icc 0 1) → c 0 = p →
    (∀ f, IsSupportFunction I N p f → 0 < derivWithin (fun s => f (c s)) (Icc 0 1) 0) →
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∉ regionBoundary I N

variable {I} {N : Set W} {p : W}

/-- **Strictly inwards in coordinates.**  Let `φ` be a map to a vector space which is smooth at the
start of the path `c`, has a surjective differential there and carries the region `N` near this
point into a convex set with interior points.  If all functions that support `N` at the start grow
with positive speed along the path, then the velocity of the path in the coordinates points into the
interior of the convex set. -/
theorem exists_add_smul_derivWithin_mem_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : W → F} {c : ℝ → W} (hφ : ContMDiffAt I 𝓘(ℝ, F) ∞ φ (c 0))
    (hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, F) φ (c 0))) {C : Set F} (hC : Convex ℝ C)
    (hCi : (interior C).Nonempty) (hp : φ (c 0) ∈ C) (hN : ∀ᶠ x in 𝓝[N] (c 0), φ x ∈ C)
    (hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ c (Icc 0 1) 0)
    (hpos : ∀ f, IsSupportFunction I N (c 0) f → 0 < derivWithin (fun s => f (c s)) (Icc 0 1) 0) :
    ∃ v, HasDerivWithinAt (φ ∘ c) v (Icc 0 1) 0 ∧
      ∃ r > (0 : ℝ), φ (c 0) + r • v ∈ interior C := by
  have hd : HasDerivWithinAt (φ ∘ c) (derivWithin (φ ∘ c) (Icc 0 1) 0) (Icc 0 1) 0 :=
    ((contMDiffWithinAt_iff_contDiffWithinAt.1 (hφ.comp_contMDiffWithinAt 0
      hc)).differentiableWithinAt (by simp)).hasDerivWithinAt
  refine ⟨_, hd, exists_add_smul_mem_interior hC hCi hp fun D hD hmin => ?_⟩
  have hf : IsSupportFunction I N (c 0) fun x => D (φ x) - D (φ (c 0)) := by
    refine ⟨(D.contMDiff.contMDiffAt.comp (c 0) hφ).sub contMDiffAt_const, sub_self _,
      hN.mono fun x hx => sub_nonneg.2 (hmin _ hx), fun h1 => hD ?_⟩
    have h2 := (D.hasFDerivAt.sub_const (D (φ (c 0)))).hasMFDerivAt.comp (c 0)
      (hφ.mdifferentiableAt (by simp)).hasMFDerivAt
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact DFunLike.congr_fun (h2.mfderiv.symm.trans h1) x
  have h1 := (D.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hd).sub_const (D (φ (c 0)))
  exact (hpos _ hf).trans_eq (h1.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)))

/-- **Regions which look like a convex set.**  Let `φ` be a map to a vector space which is smooth at
`p` and has a surjective differential there.  If it carries the region `N` near `p` into a convex
set with interior points, and if no boundary point of `N` near `p` goes to the interior of this set,
then the functions that support `N` at `p` detect the boundary. -/
theorem detectsBoundaryAt_of_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : W → F}
    (hφ : ContMDiffAt I 𝓘(ℝ, F) ∞ φ p) (hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, F) φ p))
    {C : Set F} (hC : Convex ℝ C) (hCi : (interior C).Nonempty) (hp : φ p ∈ C)
    (hN : ∀ᶠ x in 𝓝[N] p, φ x ∈ C)
    (hb : ∀ᶠ x in 𝓝 p, φ x ∈ interior C → x ∉ regionBoundary I N) : DetectsBoundaryAt I N p := by
  rintro c hc rfl hpos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨v, hd, r, hr, hv⟩ :=
    exists_add_smul_derivWithin_mem_interior hφ hsurj hC hCi hp hN (hc 0 h0) hpos
  have h1 : Tendsto c (𝓝[>] 0) (𝓝 (c 0)) := by
    have h2 := hc.continuousOn 0 h0
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h2
    exact h2.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  filter_upwards [eventually_mem_interior hC hp hd hr hv, h1.eventually hb] with s hs hs'
  exact hs' hs

/-- In a manifold, with or without corners, the supporting functions detect the boundary. -/
theorem detectsBoundaryAt_univ [IsManifold I ∞ W] (p : W) : DetectsBoundaryAt I univ p := by
  refine detectsBoundaryAt_of_map (φ := extChartAt I p) contMDiffAt_extChartAt
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)).surjective I.convex_range
    I.nonempty_interior (mem_range_self _) (Eventually.of_forall fun x => mem_range_self _) ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx hxi
  rw [regionBoundary_univ_eq_boundary]
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 ((isInteriorPoint_iff_extChartAt hx).2 hxi)

/-- In a convex region of a vector space with interior points the supporting functions detect the
boundary. -/
theorem detectsBoundaryAt_of_convex {N : Set E} (hN : Convex ℝ N) (hNi : (interior N).Nonempty)
    {p : E} (hp : p ∈ N) : DetectsBoundaryAt 𝓘(ℝ, E) N p := by
  refine detectsBoundaryAt_of_map (φ := id) contMDiffAt_id ?_ hN hNi hp
    eventually_mem_nhdsWithin (Eventually.of_forall fun x hx => ?_)
  · rw [mfderiv_id]
    exact Function.surjective_id
  · rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty]
    exact fun h => h.2 hx

/-! ### Transversality -/

/-- The derivative of a function along a path. -/
theorem derivWithin_comp_eq_mfderiv {f : W → ℝ} {c : ℝ → W}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c 0))
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c (Icc 0 1) 0) :
    derivWithin (fun s => f (c s)) (Icc 0 1) 0 =
      mfderiv I 𝓘(ℝ, ℝ) f (c 0) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) 0 (1 : ℝ)) := by
  let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (c 0)
  let B : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) 0
  have h : HasFDerivWithinAt (f ∘ c) (A.comp B) (Icc 0 1) 0 :=
    (hf.hasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ) hc.hasMFDerivWithinAt).hasFDerivWithinAt
  exact h.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))

/-- A function grows along a segment of the parameters of a rectangle with the speed that its
differential gives to the velocity of the rectangle. -/
theorem derivWithin_segment {f : W → ℝ} {g : ℝ × ℝ → W} {q q' : ℝ × ℝ} (hq : q ∈ bandRect)
    (hq' : q' ∈ bandRect) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (g q))
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I g bandRect q) :
    derivWithin (fun s : ℝ => f (g (q + s • (q' - q)))) (Icc 0 1) 0 =
      mfderiv I 𝓘(ℝ, ℝ) f (g q) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g bandRect q (q' - q)) := by
  let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (g q)
  let B : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g bandRect q
  have h : HasFDerivWithinAt (f ∘ g) (A.comp B) bandRect q :=
    (hf.hasMFDerivAt.comp_hasMFDerivWithinAt q hg.hasMFDerivWithinAt).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun s : ℝ => q + s • (q' - q)) (q' - q) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (q' - q)).const_add q).hasDerivWithinAt
  have hq0 : q + (0 : ℝ) • (q' - q) = q := by rw [zero_smul, add_zero]
  exact (HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (f := fun s : ℝ => q + s • (q' - q))
    (l := f ∘ g) (by rwa [hq0]) hl fun s hs =>
      HalfPlaneBand.convex_bandRect.add_smul_sub_mem hq hq' hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))

/-- **Strictly inwards means transverse.**  Let the rectangles `a j` lie in the region `N` and leave
its boundary strictly inwards, and let the functions that support `N` at the end points of the
rectangles detect the boundary.  Then no smooth path in the boundary of `N` sets out from an end of
a rectangle with a velocity that points into the rectangle. -/
theorem LeavesInwards.velocity_ne {m : ℕ} {a : Fin m → ℝ × ℝ → W} (ha : LeavesInwards I N a)
    (hs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) bandRect) (haN : ∀ j, ∀ q ∈ bandRect, a j q ∈ N)
    (hd : ∀ j, ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 → DetectsBoundaryAt I N (a j q)) :
    ∀ j, ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 → ∀ q' ∈ bandRect, q'.1 ≠ q.1 → ∀ γ : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1) → (∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ regionBoundary I N) →
      γ 0 = a j q →
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) 0 (1 : ℝ) : E) ≠
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect q (q' - q) := by
  intro j q hq hq1 q' hq' hne γ hγ hγN hγ0 heq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hev := hd j q hq hq1 γ hγ hγ0 fun f hf => ?_
  · obtain ⟨s, hs, hs'⟩ := (hev.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact hs (hγN s ⟨hs'.1.le, hs'.2⟩)
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (a j q) := hf.contMDiffAt.mdifferentiableAt (by simp)
  let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (a j q)
  let D : ℝ × ℝ →L[ℝ] ℝ := A.comp (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect q : ℝ × ℝ →L[ℝ] E)
  have hD : ∀ r ∈ bandRect,
      derivWithin (fun s : ℝ => f (a j (q + s • (r - q)))) (Icc 0 1) 0 = D (r - q) := fun r hr =>
    derivWithin_segment hq hr hfd ((hs j q hq).mdifferentiableWithinAt (by simp))
  -- the function grows towards the opposite end
  have h1 : 0 < D ((1 - q.1, q.2) - q) := by
    rw [← hD (1 - q.1, q.2) ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hq.2⟩]
    obtain ⟨s, t⟩ := q
    rcases hq1 with rfl | rfl
    · have h2 := ha j false (-t) ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩ f
        (by simpa [endGerm] using hf)
      simpa [endGerm] using h2
    · have h2 := ha j true t hq.2 f (by simpa [endGerm] using hf)
      simpa [endGerm, sub_eq_add_neg] using h2
  -- it does not fall along the end
  have h2 : 0 ≤ D ((q.1, q'.2) - q) := by
    have hr : ((q.1, q'.2) : ℝ × ℝ) ∈ bandRect := ⟨hq.1, hq'.2⟩
    have hmaps : MapsTo (fun s : ℝ => q + s • ((q.1, q'.2) - q)) (Icc 0 1) bandRect := fun s hs =>
      HalfPlaneBand.convex_bandRect.add_smul_sub_mem hq hr hs
    rw [← hD _ hr]
    refine hf.derivWithin_nonneg (c := fun s : ℝ => a j (q + s • ((q.1, q'.2) - q))) ?_ (by simp)
      fun s hs => haN j _ (hmaps hs)
    exact ((hs j).continuousOn.comp (by fun_prop) hmaps) 0 h0
  have h3 : q' - q = ((q'.1 - q.1) * (1 - 2 * q.1)) • ((1 - q.1, q.2) - q) + ((q.1, q'.2) - q) := by
    rcases hq1 with h | h <;> ext <;> (simp [h]; try ring)
  have h4 : 0 < (q'.1 - q.1) * (1 - 2 * q.1) := by
    rcases hq1 with h | h <;> rw [h] at hne ⊢
    · linarith [lt_of_le_of_ne hq'.1.1 hne.symm]
    · linarith [lt_of_le_of_ne hq'.1.2 hne]
  have h5 : 0 < D (q' - q) := by
    rw [h3, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos h4 h1) h2
  rw [derivWithin_comp_eq_mfderiv (by rwa [hγ0]) ((hγ 0 h0).mdifferentiableWithinAt (by simp)), hγ0]
  exact heq ▸ h5

end FurtherNotions.TransverseEnds
