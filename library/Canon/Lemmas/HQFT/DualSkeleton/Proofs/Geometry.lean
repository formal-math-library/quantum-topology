/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Export.Manifold.TriangulatedLinks
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.Triangulation.SurfaceTriangle
import Canon.Triangulation.TwistedBoundary
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The skeleton dual to a triangulation

A skeleton of a closed 3-manifold is a compact 2-dimensional complex whose complement is a disjoint
union of open balls.  The skeleton dual to a triangulation consists of the points at which the
greatest barycentric coordinate is attained at least twice.  It has a ball round every vertex, and
its open cells are discs dual to the edges, intervals dual to the triangles and points dual to the
tetrahedra.

A dual cell is the cone over the link of its simplex, which is a sphere.

## Main definitions

* `TriangulationB.peaks`: the vertices at which the barycentric coordinate is the greatest.
* `TriangulationB.dualCell`: the closed cell dual to a simplex.
* `TriangulationB.dualSkeleton`: the skeleton dual to a triangulation.

## Main results

* `TriangulationB.exists_homeomorph_dualCell`: the cell dual to a simplex is a ball.
* `TriangulationB.peaks_edgePath`: an edge meets the skeleton once, in the face dual to it.
* `TriangulationB.isSkeleton_dualSkeleton`: the dual skeleton is a skeleton.
-/

open Set Topology Metric AbstractSimplicialComplex

noncomputable section

namespace DualSkeleton

section Cone

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The cone over a sphere is a ball.**  Let `w` be a continuous map from the unit sphere to a
normed space such that the rays `t • w u`, `0 < t ≤ 1`, are disjoint and avoid zero.  Then the
points `c + t • w u` with `0 ≤ t ≤ 1` form a closed ball, whose open ball is given by `t < 1`. -/
theorem exists_homeomorph_cone (c : V) {w : sphere (0 : E) 1 → V} (hw : Continuous w)
    (h0 : ∀ u, w u ≠ 0)
    (hinj : ∀ u u' : sphere (0 : E) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ t' ∈ Ioc (0 : ℝ) 1,
      t • w u = t' • w u' → t = t' ∧ u = u') {S S' : Set V}
    (hS : ∀ x, x ∈ S ↔ x = c ∨ ∃ u, ∃ t ∈ Ioc (0 : ℝ) 1, x = c + t • w u)
    (hS' : ∀ x, x ∈ S' ↔ x = c ∨ ∃ u, ∃ t ∈ Ioo (0 : ℝ) 1, x = c + t • w u) :
    ∃ e : closedBall (0 : E) 1 ≃ₜ S, ∀ z, (e z : V) ∈ S' ↔ ‖(z : E)‖ < 1 := by
  classical
  have hdir : ∀ z : E, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  let Φ : E → V := fun z => if hz : z = 0 then c else c + ‖z‖ • w ⟨‖z‖⁻¹ • z, hdir z hz⟩
  have hΦ0 : Φ 0 = c := dif_pos rfl
  have hΦ : ∀ z (hz : z ≠ 0), Φ z = c + ‖z‖ • w ⟨‖z‖⁻¹ • z, hdir z hz⟩ := fun z hz => dif_neg hz
  have hcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      obtain ⟨C, hC⟩ := (isCompact_range hw).isBounded.exists_norm_le
      rw [ContinuousAt, hΦ0, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun z : E => ‖z‖ * max C 0) (fun _ => norm_nonneg _)
        (fun z => ?_) ?_
      · by_cases hz : z = 0
        · simp [hz, hΦ0]
        · rw [hΦ z hz, add_sub_cancel_left, norm_smul, norm_norm]
          exact mul_le_mul_of_nonneg_left ((hC _ (mem_range_self _)).trans (le_max_left _ _))
            (norm_nonneg z)
      · simpa using (continuous_norm.mul_const (max C 0)).tendsto (0 : E)
    · have hon : ContinuousOn Φ {z : E | z ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : domRestrict {z : E | z ≠ 0} Φ = fun z : {z : E | z ≠ 0} =>
            c + ‖(z : E)‖ • w ⟨‖(z : E)‖⁻¹ • (z : E), hdir z z.2⟩ :=
          funext fun z => hΦ z z.2
        rw [this]
        refine continuous_const.add ((continuous_norm.comp continuous_subtype_val).smul
          (hw.comp (Continuous.subtype_mk ?_ _)))
        exact ((continuous_norm.comp continuous_subtype_val).inv₀
          fun z => norm_ne_zero_iff.2 z.2).smul continuous_subtype_val
      exact hon.continuousAt (isOpen_ne.mem_nhds hz)
  have hray : ∀ u : sphere (0 : E) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖t • (u : E)‖ = t ∧ Φ (t • (u : E)) = c + t • w u := fun u t ht => by
    have hn : ‖t • (u : E)‖ = t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg ht.1.le]
    refine ⟨hn, ?_⟩
    rw [hΦ _ (norm_ne_zero_iff.1 (hn.trans_ne ht.1.ne'))]
    congr 2
    · congr 1
      exact Subtype.ext ((congrArg (·⁻¹ • t • (u : E)) hn).trans
        (by rw [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]))
  have hinjΦ : InjOn Φ (closedBall 0 1) := by
    intro a ha b hb hab
    rw [mem_closedBall_zero_iff] at ha hb
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · rw [ha0, hb0]
    · rw [ha0, hΦ0, hΦ b hb0, left_eq_add, smul_eq_zero] at hab
      exact absurd hab (not_or.2 ⟨norm_ne_zero_iff.2 hb0, h0 _⟩)
    · rw [hb0, hΦ0, hΦ a ha0, add_eq_left, smul_eq_zero] at hab
      exact absurd hab (not_or.2 ⟨norm_ne_zero_iff.2 ha0, h0 _⟩)
    · rw [hΦ a ha0, hΦ b hb0] at hab
      obtain ⟨h1, h2⟩ := hinj _ _ _ ⟨norm_pos_iff.2 ha0, ha⟩ _ ⟨norm_pos_iff.2 hb0, hb⟩
        (add_left_cancel hab)
      have h3 := congrArg Subtype.val h2
      simp only [h1] at h3
      exact smul_right_injective E (inv_ne_zero (norm_ne_zero_iff.2 hb0)) h3
  have hmem : ∀ z : closedBall (0 : E) 1, Φ z ∈ S := fun z => by
    refine (hS _).2 ?_
    by_cases hz : (z : E) = 0
    · exact Or.inl ((congrArg Φ hz).trans hΦ0)
    · exact Or.inr ⟨_, _, ⟨norm_pos_iff.2 hz, mem_closedBall_zero_iff.1 z.2⟩, hΦ z hz⟩
  have hsurj : ∀ x ∈ S, ∃ z : closedBall (0 : E) 1, Φ z = x := fun x hx => by
    obtain rfl | ⟨u, t, ht, rfl⟩ := (hS x).1 hx
    · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, hΦ0⟩
    · exact ⟨⟨t • (u : E), mem_closedBall_zero_iff.2 ((hray u t ht).1.trans_le ht.2)⟩,
        (hray u t ht).2⟩
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let e : closedBall (0 : E) 1 ≃ₜ S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => (⟨Φ z, hmem z⟩ : S))
      ⟨fun a b h => Subtype.ext (hinjΦ a.2 b.2 (congrArg Subtype.val h)),
        fun x => (hsurj x x.2).imp fun _ h => Subtype.ext h⟩)
    ((hcont.comp continuous_subtype_val).subtype_mk hmem)
  refine ⟨e, fun z => ?_⟩
  change Φ z ∈ S' ↔ _
  rw [hS']
  constructor
  · rintro (h | ⟨u, t, ht, h⟩)
    · have : (z : E) = 0 := hinjΦ z.2 (mem_closedBall_self zero_le_one) (h.trans hΦ0.symm)
      rw [this, norm_zero]
      exact one_pos
    · have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have : (z : E) = t • (u : E) := hinjΦ z.2
        (mem_closedBall_zero_iff.2 ((hray u t ht').1.trans_le ht'.2))
        (h.trans (hray u t ht').2.symm)
      rw [this, (hray u t ht').1]
      exact ht.2
  · intro hz
    by_cases hz0 : (z : E) = 0
    · exact Or.inl ((congrArg Φ hz0).trans hΦ0)
    · exact Or.inr ⟨_, _, ⟨norm_pos_iff.2 hz0, hz⟩, hΦ z hz0⟩

end Cone

section Links

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The points of a closed polygon with the corners `c i`, in barycentric coordinates, form a
circle. -/
theorem nonempty_homeomorph_polygon {n : ℕ} (h3 : 3 ≤ n) {c : ZMod n → V}
    (hc : Function.Injective c) :
    Nonempty (AddCircle (n : ℝ) ≃ₜ {y : V → ℝ | y ∈ stdSimplex ℝ V ∧
      ∃ i : ZMod n, ∀ l, l ≠ c i → l ≠ c (i + 1) → y l = 0}) := by
  have : NeZero n := ⟨by omega⟩
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have : Fact ((0 : ℝ) < n) := ⟨by linarith⟩
  have hone : ∀ i : ZMod n, i ≠ i + 1 := fun i h => by
    have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).1 h1)
    omega
  -- the tents over the corners
  let φ : AddCircle (n : ℝ) → ZMod n → ℝ := fun x i =>
    max 0 (1 - ‖x - ((i.val : ℝ) : AddCircle (n : ℝ))‖)
  let f : AddCircle (n : ℝ) → V → ℝ := fun x => ∑ i, φ x i • Pi.single (c i) (1 : ℝ)
  have hφ : ∀ (m : ℤ) (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ i : ZMod n,
      φ ((m + s : ℝ) : AddCircle (n : ℝ)) i =
        if i = m then 1 - s else if i = m + 1 then s else 0 := by
    intro m s hs0 hs1 i
    have hx : ((m + s : ℝ) : AddCircle (n : ℝ)) - ((i.val : ℝ) : AddCircle (n : ℝ)) =
        ((m + s - i.val : ℝ) : AddCircle (n : ℝ)) := (AddCircle.coe_sub (p := (n : ℝ)) _ _).symm
    have hval : ((i.val : ℤ) : ZMod n) = i := by simp
    have habs : |(n : ℝ)| = n := abs_of_pos (by linarith)
    -- a number that differs by a multiple of `n` has the same norm
    have hnorm : ∀ (q : ℤ) (t : ℝ), m + s - i.val = t + q * n → |t| ≤ 1 →
        ‖((m + s : ℝ) : AddCircle (n : ℝ)) - ((i.val : ℝ) : AddCircle (n : ℝ))‖ = |t| := by
      intro q t h ht
      rw [hx, h, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (n : ℝ) (x := q * n)).2
        ⟨q, zsmul_eq_mul _ _⟩, add_zero]
      exact (AddCircle.norm_coe_eq_abs_iff (n : ℝ) (by linarith)).2 (by rw [habs]; linarith)
    split_ifs with h1 h2
    · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 (hval.trans h1)
      have hq' : (m : ℝ) - i.val = n * q := by exact_mod_cast hq
      simp only [φ]
      rw [hnorm q s (by linarith) (by rwa [abs_of_nonneg hs0]), abs_of_nonneg hs0,
        max_eq_right (by linarith)]
    · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ (m + 1) n).1
        (hval.trans (h2.trans (by push_cast; rfl)))
      have hq' : (m : ℝ) + 1 - i.val = n * q := by exact_mod_cast hq
      simp only [φ]
      rw [hnorm q (s - 1) (by linarith) (by rw [abs_of_nonpos] <;> linarith),
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · simp only [φ]
      rw [hx, AddCircle.norm_eq]
      refine max_eq_left (sub_nonpos.2 ?_)
      set r := round ((n : ℝ)⁻¹ * (m + s - i.val)) with hr
      have hj : ∃ j : ℤ, (j : ℝ) = m - i.val - r * n ∧ j ≠ 0 ∧ j ≠ -1 := by
        refine ⟨m - i.val - r * n, by push_cast; ring, fun h => h1 ?_, fun h => h2 ?_⟩
        · rw [← hval]
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ⟨r, by linarith⟩
        · rw [← hval]
          exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ (m + 1) n).2 ⟨r, by linarith⟩).trans
            (by push_cast; rfl)
      obtain ⟨j, hj, h0, h1⟩ := hj
      rw [show (m : ℝ) + s - i.val - r * n = s + j by rw [hj]; ring]
      rcases (show 1 ≤ j ∨ j ≤ -2 by omega) with h | h
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        exact le_abs.2 (Or.inl (by linarith))
      · have : (j : ℝ) ≤ -2 := by exact_mod_cast h
        exact le_abs.2 (Or.inr (by linarith))
  have hf : ∀ (m : ℤ) (s : ℝ), 0 ≤ s → s ≤ 1 → f ((m + s : ℝ) : AddCircle (n : ℝ)) =
      (1 - s) • Pi.single (c m) (1 : ℝ) + s • Pi.single (c (m + 1)) (1 : ℝ) := by
    intro m s hs0 hs1
    simp only [f, hφ m s hs0 hs1]
    rw [Finset.sum_eq_add (m : ZMod n) (m + 1) (hone _) (fun i _ hi => by
      rw [if_neg hi.1, if_neg hi.2, zero_smul]) (by simp) (by simp), if_pos rfl,
      if_neg (hone _).symm, if_pos rfl]
  have hcont : Continuous f := continuous_finsetSum _ fun i _ => (continuous_const.max
    (continuous_const.sub (continuous_id.sub continuous_const).norm)).smul continuous_const
  have hfa : ∀ a : ℝ, f (a : AddCircle (n : ℝ)) =
      (1 - Int.fract a) • Pi.single (c (⌊a⌋ : ℤ)) (1 : ℝ) +
        Int.fract a • Pi.single (c ((⌊a⌋ : ℤ) + 1)) (1 : ℝ) := fun a =>
    (congrArg (fun b : ℝ => f b) (Int.floor_add_fract a).symm).trans
      (hf ⌊a⌋ (Int.fract a) (Int.fract_nonneg a) (Int.fract_lt_one a).le)
  have hmem : ∀ x, f x ∈ {y : V → ℝ | y ∈ stdSimplex ℝ V ∧
      ∃ i : ZMod n, ∀ l, l ≠ c i → l ≠ c (i + 1) → y l = 0} := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      have h0 := Int.fract_nonneg a
      have h1 := (Int.fract_lt_one a).le
      refine ⟨?_, (⌊a⌋ : ℤ), fun l hl hl' => ?_⟩
      · rw [hfa]
        exact convex_stdSimplex ℝ V (single_mem_stdSimplex ℝ _) (single_mem_stdSimplex ℝ _)
          (by linarith) h0 (by ring)
      · rw [hfa, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne hl,
          Pi.single_eq_of_ne hl']
        simp
  -- the corner before a point is seen from its coordinates
  have hcorner : ∀ a b : ℝ, f a = f b → (⌊a⌋ : ZMod n) = ⌊b⌋ ∨ (⌊a⌋ : ZMod n) = ⌊b⌋ + 1 := by
    intro a b h
    by_contra! hne
    have := congrFun h (c (⌊a⌋ : ℤ))
    rw [hfa, hfa] at this
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hc.ne (hone _)),
      Pi.single_eq_of_ne (hc.ne hne.1), Pi.single_eq_of_ne (hc.ne hne.2), smul_eq_mul] at this
    linarith [Int.fract_lt_one a]
  have hinj : Function.Injective f := by
    intro x y h
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        have hk : (⌊a⌋ : ZMod n) = ⌊b⌋ := by
          rcases hcorner a b h with hk | hk
          · exact hk
          rcases hcorner b a h.symm with hk' | hk'
          · exact hk'.symm
          have h2 : ((2 : ℕ) : ZMod n) = 0 := by
            rw [hk, add_assoc, left_eq_add] at hk'
            exact_mod_cast hk'
          have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 h2)
          omega
        have hs := congrFun h (c (⌊b⌋ : ℤ))
        rw [hfa, hfa, hk] at hs
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (hc.ne (hone _)), smul_eq_mul] at hs
        obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 hk.symm
        have hq' : (⌊a⌋ : ℝ) - ⌊b⌋ = n * q := by exact_mod_cast hq
        refine sub_eq_zero.1 ((AddCircle.coe_sub (p := (n : ℝ)) a b).symm.trans
          ((AddCircle.coe_eq_zero_iff (n : ℝ)).2 ⟨q, ?_⟩))
        rw [zsmul_eq_mul]
        linarith [Int.floor_add_fract a, Int.floor_add_fract b]
  have hsurj : ∀ y ∈ {y : V → ℝ | y ∈ stdSimplex ℝ V ∧
      ∃ i : ZMod n, ∀ l, l ≠ c i → l ≠ c (i + 1) → y l = 0}, ∃ x, f x = y := by
    rintro y ⟨⟨h0, h1⟩, i, hi⟩
    have hne : c i ≠ c (i + 1) := hc.ne (hone i)
    have hsum : y (c i) + y (c (i + 1)) = 1 := by
      rw [← h1]
      exact (Finset.sum_eq_add (c i) (c (i + 1)) hne (fun l _ hl => hi l hl.1 hl.2) (by simp)
        (by simp)).symm
    have hval : ((i.val : ℤ) : ZMod n) = i := by simp
    refine ⟨((i.val : ℤ) + y (c (i + 1)) : ℝ), ?_⟩
    rw [hf _ _ (h0 _) (by linarith [h0 (c i)]), hval]
    funext l
    rcases eq_or_ne l (c i) with rfl | hl
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
        smul_eq_mul]
      linarith
    rcases eq_or_ne l (c (i + 1)) with rfl | hl'
    · simp [hne.symm]
    · simp [hl, hl', hi l hl hl']
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (codRestrict f _ hmem)
    ⟨(injective_codRestrict hmem).2 hinj, fun y => (hsurj y y.2).imp fun x hx => Subtype.ext hx⟩)
    (hcont.codRestrict hmem)⟩

/-- The realisation of a circle is a circle. -/
theorem _root_.PreAbstractSimplicialComplex.IsCircle.nonempty_homeomorph
    {K : PreAbstractSimplicialComplex V} (h : K.IsCircle) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ⋃ t ∈ K.faces, closedFace t) := by
  obtain ⟨n, c, h3, hc, hK⟩ := h
  have hset : (⋃ t ∈ K.faces, closedFace t) = {y : V → ℝ | y ∈ stdSimplex ℝ V ∧
      ∃ i : ZMod n, ∀ l, l ≠ c i → l ≠ c (i + 1) → y l = 0} := by
    ext y
    simp only [hK, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ⟨i, rfl | rfl⟩, hy, h0⟩
      · exact ⟨hy, i, fun l hl _ => h0 l (by simpa using hl)⟩
      · exact ⟨hy, i, fun l hl hl' => h0 l (by simp [hl, hl'])⟩
    · rintro ⟨hy, i, h0⟩
      exact ⟨_, ⟨i, Or.inr rfl⟩, hy, fun l hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        exact h0 l hl.1 hl.2⟩
  obtain ⟨e⟩ := nonempty_homeomorph_polygon h3 hc
  let e₁ : Circle ≃ₜ sphere (0 : ℂ) 1 := Homeomorph.refl _
  let e₂ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  exact ⟨((AddCircle.homeomorphCircle (Nat.cast_ne_zero.2 (by omega : n ≠ 0))).trans
    (e₁.trans e₂)).symm.trans (e.trans (Homeomorph.setCongr hset.symm))⟩

/-- The realisation of two points is a sphere of dimension zero. -/
theorem _root_.PreAbstractSimplicialComplex.IsTwoPoints.nonempty_homeomorph
    {K : PreAbstractSimplicialComplex V} (h : K.IsTwoPoints) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ ⋃ t ∈ K.faces, closedFace t) := by
  obtain ⟨a, b, hab, hK⟩ := h
  rw [hK, biUnion_pair, NormalSurface.closedFace_singleton, NormalSurface.closedFace_singleton,
    singleton_union]
  set p : V → ℝ := Pi.single a 1
  set q : V → ℝ := Pi.single b 1
  have hne : p ≠ q := fun h => by
    simpa [p, q, Pi.single_eq_of_ne hab] using congrFun h a
  have hu : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u.1 0 = 1 ∨ u.1 0 = -1 := fun u => by
    have := mem_sphere_zero_iff_norm.1 u.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at this
    exact eq_or_eq_neg_of_abs_eq this
  have hs : ∀ r : ℝ, |r| = 1 → EuclideanSpace.single (0 : Fin 1) r ∈
      sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun r hr => by simpa using hr
  let g : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ({p, q} : Set (V → ℝ)) := fun u =>
    if u.1 0 = 1 then ⟨p, Or.inl rfl⟩ else ⟨q, Or.inr rfl⟩
  have hinj : Function.Injective g := fun u v h => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    have h := congrArg Subtype.val h
    rcases hu u with h1 | h1 <;> rcases hu v with h2 | h2
    · rw [h1, h2]
    · norm_num [g, h1, h2, hne] at h
    · norm_num [g, h1, h2, hne.symm] at h
    · rw [h1, h2]
  have hsurj : Function.Surjective g := by
    rintro ⟨_, rfl | rfl⟩
    · exact ⟨⟨_, hs 1 abs_one⟩, if_pos (by simp)⟩
    · exact ⟨⟨_, hs (-1) (by simp)⟩, if_neg (by norm_num)⟩
  have := Finite.of_injective g hinj
  exact ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfDiscrete⟩

end Links

end DualSkeleton

namespace TriangulationB

open DualSkeleton

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

open Classical in
/-- The vertices at which the barycentric coordinate of a point is the greatest. -/
def peaks (x : M) : Finset (Fin T.numVertices) :=
  {i | ∀ l, T.coord x l ≤ T.coord x i}

/-- The closed **cell dual to a simplex**: the points whose coordinates at the vertices of the
simplex are the greatest. -/
def dualCell (s : Finset (Fin T.numVertices)) : Set M :=
  {x | s ⊆ T.peaks x}

/-- The **skeleton dual to a triangulation**: the points whose greatest coordinate is attained at
least twice. -/
def dualSkeleton : Set M :=
  {x | 1 < (T.peaks x).card}

variable {T} {x : M} {i j v : Fin T.numVertices} {s : Finset (Fin T.numVertices)}

theorem mem_peaks : i ∈ T.peaks x ↔ ∀ l, T.coord x l ≤ T.coord x i := by
  simp [peaks]

/-- A coordinate that is attained at a peak is attained at peaks only. -/
theorem mem_peaks_iff (hi : i ∈ T.peaks x) : j ∈ T.peaks x ↔ T.coord x j = T.coord x i :=
  ⟨fun hj => (mem_peaks.1 hi j).antisymm (mem_peaks.1 hj i), fun h =>
    mem_peaks.2 fun l => h ▸ mem_peaks.1 hi l⟩

variable (T) in
/-- Every point has a greatest coordinate. -/
theorem nonempty_peaks (x : M) : (T.peaks x).Nonempty := by
  have : Nonempty (Fin T.numVertices) := by
    by_contra h
    have := T.sum_coord x
    simp [not_nonempty_iff.1 h] at this
  exact (Finite.exists_max (T.coord x)).imp fun _ => mem_peaks.2

/-- The greatest coordinate is positive. -/
theorem coord_pos (hi : i ∈ T.peaks x) : 0 < T.coord x i := by
  refine (T.coord_nonneg x i).lt_of_ne fun h => ?_
  have := T.sum_coord x
  rw [Finset.sum_eq_zero fun l _ => (h ▸ mem_peaks.1 hi l).antisymm (T.coord_nonneg x l)] at this
  exact zero_ne_one this

/-- The vertices at which the coordinate is the greatest span a simplex. -/
theorem peaks_mem (x : M) : T.peaks x ∈ T.faces := by
  obtain ⟨t, ht, h⟩ := T.exists_face_support x
  exact T.down_closed t ht _ (fun i hi => h i (coord_pos hi).ne') (T.nonempty_peaks x)

theorem isEmbedding_coord : IsEmbedding T.coord :=
  IsEmbedding.subtypeVal.comp T.toHomeomorph.symm.isEmbedding

/-- The points with given barycentric coordinates. -/
theorem mem_range_coord {y : Fin T.numVertices → ℝ} : y ∈ range T.coord ↔
    y ∈ stdSimplex ℝ (Fin T.numVertices) ∧ ∃ t ∈ T.faces, ∀ i ∉ t, y i = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨T.coord_nonneg x, T.sum_coord x⟩, (T.exists_face_support x).imp fun t ht =>
      ⟨ht.1, fun i hi => by_contra fun h => hi (ht.2 i h)⟩⟩
  · rintro ⟨hy, t, ht, h⟩
    exact ⟨T.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨t, ht, hy, h⟩⟩,
      congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)⟩

/-- The points of the realised link of a simplex. -/
theorem mem_link_iff {y : Fin T.numVertices → ℝ} :
    y ∈ ⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link s).faces, closedFace t ↔
      y ∈ stdSimplex ℝ (Fin T.numVertices) ∧ (∀ i ∈ s, y i = 0) ∧
        ∃ t ∈ T.faces, s ⊆ t ∧ ∀ i ∉ t, y i = 0 := by
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ⟨-, hts, ht⟩, hy, h0⟩
    exact ⟨hy, fun i hi => h0 i fun h => Finset.disjoint_left.1 hts h hi, t ∪ s, ht,
      Finset.subset_union_right, fun i hi => h0 i fun h => hi (Finset.mem_union_left _ h)⟩
  · rintro ⟨hy, hys, t, ht, hst, h0⟩
    have h : ∀ i ∉ t \ s, y i = 0 := fun i hi => by
      by_cases his : i ∈ s
      · exact hys i his
      · exact h0 i fun h => hi (Finset.mem_sdiff.2 ⟨h, his⟩)
    refine ⟨t \ s, ⟨?_, Finset.sdiff_disjoint, (Finset.sdiff_union_of_subset hst).symm ▸ ht⟩, hy, h⟩
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.1 he] at h
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h i (Finset.notMem_empty i)).symm.trans hy.2)

/-- **Dual cells are balls.**  The cell dual to a simplex whose link is a sphere is a closed ball,
the open ball consisting of the points with no other greatest coordinate. -/
theorem exists_homeomorph_dualCell_of_link {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (hs : s ∈ T.faces) (h : sphere (0 : E) 1 ≃ₜ
      ⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link s).faces, closedFace t) :
    ∃ e : closedBall (0 : E) 1 ≃ₜ T.dualCell s, ∀ z, T.peaks (e z) = s ↔ ‖(z : E)‖ < 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := T.nonempty_of_mem s hs
  set k : ℝ := (s.card : ℝ) with hk
  have hk0 : 0 < k := Nat.cast_pos.2 (Finset.card_pos.2 ⟨i₀, hi₀⟩)
  -- the barycentre
  let c : Fin T.numVertices → ℝ := fun i => if i ∈ s then k⁻¹ else 0
  have hcs : ∀ i ∈ s, c i = k⁻¹ := fun i hi => if_pos hi
  have hc0 : ∀ i ∉ s, c i = 0 := fun i hi => if_neg hi
  have hcsum : ∑ i, c i = 1 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hk0.ne']
  let y : sphere (0 : E) 1 → Fin T.numVertices → ℝ := fun u => (h u).1
  have hy : ∀ u, y u ∈ stdSimplex ℝ (Fin T.numVertices) ∧ (∀ i ∈ s, y u i = 0) ∧
      ∃ t ∈ T.faces, s ⊆ t ∧ ∀ i ∉ t, y u i = 0 := fun u => mem_link_iff.1 (h u).2
  have hycont : Continuous y := continuous_subtype_val.comp h.continuous
  have hm : ∀ u, 0 < 1 + k * ‖y u‖ := fun u => by positivity
  let w : sphere (0 : E) 1 → Fin T.numVertices → ℝ := fun u => (1 + k * ‖y u‖)⁻¹ • (y u - c)
  have hws : ∀ u, ∀ i ∈ s, w u i = -((1 + k * ‖y u‖)⁻¹ * k⁻¹) := fun u i hi => by
    simp only [w, Pi.smul_apply, Pi.sub_apply, (hy u).2.1 i hi, hcs i hi, smul_eq_mul]
    ring
  have hwl : ∀ u, ∀ i ∉ s, w u i = (1 + k * ‖y u‖)⁻¹ * y u i := fun u i hi => by
    simp only [w, Pi.smul_apply, Pi.sub_apply, hc0 i hi, smul_eq_mul, sub_zero]
  -- the points on the rays
  have key : ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ p, T.coord p = c + t • w u ∧ s ⊆ T.peaks p ∧
      (T.peaks p = s ↔ t < 1) := by
    intro u t ht
    obtain ⟨⟨hy0, hysum⟩, hys, r, hr, hsr, hyr⟩ := hy u
    set a := t * (1 + k * ‖y u‖)⁻¹ with ha
    have ha0 : 0 < a := mul_pos ht.1 (inv_pos.2 (hm u))
    have hat : a * (1 + k * ‖y u‖) = t := inv_mul_cancel_right₀ (hm u).ne' t
    have ha1 : a ≤ 1 := by nlinarith [ht.2, mul_nonneg hk0.le (norm_nonneg (y u))]
    have hxs : ∀ i ∈ s, (c + t • w u) i = (1 - a) * k⁻¹ := fun i hi => by
      rw [Pi.add_apply, Pi.smul_apply, hcs i hi, hws u i hi, smul_eq_mul, ha]
      ring
    have hxl : ∀ i ∉ s, (c + t • w u) i = a * y u i := fun i hi => by
      rw [Pi.add_apply, Pi.smul_apply, hc0 i hi, hwl u i hi, smul_eq_mul, ha]
      ring
    have hrange : c + t • w u ∈ range T.coord := by
      refine mem_range_coord.2 ⟨⟨fun i => ?_, ?_⟩, r, hr, fun i hi => ?_⟩
      · by_cases hi : i ∈ s
        · exact hxs i hi ▸ mul_nonneg (sub_nonneg.2 ha1) (inv_pos.2 hk0).le
        · exact hxl i hi ▸ mul_nonneg ha0.le (hy0 i)
      · rw [← Finset.sum_add_sum_compl s, Finset.sum_eq_zero hys, zero_add] at hysum
        rw [← Finset.sum_add_sum_compl s, Finset.sum_congr rfl hxs, Finset.sum_const,
          Finset.sum_congr rfl fun i hi => hxl i (Finset.mem_compl.1 hi), ← Finset.mul_sum,
          hysum, nsmul_eq_mul, ← hk, mul_left_comm, mul_inv_cancel₀ hk0.ne']
        ring
      · rw [hxl i fun h => hi (hsr h), hyr i hi, mul_zero]
    obtain ⟨p, hp⟩ := hrange
    have hle : ∀ l, T.coord p l ≤ (1 - a) * k⁻¹ := fun l => by
      by_cases hl : l ∈ s
      · rw [hp, hxs l hl]
      · rw [hp, hxl l hl, ← div_eq_mul_inv, le_div_iff₀ hk0]
        have := (le_abs_self _).trans (norm_le_pi_norm (y u) l)
        nlinarith [ht.2, mul_le_mul_of_nonneg_left this (mul_pos ha0 hk0).le]
    have hsub : s ⊆ T.peaks p := fun i hi => mem_peaks.2 fun l => by
      rw [hp, hxs i hi, ← hp]
      exact hle l
    refine ⟨p, hp, hsub, fun h => ?_, fun h => hsub.antisymm' fun l hl => ?_⟩
    · have hlt : ‖y u‖ < (1 - a) * k⁻¹ / a := by
        have hpos : 0 < (1 - a) * k⁻¹ := by
          rw [← hxs i₀ hi₀, ← hp]
          exact coord_pos (hsub hi₀)
        refine (pi_norm_lt_iff (div_pos hpos ha0)).2 fun l => ?_
        rw [Real.norm_of_nonneg (hy0 l), lt_div_iff₀' ha0]
        by_cases hl : l ∈ s
        · rwa [hys l hl, mul_zero]
        · rw [← hxl l hl, ← hp]
          refine (hle l).lt_of_ne fun he => hl (h ▸ (mem_peaks_iff (hsub hi₀)).2 ?_)
          rw [he, hp, hxs i₀ hi₀]
      rw [lt_div_iff₀' ha0, ← div_eq_mul_inv, lt_div_iff₀ hk0] at hlt
      linarith
    · by_contra hls
      have he := (mem_peaks_iff (hsub hi₀)).1 hl
      rw [hp, hxl l hls, hxs i₀ hi₀, eq_mul_inv_iff_mul_eq₀ hk0.ne'] at he
      have := (le_abs_self _).trans (norm_le_pi_norm (y u) l)
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos ha0 hk0).le]
  have hcentre : ∃ p, T.coord p = c ∧ T.peaks p = s := by
    have hnonneg : ∀ i, 0 ≤ c i := fun i => by
      by_cases hi : i ∈ s
      · exact hcs i hi ▸ (inv_pos.2 hk0).le
      · exact (hc0 i hi).ge
    obtain ⟨p, hp⟩ := mem_range_coord.2 ⟨⟨hnonneg, hcsum⟩, s, hs, hc0⟩
    refine ⟨p, hp, Finset.ext fun i => ?_⟩
    rw [mem_peaks, hp]
    constructor
    · intro hi
      by_contra his
      exact (hc0 i his ▸ hcs i₀ hi₀ ▸ hi i₀).not_gt (inv_pos.2 hk0)
    · intro hi l
      rw [hcs i hi]
      by_cases hl : l ∈ s
      · exact (hcs l hl).le
      · exact hc0 l hl ▸ (inv_pos.2 hk0).le
  have hcover : ∀ p, s ⊆ T.peaks p →
      T.coord p = c ∨ ∃ u, ∃ t ∈ Ioc (0 : ℝ) 1, T.coord p = c + t • w u := by
    intro p hp
    set a := T.coord p i₀
    have ha0 : 0 < a := coord_pos (hp hi₀)
    have ha : ∀ i ∈ s, T.coord p i = a := fun i hi => (mem_peaks_iff (hp hi₀)).1 (hp hi)
    have hl : ∀ l, T.coord p l ≤ a := mem_peaks.1 (hp hi₀)
    have h0 : ∀ i, 0 ≤ T.coord p i := T.coord_nonneg p
    have hsum := T.sum_coord p
    rw [← Finset.sum_add_sum_compl s, Finset.sum_congr rfl ha, Finset.sum_const, nsmul_eq_mul,
      ← hk] at hsum
    have hb : ∑ i ∈ sᶜ, T.coord p i = 1 - k * a := by linarith
    rcases (Finset.sum_nonneg fun i _ => h0 i : 0 ≤ ∑ i ∈ sᶜ, T.coord p i).eq_or_lt with hz | hz
    · refine Or.inl (funext fun i => ?_)
      by_cases hi : i ∈ s
      · rw [ha i hi, hcs i hi]
        exact eq_inv_of_mul_eq_one_left (by linarith)
      · rw [hc0 i hi, (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 hz.symm i
          (Finset.mem_compl.2 hi)]
    · rw [hb] at hz
      set b := 1 - k * a with hbdef
      let z : Fin T.numVertices → ℝ := fun i => if i ∈ s then 0 else T.coord p i / b
      have hzs : ∀ i ∈ s, z i = 0 := fun i hi => if_pos hi
      have hzl : ∀ i ∉ s, z i = T.coord p i / b := fun i hi => if_neg hi
      have hz0 : ∀ i, 0 ≤ z i := fun i => by
        by_cases hi : i ∈ s
        · exact (hzs i hi).ge
        · exact hzl i hi ▸ div_nonneg (h0 i) hz.le
      have hzmem : z ∈ ⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link s).faces,
          closedFace t := by
        refine mem_link_iff.2 ⟨⟨hz0, ?_⟩, hzs, ?_⟩
        · rw [← Finset.sum_add_sum_compl s, Finset.sum_eq_zero hzs, zero_add,
            Finset.sum_congr rfl fun i hi => hzl i (Finset.mem_compl.1 hi), ← Finset.sum_div, hb,
            div_self hz.ne']
        · obtain ⟨t, ht, hpt⟩ := T.exists_face_support p
          have hst : s ⊆ t := fun i hi => hpt i ((ha i hi).trans_ne ha0.ne')
          refine ⟨t, ht, hst, fun i hi => ?_⟩
          rw [hzl i fun h => hi (hst h), by_contra fun h => hi (hpt i h), zero_div]
      have hyz : y (h.symm ⟨z, hzmem⟩) = z := congrArg Subtype.val (h.apply_symm_apply _)
      have hnorm : ‖z‖ ≤ a / b := (pi_norm_le_iff_of_nonneg (div_nonneg ha0.le hz.le)).2 fun i => by
        rw [Real.norm_of_nonneg (hz0 i)]
        by_cases hi : i ∈ s
        · exact hzs i hi ▸ div_nonneg ha0.le hz.le
        · exact hzl i hi ▸ div_le_div_of_nonneg_right (hl i) hz.le
      refine Or.inr ⟨h.symm ⟨z, hzmem⟩, b * (1 + k * ‖z‖), ⟨by positivity, ?_⟩, ?_⟩
      · have : b * ‖z‖ ≤ a := by rwa [le_div_iff₀' hz] at hnorm
        nlinarith
      · have hm' : (1 + k * ‖z‖) ≠ 0 := hyz ▸ (hm _).ne'
        have : b * (1 + k * ‖z‖) * (1 + k * ‖z‖)⁻¹ = b := by field_simp
        simp only [w, hyz, smul_smul, this]
        refine funext fun i => ?_
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hi : i ∈ s
        · rw [ha i hi, hcs i hi, hzs i hi, hbdef]
          field_simp
          ring
        · rw [hc0 i hi, hzl i hi]
          field_simp
          ring
  have hinj : Function.Injective T.coord := isEmbedding_coord.injective
  obtain ⟨e, he⟩ := exists_homeomorph_cone (E := E) c (w := w) (S := T.coord '' T.dualCell s)
    (S' := T.coord '' {x | T.peaks x = s})
    (((continuous_const.add (continuous_const.mul hycont.norm)).inv₀ fun u => (hm u).ne').smul
      (hycont.sub continuous_const)) (fun u hu => by
        have h1 := congrFun hu i₀
        rw [hws u i₀ hi₀, Pi.zero_apply, neg_eq_zero] at h1
        exact (mul_pos (inv_pos.2 (hm u)) (inv_pos.2 hk0)).ne' h1)
    (fun u u' t ht t' ht' heq => by
      have h1 := congrFun heq i₀
      simp only [Pi.smul_apply, hws _ i₀ hi₀, smul_eq_mul] at h1
      have h2 : t * (1 + k * ‖y u‖)⁻¹ = t' * (1 + k * ‖y u'‖)⁻¹ :=
        mul_right_cancel₀ (inv_ne_zero hk0.ne') (show
          (t * (1 + k * ‖y u‖)⁻¹) * k⁻¹ = (t' * (1 + k * ‖y u'‖)⁻¹) * k⁻¹ by linarith)
      have h3 : y u = y u' := by
        simp only [w, smul_smul, h2] at heq
        exact sub_left_injective (smul_right_injective _
          (mul_pos ht'.1 (inv_pos.2 (hm u'))).ne' heq)
      refine ⟨?_, h.injective (Subtype.ext h3)⟩
      rw [h3] at h2
      exact mul_right_cancel₀ (inv_ne_zero (hm u').ne') h2)
    (fun x => ⟨fun ⟨p, hp, hx⟩ => hx ▸ hcover p hp, fun hx => by
      obtain rfl | ⟨u, t, ht, rfl⟩ := hx
      · exact hcentre.imp fun p hp => ⟨hp.2.ge, hp.1⟩
      · exact (key u t ht).imp fun p hp => ⟨hp.2.1, hp.1⟩⟩)
    (fun x => ⟨fun ⟨p, hp, hx⟩ => by
      subst hx
      refine (hcover p (Eq.ge hp)).imp_right fun ⟨u, t, ht, h⟩ => ⟨u, t, ⟨ht.1, ?_⟩, h⟩
      obtain ⟨q, hq, -, hqt⟩ := key u t ht
      exact hqt.1 (hinj (h.trans hq.symm) ▸ hp), fun hx => by
      obtain rfl | ⟨u, t, ht, rfl⟩ := hx
      · exact hcentre.imp fun p hp => ⟨hp.2, hp.1⟩
      · exact (key u t ⟨ht.1, ht.2.le⟩).imp fun p hp => ⟨hp.2.2.2 ht.2, hp.1⟩⟩)
  refine ⟨e.trans (isEmbedding_coord.homeomorphImage _).symm, fun z => ?_⟩
  have h : T.coord ((isEmbedding_coord.homeomorphImage (T.dualCell s)).symm (e z)) = e z :=
    congrArg Subtype.val ((isEmbedding_coord.homeomorphImage (T.dualCell s)).apply_symm_apply (e z))
  rw [← he, ← h, hinj.mem_set_image]
  rfl

/-- The barycentric coordinates along an edge. -/
theorem coord_edgePath (h : {i, j} ∈ T.complex.faces) (t : unitInterval)
    (l : Fin T.numVertices) : T.coord (T.edgePath h t) l =
      (1 - t) * (if l = i then 1 else 0) + t * (if l = j then 1 else 0) := by
  have h1 : (T.toHomeomorph.symm (T.edgePath h t) : Fin T.numVertices → ℝ) =
      (1 - (t : ℝ)) • (T.complex.vertex i : Fin T.numVertices → ℝ) +
      (t : ℝ) • (T.complex.vertex j : Fin T.numVertices → ℝ) :=
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  rw [coord, h1, AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
  simp [Pi.single_apply]

/-- **Edges cross the skeleton once.**  The path along an edge runs in the ball of its start, meets
the skeleton in the middle, in the face dual to the edge, and then runs in the ball of its end. -/
theorem peaks_edgePath (hij : i ≠ j) (h : {i, j} ∈ T.complex.faces) (t : unitInterval) :
    ((t : ℝ) < 1 / 2 → T.peaks (T.edgePath h t) = {i}) ∧
      ((t : ℝ) = 1 / 2 → T.peaks (T.edgePath h t) = {i, j}) ∧
      ((1 / 2 : ℝ) < t → T.peaks (T.edgePath h t) = {j}) := by
  have hi : T.coord (T.edgePath h t) i = 1 - t := by simp [coord_edgePath, hij]
  have hj : T.coord (T.edgePath h t) j = t := by simp [coord_edgePath, hij.symm]
  have hl : ∀ l, l ≠ i → l ≠ j → l ∉ T.peaks (T.edgePath h t) := fun l hi hj hl =>
    (coord_pos hl).ne' (by simp [coord_edgePath, hi, hj])
  have hi' : i ∈ T.peaks (T.edgePath h t) ↔ (t : ℝ) ≤ 1 / 2 := by
    refine ⟨fun h' => ?_, fun ht => ?_⟩
    · have := mem_peaks.1 h' j
      rw [hi, hj] at this
      linarith
    · obtain ⟨l, hl'⟩ := T.nonempty_peaks (T.edgePath h t)
      obtain rfl | hli := eq_or_ne l i
      · exact hl'
      obtain rfl | hlj := eq_or_ne l j
      · have := mem_peaks.1 hl' i
        rw [hi, hj] at this
        exact (mem_peaks_iff hl').2 (by rw [hi, hj]; linarith)
      · exact absurd hl' (hl l hli hlj)
  have hj' : j ∈ T.peaks (T.edgePath h t) ↔ 1 / 2 ≤ (t : ℝ) := by
    refine ⟨fun h' => ?_, fun ht => ?_⟩
    · have := mem_peaks.1 h' i
      rw [hi, hj] at this
      linarith
    · obtain ⟨l, hl'⟩ := T.nonempty_peaks (T.edgePath h t)
      obtain rfl | hlj := eq_or_ne l j
      · exact hl'
      obtain rfl | hli := eq_or_ne l i
      · have := mem_peaks.1 hl' j
        rw [hi, hj] at this
        exact (mem_peaks_iff hl').2 (by rw [hi, hj]; linarith)
      · exact absurd hl' (hl l hli hlj)
  have key : ∀ s : Finset (Fin T.numVertices), (∀ l ∈ s, l = i ∨ l = j) →
      (i ∈ s ↔ (t : ℝ) ≤ 1 / 2) → (j ∈ s ↔ 1 / 2 ≤ (t : ℝ)) → T.peaks (T.edgePath h t) = s := by
    intro s hs h1 h2
    ext l
    obtain rfl | hli := eq_or_ne l i
    · rw [hi', h1]
    obtain rfl | hlj := eq_or_ne l j
    · rw [hj', h2]
    · exact iff_of_false (hl l hli hlj) fun h => (hs l h).elim hli hlj
  refine ⟨fun ht => key _ ?_ ?_ ?_, fun ht => key _ ?_ ?_ ?_, fun ht => key _ ?_ ?_ ?_⟩ <;>
    simp [hij, hij.symm] <;> linarith

section Manifold

variable [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Dual cells of a closed 3-manifold are balls.**  The cell dual to a simplex with `4 - n`
vertices is a closed ball of dimension `n`, the open ball consisting of the points with no other
greatest coordinate. -/
theorem exists_homeomorph_dualCell (hs : s ∈ T.faces) {n : ℕ} (hn : s.card + n = 4) :
    ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ T.dualCell s,
      ∀ z, T.peaks (e z) = s ↔ ‖(z : EuclideanSpace ℝ (Fin n))‖ < 1 := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hb : Canon.manifoldBoundary 3 M = ∅ :=
    Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨-, h4, hcircle, hpoints⟩ := Export.isSingularManifold_complex_of_manifold T hM hb
  have hpos := Finset.card_pos.2 (T.nonempty_of_mem s hs)
  suffices h : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      ⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link s).faces, closedFace t) from
    exists_homeomorph_dualCell_of_link hs h.some
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · have h1 : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun u => zero_ne_one ((by simp [Subsingleton.elim u.1 0] : (0 : ℝ) = ‖u.1‖).trans
        (mem_sphere_zero_iff_norm.1 u.2))⟩
    have h2 : IsEmpty ↥(⋃ t ∈ (T.complex.toPreAbstractSimplicialComplex.link s).faces,
        closedFace t) := by
      refine ⟨fun y => ?_⟩
      obtain ⟨t, ⟨ht, hts, hf⟩, -⟩ := mem_iUnion₂.1 y.2
      have := h4 _ hf
      rw [Finset.card_union_of_disjoint hts] at this
      have := Finset.card_pos.2 ht
      omega
    exact ⟨Homeomorph.empty⟩
  · exact (hpoints s hs (by omega)).nonempty_homeomorph
  · exact (hcircle s hs (by omega)).nonempty_homeomorph
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
    exact (Export.nonempty_linkHomeomorphSphere T hM hb v).map Homeomorph.symm

/-- The open cells of the dual skeleton and the open balls off it are balls. -/
theorem nonempty_homeomorph_ball (hs : s ∈ T.faces) {n : ℕ} (hn : s.card + n = 4) :
    Nonempty ({x | T.peaks x = s} ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨e, he⟩ := exists_homeomorph_dualCell hs hn
  let f : ball (0 : EuclideanSpace ℝ (Fin n)) 1 → M := fun z => e ⟨z, ball_subset_closedBall z.2⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (e.isEmbedding.comp (IsEmbedding.inclusion ball_subset_closedBall))
  have hr : range f = {x | T.peaks x = s} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (he _).2 (mem_ball_zero_iff.1 z.2)
    · intro hx
      have h : T.peaks (e (e.symm ⟨x, hx.ge⟩)) = s := by
        rw [e.apply_symm_apply]
        exact hx
      exact ⟨⟨e.symm ⟨x, hx.ge⟩, mem_ball_zero_iff.2 ((he _).1 h)⟩,
        congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

variable (T) in
/-- **The dual skeleton is a skeleton.**  Let `T` be a triangulation of a closed 3-manifold.  The
set `P` of the points whose greatest barycentric coordinate is attained at least twice is compact.
The rest of the manifold is the disjoint union of open balls, one round every vertex `v`: the points
whose greatest coordinate is that at `v` alone.  And `P` is the union of closed discs, one for every
edge, whose open discs are disjoint. -/
theorem isSkeleton_dualSkeleton : IsCompact T.dualSkeleton ∧
    T.dualSkeletonᶜ = ⋃ v, {x | T.peaks x = {v}} ∧
    (∀ v, IsOpen {x | T.peaks x = {v}} ∧ T.vertex v ∈ {x | T.peaks x = {v}} ∧
      Nonempty ({x | T.peaks x = {v}} ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    T.dualSkeleton = ⋃ s ∈ {s ∈ T.faces | s.card = 2}, T.dualCell s ∧
    ∀ s ∈ T.faces, s.card = 2 → ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ T.dualCell s,
      ∀ z, T.peaks (e z) = s ↔ ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  have hfaces : T.dualSkeleton = ⋃ s ∈ {s ∈ T.faces | s.card = 2}, T.dualCell s := by
    ext x
    rw [mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hx)
      exact ⟨s, ⟨T.down_closed _ (peaks_mem x) s hs (Finset.card_pos.1 (by omega)), hc⟩, hs⟩
    · rintro ⟨s, ⟨-, hc⟩, hs⟩
      exact (hc.symm.trans_le (Finset.card_le_card hs) : 2 ≤ _)
  refine ⟨?_, ?_, fun v => ⟨?_, ?_, nonempty_homeomorph_ball (T.singleton_mem v) (by simp)⟩, hfaces,
    fun s hs hc => exists_homeomorph_dualCell hs (by omega)⟩
  · rw [hfaces]
    refine (toFinite _).isCompact_biUnion fun s hs => ?_
    obtain ⟨e, -⟩ := exists_homeomorph_dualCell (n := 2) hs.1 (by rw [hs.2])
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact isCompact_iff_compactSpace.2 e.compactSpace
  · ext x
    rw [mem_iUnion]
    change ¬ 1 < _ ↔ _
    have h := Finset.card_pos.2 (T.nonempty_peaks x)
    rw [show ¬ 1 < (T.peaks x).card ↔ (T.peaks x).card = 1 by omega, Finset.card_eq_one]
    rfl
  · have h : {x | T.peaks x = {v}} = ⋂ l ∈ {l | l ≠ v}, {x | T.coord x l < T.coord x v} := by
      ext x
      simp only [mem_iInter]
      change T.peaks x = {v} ↔ _
      constructor
      · intro hx l hl
        have hv : v ∈ T.peaks x := hx ▸ Finset.mem_singleton_self v
        exact (mem_peaks.1 hv l).lt_of_ne fun h =>
          hl (Finset.mem_singleton.1 (hx ▸ (mem_peaks_iff hv).2 h))
      · intro hx
        have hv : v ∈ T.peaks x := mem_peaks.2 fun l => by
          obtain rfl | hl := eq_or_ne l v
          · exact le_rfl
          · exact (hx l hl).le
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun l hl => ?_⟩
        by_contra hne
        exact (hx l hne).ne ((mem_peaks_iff hv).1 hl)
    rw [h]
    exact (toFinite _).isOpen_biInter fun l _ =>
      isOpen_lt (T.continuous_coord l) (T.continuous_coord v)
  · have h : ∀ l, T.coord (T.vertex v) l = if l = v then 1 else 0 := fun l => by
      rw [coord, vertex, Homeomorph.symm_apply_apply, AbstractSimplicialComplex.coe_vertex]
      exact Pi.single_apply v 1 l
    have hv : v ∈ T.peaks (T.vertex v) := mem_peaks.2 fun l => by
      rw [h, h, if_pos rfl]
      split_ifs <;> norm_num
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun l hl => ?_⟩
    by_contra hne
    have := (mem_peaks_iff hv).1 hl
    rw [h, h, if_pos rfl, if_neg hne] at this
    exact zero_ne_one this

end Manifold

end TriangulationB
