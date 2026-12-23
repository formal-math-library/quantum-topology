/-
Path distances of atlases of charts onto pieces of closed half-spaces of hyperbolic space.
-/
import Canon.Lemmas.GeodesicBoundary.Planes
import Canon.Lemmas.GeodesicBoundary.Proper
import Canon.Lemmas.Hyperbolic.Detour
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.PartialHomeomorph.Basic
import Mathlib.Topology.UnitInterval

/-!
# Path distances of half-space atlases

Let `A` be an atlas of a Hausdorff space `M` by charts onto relatively open subsets of closed
half-spaces of hyperbolic space `H³` whose changes of charts are locally isometries of `H³`.  The
distance given by the lengths of paths is the greatest function of two points that satisfies the
triangle inequality and is, near each point, at most the hyperbolic distance in the charts.  This
file works with this property, which does not refer to paths.

## Main definitions

* `ComparisonTheorems.GeodesicBoundary.IsHalfSpaceAtlas A`: the atlases in question.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance A d`: `d` is the path distance of the atlas.

## Main results

* `ComparisonTheorems.GeodesicBoundary.le_eVariationOn`: a function that satisfies the triangle
  inequality and is locally at most the distance in the charts is at most the length of every path.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.setOf_lt_eq`: small balls of the path distance are
  mapped isometrically by the charts onto balls of `H³` cut with half-spaces.
-/

open Set Filter Topology unitInterval Hyperbolic
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary

variable {M : Type*} [TopologicalSpace M]

/-- The set `A` of charts is an atlas of `M` by homeomorphisms from open subsets of `M` onto
relatively open subsets of closed half-spaces of hyperbolic space, and any two of its charts differ
near each common point by an isometry of hyperbolic space. -/
structure IsHalfSpaceAtlas (A : Set (PartialHomeomorph M UpperHalfSpace)) : Prop where
  /-- The domains of the charts are open. -/
  isOpen_source : ∀ φ ∈ A, IsOpen φ.source
  /-- The image of each chart is a relatively open subset of a closed half-space. -/
  exists_target_eq : ∀ φ ∈ A, ∃ (k : UpperHalfSpace ≃ᵢ UpperHalfSpace) (V : Set UpperHalfSpace),
    IsOpen V ∧ φ.target = V ∩ k '' side
  /-- The domains of the charts cover the space. -/
  exists_mem_source : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source
  /-- Two charts differ near each common point by an isometry. -/
  transition : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)

/-- The function `e` of two points is, near each point, at most the hyperbolic distance of their
images under the charts of `A`. -/
def IsLocallyLE (A : Set (PartialHomeomorph M UpperHalfSpace)) (e : M → M → ℝ≥0∞) : Prop :=
  ∀ φ ∈ A, ∀ x ∈ φ.source, ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, e y z ≤ edist (φ y) (φ z)

/-- The function `d` of two points is the path distance of the atlas `A`: the greatest function
that satisfies the triangle inequality and is, near each point, at most the hyperbolic distance in
the charts. -/
structure IsPathDistance (A : Set (PartialHomeomorph M UpperHalfSpace)) (d : M → M → ℝ≥0∞) :
    Prop where
  /-- The triangle inequality. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  /-- Near each point `d` is at most the distance in the charts. -/
  isLocallyLE : IsLocallyLE A d
  /-- It is the greatest function with these properties. -/
  greatest : ∀ e : M → M → ℝ≥0∞, (∀ x y z, e x z ≤ e x y + e y z) → IsLocallyLE A e →
    ∀ x y, e x y ≤ d x y

/-! ### Half-spaces -/

/-- A closed half-space is closed. -/
theorem isClosed_image_side (k : UpperHalfSpace ≃ᵢ UpperHalfSpace) : IsClosed (k '' side) :=
  k.toHomeomorph.isClosedMap _ isClosed_side

/-- The half-space `0 ≤ Re z` contains the geodesic segment of two of its points. -/
theorem mem_side_of_dist_add_eq {p q x : UpperHalfSpace} (hp : p ∈ side) (hq : q ∈ side)
    (h : dist p x + dist x q = dist p q) : x ∈ side := by
  set r := UpperHalfSpace.similarity (LinearIsometryEquiv.neg ℝ (E := ℂ)) 1 one_pos 0 with hr
  have hz : ∀ y : UpperHalfSpace, (r y).z.re = -y.z.re := fun y => by
    rw [hr, UpperHalfSpace.similarity_apply_z]
    simp
  have := UpperHalfSpace.re_le_of_dist_add_eq (c := 0) (p := r p) (q := r q) (x := r x)
    (by rw [hz]; exact neg_nonpos.2 hp) (by rw [hz]; exact neg_nonpos.2 hq)
    (by rw [r.dist_eq, r.dist_eq, r.dist_eq, h])
  rw [hz] at this
  exact neg_nonpos.1 this

/-- A closed half-space contains the geodesic segment of two of its points. -/
theorem mem_image_side_of_dist_add_eq {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {p q x : UpperHalfSpace} (hp : p ∈ k '' side) (hq : q ∈ k '' side)
    (h : dist p x + dist x q = dist p q) : x ∈ k '' side := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  refine ⟨k.symm x, mem_side_of_dist_add_eq ha hb ?_, k.apply_symm_apply x⟩
  rw [← k.dist_eq a, ← k.dist_eq _ b, ← k.dist_eq a b, k.apply_symm_apply, h]

/-! ### Lengths of paths -/

/-- Let `e` satisfy the triangle inequality, and let it be, near each parameter of the path `c`, at
most the distance of the values of `f`.  Then its value at the end points of `c` is at most the
total variation of `f`. -/
theorem le_eVariationOn {X N : Type*} [PseudoEMetricSpace X] {e : N → N → ℝ≥0∞}
    (htri : ∀ x y z, e x z ≤ e x y + e y z) {c : I → N} {f : I → X}
    (h : ∀ t : I, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ s' ∈ U, e (c s) (c s') ≤ edist (f s) (f s')) :
    e (c 0) (c 1) ≤ eVariationOn f univ := by
  choose U hU hle using h
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : I => interior (U i)) (fun _ => isOpen_interior)
      (fun i _ => mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 (hU i)⟩)
  have key : ∀ m : ℕ, e (c 0) (c (t m)) ≤ eVariationOn f (Icc 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i, hi⟩ := hsub 0
      have h0 : t 0 ∈ U i := interior_subset (hi (left_mem_Icc.2 (hmono (Nat.zero_le 1))))
      rw [ht0] at h0
      have := hle i 0 h0 0 h0
      rw [edist_self] at this
      rw [ht0]
      exact this.trans bot_le
    | succ m ih =>
      obtain ⟨i, hi⟩ := hsub m
      have hm := hmono (Nat.le_succ m)
      have hpiece : e (c (t m)) (c (t (m + 1))) ≤ eVariationOn f (Icc (t m) (t (m + 1))) :=
        (hle i _ (interior_subset (hi (left_mem_Icc.2 hm))) _
          (interior_subset (hi (right_mem_Icc.2 hm)))).trans
          (eVariationOn.edist_le f (left_mem_Icc.2 hm) (right_mem_Icc.2 hm))
      have hf := eVariationOn.Icc_add_Icc f (s := univ) (unitInterval.nonneg' (t := t m))
        hm (mem_univ _)
      simp only [univ_inter] at hf
      rw [← hf]
      exact (htri _ _ _).trans (add_le_add ih hpiece)
  have huniv : Icc (0 : I) (t n) = univ := by
    rw [hn n le_rfl]
    exact eq_univ_of_forall fun s => ⟨unitInterval.nonneg' (t := s), unitInterval.le_one' (t := s)⟩
  rw [← huniv, ← hn n le_rfl]
  exact key n

variable {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- Two points of the domain of a chart whose image contains the geodesic segment between their
images are joined by a path in the domain of the chart, the image of which has at most the length of
the segment. -/
theorem exists_path_of_segment {φ : PartialHomeomorph M UpperHalfSpace} {y z : M}
    (hy : y ∈ φ.source) (hz : z ∈ φ.source)
    (hseg : ∀ w, dist (φ y) w + dist w (φ z) = dist (φ y) (φ z) → w ∈ φ.target) :
    ∃ c : Path y z, (∀ t, c t ∈ φ.source) ∧
      eVariationOn (fun t => φ (c t)) univ ≤ edist (φ y) (φ z) := by
  obtain ⟨γ, hγ, h0, h1⟩ := UpperHalfSpace.exists_isometry_geodesic (φ y) (φ z)
  set L := dist (φ y) (φ z)
  have hL0 : 0 ≤ L := dist_nonneg
  let p : Path (γ 0) (γ L) := Path.segmentOfLine hγ.continuous 0 L
  have hp : ∀ t : I, p t ∈ φ.target := fun t => by
    have ht0 : 0 ≤ 0 + (t : ℝ) * (L - 0) := by
      rw [zero_add, sub_zero]
      exact mul_nonneg t.2.1 hL0
    have ht1 : 0 + (t : ℝ) * (L - 0) ≤ L := by
      rw [zero_add, sub_zero]
      exact mul_le_of_le_one_left hL0 t.2.2
    refine hseg _ ?_
    change dist _ (γ (0 + (t : ℝ) * (L - 0))) + dist (γ (0 + (t : ℝ) * (L - 0))) _ = L
    rw [← h0, ← h1, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg ht0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht1)]
    exact add_sub_cancel _ _
  refine ⟨{ toFun := fun t => φ.symm (p t)
            continuous_toFun := φ.continuousOn_symm.comp_continuous p.continuous hp
            source' := by rw [p.source, h0, φ.left_inv hy]
            target' := by rw [p.target, h1, φ.left_inv hz] }, fun t => φ.map_target (hp t), ?_⟩
  have e : (fun t => φ (φ.symm (p t))) = p := funext fun t => φ.right_inv (hp t)
  change eVariationOn (fun t => φ (φ.symm (p t))) univ ≤ _
  rw [e, ← h0, ← h1]
  exact Path.eVariationOn_segmentOfLine_le hγ 0 L

/-- Let `e` satisfy the triangle inequality and be locally at most the distance in the charts.  Its
value at the end points of a path in the domain of a chart is at most the length of the image of the
path. -/
theorem IsLocallyLE.le_eVariationOn {e : M → M → ℝ≥0∞} (h : IsLocallyLE A e)
    (htri : ∀ x y z, e x z ≤ e x y + e y z) {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A)
    {y z : M} (c : Path y z) (hc : ∀ t, c t ∈ φ.source) :
    e y z ≤ eVariationOn (fun t => φ (c t)) univ := by
  have key := ComparisonTheorems.GeodesicBoundary.le_eVariationOn htri (c := c)
    (f := fun t => φ (c t)) fun t => by
      obtain ⟨W, hW, hle⟩ := h φ hφ (c t) (hc t)
      exact ⟨_, c.continuous.continuousAt.preimage_mem_nhds hW, fun s hs s' hs' => hle _ hs _ hs'⟩
  rwa [c.source, c.target] at key

/-- Let `e` satisfy the triangle inequality and be locally at most the distance in the charts.  Two
points of the domain of a chart whose image contains the geodesic segment between their images are
at `e`-distance at most the hyperbolic distance of their images. -/
theorem IsLocallyLE.le_edist {e : M → M → ℝ≥0∞} (h : IsLocallyLE A e)
    (htri : ∀ x y z, e x z ≤ e x y + e y z) {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A)
    {y z : M} (hy : y ∈ φ.source) (hz : z ∈ φ.source)
    (hseg : ∀ w, dist (φ y) w + dist w (φ z) = dist (φ y) (φ z) → w ∈ φ.target) :
    e y z ≤ edist (φ y) (φ z) := by
  obtain ⟨c, hc, hle⟩ := exists_path_of_segment hy hz hseg
  exact (h.le_eVariationOn htri hφ c hc).trans hle

/-- Let the image of a chart into a half-space contain the part in this half-space of the closed
ball of radius `3 r` about `p`.  Then it contains the geodesic segment of any two of its points in
the ball of radius `r` about `p`. -/
theorem mem_target_of_dist_add_eq {φ : PartialHomeomorph M UpperHalfSpace}
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hk : φ.target ⊆ k '' side) {p : UpperHalfSpace} {r : ℝ}
    (hr : Metric.closedBall p (3 * r) ∩ k '' side ⊆ φ.target) {a b w : UpperHalfSpace}
    (ha : a ∈ φ.target) (har : a ∈ Metric.ball p r) (hb : b ∈ φ.target)
    (hbr : b ∈ Metric.ball p r) (hw : dist a w + dist w b = dist a b) : w ∈ φ.target := by
  rw [Metric.mem_ball] at har hbr
  refine hr ⟨?_, mem_image_side_of_dist_add_eq (hk ha) (hk hb) hw⟩
  rw [Metric.mem_closedBall]
  have h1 := dist_triangle_left w p a
  have h2 := dist_triangle_right a b p
  have h3 := dist_nonneg (x := w) (y := b)
  linarith

/-- The image of a chart contains, with a point `p`, the part of a small closed ball about `p` in
the closed half-space of the chart. -/
theorem IsHalfSpaceAtlas.exists_closedBall_subset (hA : IsHalfSpaceAtlas A)
    {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A) {p : UpperHalfSpace}
    (hp : p ∈ φ.target) : ∃ k : UpperHalfSpace ≃ᵢ UpperHalfSpace, φ.target ⊆ k '' side ∧
      ∃ r > 0, Metric.closedBall p (3 * r) ∩ k '' side ⊆ φ.target := by
  obtain ⟨k, V, hV, htar⟩ := hA.exists_target_eq φ hφ
  rw [htar] at hp ⊢
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV p hp.1
  refine ⟨k, inter_subset_right, ε / 6, by positivity, inter_subset_inter_left _ ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hball

/-- **Every atlas has a path distance.** -/
theorem IsHalfSpaceAtlas.exists_isPathDistance (hA : IsHalfSpaceAtlas A) :
    ∃ d : M → M → ℝ≥0∞, IsPathDistance A d := by
  let S : Set (M → M → ℝ≥0∞) := {e | (∀ x y z, e x z ≤ e x y + e y z) ∧ IsLocallyLE A e}
  refine ⟨fun x y => ⨆ e ∈ S, e x y, fun x y z => iSup₂_le fun e he => ?_, fun φ hφ x hx => ?_,
    fun e htri hloc x y => le_iSup₂ (f := fun e (_ : e ∈ S) => e x y) e ⟨htri, hloc⟩⟩
  · exact (he.1 x y z).trans (add_le_add (le_iSup₂ (f := fun e (_ : e ∈ S) => e x y) e he)
      (le_iSup₂ (f := fun e (_ : e ∈ S) => e y z) e he))
  · obtain ⟨k, hk, r, hr, hrk⟩ := hA.exists_closedBall_subset hφ (φ.map_source hx)
    have hc : ContinuousAt φ x := φ.continuousOn.continuousAt ((hA.isOpen_source φ hφ).mem_nhds hx)
    refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, inter_mem ((hA.isOpen_source φ hφ).mem_nhds hx)
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), fun y hy z hz => iSup₂_le fun e he => ?_⟩
    exact he.2.le_edist he.1 hφ hy.1 hz.1 fun w hw => mem_target_of_dist_add_eq hk hrk
      (φ.map_source hy.1) hy.2 (φ.map_source hz.1) hz.2 hw

namespace IsPathDistance

variable {d : M → M → ℝ≥0∞}

/-- The path distance of a point from itself is zero. -/
theorem self_eq_zero (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A d) (x : M) : d x x = 0 := by
  obtain ⟨φ, hφ, hx⟩ := hA.exists_mem_source x
  obtain ⟨W, hW, hle⟩ := hd.isLocallyLE φ hφ x hx
  have := hle x (mem_of_mem_nhds hW) x (mem_of_mem_nhds hW)
  rw [edist_self] at this
  exact le_antisymm this bot_le

/-- The path distance is symmetric. -/
theorem symm (hd : IsPathDistance A d) (x y : M) : d x y = d y x := by
  have key : ∀ x y, d y x ≤ d x y := hd.greatest (fun x y => d y x)
    (fun x y z => (hd.triangle z y x).trans_eq (add_comm _ _)) fun φ hφ x hx => by
      obtain ⟨W, hW, hle⟩ := hd.isLocallyLE φ hφ x hx
      exact ⟨W, hW, fun y hy z hz => (hle z hz y hy).trans_eq (edist_comm _ _)⟩
  exact le_antisymm (key y x) (key x y)

/-- An atlas has only one path distance. -/
theorem eq {d' : M → M → ℝ≥0∞} (hd : IsPathDistance A d) (hd' : IsPathDistance A d') : d = d' :=
  funext fun x => funext fun y => le_antisymm (hd'.greatest d hd.triangle hd.isLocallyLE x y)
    (hd.greatest d' hd'.triangle hd'.isLocallyLE x y)

/-- In a Hausdorff space let `φ` be a chart into a half-space, and let its image contain the part in
this half-space of the closed ball of radius `r` about `φ x`.  A point `q` whose path distance from
`x` is less than `r` lies in the domain of `φ`, and its path distance from `x` is at least the
hyperbolic distance of the images. -/
theorem mem_source_and_edist_le [T2Space M] (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A d)
    {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A) {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : φ.target ⊆ k '' side) {x : M} (hx : x ∈ φ.source) {r : ℝ}
    (hr : Metric.closedBall (φ x) r ∩ k '' side ⊆ φ.target) {q : M}
    (hq : d x q < ENNReal.ofReal r) : q ∈ φ.source ∧ edist (φ x) (φ q) ≤ d x q := by
  classical
  have hr0 : 0 < r := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hq
    exact not_lt_bot hq
  -- the part of the space over the closed ball is compact, so it is closed
  have hCc : IsCompact (φ.symm '' (Metric.closedBall (φ x) r ∩ k '' side)) :=
    ((isCompact_closedBall _ _).inter_right (isClosed_image_side k)).image_of_continuousOn
      (φ.continuousOn_symm.mono hr)
  have hCsub : φ.symm '' (Metric.closedBall (φ x) r ∩ k '' side) ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hr hz)
  -- the distance from `φ x` in the chart, cut off at `r` and extended by `r`
  let F : M → ℝ := fun p => if p ∈ φ.source then min (dist (φ x) (φ p)) r else r
  have hFout : ∀ p ∉ φ.symm '' (Metric.closedBall (φ x) r ∩ k '' side), F p = r := by
    intro p hp
    by_cases hps : p ∈ φ.source
    · have hlt : r ≤ dist (φ x) (φ p) := by
        by_contra hle
        exact hp ⟨φ p, ⟨Metric.mem_closedBall'.2 (not_le.1 hle).le, hk (φ.map_source hps)⟩,
          φ.left_inv hps⟩
      simp only [F, if_pos hps]
      exact min_eq_right hlt
    · simp only [F, if_neg hps]
  -- near each point it does not increase the distance in a chart
  have hloc : IsLocallyLE A fun p q => edist (F p) (F q) := by
    intro ψ hψ p hp
    by_cases hpC : p ∈ φ.symm '' (Metric.closedBall (φ x) r ∩ k '' side)
    · have hpφ : p ∈ φ.source := hCsub hpC
      obtain ⟨g, hg⟩ := hA.transition φ hφ ψ hψ p ⟨hpφ, hp⟩
      refine ⟨{y | ψ y = g (φ y)} ∩ φ.source,
        inter_mem hg ((hA.isOpen_source φ hφ).mem_nhds hpφ), fun y hy z hz => ?_⟩
      have e1 : ψ y = g (φ y) := hy.1
      have e2 : ψ z = g (φ z) := hz.1
      change edist (F y) (F z) ≤ _
      rw [e1, e2, g.isometry.edist_eq, edist_dist, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [F, if_pos hy.2, if_pos hz.2]
      rw [Real.dist_eq]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), dist_comm (φ x), dist_comm (φ x)]
      exact abs_dist_sub_le _ _ _
    · refine ⟨(φ.symm '' (Metric.closedBall (φ x) r ∩ k '' side))ᶜ,
        hCc.isClosed.isOpen_compl.mem_nhds hpC, fun y hy z hz => ?_⟩
      change edist (F y) (F z) ≤ _
      rw [hFout _ hy, hFout _ hz, edist_self]
      exact bot_le
  -- so it does not increase the path distance
  have hle : edist (F x) (F q) ≤ d x q :=
    hd.greatest (fun p q => edist (F p) (F q)) (fun _ _ _ => edist_triangle _ _ _) hloc x q
  have hFx : F x = 0 := by
    simp only [F, if_pos hx, dist_self]
    exact min_eq_left hr0.le
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    by_cases hp : p ∈ φ.source
    · simp only [F, if_pos hp]
      exact le_min dist_nonneg hr0.le
    · simp only [F, if_neg hp]
      exact hr0.le
  rw [hFx, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hF0 q)] at hle
  have hFq : F q < r := (ENNReal.ofReal_lt_ofReal_iff hr0).1 (lt_of_le_of_lt hle hq)
  have hqs : q ∈ φ.source := by
    by_contra h
    simp only [F, if_neg h] at hFq
    exact lt_irrefl _ hFq
  refine ⟨hqs, ?_⟩
  simp only [F, if_pos hqs] at hFq hle
  have hmin : min (dist (φ x) (φ q)) r = dist (φ x) (φ q) :=
    min_eq_left (le_of_not_ge fun h => by
      rw [min_eq_right h] at hFq
      exact lt_irrefl _ hFq)
  rw [hmin] at hle
  rwa [edist_dist]

/-- In a Hausdorff space let `φ` be a chart into a half-space, and let its image contain the part in
this half-space of the closed ball of radius `3 r` about `φ x`.  Then `φ` preserves the distances of
the points over the ball of radius `r` about `φ x`, for the path distance. -/
theorem eq_edist [T2Space M] (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A d)
    {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A) {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : φ.target ⊆ k '' side) {p : UpperHalfSpace} {r : ℝ}
    (hr : Metric.closedBall p (3 * r) ∩ k '' side ⊆ φ.target) {y z : M} (hy : y ∈ φ.source)
    (hyr : φ y ∈ Metric.ball p r) (hz : z ∈ φ.source) (hzr : φ z ∈ Metric.ball p r) :
    d y z = edist (φ y) (φ z) := by
  have hle : d y z ≤ edist (φ y) (φ z) :=
    hd.isLocallyLE.le_edist hd.triangle hφ hy hz fun w hw => mem_target_of_dist_add_eq hk hr
      (φ.map_source hy) hyr (φ.map_source hz) hzr hw
  rw [Metric.mem_ball] at hyr hzr
  have hyz : dist (φ y) (φ z) < 2 * r := by
    have := dist_triangle_right (φ y) (φ z) p
    linarith
  refine le_antisymm hle (hd.mem_source_and_edist_le hA hφ hk hy (r := 2 * r) ?_ ?_).2
  · refine (inter_subset_inter_left _ (Metric.closedBall_subset_closedBall' ?_)).trans hr
    linarith
  · refine hle.trans_lt ?_
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := φ y) (y := φ z)])).2 hyz

/-- In a Hausdorff space let `φ` be a chart into a half-space, and let its image contain the part in
this half-space of the closed ball of radius `3 r` about `φ x`.  The ball of radius `r` about `x`
for the path distance consists of the points over the ball of radius `r` about `φ x`. -/
theorem lt_ofReal_iff [T2Space M] (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A d)
    {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A) {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : φ.target ⊆ k '' side) {x : M} (hx : x ∈ φ.source) {r : ℝ}
    (hr : Metric.closedBall (φ x) (3 * r) ∩ k '' side ⊆ φ.target) {y : M} :
    d x y < ENNReal.ofReal r ↔ y ∈ φ.source ∧ φ y ∈ Metric.ball (φ x) r := by
  constructor
  · intro h
    have hr0 : 0 < r := by
      by_contra hr0
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hr0)] at h
      exact not_lt_bot h
    obtain ⟨h1, h2⟩ := hd.mem_source_and_edist_le hA hφ hk hx (r := r)
      ((inter_subset_inter_left _ (Metric.closedBall_subset_closedBall (by linarith))).trans hr) h
    refine ⟨h1, ?_⟩
    have h3 := h2.trans_lt h
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr0, dist_comm] at h3
  · rintro ⟨h1, h2⟩
    have hr0 : 0 < r := dist_nonneg.trans_lt h2
    rw [hd.eq_edist hA hφ hk hr hx (Metric.mem_ball_self hr0) h1 h2, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hr0, dist_comm]
    exact h2

/-- The balls of the path distance are neighbourhoods of their centres. -/
theorem setOf_lt_mem_nhds [T2Space M] (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A d) (x : M)
    {ε : ℝ≥0∞} (hε : 0 < ε) : {y | d x y < ε} ∈ 𝓝 x := by
  obtain ⟨φ, hφ, hx⟩ := hA.exists_mem_source x
  obtain ⟨W, hW, hle⟩ := hd.isLocallyLE φ hφ x hx
  have hc : ContinuousAt φ x := φ.continuousOn.continuousAt ((hA.isOpen_source φ hφ).mem_nhds hx)
  filter_upwards [hW, hc.preimage_mem_nhds (Metric.eball_mem_nhds _ hε)] with y hy hy'
  refine (hle x (mem_of_mem_nhds hW) y hy).trans_lt ?_
  rw [edist_comm]
  exact hy'

/-- Every neighbourhood of a point contains a ball of the path distance. -/
theorem exists_setOf_lt_subset [T2Space M] (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A d)
    {x : M} {U : Set M} (hU : U ∈ 𝓝 x) : ∃ ε > 0, {y | d x y < ENNReal.ofReal ε} ⊆ U := by
  obtain ⟨φ, hφ, hx⟩ := hA.exists_mem_source x
  obtain ⟨k, hk, r, hr, hrk⟩ := hA.exists_closedBall_subset hφ (φ.map_source hx)
  have h1 : φ.symm ⁻¹' U ∈ 𝓝[φ.target] (φ x) :=
    (φ.continuousOn_symm _ (φ.map_source hx)).preimage_mem_nhdsWithin' (by
      rw [φ.left_inv hx]
      exact mem_nhdsWithin_of_mem_nhds hU)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min r ε, lt_min hr hε, fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := (hd.lt_ofReal_iff hA hφ hk hx (r := min r ε)
    ((inter_subset_inter_left _ (Metric.closedBall_subset_closedBall
      (by linarith [min_le_left r ε]))).trans hrk)).1 hy
  have := hsub ⟨Metric.ball_subset_ball (min_le_right _ _) hy2, φ.map_source hy1⟩
  rwa [mem_preimage, φ.left_inv hy1] at this

/-- In a connected Hausdorff space the path distance is finite. -/
theorem ne_top [T2Space M] [PreconnectedSpace M] (hA : IsHalfSpaceAtlas A)
    (hd : IsPathDistance A d) (x y : M) : d x y ≠ ⊤ := by
  have hclopen : IsClopen {q | d x q < ⊤} := by
    constructor
    · rw [← isOpen_compl_iff]
      refine isOpen_iff_mem_nhds.2 fun q hq => ?_
      filter_upwards [hd.setOf_lt_mem_nhds hA q ENNReal.zero_lt_top] with q' hq' hq''
      refine hq ((hd.triangle x q' q).trans_lt (ENNReal.add_lt_top.2 ⟨hq'', ?_⟩))
      rw [hd.symm]
      exact hq'
    · refine isOpen_iff_mem_nhds.2 fun q hq => ?_
      filter_upwards [hd.setOf_lt_mem_nhds hA q ENNReal.zero_lt_top] with q' hq'
      exact (hd.triangle x q q').trans_lt (ENNReal.add_lt_top.2 ⟨hq, hq'⟩)
  have huniv := hclopen.eq_univ ⟨x, by
    change d x x < ⊤
    rw [hd.self_eq_zero hA]
    exact ENNReal.zero_lt_top⟩
  exact (huniv.superset (mem_univ y)).ne

/-- A connected Hausdorff space with an atlas of half-space charts is a metric space for the path
distance.  Its topology is the given one. -/
@[implicit_reducible]
noncomputable def metricSpace [T2Space M] [PreconnectedSpace M] (hA : IsHalfSpaceAtlas A)
    (hd : IsPathDistance A d) : MetricSpace M :=
  MetricSpace.ofDistTopology (fun x y => (d x y).toReal)
    (fun x => by rw [hd.self_eq_zero hA, ENNReal.toReal_zero])
    (fun x y => by rw [hd.symm])
    (fun x y z => by
      rw [← ENNReal.toReal_add (hd.ne_top hA x y) (hd.ne_top hA y z)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hd.ne_top hA x y, hd.ne_top hA y z⟩)
        (hd.triangle x y z))
    (fun s => by
      have key : ∀ x y : M, ∀ ε : ℝ, 0 < ε → ((d x y).toReal < ε ↔ d x y < ENNReal.ofReal ε) :=
        fun x y ε hε => (ENNReal.lt_ofReal_iff_toReal_lt (hd.ne_top hA x y)).symm
      refine isOpen_iff_mem_nhds.trans (forall₂_congr fun x _ => ⟨fun h => ?_, ?_⟩)
      · obtain ⟨ε, hε, hsub⟩ := hd.exists_setOf_lt_subset hA h
        exact ⟨ε, hε, fun y hy => hsub ((key x y ε hε).1 hy)⟩
      · rintro ⟨ε, hε, hsub⟩
        filter_upwards [hd.setOf_lt_mem_nhds hA x (ENNReal.ofReal_pos.2 hε)] with y hy
        exact hsub y ((key x y ε hε).2 hy))
    (fun x y h => by
      by_contra hne
      obtain ⟨ε, hε, hsub⟩ := hd.exists_setOf_lt_subset hA (isOpen_ne.mem_nhds hne)
      have h0 : d x y = 0 := ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (hd.ne_top hA x y)
      exact hsub (show d x y < ENNReal.ofReal ε by rw [h0]; exact ENNReal.ofReal_pos.2 hε) rfl)

end IsPathDistance

end ComparisonTheorems.GeodesicBoundary
