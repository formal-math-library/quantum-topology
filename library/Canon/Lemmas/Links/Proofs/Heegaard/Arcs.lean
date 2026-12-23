import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscRegion
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EulerCount
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions

/-!
# The arcs of a system of curves

A frame of a transverse system of circles on a surface directs the circles. So the crossings cut
each circle into directed arcs, with a region on either side, and each crossing has four corners.

## Main definitions

* `Published.Links.Heegaard.dartOf`: the quadrant at a crossing in a direction of a circle and on
  one side of it;
* `Published.Links.Heegaard.next`: the next crossing on a circle;
* `Published.Links.Heegaard.Arc`: the arcs of a family of circles, with their ends and sides.

## Main results

* `Published.Links.Heegaard.reflTransGen_arc`: the arcs of a circle follow one another;
* `Published.Links.Heegaard.eqvGen_region_iff`: the regions joined across the arcs of one family
  are those in one part of the surface off the circles of the other.
-/

noncomputable section

open Set Filter Function
open Canon Canon.Floer.Heegaard CurveSystem CurveFrame Nice
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (F : H.CurveFrame o)

/-- At a crossing the direction of each circle and its sides are the signs in the chart, up to
one sign. -/
theorem exists_crossing_sign (a : Bool) (p : H.crossings) : ∃ x : Fin m × Bool,
    (p : S) ∈ H.circle a x.1 ∧ ∀ t, F.core a x.1 t = p → ∀ σ v,
      F.DartAt a x.1 t σ v (p, quad a (x.2 == σ) (x.2 == v)) := by
  obtain ⟨i, t, ht⟩ := F.exists_core_eq (a := a) ((mem_crossings_iff a).1 p.2).1
  have htT : t ∈ F.times a i := show F.core a i t ∈ H.crossings from ht ▸ p.2
  obtain ⟨s, hs⟩ := F.exists_sign a i htT
  have hp : (⟨F.core a i t, htT⟩ : H.crossings) = p := Subtype.ext ht
  rw [hp] at hs
  refine ⟨(i, s), ht ▸ F.core_mem_circle a i t, fun t' ht' σ v => ?_⟩
  obtain ⟨-, n, rfl⟩ := F.eq_of_core_eq (ht.trans ht'.symm)
  exact (hs σ v).add_int n

/-- The circle of a family through a crossing. -/
def circleOf (a : Bool) (p : H.crossings) : Fin m := (exists_crossing_sign F a p).choose.1

/-- The sign of a circle at a crossing: whether its direction is that of the chart. -/
def signOf (a : Bool) (p : H.crossings) : Bool := (exists_crossing_sign F a p).choose.2

/-- The quadrant at a crossing in the direction `σ` of a circle and on its side `v`. -/
def dartOf (a : Bool) (p : H.crossings) (σ v : Bool) : H.Dart :=
  (p, quad a (signOf F a p == σ) (signOf F a p == v))

theorem mem_circle_circleOf (a : Bool) (p : H.crossings) : (p : S) ∈ H.circle a (circleOf F a p) :=
  (exists_crossing_sign F a p).choose_spec.1

theorem dartAt_dartOf {a : Bool} {p : H.crossings} {i : Fin m} {t : ℝ} (ht : F.core a i t = p)
    (σ v : Bool) : F.DartAt a i t σ v (dartOf F a p σ v) := by
  obtain rfl : i = circleOf F a p := by
    by_contra hne
    exact Set.disjoint_left.1 (F.disjoint a hne) (ht ▸ F.core_mem_circle a i t)
      (mem_circle_circleOf F a p)
  exact (exists_crossing_sign F a p).choose_spec.2 t ht σ v

theorem core_circleOf_eq {a : Bool} {p : H.crossings} {i : Fin m} {t : ℝ}
    (ht : F.core a i t = p) : circleOf F a p = i := by
  by_contra hne
  exact Set.disjoint_left.1 (F.disjoint a hne) (mem_circle_circleOf F a p)
    (ht ▸ F.core_mem_circle a i t)

theorem exists_core_circleOf (a : Bool) (p : H.crossings) :
    ∃ t, F.core a (circleOf F a p) t = p := by
  have h := mem_circle_circleOf F a p
  rwa [← F.range_core a] at h

theorem circleOf_eq_iff {a : Bool} {p : H.crossings} {i : Fin m} :
    circleOf F a p = i ↔ (p : S) ∈ H.circle a i := by
  refine ⟨fun h => h ▸ mem_circle_circleOf F a p, fun h => ?_⟩
  rw [← F.range_core a i] at h
  obtain ⟨t, ht⟩ := h
  exact core_circleOf_eq F ht

theorem flipDart_dartOf (a : Bool) (p : H.crossings) (σ v : Bool) :
    H.flipDart a (dartOf F a p σ v) = dartOf F a p σ (!v) := by
  simp only [dartOf, flipDart, ← quad_not]
  congr 2
  cases signOf F a p <;> cases v <;> rfl

theorem exists_dartOf_eq (a : Bool) (d : H.Dart) : ∃ σ v, dartOf F a d.1 σ v = d := by
  obtain ⟨σ, v, h⟩ := exists_quad_eq a d.2
  refine ⟨signOf F a d.1 == σ, signOf F a d.1 == v, Prod.ext rfl ?_⟩
  rw [← h]
  simp only [dartOf]
  congr 1
  · cases signOf F a d.1 <;> cases σ <;> rfl
  · cases signOf F a d.1 <;> cases v <;> rfl

theorem dartOf_injective {a : Bool} {p p' : H.crossings} {σ v σ' v' : Bool}
    (h : dartOf F a p σ v = dartOf F a p' σ' v') : p = p' ∧ σ = σ' ∧ v = v' := by
  obtain rfl : p = p' := congrArg Prod.fst h
  obtain ⟨h1, h2⟩ := quad_injective _ _ _ _ _ (congrArg Prod.snd h)
  exact ⟨rfl, beq_cancel h1, beq_cancel h2⟩

variable [T2Space S]

/-- The next crossing on the circle of a family through a crossing. -/
def next (a : Bool) (p : H.crossings) : H.crossings := (F.edgeStep a (dartOf F a p true true)).1

theorem edgeStep_dartOf_of_free {a : Bool} {i : Fin m} {σ : Bool} {t t' : ℝ}
    (hlt : 0 < sgn σ * (t' - t)) (hfree : F.FreeBetween a i σ t t') {p p' : H.crossings}
    (ht : F.core a i t = p) (ht' : F.core a i t' = p') (v : Bool) :
    F.edgeStep a (dartOf F a p σ v) = dartOf F a p' (!σ) v :=
  edgeStep_eq ⟨i, t, t', σ, v, hlt, hfree, dartAt_dartOf F ht σ v, dartAt_dartOf F ht' (!σ) v⟩

theorem edgeStep_dartOf_true (a : Bool) (p : H.crossings) (v : Bool) :
    F.edgeStep a (dartOf F a p true v) = dartOf F a (next F a p) false v := by
  obtain ⟨t, ht⟩ := exists_core_circleOf F a p
  obtain ⟨t', ht', hlt, hfree⟩ := F.exists_next
    (show (F.times a (circleOf F a p)).Nonempty from
      ⟨t, show F.core a _ t ∈ H.crossings from ht ▸ p.2⟩) t true
  have h := edgeStep_dartOf_of_free F hlt hfree ht (p' := ⟨_, ht'⟩) rfl
  have hn : next F a p = ⟨_, ht'⟩ := congrArg Prod.fst (h true)
  rw [h v, hn]
  rfl

theorem next_eq_of_free {a : Bool} {i : Fin m} {t t' : ℝ} (hlt : t < t')
    (hfree : ∀ x ∈ Ioo t t', x ∉ F.times a i) {p p' : H.crossings}
    (ht : F.core a i t = p) (ht' : F.core a i t' = p') : next F a p = p' :=
  congrArg Prod.fst (edgeStep_dartOf_of_free F (σ := true) (by simpa using hlt)
    (fun x h1 h2 => hfree x ⟨by simpa using h1, by simpa using h2⟩) ht ht' true)

theorem bijective_next (a : Bool) : Bijective (next F a) := by
  constructor
  · intro p p' h
    have h1 := edgeStep_dartOf_true F a p true
    rw [h, ← edgeStep_dartOf_true F a p' true] at h1
    exact (dartOf_injective F ((F.involutive_edgeStep a).injective h1)).1
  · intro p
    obtain ⟨t, ht⟩ := exists_core_circleOf F a p
    have htT : t ∈ F.times a (circleOf F a p) := show F.core a _ t ∈ H.crossings from ht ▸ p.2
    obtain ⟨t', ht', hlt, hfree⟩ := F.exists_next ⟨t, htT⟩ t false
    simp only [sgn_false] at hlt hfree
    exact ⟨⟨_, ht'⟩, next_eq_of_free F (by linarith) (fun x hx =>
      hfree x (by linarith [hx.2]) (by linarith [hx.1])) rfl ht⟩

theorem circleOf_next (a : Bool) (p : H.crossings) :
    circleOf F a (next F a p) = circleOf F a p := by
  obtain ⟨t, ht⟩ := exists_core_circleOf F a p
  have htT : t ∈ F.times a (circleOf F a p) := show F.core a _ t ∈ H.crossings from ht ▸ p.2
  obtain ⟨t', ht', hlt, hfree⟩ := F.exists_next ⟨t, htT⟩ t true
  simp only [sgn_true, one_mul, sub_pos] at hlt hfree
  rw [next_eq_of_free F hlt (fun x hx => hfree x hx.1 hx.2) ht (p' := ⟨_, ht'⟩) rfl]
  exact core_circleOf_eq F rfl

/-- The arcs of a family: the arc that starts at a crossing, and the circles without a
crossing. -/
abbrev Arc (a : Bool) : Type _ := H.crossings ⊕ {i : Fin m // ¬(F.times a i).Nonempty}

/-- The circle of an arc. -/
def arcCircle (a : Bool) : Arc F a → Fin m := Sum.elim (circleOf F a) Subtype.val

/-- The start and the end of an arc, if it is not a whole circle. -/
def arcEnds (a : Bool) : Arc F a → Option (H.crossings × H.crossings) :=
  Sum.elim (fun p => some (p, next F a p)) fun _ => none

theorem exists_sideMem_zero {a : Bool} (i : {i : Fin m // ¬(F.times a i).Nonempty}) (v : Bool) :
    ∃ R, F.SideMem a i 0 v R :=
  F.exists_sideMem (fun h => i.2 ⟨0, h⟩) v

/-- The region on a side of an arc: on its left for `true`. -/
def arcSide (a v : Bool) : Arc F a → H.Region :=
  Sum.elim (fun p => dartRegion F.isTransverse (dartOf F a p true v))
    fun i => (exists_sideMem_zero F i v).choose

theorem arcEnds_eq_some {a : Bool} {x : Arc F a} {p q : H.crossings} :
    arcEnds F a x = some (p, q) ↔ x = Sum.inl p ∧ next F a p = q := by
  rcases x with x | x
  · simp only [arcEnds, Sum.elim_inl, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩⟩
  · simp [arcEnds]

/-- Each time off the crossings is on an arc, whose sides are those of the circle at that time. -/
theorem exists_arc {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i) :
    ∃ x : Arc F a, arcCircle F a x = i ∧ ∀ v, F.SideMem a i u v (arcSide F a v x) := by
  by_cases hne : (F.times a i).Nonempty
  · obtain ⟨t, ht, hlt, hfree⟩ := F.exists_next hne u false
    simp only [sgn_false] at hlt hfree
    refine ⟨Sum.inl ⟨_, ht⟩, core_circleOf_eq F rfl, fun v => OnEdge.dartRegion ⟨hu, t, true,
      by simp only [sgn_true]; linarith, fun x h1 h2 => ?_, dartAt_dartOf F rfl true v⟩⟩
    simp only [sgn_true] at h1 h2
    exact hfree x (by linarith) (by linarith)
  · exact ⟨Sum.inr ⟨i, hne⟩, rfl, fun v => F.sideMem_congr (fun x _ hx => hne ⟨x, hx⟩)
      (exists_sideMem_zero F ⟨i, hne⟩ v).choose_spec⟩

/-- Each arc runs through a time off the crossings. -/
theorem exists_sideMem_arcSide {a : Bool} (x : Arc F a) :
    ∃ u, u ∉ F.times a (arcCircle F a x) ∧
      ∀ v, F.SideMem a (arcCircle F a x) u v (arcSide F a v x) := by
  rcases x with p | i
  · obtain ⟨t, ht⟩ := exists_core_circleOf F a p
    have h := fun v => (tendsto_sgn_mul true).eventually
      (dartAt_dartOf F ht true v).eventually_onEdge
    obtain ⟨w, ⟨h1, h2⟩, hw⟩ := (((h true).and (h false)).and (eventually_sgn_mul_pos true)).exists
    refine ⟨t + sgn true * w, (h1 hw).1, fun v => ?_⟩
    cases v
    exacts [(h2 hw).dartRegion, (h1 hw).dartRegion]
  · exact ⟨0, fun h => i.2 ⟨0, h⟩, fun v => (exists_sideMem_zero F i v).choose_spec⟩

/-- The arcs of a circle follow one another round it. -/
theorem reflTransGen_arc {a : Bool} {x y : Arc F a} (h : arcCircle F a x = arcCircle F a y) :
    Relation.ReflTransGen (fun x y => ∃ p q r, arcEnds F a x = some (p, q) ∧
      arcEnds F a y = some (q, r)) x y := by
  have hcross : ∀ p : H.crossings, (F.times a (circleOf F a p)).Nonempty := fun p => by
    obtain ⟨t, ht⟩ := exists_core_circleOf F a p
    exact ⟨t, show F.core a _ t ∈ H.crossings from ht ▸ p.2⟩
  rcases x with p | i <;> rcases y with q | j
  · obtain ⟨t, ht⟩ := exists_core_circleOf F a p
    obtain ⟨t', ht'⟩ := exists_core_circleOf F a q
    rw [← show circleOf F a p = circleOf F a q from h] at ht'
    set i := circleOf F a p
    have htT : t ∈ F.times a i := show F.core a _ t ∈ H.crossings from ht ▸ p.2
    -- a time of the second crossing less than one turn later
    obtain ⟨s, hs, hts, hst⟩ : ∃ s, F.core a i s = q ∧ t ≤ s ∧ s < t + 1 := by
      refine ⟨t' + ((-⌊t' - t⌋ : ℤ) : ℝ), (F.band_add_int a i t' 0 _).trans ht', ?_, ?_⟩ <;>
        push_cast
      · linarith [Int.floor_le (t' - t)]
      · linarith [Int.lt_floor_add_one (t' - t)]
    have hfin : (F.times a i ∩ Icc t s).Finite := by
      refine Set.Finite.of_finite_image (F.finite_crossings.subset
        (image_subset_iff.2 fun x hx => hx.1) : (F.core a i '' _).Finite) fun x hx y hy hxy => ?_
      obtain ⟨-, n, rfl⟩ := F.eq_of_core_eq hxy
      have h1 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
      rw [Int.cast_lt, Int.cast_lt] at h1
      obtain rfl : n = 0 := by omega
      simp
    -- the last crossing before it that is reached
    set A : Set ℝ := {x | ∃ hx : x ∈ F.times a i, x ∈ Icc t s ∧ Relation.ReflTransGen
      (fun x y => ∃ p q r, arcEnds F a x = some (p, q) ∧ arcEnds F a y = some (q, r))
        (Sum.inl p : Arc F a) (Sum.inl ⟨F.core a i x, hx⟩)}
    have hA : A.Finite := hfin.subset fun x ⟨hx, hx', _⟩ => ⟨hx, hx'⟩
    have htA : t ∈ A := ⟨htT, ⟨le_rfl, hts⟩, by
      rw [show (⟨F.core a i t, htT⟩ : H.crossings) = p from Subtype.ext ht]⟩
    obtain ⟨x, ⟨hx, hxI, hxr⟩, hmax⟩ := hA.exists_maximalFor id A ⟨t, htA⟩
    rcases eq_or_lt_of_le hxI.2 with rfl | hlt
    · rwa [show (⟨F.core a i x, hx⟩ : H.crossings) = q from Subtype.ext hs] at hxr
    obtain ⟨x', hx', hxx', hfree⟩ := F.exists_next ⟨t, htT⟩ x true
    simp only [sgn_true, one_mul, sub_pos] at hxx' hfree
    have hx's : x' ≤ s := not_lt.1 fun h' => hfree s hlt h'
      (show F.core a i s ∈ H.crossings from hs ▸ q.2)
    have hn : next F a ⟨F.core a i x, hx⟩ = ⟨F.core a i x', hx'⟩ :=
      next_eq_of_free F hxx' (fun z hz => hfree z hz.1 hz.2) rfl rfl
    exact absurd (hmax (j := x') ⟨hx', ⟨hxI.1.trans hxx'.le, hx's⟩, hxr.tail
      ⟨_, _, _, rfl, (arcEnds_eq_some F).2 ⟨congrArg Sum.inl hn.symm, rfl⟩⟩⟩ hxx'.le)
      (not_le.2 hxx')
  · exact absurd (hcross p) ((show circleOf F a p = j from h) ▸ j.2)
  · exact absurd (hcross q) ((show circleOf F a q = i from h.symm) ▸ i.2)
  · rw [show i = j from Subtype.ext h]

include F in
/-- The points off the curves are dense. -/
theorem exists_mem_regionSet {x : S} {M : Set S} (hM : M ∈ 𝓝 x) :
    ∃ z ∈ M, ∃ R, z ∈ H.regionSet R := by
  by_cases hx : x ∈ H.complement
  · exact ⟨x, mem_of_mem_nhds hM, _, mem_regionSet.2 ⟨hx, rfl⟩⟩
  by_cases hc : x ∈ H.crossings
  · have hg : F.Germ x _ _ := .corner (⟨x, hc⟩, 0) rfl
    obtain ⟨w, hw, hwM⟩ := ((F.eventually_corner_mem (⟨x, hc⟩, 0)).and
      (hg.tendsto.eventually hM)).exists
    exact ⟨_, hwM, _, hw⟩
  · obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hx
    obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
    have hg : F.Germ (F.core a i u) _ _ := .side a i u true hc rfl
    obtain ⟨R, hR⟩ := F.exists_sideMem (show u ∉ F.times a i from hc) true
    obtain ⟨w, hw, hwM⟩ := (hR.and (hg.tendsto.eventually hM)).exists
    exact ⟨_, hwM, _, hw⟩

/-- A relation between the two sides of each arc that meets a connected set joins all regions that
meet this set. -/
theorem eqvGen_region {r : H.Region → H.Region → Prop} {C : Set S} (hC : IsPreconnected C)
    (hr : ∀ a, (C ∩ H.circleUnion a).Nonempty →
      ∀ x : Arc F a, r (arcSide F a true x) (arcSide F a false x))
    {R R' : H.Region} {z z' : S} (hz : z ∈ C) (hz' : z' ∈ C) (hR : z ∈ H.regionSet R)
    (hR' : z' ∈ H.regionSet R') : Relation.EqvGen r R R' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hopen := isOpen_regionSet F.isOpen_complement
  -- the sides of a circle at one time
  have hside : ∀ {a i u v v' Q Q'}, (C ∩ H.circleUnion a).Nonempty → u ∉ F.times a i →
      F.SideMem a i u v Q → F.SideMem a i u v' Q' → Relation.EqvGen r Q Q' := by
    intro a i u v v' Q Q' ha hu hQ hQ'
    obtain ⟨x, -, hx⟩ := exists_arc F hu
    rw [F.sideMem_unique hQ (hx v), F.sideMem_unique hQ' (hx v')]
    cases v <;> cases v'
    exacts [.refl _, .symm _ _ (.rel _ _ (hr a ha x)), .rel _ _ (hr a ha x), .refl _]
  -- the quadrants of one crossing
  have hflip : ∀ {a} (d : H.Dart), (C ∩ H.circleUnion a).Nonempty →
      Relation.EqvGen r (dartRegion F.isTransverse d)
        (dartRegion F.isTransverse (H.flipDart a d)) := by
    intro a d ha
    obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt a d
    obtain ⟨w, ⟨h1, h2⟩, hw⟩ := (((tendsto_sgn_mul σ).eventually (hd.eventually_onEdge.and
      hd.flip_side.eventually_onEdge)).and (eventually_sgn_mul_pos σ)).exists
    exact hside ha (h1 hw).1 (h1 hw).dartRegion (h2 hw).dartRegion
  have hdart : ∀ p : H.crossings, (p : S) ∈ C → ∀ q q',
      Relation.EqvGen r (dartRegion F.isTransverse (p, q)) (dartRegion F.isTransverse (p, q')) := by
    intro p hp q q'
    have ha : ∀ a, (C ∩ H.circleUnion a).Nonempty :=
      fun a => ⟨p, hp, ((mem_crossings_iff a).1 p.2).1⟩
    have h1 := hflip (p, q) (ha true)
    have h2 := hflip (p, q) (ha false)
    have h3 := h1.trans _ _ _ (hflip (H.flipDart true (p, q)) (ha false))
    have hq : ∀ q q' : Fin 4, q' = q ∨ q' = flipSide true q ∨ q' = flipSide false q ∨
        q' = flipSide false (flipSide true q) := by decide
    rcases hq q q' with rfl | rfl | rfl | rfl
    exacts [.refl _, h1, h2, h3]
  -- the regions near one point
  have hnear : ∀ y ∈ C, ∃ M, IsOpen M ∧ y ∈ M ∧ ∀ x ∈ M, ∀ x' ∈ M, ∀ Q Q', x ∈ H.regionSet Q →
      x' ∈ H.regionSet Q' → Relation.EqvGen r Q Q' := by
    intro y hy
    by_cases hyc : y ∈ H.complement
    · refine ⟨_, hopen (ConnectedComponents.mk ⟨y, hyc⟩), mem_regionSet.2 ⟨hyc, rfl⟩,
        fun x hx x' hx' Q Q' hQ hQ' => ?_⟩
      rw [eq_of_mem_regionSet hQ hx, eq_of_mem_regionSet hQ' hx']
      exact .refl _
    obtain ⟨M, hM, hyM, -, hbox⟩ := F.exists_germ_nhd hyc isOpen_univ (mem_univ _)
    refine ⟨M, hM, hyM, fun x hx x' hx' Q Q' hQ hQ' => ?_⟩
    have key : ∀ {x Q}, x ∈ M → x ∈ H.regionSet Q → ∃ f L, F.Germ y f L ∧
        ∀ᶠ w in 𝓝[>] 0, f w ∈ H.regionSet Q := by
      intro x Q hx hQ
      obtain ⟨f, L, hg, T, hTsub, hT, hxT, hfT⟩ := hbox x ⟨hx, regionSet_subset_complement Q hQ⟩
      exact ⟨f, L, hg, hfT.mono fun w hw => subset_regionSet_of_isPreconnected hT
        (hTsub.trans inter_subset_right) hxT hQ hw⟩
    obtain ⟨f, L, hg, hf⟩ := key hx hQ
    obtain ⟨f', L', hg', hf'⟩ := key hx' hQ'
    cases hg with
    | side a i u v hu hy₁ =>
      cases hg' with
      | corner d hd => exact absurd (show F.core a i u ∈ H.crossings from hy₁ ▸ hd ▸ d.1.2) hu
      | side a' i' u' v' hu' hy₂ =>
        obtain rfl : a' = a := by
          by_contra hne
          obtain rfl : a' = !a := by cases a <;> cases a' <;> simp_all
          exact hu ((mem_crossings_iff a).2 ⟨F.core_mem_circleUnion a i u,
            (hy₂.trans hy₁.symm) ▸ F.core_mem_circleUnion (!a) i' u'⟩)
        obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq (hy₁.trans hy₂.symm)
        exact hside (v' := v') ⟨y, hy, hy₁ ▸ F.core_mem_circleUnion a' i u⟩ hu hf
          (hf'.mono fun w hw => by simpa only [F.band_add_int] using hw)
    | corner d hd =>
      cases hg' with
      | side a i u v hu hy₁ =>
        exact absurd (show F.core a i u ∈ H.crossings from hy₁ ▸ hd ▸ d.1.2) hu
      | corner d' hd' =>
        obtain ⟨w, hw, hw'⟩ := (hf.and (F.eventually_corner_mem d)).exists
        obtain ⟨w', hw₁, hw₁'⟩ := (hf'.and (F.eventually_corner_mem d')).exists
        rw [eq_of_mem_regionSet hw hw', eq_of_mem_regionSet hw₁ hw₁']
        obtain ⟨p, q⟩ := d
        obtain ⟨p', q'⟩ := d'
        obtain rfl : p = p' := Subtype.ext (hd.trans hd'.symm)
        exact hdart p (show (p : S) ∈ C from hd ▸ hy) q q'
  by_contra hne
  set U := {x | ∃ M, IsOpen M ∧ x ∈ M ∧ ∀ x ∈ M, ∀ Q, x ∈ H.regionSet Q → Relation.EqvGen r R Q}
  set V := {x | ∃ M, IsOpen M ∧ x ∈ M ∧ ∀ x ∈ M, ∀ Q, x ∈ H.regionSet Q → ¬Relation.EqvGen r R Q}
  obtain ⟨x, -, ⟨M, hM, hxM, hMr⟩, M', hM', hxM', hMr'⟩ := hC U V
    (isOpen_iff_forall_mem_open.2 fun x ⟨M, hM, hxM, h⟩ => ⟨M, fun y hy => ⟨M, hM, hy, h⟩, hM, hxM⟩)
    (isOpen_iff_forall_mem_open.2 fun x ⟨M, hM, hxM, h⟩ => ⟨M, fun y hy => ⟨M, hM, hy, h⟩, hM, hxM⟩)
    (fun y hy => by
      obtain ⟨M, hM, hyM, h⟩ := hnear y hy
      obtain ⟨x, hx, Q, hQ⟩ := exists_mem_regionSet F (hM.mem_nhds hyM)
      by_cases hQr : Relation.EqvGen r R Q
      · exact Or.inl ⟨M, hM, hyM, fun x' hx' Q' hQ' => hQr.trans _ _ _ (h x hx x' hx' Q Q' hQ hQ')⟩
      · exact Or.inr ⟨M, hM, hyM, fun x' hx' Q' hQ' h' =>
          hQr (h'.trans _ _ _ (h x' hx' x hx Q' Q hQ' hQ))⟩)
    ⟨z, hz, _, hopen R, hR, fun x hx Q hQ => eq_of_mem_regionSet hx hQ ▸ .refl _⟩
    ⟨z', hz', _, hopen R', hR', fun x hx Q hQ => eq_of_mem_regionSet hx hQ ▸ hne⟩
  obtain ⟨y, ⟨hyM, hyM'⟩, Q, hQ⟩ := exists_mem_regionSet F ((hM.inter hM').mem_nhds ⟨hxM, hxM'⟩)
  exact hMr' y hyM' Q hQ (hMr y hyM Q hQ)

/-- The regions joined across the arcs of one family are those in one part of the surface off the
circles of the other family. -/
theorem eqvGen_region_iff (a : Bool) {R R' : H.Region} {z z' : S} (hz : z ∈ H.regionSet R)
    (hz' : z' ∈ H.regionSet R') :
    Relation.EqvGen (fun Q Q' => ∃ x : Arc F a, arcSide F a true x = Q ∧ arcSide F a false x = Q')
      R R' ↔ z' ∈ connectedComponentIn (H.circleUnion !a)ᶜ z := by
  have hsub : ∀ Q, H.regionSet Q ⊆ (H.circleUnion !a)ᶜ := fun Q y hy =>
    ((mem_complement_iff a).1 (regionSet_subset_complement Q hy)).2
  have hpre : ∀ Q, IsPreconnected (H.regionSet Q) := fun Q => by
    obtain ⟨⟨y, hyc⟩, hy⟩ := ConnectedComponents.surjective_coe Q
    rw [regionSet_eq_connectedComponentIn (mem_regionSet.2 ⟨hyc, hy⟩)]
    exact isPreconnected_connectedComponentIn
  constructor
  · intro h
    induction h generalizing z z' with
    | refl R => exact (hpre R).subset_connectedComponentIn hz (hsub R) hz'
    | symm _ _ _ ih =>
      rw [← connectedComponentIn_eq (ih hz' hz)]
      exact mem_connectedComponentIn (hsub _ hz')
    | trans _ Q _ _ _ ih ih' =>
      obtain ⟨⟨y, hyc⟩, hy⟩ := ConnectedComponents.surjective_coe Q
      have hyQ : y ∈ H.regionSet Q := mem_regionSet.2 ⟨hyc, hy⟩
      rw [connectedComponentIn_eq (ih hz hyQ)]
      exact ih' hyQ hz'
    | rel Q Q' h =>
      obtain ⟨x, rfl, rfl⟩ := h
      obtain ⟨u, hu, hx⟩ := exists_sideMem_arcSide F x
      obtain ⟨ε, hε, hbox⟩ := F.exists_box hu isOpen_univ (mem_univ _)
      set T := (fun w => F.band a (arcCircle F a x) (u, w)) '' Ioo (-ε) ε
      have hT : IsPreconnected T :=
        isPreconnected_Ioo.image _
          ((F.continuous_band _ _).comp (Continuous.prodMk_right u)).continuousOn
      have hTsub : T ⊆ (H.circleUnion !a)ᶜ := by
        rintro _ ⟨w, hw, rfl⟩ hc
        exact (hbox u w (by simpa using hε) (abs_lt.2 hw)).2 (Or.inl hc)
      have hmeet : ∀ v, ∃ y ∈ T, y ∈ H.regionSet (arcSide F a v x) := fun v => by
        obtain ⟨w, hw, hwε⟩ := ((hx v).and (Ioo_mem_nhdsGT hε)).exists
        exact ⟨_, ⟨sgn v * w,
          by cases v <;> simp <;> constructor <;> linarith [hwε.1, hwε.2], rfl⟩, hw⟩
      obtain ⟨y, hyT, hy⟩ := hmeet true
      obtain ⟨y', hyT', hy'⟩ := hmeet false
      have hU := ((hpre _).union y hy hyT hT).union y' (Or.inr hyT') hy' (hpre _)
      exact hU.subset_connectedComponentIn (Or.inl (Or.inl hz))
        (union_subset (union_subset (hsub _) hTsub) (hsub _)) (Or.inr hz')
  · intro h
    refine eqvGen_region F isPreconnected_connectedComponentIn (fun b hb x => ?_)
      (mem_connectedComponentIn (hsub R hz)) h hz hz'
    obtain rfl : b = a := by
      by_contra hne
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      obtain ⟨y, hy, hy'⟩ := hb
      exact connectedComponentIn_subset _ _ hy hy'
    exact ⟨x, rfl, rfl⟩

end Published.Links.Heegaard

end
