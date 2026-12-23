import Canon.Lemmas.Links2.Proofs.RibbonLevel.Walls
import Canon.Lemmas.Links2.RibbonSlices.Rows
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChart

/-!
# Rows of the ribbon graph drawn in a chart

A chart lists strands over intervals of heights.  Thickened to flat ribbons with their front side
towards the viewer, they form a ribbon graph, and the rows in which horizontal planes cut this graph
are the lists of the strands from left to right.

## Main definitions

* `Published2.Links.RibbonLevel.IsSmooth C`: the strands of the chart are smooth and disjoint.
* `Published2.Links.RibbonLevel.graph C`: the ribbon graph drawn in the chart `C`.
-/

open CategoryTheory RibbonGraphB Set Canon.Skein.RibbonLevel Published2.RibbonSlices

universe v u

namespace Published2.Links.RibbonLevel

section Strands

variable {κ : Type u} {C : Chart κ}

/-- The coordinates of a point of a chart in the order of the official version: first the depth,
then the place from left to right, then the height. -/
def turn (p : Point) : ℝ × ℝ × ℝ :=
  (p 2, p 0, p 1)

/-- The strands of the chart are smooth graphs over intervals of heights, and they meet only at
common ends. -/
structure IsSmooth (C : Chart κ) : Prop where
  /-- The intervals of heights are not points. -/
  lt : ∀ i, C.lo i < C.hi i
  /-- The point of a strand at a height has this height. -/
  height : ∀ i, ∀ t ∈ Icc (C.lo i) (C.hi i), C.place i t 1 = t
  /-- The strands are continuous. -/
  continuousOn : ∀ i, ContinuousOn (C.place i) (Icc (C.lo i) (C.hi i))
  /-- The strands are smooth between their ends. -/
  differentiableAt : ∀ i, ∀ t ∈ Ioo (C.lo i) (C.hi i), DifferentiableAt ℝ (C.place i) t
  /-- No strand meets another one between its ends. -/
  eq_of_place_eq : ∀ i j, ∀ t ∈ Ioo (C.lo i) (C.hi i), t ∈ Icc (C.lo j) (C.hi j) →
    C.place i t = C.place j t → i = j

open Classical in
/-- The tangent of a strand, in its direction; where the strand ends, the curve turns and its
tangent is horizontal. -/
noncomputable def tangent (C : Chart κ) (i : Fin C.size) (t : ℝ) : ℝ × ℝ × ℝ :=
  if t ∈ Ioo (C.lo i) (C.hi i) then outward (C.strandEnd i).2 • turn (deriv (C.place i) t)
  else (0, 1, 0)

theorem turn_injective : Function.Injective turn := by
  intro p q h
  simp only [turn, Prod.mk.injEq] at h
  ext k
  fin_cases k
  exacts [h.2.1, h.2.2, h.1]

/-- The place of a strand from left to right is continuous. -/
theorem IsSmooth.continuousOn_place (hC : IsSmooth C) (i : Fin C.size) :
    ContinuousOn (fun t => C.place i t 0) (Icc (C.lo i) (C.hi i)) :=
  (PiLp.continuous_apply 2 _ 0).comp_continuousOn (hC.continuousOn i)

/-- The derivative of a coordinate of a strand. -/
theorem IsSmooth.hasDerivAt (hC : IsSmooth C) {i : Fin C.size} {t : ℝ}
    (ht : t ∈ Ioo (C.lo i) (C.hi i)) (k : Fin 3) :
    HasDerivAt (fun t => C.place i t k) (deriv (C.place i) t k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
    (hC.differentiableAt i t ht).hasDerivAt

/-- Between its ends a strand rises at unit speed. -/
theorem IsSmooth.deriv_height (hC : IsSmooth C) {i : Fin C.size} {t : ℝ}
    (ht : t ∈ Ioo (C.lo i) (C.hi i)) : deriv (C.place i) t 1 = 1 := by
  refine (hC.hasDerivAt ht 1).unique ((hasDerivAt_id t).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact hC.height i s (Ioo_subset_Icc_self hs)

/-- A ribbon runs upwards or downwards as the direction of its strand says. -/
theorem IsSmooth.outward_tangent (hC : IsSmooth C) {i : Fin C.size} {t : ℝ}
    (ht : t ∈ Ioo (C.lo i) (C.hi i)) (ε : Bool) :
    0 < outward ε * (tangent C i t).2.2 ↔ ε = (C.strandEnd i).2 := by
  rw [tangent, if_pos ht]
  simp only [turn, Prod.smul_snd, hC.deriv_height ht, smul_eq_mul, mul_one]
  cases ε <;> cases (C.strandEnd i).2 <;> simp [outward]

/-- Between its ends a strand of a chart has the slope of its tangent. -/
theorem IsSmooth.slope_tangent (hC : IsSmooth C) {i : Fin C.size} {t : ℝ}
    (ht : t ∈ Ioo (C.lo i) (C.hi i)) :
    (tangent C i t).2.1 / (tangent C i t).2.2 = deriv (C.place i) t 0 := by
  rw [tangent, if_pos ht]
  simp only [turn, Prod.smul_snd, Prod.smul_fst, hC.deriv_height ht, smul_eq_mul, mul_one]
  cases (C.strandEnd i).2 <;> simp [outward]

end Strands

variable {V : Type u} [Category.{v} V] {C : Chart V}

/-- The ribbon graph drawn in a chart, without its coupons: flat ribbons along the strands, with
their front side towards the viewer. -/
def graph (C : Chart V) : Figure V :=
  ({z | ∃ i, ∃ t ∈ Icc (C.lo i) (C.hi i),
    z = (turn (C.place i t), tangent C i t, (1, 0, 0), (C.strandEnd i).1)}, ∅)

/-- A point of the graph lies on a strand at its height. -/
theorem IsSmooth.exists_strand (hC : IsSmooth C)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ (graph C).1) :
    ∃ i, z.1.2.2 ∈ Icc (C.lo i) (C.hi i) ∧ z = (turn (C.place i z.1.2.2), tangent C i z.1.2.2,
      (1, 0, 0), (C.strandEnd i).1) := by
  obtain ⟨i, t, ht, rfl⟩ := hz
  have : (turn (C.place i t)).2.2 = t := hC.height i t ht
  exact ⟨i, by rwa [this], by rw [this]⟩

/-- When within a region the plane of height `h` passes just the strands of the list, from left to
right and not at their ends, it cuts the graph in the region in the row of these strands. -/
theorem IsSmooth.isRowAt (hC : IsSmooth C) {R : Set (ℝ × ℝ × ℝ)} {h : ℝ} {l : List (Fin C.size)}
    (h1 : ∀ i ∈ l, h ∈ Ioo (C.lo i) (C.hi i) ∧ turn (C.place i h) ∈ R)
    (h2 : ∀ i, h ∈ Icc (C.lo i) (C.hi i) → turn (C.place i h) ∈ R → i ∈ l)
    (h3 : C.IsOrdered h l) : IsRowAt (part (graph C) R) h (l.map C.strandEnd) := by
  refine isRowAt_iff_exists.2 ⟨⟨fun z hz hh => ?_, fun κ hκ => hκ.1.elim⟩,
    l.map fun i => ((C.place i h 2, C.place i h 0), C.strandEnd i), by simp [Function.comp_def],
    List.pairwise_map.2 h3, fun p X ε => ?_⟩
  · obtain ⟨i, hi, he⟩ := hC.exists_strand hz.1
    rw [hh] at hi he
    have hi' := (h1 i (h2 i hi (by simpa [he] using hz.2))).1
    rw [he]
    intro (h0 : (tangent C i h).2.2 = 0)
    have := (hC.outward_tangent hi' (C.strandEnd i).2).2 rfl
    simp [h0] at this
  · rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, he⟩
      simp only [Prod.ext_iff] at he
      obtain ⟨⟨hp1, hp2⟩, hX, hε⟩ := he
      have hIcc := Ioo_subset_Icc_self (h1 i hi).1
      have hp : (p.1, p.2, h) = turn (C.place i h) := by
        rw [turn, hC.height i h hIcc, hp1, hp2]
      refine ⟨tangent C i h, (1, 0, 0), ⟨⟨i, h, hIcc, ?_⟩, hp ▸ (h1 i hi).2⟩,
        (hC.outward_tangent (h1 i hi).1 ε).2 hε.symm⟩
      rw [hp, hX]
    · rintro ⟨τ, n, ⟨hz, hR⟩, ho⟩
      obtain ⟨i, hi, he⟩ := hC.exists_strand hz
      obtain ⟨hp, rfl, -, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using he
      have hil := h2 i hi (hp ▸ hR)
      have hε := (hC.outward_tangent (h1 i hil).1 ε).1 ho
      simp only [turn, Prod.mk.injEq] at hp
      exact ⟨i, hil, by simp [hε, ← hp.1, ← hp.2.1]⟩

/-- A finite set of indices on which a function is injective is a list with increasing values. -/
theorem exists_sorted {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι) (hf : InjOn f S) :
    ∃ l : List ι, (∀ i, i ∈ l ↔ i ∈ S) ∧ l.Pairwise fun i j => f i < f j := by
  induction S using Finset.induction_on_max_value f with
  | empty => exact ⟨[], by simp, .nil⟩
  | insert a s ha hmax ih =>
    obtain ⟨l, h1, h2⟩ := ih (hf.mono (by simp))
    refine ⟨l ++ [a], fun i => by simp [h1, or_comm], List.pairwise_append.2
      ⟨h2, List.pairwise_singleton _ _, fun i hi j hj => ?_⟩⟩
    rw [List.mem_singleton] at hj
    subst hj
    rw [h1] at hi
    exact (hmax i hi).lt_of_ne fun he => ha (hf (by simp [hi]) (by simp) he ▸ hi)

/-- When all planes with heights in an interval cut the graph in a region in the same row, the
strands in the region run through all these heights, and they form the row from left to right. -/
theorem IsSmooth.exists_list (hC : IsSmooth C) {R : Set (ℝ × ℝ × ℝ)} {J : Set ℝ}
    (hJ : J.Nonempty) (hJ' : IsPreconnected J) {w : List (V × Bool)}
    (hR : ∀ i, ∀ s ∈ J, ∀ t ∈ J, s ∈ Icc (C.lo i) (C.hi i) → t ∈ Icc (C.lo i) (C.hi i) →
      turn (C.place i s) ∈ R → turn (C.place i t) ∈ R)
    (H : ∀ h ∈ J, IsRowAt (part (graph C) R) h w) :
    ∃ l : List (Fin C.size), l.map C.strandEnd = w ∧
      (∀ i, i ∈ l ↔ ∃ t ∈ J, t ∈ Icc (C.lo i) (C.hi i) ∧ turn (C.place i t) ∈ R) ∧
      (∀ i ∈ l, ∀ h ∈ J, h ∈ Ioo (C.lo i) (C.hi i) ∧ turn (C.place i h) ∈ R) ∧
      ∀ h ∈ J, C.IsOrdered h l := by
  classical
  have hmem : ∀ i, ∀ t ∈ Icc (C.lo i) (C.hi i), turn (C.place i t) ∈ R →
      (turn (C.place i t), tangent C i t, (1, 0, 0), (C.strandEnd i).1) ∈ (part (graph C) R).1 :=
    fun i t ht h => ⟨⟨i, t, ht, rfl⟩, h⟩
  have hinner : ∀ i, ∀ t ∈ J, t ∈ Icc (C.lo i) (C.hi i) → turn (C.place i t) ∈ R →
      t ∈ Ioo (C.lo i) (C.hi i) := by
    intro i t hJt ht h
    by_contra hn
    have := (H t hJt).1.1 _ (hmem i t ht h) (hC.height i t ht)
    simp [tangent, hn] at this
  have hthrough : ∀ i, (∃ t ∈ J, t ∈ Icc (C.lo i) (C.hi i) ∧ turn (C.place i t) ∈ R) →
      ∀ h ∈ J, h ∈ Ioo (C.lo i) (C.hi i) ∧ turn (C.place i h) ∈ R := by
    rintro i ⟨t, hJt, ht, htR⟩ h hh
    have ht' := hinner i t hJt ht htR
    have hlo := left_mem_Icc.2 (hC.lt i).le
    have hhi := right_mem_Icc.2 (hC.lt i).le
    have h1 : C.lo i < h := by
      by_contra! hle
      have hJl := hJ'.ordConnected.out hh hJt ⟨hle, ht'.1.le⟩
      exact lt_irrefl _ (hinner i _ hJl hlo (hR i t hJt _ hJl ht hlo htR)).1
    have h2 : h < C.hi i := by
      by_contra! hle
      have hJl := hJ'.ordConnected.out hJt hh ⟨ht'.2.le, hle⟩
      exact lt_irrefl _ (hinner i _ hJl hhi (hR i t hJt _ hJl ht hhi htR)).2
    exact ⟨⟨h1, h2⟩, hR i t hJt h hh ht ⟨h1.le, h2.le⟩ htR⟩
  set S : Finset (Fin C.size) :=
    {i | ∃ t ∈ J, t ∈ Icc (C.lo i) (C.hi i) ∧ turn (C.place i t) ∈ R}
  have hS : ∀ i, i ∈ S ↔ ∃ t ∈ J, t ∈ Icc (C.lo i) (C.hi i) ∧ turn (C.place i t) ∈ R :=
    fun i => by simp [S]
  have hinj : ∀ h ∈ J, ∀ i ∈ S, ∀ j ∈ S, C.place i h 0 = C.place j h 0 → i = j := by
    intro h hh i hi j hj he
    obtain ⟨hi1, hi2⟩ := hthrough i ((hS i).1 hi) h hh
    obtain ⟨hj1, hj2⟩ := hthrough j ((hS j).1 hj) h hh
    have hi1' := Ioo_subset_Icc_self hi1
    have hj1' := Ioo_subset_Icc_self hj1
    exact hC.eq_of_place_eq i j h hi1 hj1' (turn_injective ((H h hh).eq_of_snd_eq
      (hmem i h hi1' hi2) (hmem j h hj1' hj2) (hC.height i h hi1') (hC.height j h hj1') he).1)
  obtain ⟨h₀, hh₀⟩ := hJ
  obtain ⟨l, hl, hl'⟩ := exists_sorted (fun i => C.place i h₀ 0) S
    fun i hi j hj => hinj h₀ hh₀ i hi j hj
  refine ⟨l, (hC.isRowAt (fun i hi => hthrough i ((hS i).1 ((hl i).1 hi)) h₀ hh₀) (fun i hi hiR =>
    (hl i).2 ((hS i).2 ⟨h₀, hh₀, hi, hiR⟩)) hl').unique (H h₀ hh₀), fun i => (hl i).trans (hS i),
    fun i hi => hthrough i ((hS i).1 ((hl i).1 hi)), fun h hh => ?_⟩
  refine (List.Pairwise.and_mem.1 hl').imp fun {i j} ⟨hi, hj, hij⟩ => ?_
  have hi' := hthrough i ((hS i).1 ((hl i).1 hi))
  have hj' := hthrough j ((hS j).1 ((hl j).1 hj))
  refine lt_of_forall_ne hJ' ((hC.continuousOn_place i).mono fun t ht =>
    Ioo_subset_Icc_self (hi' t ht).1) ((hC.continuousOn_place j).mono fun t ht =>
    Ioo_subset_Icc_self (hj' t ht).1) (fun t ht he => ?_) hh₀ hh hij
  rw [hinj t ht i ((hl i).1 hi) j ((hl j).1 hj) he] at hij
  exact lt_irrefl _ hij

/-! ### Regions of a slab -/

/-- A point of a strand lies in a region of the slab if its height and its place say so. -/
theorem IsSmooth.turn_mem_iff {κ : Type*} {C : Chart κ} (hC : IsSmooth C) {P : ℝ → ℝ → Prop}
    {a b t : ℝ} {i : Fin C.size} (ht : t ∈ Icc (C.lo i) (C.hi i)) :
    turn (C.place i t) ∈ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1} ↔
      t ∈ Icc a b ∧ P t (C.place i t 0) := by
  simp only [turn, mem_ofPred_eq, hC.height i t ht]

/-- When in a region of a slab the plane of height `h` passes just the strands of the list, from
left to right and not at their ends, it cuts the graph there in the row of these strands. -/
theorem IsSmooth.isRowAt_region (hC : IsSmooth C) {P : ℝ → ℝ → Prop} {a b h : ℝ}
    (hh : h ∈ Icc a b) {l : List (Fin C.size)}
    (h1 : ∀ i ∈ l, h ∈ Ioo (C.lo i) (C.hi i) ∧ P h (C.place i h 0))
    (h2 : ∀ i, h ∈ Icc (C.lo i) (C.hi i) → P h (C.place i h 0) → i ∈ l)
    (h3 : C.IsOrdered h l) :
    IsRowAt (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) h (l.map C.strandEnd) :=
  hC.isRowAt (fun i hi => ⟨(h1 i hi).1,
    (hC.turn_mem_iff (Ioo_subset_Icc_self (h1 i hi).1)).2 ⟨hh, (h1 i hi).2⟩⟩)
    (fun i hi hR => h2 i hi ((hC.turn_mem_iff hi).1 hR).2) h3

/-- When all planes with heights in an interval cut the graph in a region of a slab in the same row,
the strands in the region run through all these heights, and they form the row from left to
right. -/
theorem IsSmooth.exists_list_region (hC : IsSmooth C) {P : ℝ → ℝ → Prop} {a b : ℝ} {J : Set ℝ}
    (hJ : J.Nonempty) (hJ' : IsPreconnected J) (hJab : J ⊆ Icc a b) {w : List (V × Bool)}
    (hP : ∀ i, ∀ s ∈ J, ∀ t ∈ J, s ∈ Icc (C.lo i) (C.hi i) → t ∈ Icc (C.lo i) (C.hi i) →
      P s (C.place i s 0) → P t (C.place i t 0))
    (H : ∀ h ∈ J, IsRowAt (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}) h w) :
    ∃ l : List (Fin C.size), l.map C.strandEnd = w ∧
      (∀ i, i ∈ l ↔ ∃ t ∈ J, t ∈ Icc (C.lo i) (C.hi i) ∧ P t (C.place i t 0)) ∧
      (∀ i ∈ l, ∀ h ∈ J, h ∈ Ioo (C.lo i) (C.hi i) ∧ P h (C.place i h 0)) ∧
      ∀ h ∈ J, C.IsOrdered h l := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hC.exists_list hJ hJ' (fun i s hs t ht hi hi' hR =>
    (hC.turn_mem_iff hi').2 ⟨hJab ht, hP i s hs t ht hi hi' ((hC.turn_mem_iff hi).1 hR).2⟩) H
  refine ⟨l, h1, fun i => (h2 i).trans ?_, fun i hi h hh => ?_, h4⟩
  · exact exists_congr fun t => and_congr_right fun ht => and_congr_right fun hi =>
      (hC.turn_mem_iff hi).trans (and_iff_right (hJab ht))
  · have := h3 i hi h hh
    exact ⟨this.1, ((hC.turn_mem_iff (Ioo_subset_Icc_self this.1)).1 this.2).2⟩

/-- The ribbons of the graph are flat. -/
theorem flat_graph {R : Set (ℝ × ℝ × ℝ)} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V}
    (hz : z ∈ (part (graph C) R).1) : (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ (part (graph C) R).1 := by
  obtain ⟨⟨i, t, ht, rfl⟩, hR⟩ := hz
  exact ⟨⟨i, t, ht, rfl⟩, hR⟩

/-- A point of the graph in a region lies on one of the strands there. -/
theorem IsSmooth.exists_strand_region (hC : IsSmooth C) {P : ℝ → ℝ → Prop} {a b : ℝ}
    {l : List (Fin C.size)}
    (hP : ∀ k, ∀ t ∈ Icc a b, t ∈ Icc (C.lo k) (C.hi k) → (P t (C.place k t 0) ↔ k ∈ l))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V}
    (hz : z ∈ (part (graph C) {p | p.2.2 ∈ Icc a b ∧ P p.2.2 p.2.1}).1) :
    ∃ k ∈ l, z.1.2.2 ∈ Icc (C.lo k) (C.hi k) ∧ z.1 = turn (C.place k z.1.2.2) := by
  obtain ⟨k, hk, he⟩ := hC.exists_strand hz.1
  have h1 : z.1 = turn (C.place k z.1.2.2) := congrArg Prod.fst he
  have h2 := hz.2
  rw [h1] at h2
  obtain ⟨h3, h4⟩ := (hC.turn_mem_iff hk).1 h2
  exact ⟨k, (hP k _ h3 hk).1 h4, hk, h1⟩

/-- A strand does not end in a plane that is transverse to the ribbons. -/
theorem IsSmooth.ne_of_isTransverseLevel (hC : IsSmooth C) {h : ℝ}
    (hr : IsTransverseLevel (graph C) h) (i : Fin C.size) : C.lo i ≠ h ∧ C.hi i ≠ h := by
  constructor
  · rintro rfl
    have hm := left_mem_Icc.2 (hC.lt i).le
    exact hr.1 _ ⟨i, C.lo i, hm, rfl⟩ (hC.height i _ hm) (by simp [tangent])
  · rintro rfl
    have hm := right_mem_Icc.2 (hC.lt i).le
    exact hr.1 _ ⟨i, C.hi i, hm, rfl⟩ (hC.height i _ hm) (by simp [tangent])

end Published2.Links.RibbonLevel
