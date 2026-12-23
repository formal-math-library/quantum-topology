/-
The arcs of a drawn diagram are read from the link on which it is drawn.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.Diagram.FamilyIsotopy

/-!
# The arcs of a diagram and the double points of the link

A diagram drawn on a link has one strand through each double point of the projection, and
following an arc of the diagram leads to the next double point along the link.  The components
without crossings are the components of the link without double points.

## Main definitions

* `FoamCat.DrawingCode.IsDouble`: a point of the link over a double point of the projection.
* `FoamCat.DrawingCode.IsNextDouble`: the next such point along the link.
* `FoamCat.DrawingCode.IsTracing`: the data by which a diagram is drawn.

## Main results

* `FoamCat.DrawingCode.IsTracing.exists_strandPoint`: the points of the strands.
* `FoamCat.DrawingCode.IsTracing.isNextDouble_arcEnd`: arcs lead to next double points.
* `FoamCat.DrawingCode.IsTracing.nonempty_plainLoop_equiv`: the components without crossings.
-/

open GlFoam Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.DrawingCode

variable {n : ℕ} {D : DrawnDiagram}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}

variable (L) in
/-- The point lies on the link and another point of the link lies on its vertical line. -/
def IsDouble (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ∈ L.carrier ∧ ∃ y ∈ L.carrier, y ≠ x ∧ planeProj y = planeProj x

variable (L) in
/-- The second point is the first double point after the first along the link. -/
def IsNextDouble (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ i t T, 0 < T ∧ L i t = x ∧ L i (t + T) = y ∧ IsDouble L y ∧
    ∀ r ∈ Ioo t (t + T), ¬ IsDouble L (L i r)

/-- A double point has one next double point at most. -/
theorem IsNextDouble.unique {x y y' : EuclideanSpace ℝ (Fin 3)} (hy : IsNextDouble L x y)
    (hy' : IsNextDouble L x y') : y = y' := by
  obtain ⟨i, t, T, hT, rfl, rfl, hd, hno⟩ := hy
  obtain ⟨j, t', T', hT', he, rfl, hd', hno'⟩ := hy'
  obtain ⟨rfl, k, hk⟩ := L.injective he
  have e : ∀ r, L j (t + r) = L j (t' + r) := fun r => by
    rw [show t' + r = t + r + k * (2 * Real.pi) by linarith]
    exact (((L.periodic j).int_mul k) _).symm
  rcases lt_trichotomy T T' with h | h | h
  · exact absurd hd (e T ▸ hno' (t' + T) ⟨by linarith, by linarith⟩)
  · rw [h, e]
  · exact absurd hd' ((e T').symm ▸ hno (t + T') ⟨by linarith, by linarith⟩)

/-- No three points of the link are over one point of a regular projection. -/
theorem eq_or_eq_of_double (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L)
    {x y z : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hz : z ∈ L.carrier) (hxy : x ≠ y) (exy : planeProj x = planeProj y)
    (exz : planeProj x = planeProj z) : z = x ∨ z = y := by
  obtain ⟨P, hP⟩ := hP
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨k, r, rfl⟩ := mem_iUnion.1 hz
  have key : ∀ {i j : Fin n} {s t : ℝ}, planeProj (L i s) = planeProj (L j t) →
      P i s = P j t := fun {i j s t} e => by
    rw [hP.1, hP.1]
    simp only [planeProj, Prod.mk.injEq] at e
    ext m
    fin_cases m
    · simpa [Diagram.vertProj] using e.1
    · simpa [Diagram.vertProj] using e.2
  have same : ∀ {i j : Fin n} {s t : ℝ}, Diagram.SameParam i j s t → L i s = L j t := by
    rintro i j s t ⟨rfl, m, hm⟩
    rw [show s = t + m * (2 * Real.pi) by linarith]
    exact (L.periodic i).int_mul m _
  rcases P.no_triple (key exy) (key (exy.symm.trans exz)) with e | e | e
  · exact absurd (same e) hxy
  · exact Or.inr (same e).symm
  · exact Or.inl (same e).symm

variable (D L h) in
/-- The data by which the diagram is drawn on the link: a component and a parameter for every
segment. -/
structure IsTracing (comp : Fin D.numEdges → Fin n) (u : Fin D.numEdges → ℝ → ℝ) : Prop where
  /-- The parameters are continuous. -/
  continuousOn : ∀ e, ContinuousOn (u e) (Icc 0 1)
  /-- The segments run forwards. -/
  strictMonoOn : ∀ e, StrictMonoOn (u e) (Icc 0 1)
  /-- The segments lie under the link. -/
  proj : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
    planeProj (L (comp e) (u e s)) = h (AffineMap.lineMap (D.tail e) (D.head e) s)
  /-- Following segments continue along the link. -/
  next : ∀ e e', D.tail e' = D.head e → L (comp e') (u e' 0) = L (comp e) (u e 1)
  /-- All of the link is covered. -/
  cover : ∀ i θ, ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, L i θ = L (comp e) (u e s)
  /-- The over segment is higher. -/
  over : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
      AffineMap.lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' →
    L (comp (D.underEdge c)) (u (D.underEdge c) s') 2 <
      L (comp (D.overEdge c)) (u (D.overEdge c) s) 2
  /-- The diagram is drawn. -/
  draws : Draws D L h

/-- A drawn diagram has such data. -/
theorem exists_isTracing (hd : Draws D L h) : ∃ comp u, IsTracing D L h comp u := by
  obtain ⟨-, -, comp, u, hu, hn, hc, ho⟩ := id hd
  exact ⟨comp, u, fun e => (hu e).1, fun e => (hu e).2.1, fun e => (hu e).2.2, hn, hc, ho, hd⟩

namespace IsTracing

variable (H : IsTracing D L h comp u)
include H

/-- A parameter between those of two points of a segment is that of a point between them. -/
theorem exists_param (e : Fin D.numEdges) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) {r : ℝ} (hr : r ∈ Icc (u e a) (u e b)) :
    ∃ s ∈ Icc a b, u e s = r :=
  intermediate_value_Icc hab ((H.continuousOn e).mono (Icc_subset_Icc ha.1 hb.2)) hr

/-- A double point of a segment is its crossing, inside it. -/
theorem exists_crossing_of_isDouble {e : Fin D.numEdges} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : IsDouble L (L (comp e) (u e s))) :
    ∃ c, (D.overEdge c = e ∨ D.underEdge c = e) ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      Placement.IsCrossPoint D c (AffineMap.lineMap (D.tail e) (D.head e) s) := by
  obtain ⟨hx, y, hy, hne, hxy⟩ := hd
  obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double H.draws hx hy hne.symm hxy.symm
  rw [H.proj e s hs, Homeomorph.symm_apply_apply] at hc
  obtain ⟨q, hq, hq1, hq2, hq3, hq4⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hc hq
  have hmem : D.overEdge c = e ∨ D.underEdge c = e := by
    by_contra hno
    obtain ⟨hno1, hno2⟩ := not_or.1 hno
    have h' := (D.quad_edge c e (Ne.symm hno1) (Ne.symm hno2)
      (a := AffineMap.lineMap (D.tail e) (D.head e) s) ⟨?_, ?_⟩).1
    · rcases h' with h' | h' | h' | h'
      exacts [hq1 h', hq2 h', hq3 h', hq4 h']
    · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))) hc.1
    · rw [segment_eq_image_lineMap]
      exact ⟨s, hs, rfl⟩
  have hends : s ≠ 0 ∧ s ≠ 1 := by
    constructor <;> rintro rfl <;> rcases hmem with rfl | rfl
    · exact hq1 (AffineMap.lineMap_apply_zero _ _)
    · exact hq3 (AffineMap.lineMap_apply_zero _ _)
    · exact hq2 (AffineMap.lineMap_apply_one _ _)
    · exact hq4 (AffineMap.lineMap_apply_one _ _)
  exact ⟨c, hmem, ⟨lt_of_le_of_ne hs.1 hends.1.symm, lt_of_le_of_ne hs.2 hends.2⟩, hc⟩

/-- A plain segment has no double point. -/
theorem not_isDouble_of_isPlain {e : Fin D.numEdges} (he : D.IsPlain e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ¬ IsDouble L (L (comp e) (u e s)) := fun hd => by
  obtain ⟨c, hc, -⟩ := H.exists_crossing_of_isDouble hs hd
  exact hc.elim (he c).1 (he c).2

/-- Every strand of a crossing has its point inside it: the double point over the crossing. -/
theorem exists_strandPoint (x : Fin D.numCrossings × Bool) : ∃ s ∈ Ioo (0 : ℝ) 1,
    Placement.IsCrossPoint D x.1 (AffineMap.lineMap (D.tail (D.strand x)) (D.head (D.strand x)) s) ∧
    IsDouble L (L (comp (D.strand x)) (u (D.strand x) s)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, IsDouble L (L (comp (D.strand x)) (u (D.strand x) t)) → t = s := by
  obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint x.1
  have hedge : D.strand x = D.overEdge x.1 ∨ D.strand x = D.underEdge x.1 := by
    obtain ⟨c, l⟩ := x
    rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> cases l <;>
      simp [DrawnDiagram.strand, hl, hr]
  have hseg : q ∈ segment ℝ (D.tail (D.strand x)) (D.head (D.strand x)) := by
    rcases hedge with e | e <;> rw [e]
    exacts [hq.1, hq.2]
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨s, hs, rfl⟩ := hseg
  have hdouble : IsDouble L (L (comp (D.strand x)) (u (D.strand x) s)) := by
    refine ⟨mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
    obtain ⟨a, ha, b, hb, hab, ea, eb⟩ := Placement.isDouble_crossPoint H.draws hq
    have e := H.proj (D.strand x) s hs
    by_cases hxa : a = L (comp (D.strand x)) (u (D.strand x) s)
    · exact ⟨b, hb, hxa ▸ hab.symm, eb.trans e.symm⟩
    · exact ⟨a, ha, hxa, ea.trans e.symm⟩
  obtain ⟨c, -, hs', -⟩ := H.exists_crossing_of_isDouble hs hdouble
  refine ⟨s, hs', hq, hdouble, fun t ht htd => ?_⟩
  obtain ⟨c', hc', -, hcp⟩ := H.exists_crossing_of_isDouble ht htd
  have hx : c' = x.1 := by
    have inj := D.crossing_injective
    rcases hc' with e' | e' <;> rcases hedge with e | e
    · exact Sum.inl_injective (inj (a₁ := .inl c') (a₂ := .inl x.1) (e'.trans e))
    · exact absurd (inj (a₁ := .inl c') (a₂ := .inr x.1) (e'.trans e)) (by simp)
    · exact absurd (inj (a₁ := .inr c') (a₂ := .inl x.1) (e'.trans e)) (by simp)
    · exact Sum.inr_injective (inj (a₁ := .inr c') (a₂ := .inr x.1) (e'.trans e))
  exact AffineMap.lineMap_injective ℝ (D.tail_ne_head _)
    (Placement.crossPoint_unique (hx ▸ hcp) hq)

/-- The parameter of the crossing on a strand. -/
def crossParam (x : Fin D.numCrossings × Bool) : ℝ := (H.exists_strandPoint x).choose

/-- The point of the link over the crossing on a strand. -/
def strandPoint (x : Fin D.numCrossings × Bool) : EuclideanSpace ℝ (Fin 3) :=
  L (comp (D.strand x)) (u (D.strand x) (H.crossParam x))

/-- It is inside the strand. -/
theorem crossParam_mem (x : Fin D.numCrossings × Bool) : H.crossParam x ∈ Ioo (0 : ℝ) 1 :=
  (H.exists_strandPoint x).choose_spec.1

/-- It is over the crossing. -/
theorem planeProj_strandPoint (x : Fin D.numCrossings × Bool) {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D x.1 p) : planeProj (H.strandPoint x) = h p := by
  rw [strandPoint, H.proj _ _ (Ioo_subset_Icc_self (H.crossParam_mem x)),
    Placement.crossPoint_unique hp (H.exists_strandPoint x).choose_spec.2.1]
  rfl

/-- It is a double point. -/
theorem isDouble_strandPoint (x : Fin D.numCrossings × Bool) : IsDouble L (H.strandPoint x) :=
  (H.exists_strandPoint x).choose_spec.2.2.1

/-- The only one on the strand. -/
theorem eq_crossParam (x : Fin D.numCrossings × Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : IsDouble L (L (comp (D.strand x)) (u (D.strand x) t))) : t = H.crossParam x :=
  (H.exists_strandPoint x).choose_spec.2.2.2 t ht hd

/-- Every double point is the point of a strand. -/
theorem exists_eq_strandPoint {y : EuclideanSpace ℝ (Fin 3)} (hy : IsDouble L y) :
    ∃ x, H.strandPoint x = y := by
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hy.1
  obtain ⟨e, s, hs, he⟩ := H.cover i θ
  rw [he] at hy ⊢
  obtain ⟨c, hc, -⟩ := H.exists_crossing_of_isDouble hs hy
  obtain ⟨x, hx⟩ := D.not_isPlain_iff.1 fun hp => hc.elim (hp c).1 (hp c).2
  subst hx
  exact ⟨x, by rw [strandPoint, H.eq_crossParam x hs hy]⟩

/-- The higher point over a crossing is on the over strand. -/
theorem strandPoint_lt (c : Fin D.numCrossings) {l l' : Bool}
    (hl : D.strand (c, l) = D.overEdge c) (hl' : D.strand (c, l') = D.underEdge c) :
    H.strandPoint (c, l') 2 < H.strandPoint (c, l) 2 := by
  have h1 := (H.exists_strandPoint (c, l)).choose_spec.2.1
  have h2 := (H.exists_strandPoint (c, l')).choose_spec.2.1
  have e := Placement.crossPoint_unique h1 h2
  have key := H.over c _ (Ioo_subset_Icc_self (H.crossParam_mem (c, l))) _
    (Ioo_subset_Icc_self (H.crossParam_mem (c, l'))) (by rw [← hl, ← hl']; exact e)
  rw [← hl, ← hl'] at key
  exact key

/-- The two points of a crossing differ. -/
theorem strandPoint_ne_flip (c : Fin D.numCrossings) :
    H.strandPoint (c, true) ≠ H.strandPoint (c, false) := fun e => by
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · have := H.strandPoint_lt c (l := true) (l' := false) (by simp [DrawnDiagram.strand, hl])
      (by simp [DrawnDiagram.strand, hr])
    rw [e] at this
    exact lt_irrefl _ this
  · have := H.strandPoint_lt c (l := false) (l' := true) (by simp [DrawnDiagram.strand, hr])
      (by simp [DrawnDiagram.strand, hl])
    rw [e] at this
    exact lt_irrefl _ this

/-- Different strands have different points. -/
theorem strandPoint_injective : Injective H.strandPoint := by
  intro x y e
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint x.1
  obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint y.1
  have hpq : p = q := h.injective
    ((H.planeProj_strandPoint x hp).symm.trans (e ▸ H.planeProj_strandPoint y hq))
  obtain ⟨c, l⟩ := x
  obtain ⟨c', l'⟩ := y
  obtain rfl : c = c' := Placement.crossPoint_injective hp (hpq ▸ hq)
  cases l <;> cases l'
  exacts [rfl, absurd e.symm (H.strandPoint_ne_flip c), absurd e (H.strandPoint_ne_flip c), rfl]

/-- A stretch of a segment, shifted to a parameter of the same point. -/
theorem exists_stretch (e : Fin D.numEdges) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) {i : Fin n} {τ : ℝ}
    (hτ : L i τ = L (comp e) (u e a)) :
    i = comp e ∧ L i (τ + (u e b - u e a)) = L (comp e) (u e b) ∧
      ∀ r ∈ Icc τ (τ + (u e b - u e a)), ∃ s ∈ Icc a b, L i r = L (comp e) (u e s) ∧
        r - τ = u e s - u e a := by
  obtain ⟨rfl, k, hk⟩ := L.injective hτ
  refine ⟨rfl, ?_, fun r hr => ?_⟩
  · rw [show τ + (u e b - u e a) = u e b + k * (2 * Real.pi) by linarith]
    exact (L.periodic _).int_mul k _
  · obtain ⟨s, hs, hsr⟩ := H.exists_param e ha hb hab (r := r - k * (2 * Real.pi))
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨s, hs, ?_, by linarith⟩
    rw [show r = u e s + k * (2 * Real.pi) by linarith]
    exact (L.periodic _).int_mul k _

/-- Going along following segments goes forwards along the link. -/
theorem exists_walk (e : Fin D.numEdges) {i : Fin n} {t : ℝ}
    (ht : L i t = L (comp e) (u e 0)) (m : ℕ) :
    ∃ T, 0 ≤ T ∧ (0 < m → 0 < T) ∧
      L i (t + T) = L (comp (D.succEdge^[m] e)) (u (D.succEdge^[m] e) 0) ∧
      ∀ r ∈ Ico t (t + T), ∃ j < m, ∃ s ∈ Icc (0 : ℝ) 1,
        L i r = L (comp (D.succEdge^[j] e)) (u (D.succEdge^[j] e) s) := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, fun h => absurd h (lt_irrefl 0), by simpa using ht,
      fun r hr => by have := hr.1; have := hr.2; linarith⟩
  | succ m ih =>
    obtain ⟨T, hT, -, hend, hcov⟩ := ih
    obtain ⟨-, h1, h2⟩ := H.exists_stretch (D.succEdge^[m] e) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_le_one hend
    have hpos := H.strictMonoOn (D.succEdge^[m] e) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one
    refine ⟨T + (u (D.succEdge^[m] e) 1 - u (D.succEdge^[m] e) 0), by linarith,
      fun _ => by linarith, ?_, fun r hr => ?_⟩
    · rw [← add_assoc, h1, iterate_succ_apply']
      exact (H.next _ _ (D.tail_succEdge _)).symm
    · rcases lt_or_ge r (t + T) with hlt | hge
      · obtain ⟨j, hj, hs⟩ := hcov r ⟨hr.1, hlt⟩
        exact ⟨j, hj.trans_le m.le_succ, hs⟩
      · obtain ⟨s, hs, he, -⟩ := h2 r ⟨hge, by linarith [hr.2]⟩
        exact ⟨m, m.lt_succ_self, s, hs, he⟩

/-- **An arc leads to the next double point.** -/
theorem isNextDouble_arcEnd (x : Fin D.numCrossings × Bool) :
    IsNextDouble L (H.strandPoint x) (H.strandPoint (D.arcEnd x)) := by
  set e := D.strand x
  set i := comp e
  set t := u e (H.crossParam x)
  have hx := H.crossParam_mem x
  have hy := H.crossParam_mem (D.arcEnd x)
  -- the rest of the strand
  obtain ⟨-, h₁, hc₁⟩ := H.exists_stretch e (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one)
    hx.2.le (i := i) (τ := t) rfl
  set T₁ := u e 1 - u e (H.crossParam x) with hT₁
  have hpos₁ : 0 < T₁ := sub_pos.2
    (H.strictMonoOn e (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2)
  -- the plain segments
  have hsucc : L i (t + T₁) = L (comp (D.succEdge e)) (u (D.succEdge e) 0) :=
    h₁.trans (H.next _ _ (D.tail_succEdge e)).symm
  obtain ⟨T₂, hT₂, -, h₂, hc₂⟩ := H.exists_walk (D.succEdge e) hsucc (D.arcLength x)
  rw [← iterate_succ_apply, ← D.strand_arcEnd x] at h₂
  -- the beginning of the last strand
  obtain ⟨-, h₃, hc₃⟩ := H.exists_stretch (D.strand (D.arcEnd x)) (left_mem_Icc.2 zero_le_one)
    (Ioo_subset_Icc_self hy) hy.1.le h₂
  set T₃ := u (D.strand (D.arcEnd x)) (H.crossParam (D.arcEnd x)) -
    u (D.strand (D.arcEnd x)) 0 with hT₃
  have hpos₃ : 0 < T₃ := sub_pos.2
    (H.strictMonoOn _ (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hy) hy.1)
  refine ⟨i, t, T₁ + T₂ + T₃, by linarith, rfl, ?_, H.isDouble_strandPoint _, fun r hr hd => ?_⟩
  · rw [← add_assoc, ← add_assoc]
    exact h₃
  rcases le_or_gt r (t + T₁) with h1 | h1
  · obtain ⟨s, hs, he, hrs⟩ := hc₁ r ⟨hr.1.le, h1⟩
    rw [he] at hd
    obtain rfl := H.eq_crossParam x ⟨hx.1.le.trans hs.1, hs.2⟩ hd
    linarith [hr.1]
  rcases lt_or_ge r (t + T₁ + T₂) with h2 | h2
  · obtain ⟨j, hj, s, hs, he⟩ := hc₂ r ⟨h1.le, h2⟩
    rw [he] at hd
    refine H.not_isDouble_of_isPlain ?_ hs hd
    rw [← iterate_succ_apply]
    exact D.isPlain_iterate hj
  · obtain ⟨s, hs, he, hrs⟩ := hc₃ r ⟨h2, by linarith [hr.2]⟩
    rw [he] at hd
    obtain rfl := H.eq_crossParam (D.arcEnd x) ⟨hs.1, hs.2.trans hy.2.le⟩ hd
    linarith [hr.2]

/-- The components without crossings are those of the link without double points. -/
theorem nonempty_plainLoop_equiv :
    Nonempty (D.PlainLoop ≃ {i : Fin n // ∀ θ, ¬ IsDouble L (L i θ)}) := by
  -- a component without crossings covers its component of the link
  have hcover : ∀ (S : D.PlainLoop) (θ : ℝ), ∃ e ∈ S.1, ∃ s ∈ Icc (0 : ℝ) 1,
      L (comp (D.loopBase S)) θ = L (comp e) (u e s) := by
    intro S θ
    set e := D.loopBase S
    obtain ⟨m, hm⟩ := D.exists_iterate_succEdge e
    obtain ⟨T, -, hT, hend, hcov⟩ := H.exists_walk e (i := comp e) (t := u e 0) rfl (m + 1)
    rw [hm] at hend
    obtain ⟨-, k, hk⟩ := L.injective hend
    have hTpos := hT m.succ_pos
    have hTk : T = k * (2 * Real.pi) := by linarith
    have hk1 : (1 : ℤ) ≤ k := by
      by_contra hk0
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      nlinarith [Real.pi_pos]
    have hperiod : 2 * Real.pi ≤ T := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [Real.pi_pos]
    obtain ⟨l, hl⟩ := Reidemeister.exists_int_sub_mem_Ico Real.two_pi_pos (θ - u e 0)
    obtain ⟨j, -, s, hs, he⟩ := hcov (θ - l * (2 * Real.pi))
      ⟨by linarith [hl.1], by linarith [hl.2]⟩
    refine ⟨_, (D.mem_loop_iff S _).2 ⟨j, rfl⟩, s, hs, ?_⟩
    rw [← he]
    exact ((L.periodic _).sub_int_mul_eq l).symm
  have hfree : ∀ (S : D.PlainLoop) (θ : ℝ), ¬ IsDouble L (L (comp (D.loopBase S)) θ) := by
    intro S θ
    obtain ⟨e, he, s, hs, hθ⟩ := hcover S θ
    rw [hθ]
    exact H.not_isDouble_of_isPlain (D.isPlain_of_mem_loop he) hs
  refine ⟨Equiv.ofBijective (fun S => ⟨comp (D.loopBase S), hfree S⟩) ⟨fun S S' hSS => ?_,
    fun ⟨i, hi⟩ => ?_⟩⟩
  · have hc : comp (D.loopBase S) = comp (D.loopBase S') := congrArg Subtype.val hSS
    set b := D.loopBase S'
    obtain ⟨e, he, s, hs, hθ⟩ := hcover S (u b (1 / 2))
    rw [hc] at hθ
    have hb : b ∈ S'.1 := (D.mem_loop_iff S' b).2 ⟨0, rfl⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have heq : AffineMap.lineMap (D.tail b) (D.head b) (1 / 2 : ℝ) =
        AffineMap.lineMap (D.tail e) (D.head e) s :=
      h.injective (by rw [← H.proj _ _ hhalf, ← H.proj _ _ hs, hθ])
    have heb : e = b := by
      by_contra hne
      have hp := D.isPlain_of_mem_loop hb
      have hmem := (D.meet b e (Ne.symm hne) (fun c => ⟨fun h => (hp c).1 h.1, fun h => (hp c).2 h.2⟩)
        (a := AffineMap.lineMap (D.tail b) (D.head b) (1 / 2 : ℝ))
        ⟨by rw [segment_eq_image_lineMap]; exact ⟨_, hhalf, rfl⟩,
          by rw [heq, segment_eq_image_lineMap]; exact ⟨_, hs, rfl⟩⟩).1
      have inj := AffineMap.lineMap_injective ℝ (D.tail_ne_head b)
      rcases hmem with h0 | h0
      · have := inj (h0.trans (AffineMap.lineMap_apply_zero _ _).symm); norm_num at this
      · have := inj (h0.trans (AffineMap.lineMap_apply_one _ _).symm); norm_num at this
    exact D.loop_ext he (heb ▸ hb)
  · obtain ⟨e, s, hs, he⟩ := H.cover i 0
    obtain ⟨hie, -⟩ := L.injective he
    subst hie
    have hcomp : ∀ m, comp (D.succEdge^[m] e) = comp e := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [iterate_succ_apply', ← ih]
        exact (L.injective (H.next _ _ (D.tail_succEdge _))).1
    have hplain : ∀ m, D.IsPlain (D.succEdge^[m] e) := by
      intro m
      by_contra hnp
      obtain ⟨x, hx⟩ := D.not_isPlain_iff.1 hnp
      refine hi (u (D.strand x) (H.crossParam x)) ?_
      have : comp e = comp (D.strand x) := by rw [hx, hcomp]
      rw [this]
      exact H.isDouble_strandPoint x
    let S : D.PlainLoop := ⟨{x | Relation.ReflTransGen D.Follows e x}, e, rfl, fun x hx => by
      obtain ⟨m, rfl⟩ := D.reflTransGen_follows_iff.1 hx
      exact hplain m⟩
    refine ⟨S, Subtype.ext ?_⟩
    obtain ⟨m, hm⟩ := D.reflTransGen_follows_iff.1
      (show D.loopBase S ∈ S.1 from (D.mem_loop_iff S _).2 ⟨0, rfl⟩)
    show comp (D.loopBase S) = comp e
    rw [← hm, hcomp]

end IsTracing

end FoamCat.DrawingCode
