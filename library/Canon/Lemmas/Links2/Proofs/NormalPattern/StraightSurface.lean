/-
The flat surface of a pattern: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.NormalPattern.Curve
import Canon.Lemmas.Links2.Proofs.NormalPattern.OfVector
import Canon.Lemmas.ThreeDIndex.Quadrilateral
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Fold
import Canon.Published2.NormalSurface.StraightSurface

/-!
# The flat surface of a reduced pattern

The proofs fill the curves of a reduced pattern by flat triangles in barycentric coordinates.  The
filling of a curve is an official elementary normal disc made of flat triangles, and all of them
together are an official normal surface made of flat triangles, in the triangulation whose vertices
are the standard basis vectors.  Of the two official discs of a square the proofs take the one whose
diagonal is farther from the edge which the square cuts off; this determines the discs and the
surface.

## Main results

* `Published2.Links.NormalPattern.eq_curveDisc_iff`, `isStraightDisc_curveDisc`: the discs.
* `Published2.Links.NormalPattern.eq_discSpace_iff`, `isStraightSurface_discSpace`: the surface.
-/

open Finset Canon.TetraComplex Canon.TetraComplex.Pattern

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V} {P : K.Pattern} {s : Finset V}
  {C : Finset (Finset V × ℤ)}

/-- The two weights of a point on an edge. -/
theorem place_add_place {v w : V} (hvw : v ≠ w) {x : Finset V × ℤ} (hx : x.1 = {v, w}) :
    place x v + place x w = 1 := by
  have := (isWeight_place (y := x) (by rw [hx, card_pair hvw])).sum_eq
  rwa [hx, sum_pair hvw] at this

/-- If the four corners of a square lie in a plane, its diagonals meet. -/
theorem exists_diagonals_meet {a b c d : V} {p q r u : Finset V × ℤ} (hnd : [a, b, c, d].Nodup)
    (hp : p.1 = {a, c}) (hq : q.1 = {a, d}) (hr : r.1 = {b, c}) (hu : u.1 = {b, d})
    (h : place p a * place r c * (place q d * place u b) =
      place q a * place u d * (place p c * place r b)) :
    ∃ l m : ℝ, 0 < l ∧ l < 1 ∧ 0 < m ∧ m < 1 ∧
      l • place p + (1 - l) • place u = m • place q + (1 - m) • place r := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
  have p1 := place_add_place hac hp
  have q1 := place_add_place had hq
  have r1 := place_add_place hbc hr
  have u1 := place_add_place hbd hu
  have pa : 0 < place p a := place_pos (by simp [hp])
  have pc : 0 < place p c := place_pos (by simp [hp])
  have qa : 0 < place q a := place_pos (by simp [hq])
  have qd : 0 < place q d := place_pos (by simp [hq])
  have rb : 0 < place r b := place_pos (by simp [hr])
  have rc : 0 < place r c := place_pos (by simp [hr])
  have ub : 0 < place u b := place_pos (by simp [hu])
  have ud : 0 < place u d := place_pos (by simp [hu])
  have S : 0 < place p a * place r c + place p c * place q a := by positivity
  have e : 1 - place q a * place r c / (place p a * place r c + place p c * place q a) =
      (place p c * place q a * place r b + place p a * place r c * place q d) /
        (place p a * place r c + place p c * place q a) := by
    rw [eq_div_iff S.ne', sub_mul, div_mul_cancel₀ _ S.ne']
    linear_combination (-place p c * place q a) * r1 - place p a * place r c * q1 +
      place q a * place r c * p1
  have e' : 1 - place p a * place r c / (place p a * place r c + place p c * place q a) =
      place p c * place q a / (place p a * place r c + place p c * place q a) := by
    rw [eq_div_iff S.ne', sub_mul, div_mul_cancel₀ _ S.ne']
    ring
  refine ⟨place q a * place r c / (place p a * place r c + place p c * place q a),
    place p a * place r c / (place p a * place r c + place p c * place q a), by positivity, ?_,
    by positivity, ?_, ?_⟩
  · rw [← sub_pos, e]
    positivity
  · rw [← sub_pos, e']
    positivity
  rw [e, e']
  have off : ∀ {x : Finset V × ℤ} {v e f : V}, x.1 = {e, f} → v ≠ e → v ≠ f → place x v = 0 :=
    fun hx he hf => place_of_notMem (by simp [hx, he, hf])
  funext v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hva : v = a
  · subst hva
    rw [off hu hab had, off hr hab hac]
    ring
  by_cases hvb : v = b
  · subst hvb
    rw [off hp hva hbc, off hq hva hbd]
    field_simp
    linear_combination h + place p c * place q a * place r v * u1
  by_cases hvc : v = c
  · subst hvc
    rw [off hu hvb hcd, off hq hva hcd]
    ring
  by_cases hvd : v = d
  · subst hvd
    rw [off hp hva hvc, off hr hvb hvc]
    field_simp
    linear_combination -h + place p a * place r c * place q v * u1
  rw [off hp hva hvc, off hq hva hvd, off hr hvb hvc, off hu hvb hvd]
  ring

/-- The two discs of a flat square are equal. -/
theorem union_convexHull_eq {a b c d : V} {p q r u : Finset V × ℤ} (hnd : [a, b, c, d].Nodup)
    (hp : p.1 = {a, c}) (hq : q.1 = {a, d}) (hr : r.1 = {b, c}) (hu : u.1 = {b, d})
    (h : place p a * place r c * (place q d * place u b) =
      place q a * place u d * (place p c * place r b)) :
    convexHull ℝ ({place p, place q, place u} : Set (V → ℝ)) ∪
        convexHull ℝ {place p, place r, place u} =
      convexHull ℝ {place p, place q, place r} ∪ convexHull ℝ {place q, place r, place u} := by
  obtain ⟨l, m, hl, hl', hm, hm', h⟩ := exists_diagonals_meet hnd hp hq hr hu h
  have h1 := TuraevViro.GluedTetrahedra.convexHull_quad hl.le hl'.le hm hm' h
  have h2 := TuraevViro.GluedTetrahedra.convexHull_quad hm.le hm'.le hl hl' h.symm
  rw [Set.insert_comm (place p) (place q) {place r}, h2, Set.pair_comm (place r), h1,
    Set.insert_comm (place p), Set.pair_comm (place u)]

/-- The quotient of the weights of a point of an edge at its ends in `U` and outside of `U`. -/
noncomputable def odds (U : Finset V) (x : Finset V × ℤ) : ℝ :=
  (∑ v ∈ U, place x v) / (1 - ∑ v ∈ U, place x v)

/-- The flat discs with the boundary `C` in the tetrahedron `s` in which a square is cut along the
diagonal that is farther from the edge `U` which the square cuts off: the product of the odds at
this edge is not greater for the ends of the diagonal than for the two other corners. -/
def IsBentDisc (s : Finset V) (C : Finset (Finset V × ℤ)) (D : Set (V → ℝ)) : Prop :=
  C.card = 3 ∧ D = convexHull ℝ (place '' C) ∨
    C.card = 4 ∧ ∃ b ∈ C, ∃ d ∈ C, Disjoint b.1 d.1 ∧
      (∀ U ∈ NormalSurface.discTypes s, (∀ x ∈ C, (U ∩ x.1).card = 1) →
        ∏ x ∈ (C.erase b).erase d, odds U x ≤ odds U b * odds U d) ∧
      D = convexHull ℝ (place '' C.erase b) ∪ convexHull ℝ (place '' C.erase d)

/-- A square cuts off one edge with the least vertex, which is its type. -/
theorem eq_curvePart (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    {a b c d : V} {p q r u : Finset V × ℤ} (hnd : [a, b, c, d].Nodup) (hsd : s = {a, b, c, d})
    (hp : p.1 = {a, c}) (hq : q.1 = {a, d}) (hr : r.1 = {b, c}) (hu : u.1 = {b, d})
    (hCe : C = {p, q, r, u}) (hU : curvePart s C = {a, b}) {U : Finset V}
    (hUs : U ∈ NormalSurface.discTypes s) (h : ∀ x ∈ C, (U ∩ x.1).card = 1) : U = {a, b} := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
  obtain ⟨x, hx⟩ := (mem_curvesIn hs).1 hC
  have hm := hR.curvePart_mem hs x
  rw [hx, hU, discParts, mem_filter, card_pair hab] at hm
  obtain ⟨m, hm, hmin⟩ := (hm.2.resolve_left (by norm_num)).2
  obtain ⟨hUs, hU2⟩ := mem_filter.1 hUs
  have h1 := h p (by simp [hCe])
  have h2 := h q (by simp [hCe])
  have h3 := h r (by simp [hCe])
  have h4 := h u (by simp [hCe])
  rw [hp, card_inter_pair_eq_one hac] at h1
  rw [hq, card_inter_pair_eq_one had] at h2
  rw [hr, card_inter_pair_eq_one hbc] at h3
  rw [hu, card_inter_pair_eq_one hbd] at h4
  have hin : ∀ {e f : V}, (∀ v ∈ ({a, b, c, d} : Finset V), v ∈ U ↔ v = e ∨ v = f) →
      e ∈ ({a, b, c, d} : Finset V) → f ∈ ({a, b, c, d} : Finset V) → U = {e, f} := by
    intro e f h he hf
    ext v
    rw [mem_insert, mem_singleton]
    exact ⟨fun hv => (h v (hsd ▸ mem_powerset.1 hUs hv)).1 hv, fun hv =>
      (h v (hv.elim (fun h => h ▸ he) fun h => h ▸ hf)).2 hv⟩
  by_cases ha : a ∈ U
  · have hcU : c ∉ U := fun hc => h1 (iff_of_true ha hc)
    have hdU : d ∉ U := fun hd => h2 (iff_of_true ha hd)
    have hbU : b ∈ U := by_contra fun hb => h3 (iff_of_false hb hcU)
    refine hin (fun v hv => ?_) (by simp) (by simp)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [*, Ne.symm]
  · have hcU : c ∈ U := by_contra fun hc => h1 (iff_of_false ha hc)
    have hdU : d ∈ U := by_contra fun hd => h2 (iff_of_false ha hd)
    have hbU : b ∉ U := fun hb => h3 (iff_of_true hb hcU)
    have hUe : U = {c, d} := by
      refine hin (fun v hv => ?_) (by simp) (by simp)
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [*, Ne.symm]
    obtain ⟨m', hm', hmin'⟩ := (hU2.resolve_left (by rw [hUe, card_pair hcd]; norm_num)).2
    have hms : m ∈ s := by
      rw [hsd]
      rcases mem_insert.1 hm with h | h
      · simp [h]
      · simp [mem_singleton.1 h]
    have hmU : m ∈ U := le_antisymm (hmin _ (mem_powerset.1 hUs hm')) (hmin' _ hms) ▸ hm'
    rcases mem_insert.1 hm with h | h
    · exact absurd (h ▸ hmU) ha
    · exact absurd (mem_singleton.1 h ▸ hmU) hbU

/-- The odds of a point on an edge with one end in `U`. -/
theorem odds_eq {U : Finset V} {v w : V} {x : Finset V × ℤ} (hx : x.1 = {v, w}) (hv : v ∈ U)
    (hw : w ∉ U) : odds U x = place x v / place x w := by
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  have h : ∑ u ∈ U, place x u = place x v := sum_eq_single v
    (fun u hu huv => place_of_notMem (by
      rw [hx, mem_insert, mem_singleton]
      exact not_or.2 ⟨huv, fun h => hw (h ▸ hu)⟩))
    fun h => absurd hv h
  rw [odds, h, ← place_add_place hvw hx, add_sub_cancel_left]

/-- **The disc of the proofs among the official ones.**  The filling of a curve of a reduced pattern
in a tetrahedron is the one flat disc with this curve as its boundary in which a square is cut along
the diagonal that is farther from the edge which the square cuts off. -/
theorem eq_curveDisc_iff (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    {D : Set (V → ℝ)} : D = curveDisc s C ↔ IsBentDisc s C D := by
  have h := hR.isTriangulation_cells hs hC
  rw [curveDisc]
  generalize cells s C = T at h
  have hb := h.basic.1
  cases h with
  | triangle =>
    have h3 := (hb C (by simp)).2.1
    simp [IsBentDisc, h3]
  | @quadrilateral a b c d p q r u hnd hsd hp hq hr hu hCe hU hbend =>
    obtain ⟨⟨hpq, hpr, hpu, hqr, hqu, hru⟩, dpu, dqr, hd1, hd2, hd3, hd4⟩ :=
      quad_points hnd hp hq hr hu
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := four_ne hnd
    have h4 : C.card = 4 := by
      rw [hCe, card_insert_of_notMem, card_insert_of_notMem, card_pair hru] <;> simp [*]
    have op := odds_eq (U := {a, b}) hp (by simp) (by simp [hac.symm, hbc.symm])
    have oq := odds_eq (U := {a, b}) hq (by simp) (by simp [had.symm, hbd.symm])
    have or := odds_eq (U := {a, b}) hr (by simp) (by simp [hac.symm, hbc.symm])
    have ou := odds_eq (U := {a, b}) hu (by simp) (by simp [had.symm, hbd.symm])
    have pc : 0 < place p c := place_pos (by simp [hp])
    have qd : 0 < place q d := place_pos (by simp [hq])
    have rc : 0 < place r c := place_pos (by simp [hr])
    have ud : 0 < place u d := place_pos (by simp [hu])
    have hodds : odds {a, b} p * odds {a, b} u ≤ odds {a, b} q * odds {a, b} r := by
      rw [op, oq, or, ou, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity)
        (by positivity)]
      linarith
    have er : C.erase r = {p, q, u} := by
      rw [show C = insert r {p, q, u} by
        rw [hCe, Finset.insert_comm q, Finset.insert_comm p],
        erase_insert (by simp [hpr.symm, hqr.symm, hru])]
    have eq : C.erase q = {p, r, u} := by
      rw [show C = insert q {p, r, u} by rw [hCe, Finset.insert_comm p],
        erase_insert (by simp [hpq.symm, hqr, hqu])]
    have ep : C.erase p = {q, r, u} := by
      rw [hCe, erase_insert (by simp [hpq, hpr, hpu])]
    have eu : C.erase u = {p, q, r} := by
      rw [show C = insert u {p, q, r} by
        rw [hCe, pair_comm r, Finset.insert_comm q, Finset.insert_comm p],
        erase_insert (by simp [hpu.symm, hqu.symm, hru.symm])]
    have hcell : (⋃ t ∈ ({{p, q, u}, {p, r, u}} : Finset (Finset (Finset V × ℤ))),
        convexHull ℝ (place '' (t : Set (Finset V × ℤ)))) =
        (convexHull ℝ (place '' C.erase r) ∪ convexHull ℝ (place '' C.erase q) :
          Set (V → ℝ)) := by
      rw [set_biUnion_insert, set_biUnion_singleton, er, eq]
    have huniq : odds {a, b} q * odds {a, b} r ≤ odds {a, b} p * odds {a, b} u →
        (convexHull ℝ (place '' C.erase p) ∪ convexHull ℝ (place '' C.erase u) : Set (V → ℝ)) =
          convexHull ℝ (place '' C.erase r) ∪ convexHull ℝ (place '' C.erase q) := by
      intro h
      rw [op, oq, or, ou, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity)
        (by positivity)] at h
      rw [er, eq, ep, eu]
      have := union_convexHull_eq hnd hp hq hr hu (by linarith)
      simpa [Set.image_insert_eq, Set.union_comm] using this.symm
    rw [hcell]
    constructor
    · rintro rfl
      refine .inr ⟨h4, r, by simp [hCe], q, by simp [hCe], dqr.symm, fun U hU' h => ?_, rfl⟩
      obtain rfl := eq_curvePart hR hs hC hnd hsd hp hq hr hu hCe hU hU' h
      rw [er, show ({p, q, u} : Finset (Finset V × ℤ)).erase q = {p, u} by
        rw [Finset.insert_comm, erase_insert (by simp [hpq.symm, hqu])], prod_pair hpu,
        mul_comm (odds _ r)]
      exact hodds
    · rintro (⟨h3, -⟩ | ⟨-, x, hx, y, hy, hxy, hle, rfl⟩)
      · omega
      have hU' : ({a, b} : Finset V) ∈ NormalSurface.discTypes s := by
        obtain ⟨x, hx⟩ := (mem_curvesIn hs).1 hC
        exact hU ▸ hx ▸ hR.curvePart_mem hs x
      have hle := hle {a, b} hU' (by
        simp only [hCe, mem_insert, mem_singleton]
        rintro x (rfl | rfl | rfl | rfl) <;> simp only [hp, hq, hr, hu] <;>
          rw [card_inter_pair_eq_one (by assumption)] <;> simp [*, Ne.symm])
      have hne : ∀ z ∈ C, ¬Disjoint z.1 z.1 := by
        simp only [hCe, mem_insert, mem_singleton]
        rintro z (rfl | rfl | rfl | rfl) <;> simp [*]
      have hpu' : (C.erase p).erase u = {q, r} := by
        rw [erase_right_comm, eu, erase_insert (by simp [hpq, hpr])]
      have hx' := hx
      simp only [hCe, mem_insert, mem_singleton] at hx' hy
      rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd hxy (hne _ hx)
        | exact absurd hxy ‹_›
        | exact absurd hxy.symm ‹_›
        | skip
      · rw [hpu', prod_pair hqr] at hle
        exact huniq hle
      · exact Set.union_comm _ _
      · rfl
      · rw [erase_right_comm, hpu', prod_pair hqr, mul_comm (odds _ x)] at hle
        exact (Set.union_comm _ _).trans (huniq hle)

/-- **Discs.**  The filling of a curve of a reduced pattern in a tetrahedron is an official
elementary normal disc made of flat triangles with this curve as its boundary. -/
theorem isStraightDisc_curveDisc (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s) :
    NormalSurface.IsStraightDisc place C (curveDisc s C) :=
  ((eq_curveDisc_iff hR hs hC).1 rfl).imp_right fun ⟨h4, b, hb, d, hd, hbd, _, h⟩ =>
    ⟨h4, b, hb, d, hd, hbd, h⟩

/-- The places of the proofs put the points of a pattern on the straight edges between the standard
basis vectors, in their order. -/
theorem isPlacement_place (P : K.Pattern) :
    NormalSurface.IsPlacement (toArcPattern P) (fun a => Pi.single a (1 : ℝ)) place := by
  have h2 : ∀ i : ℤ, (0 : ℝ) < 2 ^ i := fun i => zpow_pos two_pos i
  refine ⟨fun x => 2 ^ x.2 / (1 + 2 ^ x.2), fun a b i hab _ => ⟨?_, ?_, funext fun v => ?_⟩,
    fun e i j _ _ hij => ?_⟩
  · have := h2 i
    positivity
  · rw [div_lt_one (by linarith [h2 i])]
    linarith
  · obtain ⟨h₁, h₂⟩ := place_pair hab (y := ({a, b}, i)) rfl
    have h3 : (1 : ℝ) + 2 ^ i ≠ 0 := by linarith [h2 i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : v = a
    · subst ha
      rw [h₁, Pi.single_eq_same, Pi.single_eq_of_ne hab.ne]
      field_simp
      ring
    · by_cases hb : v = b
      · subst hb
        rw [h₂, Pi.single_eq_same, Pi.single_eq_of_ne ha]
        ring
      · rw [place_of_notMem (by simp [ha, hb]), Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb]
        ring
  · have := h2 i
    have h3 : (2 : ℝ) ^ i < 2 ^ j := zpow_lt_zpow_right₀ one_lt_two hij
    rw [div_lt_div_iff₀ (by linarith) (by linarith [h2 j])]
    linarith

/-- An official curve on a tetrahedron is empty or a curve of the proofs. -/
theorem curve_eq_empty_or_mem (P : K.Pattern) (hs : s ∈ K.tets) (x : Finset V × ℤ) :
    NormalSurface.curve (toArcPattern P) s x = ∅ ∨
      NormalSurface.curve (toArcPattern P) s x ∈ P.curvesIn s := by
  classical
  refine (eq_empty_or_nonempty _).imp_right fun ⟨y, hy⟩ => ?_
  simp only [NormalSurface.curve, mem_filter] at hy
  obtain ⟨hy, hys, hxy⟩ := hy
  refine (mem_curvesIn hs).2 ⟨⟨y, mem_filter.2 ⟨hy, hys⟩⟩, (curve_eq P hs _).trans ?_⟩
  exact filter_congr fun z _ => and_congr_right fun _ =>
    ⟨fun h => .trans _ _ _ hxy h, fun h => .trans _ _ _ (.symm _ _ hxy) h⟩

/-- Nothing fills the empty set of points. -/
theorem curveDisc_empty : curveDisc s (∅ : Finset (Finset V × ℤ)) = ∅ := by
  have h : ¬∃ T, IsTriangulation s (∅ : Finset (Finset V × ℤ)) T := by
    rintro ⟨T, h⟩
    cases h with
    | triangle _ _ _ _ _ hC _ => exact insert_ne_empty _ _ hC.symm
    | quadrilateral _ _ _ _ _ _ hC _ _ => exact insert_ne_empty _ _ hC.symm
  simp [curveDisc, cells, h]

/-- The official curve through a point on a tetrahedron is a curve of the proofs. -/
theorem curve_mem_curvesIn (P : K.Pattern) (hs : s ∈ K.tets) {x : Finset V × ℤ} (hx : x ∈ P.pts)
    (hxs : x.1 ⊆ s) : NormalSurface.curve (toArcPattern P) s x ∈ P.curvesIn s :=
  (mem_curvesIn hs).2 ⟨⟨x, mem_filter.2 ⟨hx, hxs⟩⟩, curve_eq P hs _⟩

/-- The flat surface of a pattern is the union of the discs of its official curves. -/
theorem discSpace_eq_setOf (P : K.Pattern) : P.discSpace =
    {q | ∃ t ∈ toComplex K, t.card = 4 ∧ ∃ x ∈ P.pts, x.1 ⊆ t ∧
      q ∈ curveDisc t (NormalSurface.curve (toArcPattern P) t x)} := by
  ext q
  simp only [discSpace_eq, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, C, hC, hq⟩
    obtain ⟨x, rfl⟩ := (mem_curvesIn ht).1 hC
    obtain ⟨hx, hxt⟩ := mem_filter.1 x.2
    exact ⟨t, (mem_tets_iff.1 ht).1, (mem_tets_iff.1 ht).2, x, hx, hxt, curve_eq P ht x ▸ hq⟩
  · rintro ⟨t, ht, h4, x, hx, hxt, hq⟩
    have hs : t ∈ K.tets := mem_tets_iff.2 ⟨ht, h4⟩
    exact ⟨t, hs, _, curve_mem_curvesIn P hs hx hxt, hq⟩

/-- **Surfaces.**  The flat surface of a reduced pattern is an official normal surface made of flat
triangles with this pattern, where the vertices are the standard basis vectors. -/
theorem isStraightSurface_discSpace (hR : P.IsReduced) :
    NormalSurface.IsStraightSurface (toArcPattern P) (fun a => Pi.single a (1 : ℝ))
      P.discSpace := by
  refine ⟨isNormal_of_isReduced hR, place, isPlacement_place P, curveDisc, fun t ht h4 => ?_,
    discSpace_eq_setOf P⟩
  have hs : t ∈ K.tets := mem_tets_iff.2 ⟨ht, h4⟩
  refine ⟨fun x hx hxt => isStraightDisc_curveDisc hR hs (curve_mem_curvesIn P hs hx hxt), ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
  rcases curve_eq_empty_or_mem P hs x with h | h
  · simp [Function.onFun, h, curveDisc_empty]
  · rcases curve_eq_empty_or_mem P hs y with h' | h'
    · simp [Function.onFun, h', curveDisc_empty]
    · exact hR.disjoint_curveDisc hs h h' hne

/-- **The surface of the proofs among the official ones.**  The flat surface of a reduced pattern is
the one union of flat discs, one for each official curve of the pattern, in which every square is
cut along the diagonal that is farther from the edge which the square cuts off. -/
theorem eq_discSpace_iff (hR : P.IsReduced) {S : Set (V → ℝ)} :
    S = P.discSpace ↔ ∃ D : Finset V → Finset (Finset V × ℤ) → Set (V → ℝ),
      (∀ t ∈ toComplex K, t.card = 4 → ∀ x ∈ P.pts, x.1 ⊆ t →
        IsBentDisc t (NormalSurface.curve (toArcPattern P) t x)
          (D t (NormalSurface.curve (toArcPattern P) t x))) ∧
      S = {q | ∃ t ∈ toComplex K, t.card = 4 ∧ ∃ x ∈ P.pts, x.1 ⊆ t ∧
        q ∈ D t (NormalSurface.curve (toArcPattern P) t x)} := by
  have key : ∀ {t}, t ∈ toComplex K → t.card = 4 → ∀ {x}, x ∈ P.pts → x.1 ⊆ t → ∀ {D},
      D = curveDisc t (NormalSurface.curve (toArcPattern P) t x) ↔
        IsBentDisc t (NormalSurface.curve (toArcPattern P) t x) D := fun ht h4 _ hx hxt _ =>
    have hs := mem_tets_iff.2 ⟨ht, h4⟩
    eq_curveDisc_iff hR hs (curve_mem_curvesIn P hs hx hxt)
  constructor
  · rintro rfl
    exact ⟨curveDisc, fun t ht h4 x hx hxt => (key ht h4 hx hxt).1 rfl, discSpace_eq_setOf P⟩
  · rintro ⟨D, hD, rfl⟩
    rw [discSpace_eq_setOf]
    ext q
    refine exists_congr fun t => and_congr_right fun ht => and_congr_right fun h4 =>
      exists_congr fun x => and_congr_right fun hx => and_congr_right fun hxt => ?_
    rw [(key ht h4 hx hxt).2 (hD t ht h4 x hx hxt)]

end Published2.Links.NormalPattern
