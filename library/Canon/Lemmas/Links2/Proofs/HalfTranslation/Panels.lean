/-
Surfaces glued from rectangular panels, as surfaces glued from polygons.
-/
import Canon.Lemmas.Links2.HalfTranslation.PolygonPresentation
import Canon.Lemmas.Links2.Proofs.HalfTranslation.PanelPolygons

/-!
# Surfaces glued from panels

The surfaces that the proofs glue from rectangular panels are official half-translation surfaces,
glued from polygons: the polygons are the panels.

## Main result

* `Published2.Links.HalfTranslation.exists_polygonPresentation`
-/

open Filter Set Topology
open Surface (Panels PanelShape)
open Published2.Polygon Published2.HalfTranslation

namespace Published2.Links.PanelGluing

variable {D : Type} [TopologicalSpace D] {P : Panels D} [Finite D] [DiscreteTopology D]

/-- The polygons are the panels. -/
theorem region_presentation (f : faces P) : (presentation P).region f = {z | P.InPanel (f, z)} :=
  inside_union_boundary_rectangle (P.wid_pos _) (P.len_pos _) (fun _ ht => (mem_times.1 ht).1)
    (corners_mem_times _).1 (corners_mem_times _).2.1 (corners_mem_times _).2.2.1
    (corners_mem_times _).2.2.2

/-- A point of a polygon as a point of a panel. -/
def toPoint (a : Σ f, (presentation P).region f) : P.Point :=
  ⟨(a.1.1, a.2), (region_presentation a.1).subset a.2.2⟩

/-- The polygons have the topology of the panels. -/
theorem continuous_toPoint : Continuous (toPoint (P := P)) := by
  refine continuous_sigma fun f => IsInducing.subtypeVal.continuous_iff.2 ?_
  exact (continuous_const (y := (f : faces P).1)).prodMk continuous_subtype_val

/-- Every point of a panel belongs to a polygon, perhaps after a half turn. -/
theorem exists_toPoint_eq (p : P.Point) : ∃ a, toPoint a = p ∨ toPoint a = P.turn p := by
  by_cases h : p.1.1 ∈ faces P
  · exact ⟨⟨⟨p.1.1, h⟩, p.1.2, (region_presentation _).superset p.2⟩, .inl rfl⟩
  · exact ⟨⟨⟨P.τ p.1.1, (mem_faces_τ P).2 h⟩, _, (region_presentation _).superset (P.turn p).2⟩,
      .inr rfl⟩

/-- No two points of polygons are the same point of a panel, not even after a half turn. -/
theorem eq_of_toPoint {a b : Σ f, (presentation P).region f}
    (h : toPoint a = toPoint b ∨ toPoint a = P.turn (toPoint b)) : a = b := by
  obtain ⟨f, z⟩ := a
  obtain ⟨f', z'⟩ := b
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain rfl : f = f' := Subtype.ext h1
    exact congrArg (Sigma.mk f) (Subtype.ext (h2 : (z : ℂ) = z'))
  · have h1 : (f : faces P).1 = P.τ (f' : faces P).1 := congrArg (fun p => p.1.1) h
    exact absurd f'.2 ((mem_faces_τ P).1 (h1 ▸ f.2))

omit [Finite D] [DiscreteTopology D] in
/-- The place of a boundary point in the plane. -/
theorem boundaryPoint_eq_edge (v : P.Spot) : boundaryPoint P v.1 = P.edge v := by
  have h := v.2.2
  rw [boundaryPoint, rectangleLoop, PanelShape.edge]
  split_ifs <;> first
    | rfl
    | (exfalso; linarith)

omit [Finite D] [DiscreteTopology D] in
/-- The place of a boundary point, seen from the points before it, is the point itself or the turned
one. -/
theorem exists_eq_backPlace (v : P.Spot) : ∃ p : P.Point,
    p.1 = ((backPlace P.toPanelShape v).1, boundaryPoint P (backPlace P.toPanelShape v)) ∧
      (p = P.spotPoint v ∨ p = P.turn (P.spotPoint v)) := by
  rw [backPlace]
  split_ifs with h0
  · refine ⟨_, Prod.ext rfl ?_, .inr rfl⟩
    change P.corner v.1.1 - P.edge v = _
    rw [boundaryPoint, P.wid_τ, P.len_τ,
      rectangleLoop_bottom (by linarith [P.len_pos v.1.1]) le_rfl, PanelShape.edge, h0,
      if_pos (P.wid_pos _).le, PanelShape.corner]
    apply Complex.ext <;> simp
  · exact ⟨_, Prod.ext rfl (boundaryPoint_eq_edge v).symm, .inl rfl⟩

/-- The points of a side, as points of the panels. -/
theorem toPoint_sidePoint (s : Sides P) (t : unitInterval) {p : P.Point}
    (h : p.1 = ((spot s).1.1, boundaryPoint P ((spot s).1.1, (spot s).1.2 + t * length s))) :
    toPoint ((presentation P).sidePoint s t) = p ∨
      toPoint ((presentation P).sidePoint s t) = P.turn p := by
  have h1 : (toPoint ((presentation P).sidePoint s t)).1 =
      ((s.1 : D), rectangleLoop (P.wid s.1) (P.len s.1) (start s + t * length s)) :=
    Prod.ext rfl (edgePath_eq s t.2)
  have hx : t * length s ∈ Icc 0 (length s) := ⟨mul_nonneg t.2.1 (length_pos s).le,
    mul_le_of_le_one_left (length_pos s).le t.2.2⟩
  rcases rectangleLoop_start_add s with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl (Subtype.ext (h1.trans ((Prod.ext h2.symm (h3 _ hx)).trans h.symm)))
  · refine .inr (Subtype.ext (h1.trans ?_))
    change _ = P.turnFun p.1
    rw [h, PanelShape.turnFun]
    refine Prod.ext ?_ ((h3 _ hx).trans ?_)
    · simp only [h2, P.τ_τ]
    · simp only [h2, P.corner_τ]

/-- A point of a side is glued to the point that follows it in the gluing of the panels. -/
theorem exists_toPoint_sidePoint (s : Sides P) {t : unitInterval} {w : P.Spot}
    (ht : t ≠ 1) (hw : w.1 = ((spot s).1.1, (spot s).1.2 + t * length s)) :
    (toPoint ((presentation P).sidePoint s t) = P.spotPoint w ∨
      toPoint ((presentation P).sidePoint s t) = P.turn (P.spotPoint w)) ∧
    (toPoint ((presentation P).sidePoint (pair s) (unitInterval.symm t)) = P.spotPoint (P.succ w) ∨
      toPoint ((presentation P).sidePoint (pair s) (unitInterval.symm t)) =
        P.turn (P.spotPoint (P.succ w))) := by
  have ht' : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => ht (Subtype.ext h)
  have h0 := length_pos s
  have hd : w.1.1 = (spot s).1.1 := by rw [hw]
  refine ⟨toPoint_sidePoint s t (Prod.ext hd (by rw [← hw, boundaryPoint_eq_edge]; rfl)), ?_⟩
  obtain ⟨p, hp, hp'⟩ := exists_eq_backPlace (P.succ w)
  have h1 : backPlace P.toPanelShape (P.succ w) = ((spot (pair s)).1.1,
      (spot (pair s)).1.2 + unitInterval.symm t * length (pair s)) := by
    refine ((isSide_spot s).gluedPlace_eq hd ?_).trans ?_
    · rw [hw]
      exact ⟨by simpa using mul_nonneg t.2.1 h0.le, by simpa using mul_lt_of_lt_one_left h0 ht'⟩
    · rw [(pair_spec s).1, hw, (pair_spec s).2.2, unitInterval.coe_symm_eq]
      exact Prod.ext rfl (by ring)
  rw [h1] at hp
  have h2 := toPoint_sidePoint (pair s) (unitInterval.symm t) hp
  rcases hp' with rfl | rfl
  · exact h2
  · rw [P.turn_turn] at h2
    exact h2.symm

/-- Every boundary point lies on a side. -/
theorem exists_sidePoint (w : P.Spot) : ∃ (s : Sides P) (t : unitInterval), t ≠ 1 ∧
    w.1 = ((spot s).1.1, (spot s).1.2 + t * length s) := by
  obtain ⟨f, r, hr, h⟩ := exists_place_eq w
  obtain ⟨i, hi⟩ := exists_mem_Ico (corners_mem_times (f : D)).1 hr
  let s : Sides P := ⟨f, i⟩
  have h0 := length_pos s
  have h1 : start s ≤ r := hi.1
  have h2 : r < stop s := hi.2
  have hi' : r - start s < length s := sub_lt_sub_right h2 _
  refine ⟨s, ⟨(r - start s) / length s, div_nonneg (sub_nonneg.2 h1) h0.le,
    (div_le_one h0).2 hi'.le⟩, fun h => ?_, ?_⟩
  · exact hi'.ne ((div_eq_one_iff_eq h0.ne').1 (congrArg Subtype.val h))
  · rw [div_mul_cancel₀ _ h0.ne', ← h]
    have h3 := place_add (P := P) (f := (f : D)) (sub_nonneg.2 h1) fun h => by
      linarith [stop_le (s := s) h]
    rwa [add_sub_cancel] at h3

/-- The point of the surface of the presentation that comes from a point of a panel. -/
noncomputable def toSurface (p : P.Point) : (presentation P).Surface :=
  (presentation P).toSurface (exists_toPoint_eq p).choose

/-- It comes from the same point of a polygon. -/
theorem toSurface_eq {p : P.Point} {a : Σ f, (presentation P).region f}
    (h : toPoint a = p ∨ toPoint a = P.turn p) :
    toSurface p = (presentation P).toSurface a := by
  refine congrArg _ (eq_of_toPoint ?_)
  rcases (exists_toPoint_eq p).choose_spec with h1 | h1 <;> rcases h with h | h
  · exact .inl (h1.trans h.symm)
  · exact .inr (by rw [h1, h, P.turn_turn])
  · exact .inr (by rw [h1, h])
  · exact .inl (h1.trans h.symm)

/-- A point and the turned one are the same point of the surface. -/
theorem toSurface_turn (p : P.Point) : toSurface (P.turn p) = toSurface p := by
  refine (toSurface_eq ?_).trans (toSurface_eq (exists_toPoint_eq p).choose_spec).symm
  rw [P.turn_turn]
  exact (exists_toPoint_eq p).choose_spec.symm

/-- Points that follow each other in the gluing of the panels are glued in the presentation. -/
theorem toSurface_succ (w : P.Spot) :
    toSurface (P.spotPoint (P.succ w)) = toSurface (P.spotPoint w) := by
  obtain ⟨s, t, ht, hw⟩ := exists_sidePoint w
  obtain ⟨h1, h2⟩ := exists_toPoint_sidePoint s ht hw
  exact (toSurface_eq h2).trans
    ((PolygonPresentation.toSurface_pair (P := presentation P) s t).trans (toSurface_eq h1).symm)

/-- Points that are glued in the panels are glued in the presentation. -/
theorem toSurface_eq_of_rel {p q : P.Point} (h : P.rel p q) : toSurface p = toSurface q := by
  have key {p q : P.Point} (hi : P.IsInner p.1) (h : P.rel p q) : toSurface p = toSurface q := by
    rcases P.inner_rel p q hi h with rfl | rfl
    exacts [rfl, (toSurface_turn p).symm]
  rcases P.preimage_cases p with hi | ⟨u, hu⟩
  · exact key hi h
  rcases P.preimage_cases q with hi | ⟨v, hv⟩
  · exact (key hi (P.rel.symm h)).symm
  have hu' : toSurface p = toSurface (P.spotPoint u) ∧ P.pt p = P.pt (P.spotPoint u) := by
    rcases hu with rfl | rfl
    exacts [⟨rfl, rfl⟩, ⟨toSurface_turn _, P.pt_turn _⟩]
  have hv' : toSurface q = toSurface (P.spotPoint v) ∧ P.pt q = P.pt (P.spotPoint v) := by
    rcases hv with rfl | rfl
    exacts [⟨rfl, rfl⟩, ⟨toSurface_turn _, P.pt_turn _⟩]
  obtain ⟨n, rfl⟩ := P.exists_succ_iterate_eq (hu'.2.symm.trans ((P.pt_eq_pt.2 h).trans hv'.2))
  rw [hu'.1, hv'.1]
  clear hu hv hu' hv' h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', toSurface_succ, ih]

/-- Points that are glued in the presentation are glued in the panels. -/
theorem pt_toPoint_sidePoint (s : Sides P) (t : unitInterval) :
    P.pt (toPoint ((presentation P).sidePoint s t)) =
      P.pt (toPoint ((presentation P).sidePoint (pair s) (unitInterval.symm t))) := by
  have key (s : Sides P) {t : unitInterval} (ht : t ≠ 1) :
      P.pt (toPoint ((presentation P).sidePoint s t)) =
        P.pt (toPoint ((presentation P).sidePoint (pair s) (unitInterval.symm t))) := by
    have ht' : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => ht (Subtype.ext h)
    have h0 := length_pos s
    let w : P.Spot := ⟨((spot s).1.1, (spot s).1.2 + t * length s),
      add_nonneg (spot s).2.1 (mul_nonneg t.2.1 h0.le),
      (add_lt_add_right (mul_lt_of_lt_one_left h0 ht') _).trans_le (isSide_spot s).le⟩
    have hp {p q : P.Point} (h : p = q ∨ p = P.turn q) : P.pt p = P.pt q := by
      rcases h with rfl | rfl
      exacts [rfl, P.pt_turn _]
    obtain ⟨h1, h2⟩ := exists_toPoint_sidePoint s (w := w) ht rfl
    rw [hp h1, hp h2, P.pt_spotPoint_succ]
  by_cases ht : t = 1
  · subst ht
    have h := key (pair s) (t := 0) (by simp)
    rw [pair_pair, unitInterval.symm_zero] at h
    rw [unitInterval.symm_one, h]
  · exact key s ht

end Published2.Links.PanelGluing

namespace Published2.Links.HalfTranslation

open PanelGluing

variable {D : Type} [TopologicalSpace D] [Finite D] [DiscreteTopology D]

/-- **Gluings of panels are polygonal presentations.**  Every surface that the proofs glue from
rectangular panels has an official presentation by polygons, the panels themselves, and the
homeomorphism between the two glued surfaces is the identity on each of them. -/
theorem exists_polygonPresentation (P : Panels D) : ∃ (Q : PolygonPresentation) (d : Q.Face → D)
    (h : ∀ f, Q.region f = {z | P.InPanel (d f, z)}) (e : Q.Surface ≃ₜ P.Space),
    ∀ f (z : Q.region f), e (Q.toSurface ⟨f, z⟩) = P.pt ⟨(d f, z), (h f).subset z.2⟩ := by
  let F : (presentation P).Surface → P.Space := Quot.lift (fun a => P.pt (toPoint a)) (by
    rintro _ _ ⟨s, t, rfl, rfl⟩
    exact pt_toPoint_sidePoint s t)
  have hF : Continuous F := (presentation P).isQuotientMap_toSurface.continuous_iff.2
    (P.continuous_pt.comp continuous_toPoint)
  have hinj : Function.Injective F := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact (toSurface_eq (.inl rfl)).symm.trans
      ((toSurface_eq_of_rel (P.pt_eq_pt.1 h)).trans (toSurface_eq (.inl rfl)))
  have hsurj : Function.Surjective F := fun x => by
    obtain ⟨p, rfl⟩ := P.surjective_pt x
    obtain ⟨a, ha | ha⟩ := exists_toPoint_eq p
    exacts [⟨Quot.mk _ a, congrArg P.pt ha⟩,
      ⟨Quot.mk _ a, (congrArg P.pt ha).trans (P.pt_turn p)⟩]
  exact ⟨presentation P, Subtype.val, region_presentation,
    hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), fun f z => rfl⟩

end Published2.Links.HalfTranslation
