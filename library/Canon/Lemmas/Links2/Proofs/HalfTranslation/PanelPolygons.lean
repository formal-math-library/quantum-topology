/-
The panels of a gluing as polygons with sides that are glued in pairs.
-/
import Canon.Lemmas.Links2.PlanePolygon.Rectangle
import Canon.Lemmas.Links2.Proofs.HalfTranslation.PanelSides
import Canon.Published2.HalfTranslation.PolygonPresentation

/-!
# Panels as polygons

A gluing of panels gives every rectangle twice, once for each of two reversed darts.  One of them is
chosen.  The breaks on the boundary of the rectangle are taken as vertices of a polygon, so that its
sides are glued in pairs.  This is a polygonal presentation of a half-translation surface.

## Main definition

* `Published2.Links.PanelGluing.presentation`
-/

open Filter Set Topology
open Surface (Panels PanelShape)
open Published2.Polygon Published2.HalfTranslation

namespace Published2.Links.PanelGluing

variable {D : Type} [TopologicalSpace D] (P : Panels D)

/-- Every rectangle belongs to two darts, which are the reversals of each other. One of them, in
this set, stands for the rectangle. -/
def faces : Set D := {d | WellOrderingRel d (P.τ d)}

/-- Of two darts with the same rectangle one stands for it. -/
theorem mem_faces_τ {d : D} : P.τ d ∈ faces P ↔ d ∉ faces P := by
  rw [faces, mem_ofPred_eq, mem_ofPred_eq, P.τ_τ]
  refine ⟨fun h h' => asymm h h', fun h => ?_⟩
  rcases trichotomous_of WellOrderingRel d (P.τ d) with h' | h' | h'
  exacts [absurd h' h, absurd h'.symm (P.τ_ne d), h']

/-- The place on the boundary of the rectangle of `f` at the time `s`, when the boundary is run
through from the corner of `f`. The second half of the boundary is named after the reversed dart. -/
noncomputable def place (f : D) (s : ℝ) : D × ℝ :=
  if s < P.wid f + P.len f then (f, s) else (P.τ f, s - (P.wid f + P.len f))

variable {P}

/-- The places on the boundary are boundary points. -/
theorem place_mem {f : D} {s : ℝ} (hs : s ∈ Ico 0 (P.wid f + P.len f + (P.wid f + P.len f))) :
    (place P f s).2 ∈ Ico 0 (P.wid (place P f s).1 + P.len (place P f s).1) := by
  rw [place]
  split_ifs with h
  · exact ⟨hs.1, h⟩
  · rw [P.wid_τ, P.len_τ]
    exact ⟨sub_nonneg.2 (not_lt.1 h), by linarith [hs.2]⟩

/-- The boundary does not meet itself. -/
theorem place_injOn (f : D) :
    InjOn (place P f) (Ico 0 (P.wid f + P.len f + (P.wid f + P.len f))) := by
  intro s hs t ht h
  rw [place, place] at h
  split_ifs at h with h1 h2 h2
  · exact congrArg Prod.snd h
  · exact absurd (congrArg Prod.fst h).symm (P.τ_ne f)
  · exact absurd (congrArg Prod.fst h) (P.τ_ne f)
  · exact sub_left_injective (congrArg Prod.snd h)

/-- The boundary is run through at unit speed. -/
theorem place_add {f : D} {s x : ℝ} (hx : 0 ≤ x)
    (h : s < P.wid f + P.len f → s + x < P.wid f + P.len f) :
    place P f (s + x) = ((place P f s).1, (place P f s).2 + x) := by
  rw [place, place]
  split_ifs with h1 h2 h2
  · rfl
  · linarith
  · exact absurd (h h2) h1
  · exact Prod.ext rfl (by ring)

variable [Finite D] [DiscreteTopology D]

variable (P) in
/-- The boundary of a rectangle is broken at finitely many times. -/
theorem finite_times (f : D) : {s | s ∈ Ico 0 (P.wid f + P.len f + (P.wid f + P.len f)) ∧
    place P f s ∈ Subtype.val '' breaks P}.Finite := by
  refine Finite.of_finite_image (((finite_breaks P).image Subtype.val).subset ?_)
    ((place_injOn f).mono fun s hs => hs.1)
  rintro _ ⟨s, hs, rfl⟩
  exact hs.2

variable (P) in
/-- The times at which the boundary of a rectangle is broken. -/
noncomputable def times (f : D) : Finset ℝ := (finite_times P f).toFinset

/-- The boundary is broken at a time if its place then is a break. -/
theorem mem_times {f : D} {s : ℝ} : s ∈ times P f ↔
    s ∈ Ico 0 (P.wid f + P.len f + (P.wid f + P.len f)) ∧ place P f s ∈ Subtype.val '' breaks P :=
  (finite_times P f).mem_toFinset

/-- The boundary is broken at the corners. -/
theorem mem_times_of_quarters {f : D} {s : ℝ}
    (hs : s ∈ Ico 0 (P.wid f + P.len f + (P.wid f + P.len f)))
    (h : (place P f s).2 = 0 ∨ (place P f s).2 = P.wid (place P f s).1) : s ∈ times P f :=
  mem_times.2 ⟨hs, ⟨⟨_, place_mem hs⟩, .inr ⟨_, by simp [PanelShape.quarters, h], rfl⟩, rfl⟩⟩

/-- The times of the four corners. -/
theorem corners_mem_times (f : D) : 0 ∈ times P f ∧ P.wid f ∈ times P f ∧
    P.wid f + P.len f ∈ times P f ∧ P.wid f + P.len f + P.wid f ∈ times P f := by
  have hw := P.wid_pos f
  have hl := P.len_pos f
  refine ⟨mem_times_of_quarters ⟨le_rfl, by linarith⟩ ?_,
    mem_times_of_quarters ⟨hw.le, by linarith⟩ ?_,
    mem_times_of_quarters ⟨by linarith, by linarith⟩ ?_,
    mem_times_of_quarters ⟨by linarith, by linarith⟩ ?_⟩
  · simp [place, add_pos hw hl]
  · simp [place, hl]
  · simp [place]
  · simp [place, hw.not_gt, P.wid_τ]

variable (P) in
/-- The **sides** of the rectangles. -/
abbrev Sides : Type := Σ f : faces P, Fin (times P f).card

/-- The time at which a side starts. -/
noncomputable def start (s : Sides P) : ℝ := (times P s.1).orderEmbOfFin rfl s.2

/-- The time at which a side ends. -/
noncomputable def stop (s : Sides P) : ℝ :=
  stopTime (times P s.1) (P.wid s.1 + P.len s.1 + (P.wid s.1 + P.len s.1)) s.2

/-- The length of a side. -/
noncomputable def length (s : Sides P) : ℝ := stop s - start s

/-- A side starts at a break. -/
theorem start_mem (s : Sides P) : start s ∈ times P s.1 := Finset.orderEmbOfFin_mem _ _ _

/-- A side starts before it ends. -/
theorem start_lt_stop (s : Sides P) : start s < stop s :=
  lt_stopTime (fun _ ht => (mem_times.1 ht).1.2) _

/-- The break at which a side starts. -/
noncomputable def spot (s : Sides P) : P.Spot :=
  ⟨place P s.1 (start s), place_mem (mem_times.1 (start_mem s)).1⟩

/-- A side starts at a break. -/
theorem spot_mem_breaks (s : Sides P) : spot s ∈ breaks P := by
  obtain ⟨-, v, hv, h⟩ := mem_times.1 (start_mem s)
  rwa [show spot s = v from Subtype.ext h.symm]

omit [Finite D] [DiscreteTopology D] in
/-- The boundaries of two rectangles do not meet. -/
theorem eq_of_place_eq {f f' : faces P} {s t : ℝ} (h : place P f s = place P f' t) : f = f' := by
  have h1 (f : faces P) (s : ℝ) : (place P f s).1 = f ∨ (place P f s).1 = P.τ f := by
    rw [place]
    split_ifs <;> simp
  have h2 (f f' : faces P) : (f : D) ≠ P.τ f' := fun h => (mem_faces_τ P).1 (h ▸ f.2) f'.2
  refine Subtype.ext ?_
  rcases h1 f s with h3 | h3 <;> rcases h1 f' t with h4 | h4 <;> rw [h, h4] at h3
  · exact h3.symm
  · exact absurd h3.symm (h2 _ _)
  · exact absurd h3 (h2 _ _)
  · rw [← P.τ_τ f, ← h3, P.τ_τ]

/-- Different sides start at different breaks. -/
theorem spot_injective : Function.Injective (spot (P := P)) := by
  rintro ⟨f, i⟩ ⟨f', j⟩ h
  replace h := congrArg Subtype.val h
  obtain rfl := eq_of_place_eq h
  obtain rfl : i = j := ((times P f).orderEmbOfFin rfl).injective (place_injOn (f : D)
    (mem_times.1 (start_mem ⟨f, i⟩)).1 (mem_times.1 (start_mem ⟨f, j⟩)).1 h)
  rfl

omit [Finite D] [DiscreteTopology D] in
/-- Every boundary point lies on the boundary of a rectangle. -/
theorem exists_place_eq (u : P.Spot) : ∃ f : faces P,
    ∃ t ∈ Ico 0 (P.wid f + P.len f + (P.wid f + P.len f)), place P f t = u.1 := by
  obtain ⟨⟨d, a⟩, h0, h1⟩ := u
  simp only at h0 h1
  by_cases hd : d ∈ faces P
  · exact ⟨⟨d, hd⟩, a, ⟨h0, by simp only; linarith⟩, if_pos h1⟩
  · refine ⟨⟨P.τ d, (mem_faces_τ P).2 hd⟩, P.wid d + P.len d + a, ?_, ?_⟩
    · simp only [P.wid_τ, P.len_τ]
      exact ⟨by linarith, by linarith⟩
    · simp [place, P.wid_τ, P.len_τ, P.τ_τ, h0]

/-- A side starts at every break. -/
theorem exists_spot_eq {u : P.Spot} (hu : u ∈ breaks P) : ∃ s, spot s = u := by
  obtain ⟨f, t, ht, h⟩ := exists_place_eq u
  obtain ⟨i, rfl⟩ : t ∈ range ((times P f).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_times.2 ⟨ht, u, hu, h.symm⟩
  exact ⟨⟨f, i⟩, Subtype.ext h⟩

/-- A side that starts in the first half of the boundary ends there. -/
theorem stop_le {s : Sides P} (h : start s < P.wid s.1 + P.len s.1) :
    stop s ≤ P.wid s.1 + P.len s.1 :=
  (le_or_stopTime_le (corners_mem_times (s.1 : D)).2.2.1 s.2).resolve_left h.not_ge

/-- The sides of the rectangles are sides of the boundary between two breaks. -/
theorem isSide_spot (s : Sides P) : IsSide (spot s) ((spot s).1.2 + length s) := by
  rw [length]
  have h1 := start_lt_stop s
  have h2 := (mem_times.1 (start_mem s)).1
  have h3 : stop s ≤ P.wid s.1 + P.len s.1 + (P.wid s.1 + P.len s.1) := by
    rcases stopTime_mem (times P s.1) _ s.2 with h | h
    exacts [(mem_times.1 h).1.2.le, h.le]
  have h4 : start s < P.wid s.1 + P.len s.1 → stop s ≤ P.wid s.1 + P.len s.1 := stop_le
  refine ⟨spot_mem_breaks s, by linarith, ?_, fun w hw hw' hwb => ?_, fun w hw => ?_⟩
  · simp only [spot, place]
    split_ifs with h
    · simp only
      linarith [h4 h]
    · simp only [P.wid_τ, P.len_τ]
      linarith
  · have h5 : start s + (w.1.2 - (spot s).1.2) ∈ times P s.1 := by
      refine mem_times.2 ⟨⟨by linarith [h2.1, hw'.1], by linarith [hw'.2]⟩, w, hwb, ?_⟩
      rw [place_add (by linarith [hw'.1]) fun h => by linarith [h4 h, hw'.2]]
      exact Prod.ext hw (by simp [spot])
    rcases le_or_stopTime_le (M := P.wid s.1 + P.len s.1 + (P.wid s.1 + P.len s.1)) h5 s.2
      with h | h
    · linarith [hw'.1, show start s + (w.1.2 - (spot s).1.2) ≤ start s from h]
    · linarith [hw'.2, show stop s ≤ start s + (w.1.2 - (spot s).1.2) from h]
  · have h5 := w.2.2
    rw [hw] at h5
    have h6 : stop s < P.wid s.1 + P.len s.1 + (P.wid s.1 + P.len s.1) ∧
        (start s < P.wid s.1 + P.len s.1 → stop s < P.wid s.1 + P.len s.1) := by
      simp only [spot, place] at h5
      split_ifs at h5 with h
      · simp only at h5
        exact ⟨by linarith [h2.1], fun _ => by linarith⟩
      · simp only [P.wid_τ, P.len_τ] at h5
        exact ⟨by linarith, fun h' => absurd h' h⟩
    have h7 := place_add (sub_nonneg.2 h1.le) fun h => by linarith [h6.2 h]
    rw [add_sub_cancel] at h7
    obtain ⟨-, v, hv, h8⟩ := mem_times.1
      ((stopTime_mem (times P s.1) _ s.2).resolve_right h6.1.ne)
    rwa [show w = v from Subtype.ext (hw.trans (h7.symm.trans h8.symm))]

/-- Every side of a rectangle is glued to one. -/
theorem exists_pair (s : Sides P) : ∃ s' : Sides P,
    gluedPlace (spot s) = ((spot s').1.1, (spot s').1.2 + length s') ∧
      gluedPlace (spot s') = ((spot s).1.1, (spot s).1.2 + length s) ∧ length s' = length s := by
  obtain ⟨v, c, hv, h1, h2, h3⟩ := (isSide_spot s).exists_pair
  obtain ⟨s', rfl⟩ := exists_spot_eq hv.start_mem
  obtain rfl := hv.stop_eq (isSide_spot s')
  exact ⟨s', h1, h2, by linarith⟩

/-- The side to which a side is glued. -/
noncomputable def pair (s : Sides P) : Sides P := (exists_pair s).choose

/-- The two sides of a pair have the same length, and each is glued to the other backwards. -/
theorem pair_spec (s : Sides P) :
    gluedPlace (spot s) = ((spot (pair s)).1.1, (spot (pair s)).1.2 + length (pair s)) ∧
      gluedPlace (spot (pair s)) = ((spot s).1.1, (spot s).1.2 + length s) ∧
        length (pair s) = length s :=
  (exists_pair s).choose_spec

/-- The sides are glued in pairs. -/
theorem pair_pair (s : Sides P) : pair (pair s) = s := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((pair_spec (pair s)).1.symm.trans (pair_spec s).2.1)
  exact spot_injective (IsSide.eq (h2 ▸ isSide_spot (pair (pair s))) (isSide_spot s) h1)

/-- The rectangle of a dart as a polygon, with the breaks as vertices. -/
noncomputable abbrev rectangle (f : D) : Polygon ℂ (times P f).card :=
  inscribed (rectangleLoop (P.wid f) (P.len f)) (times P f)

variable (P) in
/-- The place in the plane of a boundary point, which is named by a dart and a distance. -/
noncomputable abbrev boundaryPoint (x : D × ℝ) : ℂ :=
  rectangleLoop (P.wid x.1) (P.len x.1) x.2

omit [Finite D] [DiscreteTopology D] in
/-- A side runs straight in the direction of the boundary at its start. -/
theorem IsSide.boundaryPoint_eq {u : P.Spot} {b x : ℝ} (h : IsSide u b) (hx : 0 ≤ x)
    (hxb : u.1.2 + x ≤ b) :
    boundaryPoint P (u.1.1, u.1.2 + x) = P.edge u + x * P.dir u := by
  simp only [boundaryPoint, rectangleLoop, PanelShape.edge, PanelShape.dir, ← h.le_wid_iff]
  have h1 := h.le
  rcases le_or_gt b (P.wid u.1.1) with h2 | h2
  · rw [if_pos (hxb.trans h2), if_pos h2, if_pos (h.lt.le.trans h2)]
    apply Complex.ext <;> simp
    ring
  · have h3 : P.wid u.1.1 ≤ u.1.2 := not_lt.1 (h.le_wid_iff.not.1 h2.not_ge)
    rw [if_neg h2.not_ge]
    split_ifs <;> first
      | (exfalso; linarith)
      | (apply Complex.ext <;> simp <;> linarith)

/-- The points of a side in the rectangle of a dart: they are named after this dart, or after the
reversed one, and then the rectangle has to be turned. -/
theorem rectangleLoop_start_add (s : Sides P) :
    ((spot s).1.1 = s.1 ∧ ∀ x ∈ Icc 0 (length s),
      rectangleLoop (P.wid s.1) (P.len s.1) (start s + x) =
        boundaryPoint P ((spot s).1.1, (spot s).1.2 + x)) ∨
    ((spot s).1.1 = P.τ s.1 ∧ ∀ x ∈ Icc 0 (length s),
      rectangleLoop (P.wid s.1) (P.len s.1) (start s + x) =
        P.corner s.1 - boundaryPoint P ((spot s).1.1, (spot s).1.2 + x)) := by
  have h := (isSide_spot s).le
  simp only [spot, place] at h ⊢
  split_ifs with h1
  · exact .inl ⟨rfl, fun x _ => rfl⟩
  · rw [if_neg h1] at h
    simp only [P.wid_τ, P.len_τ] at h
    refine .inr ⟨rfl, fun x hx => ?_⟩
    simp only [boundaryPoint, P.wid_τ, P.len_τ, PanelShape.corner]
    rw [← rectangleLoop_add (P.wid_pos _) (P.len_pos _)
      ⟨by linarith [hx.1], by linarith [hx.2, show length s = stop s - start s from rfl]⟩]
    ring_nf

/-- A side is run through at constant speed. -/
theorem edgePath_eq (s : Sides P) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (rectangle (P := P) s.1).edgePath ℝ s.2 x =
      rectangleLoop (P.wid s.1) (P.len s.1) (start s + x * length s) := by
  refine (edgePath_rectangle (P.wid_pos _) (P.len_pos _) (fun _ ht => (mem_times.1 ht).1)
    (corners_mem_times _).1 (corners_mem_times _).2.1 (corners_mem_times _).2.2.1
    (corners_mem_times _).2.2.2 s.2 hx).trans (congrArg _ ?_)
  rw [AffineMap.lineMap_apply_ring']
  exact add_comm _ _

/-- Sides have positive length. -/
theorem length_pos (s : Sides P) : 0 < length s := sub_pos.2 (start_lt_stop s)

/-- A side has the direction of the boundary at its start, up to a half turn. -/
theorem exists_edgePath_eq (s : Sides P) : ∃ σ : ℤˣ, ∀ t : ℝ,
    (rectangle (P := P) s.1).edgePath ℝ s.2 t = (rectangle (P := P) s.1).edgePath ℝ s.2 0 +
      t * (((σ : ℤ) : ℂ) * (length s * P.dir (spot s))) := by
  have h2 := length_pos s
  have h3 (σ : ℤˣ) (h : (rectangle (P := P) s.1).edgePath ℝ s.2 1 =
      (rectangle (P := P) s.1).edgePath ℝ s.2 0 + ((σ : ℤ) : ℂ) * (length s * P.dir (spot s))) :
      ∃ σ : ℤˣ, ∀ t : ℝ, (rectangle (P := P) s.1).edgePath ℝ s.2 t =
        (rectangle (P := P) s.1).edgePath ℝ s.2 0 +
          t * (((σ : ℤ) : ℂ) * (length s * P.dir (spot s))) := by
    refine ⟨σ, fun t => ?_⟩
    rw [← sub_eq_iff_eq_add'.2 h]
    simp [Polygon.edgePath, AffineMap.lineMap_apply, add_comm]
  have h4 (x : ℝ) (hx : x ∈ Icc 0 (length s)) := (isSide_spot s).boundaryPoint_eq hx.1
    (add_le_add_right hx.2 (spot s).1.2)
  have h5 : (0 : ℝ) ∈ Icc 0 (length s) := ⟨le_rfl, h2.le⟩
  have h6 : length s ∈ Icc 0 (length s) := ⟨h2.le, le_rfl⟩
  rcases rectangleLoop_start_add s with ⟨-, h7⟩ | ⟨-, h7⟩
  · refine h3 1 ?_
    rw [edgePath_eq s (x := 1) (by simp), edgePath_eq s (x := 0) (by simp), one_mul, zero_mul,
      h7 _ h5, h7 _ h6, h4 _ h5, h4 _ h6]
    simp
  · refine h3 (-1) ?_
    rw [edgePath_eq s (x := 1) (by simp), edgePath_eq s (x := 0) (by simp), one_mul, zero_mul,
      h7 _ h5, h7 _ h6, h4 _ h5, h4 _ h6]
    push_cast
    ring

/-- Two sides that are glued to each other are related by a translation or a half turn. -/
theorem exists_gluing (s : Sides P) : ∃ (σ : ℤˣ) (c : ℂ), ∀ t : ℝ,
    (rectangle (P := P) (pair s).1).edgePath ℝ (pair s).2 (1 - t) =
      ((σ : ℤ) : ℂ) * (rectangle (P := P) s.1).edgePath ℝ s.2 t + c := by
  obtain ⟨σ, hσ⟩ := exists_edgePath_eq s
  obtain ⟨σ', hσ'⟩ := exists_edgePath_eq (pair s)
  have h1 : P.dir (spot s) ^ 2 = P.dir (spot (pair s)) ^ 2 :=
    (isSide_spot (pair s)).dir_sq_eq (pair_spec s).1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤˣ, P.dir (spot (pair s)) = ((ρ : ℤ) : ℂ) * P.dir (spot s) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩]
  have hσσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine ⟨-(σ' * ρ * σ), (rectangle (P := P) (pair s).1).edgePath ℝ (pair s).2 0 +
    ((σ' : ℤ) : ℂ) * (length s * (((ρ : ℤ) : ℂ) * P.dir (spot s))) + ((σ' : ℤ) : ℂ) *
      ((ρ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) * (rectangle (P := P) s.1).edgePath ℝ s.2 0, fun t => ?_⟩
  rw [hσ', hσ t, (pair_spec s).2.2, hρ]
  push_cast
  linear_combination ((σ' : ℤ) : ℂ) * ((ρ : ℤ) : ℂ) * t * length s * P.dir (spot s) * hσσ

variable (P) in
/-- **The polygonal presentation of a gluing of panels.**  The polygons are the rectangles, with the
breaks on their boundaries as vertices. -/
noncomputable def presentation : PolygonPresentation where
  Face := faces P
  finite_face := inferInstance
  numSides f := (times P f).card
  polygon f := rectangle (P := P) f
  isSimple _ := isSimple_rectangle (P.wid_pos _) (P.len_pos _) (fun _ ht => (mem_times.1 ht).1)
    (corners_mem_times _).1 (corners_mem_times _).2.1 (corners_mem_times _).2.2.1
    (corners_mem_times _).2.2.2
  left_mem_inside _ := left_mem_inside_rectangle (P.wid_pos _) (P.len_pos _)
    (fun _ ht => (mem_times.1 ht).1) (corners_mem_times _).1 (corners_mem_times _).2.1
    (corners_mem_times _).2.2.1 (corners_mem_times _).2.2.2
  pair := pair
  pair_pair := pair_pair
  exists_gluing := exists_gluing

end Published2.Links.PanelGluing
