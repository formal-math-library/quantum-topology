/-
The webs inside a standard antiparallel bigon and inside its straight strands.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiMaps
import Canon.Lemmas.FloerLinks.Reidemeister.AntiStraightening
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveFoams

/-!
# Webs inside a standard antiparallel bigon

The resolutions with given choices at the bigon, the web without the circle and the resolution of
the straight strands have in the disc the segments of the standard pictures, whatever lies
outside, and all of them have the same points on and outside the rim.

* `FloerLinks.innerSegments_circle_congr`, `FloerLinks.outerSegments_circle`,
  `FloerLinks.rimPoints_circle`: the web without the circle.
* `FloerLinks.StandardAntiBigon.innerSegments_bigon`,
  `FloerLinks.StandardAntiBigon.innerSegments_strands`,
  `FloerLinks.StandardAntiBigon.innerSegments_circleWeb`: the segments inside.
* `FloerLinks.StandardAntiBigon.webSupport_eq`: the points on and outside the rim.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat

set_option maxSynthPendingDepth 3

section Circle

variable {D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool} (h : D.IsAntiBigon A B l)
  (hD : ∀ e, D.colour e = 1) {r : D.State} (hA : (r A : ℕ) = 0) (hB : (r B : ℕ) = 0)
  {U : Set (ℝ × ℝ)}

include h hD hA hB

/-- A piece is on the circle if its ends are two corners of the loop in a row. -/
theorem mem_bigonPieces_iff {x : D.Piece} (hx : D.pieceThickness r x ≠ 0) :
    x ∈ D.bigonPieces l false A B ↔
      ∃ j, D.pieceTail x = D.bigonLoop l false A B j ∧
        D.pieceHead x = D.bigonLoop l false A B (j + 1) := by
  constructor
  · intro hm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hm
    exact ⟨j, rfl, (h.bigonLoop_succ j).symm⟩
  · rintro ⟨j, ht, hh⟩
    rw [piece_eq_of_ends hx (h.thickness_get hD (IsAntiBigon.rung_smoothed hD hA hB).1
      (IsAntiBigon.rung_smoothed hD hA hB).2 j) ht (hh.trans (h.bigonLoop_succ j))]
    exact List.get_mem _ j

open Classical in
/-- The thickness without the circle, read off the ends. -/
theorem circleThickness_eq {x : D.Piece} (hx : D.pieceThickness r x ≠ 0) :
    IsAntiBigon.circleThickness A B l r x = D.pieceThickness r x -
      if ∃ j, D.pieceTail x = D.bigonLoop l false A B j ∧
        D.pieceHead x = D.bigonLoop l false A B (j + 1) then 1 else 0 := by
  unfold IsAntiBigon.circleThickness
  exact congrArg _ (if_congr (mem_bigonPieces_iff h hD hA hB hx) rfl rfl)

open Classical in
/-- **The segments inside of the web without the circle** are those of the resolution, one thinner
along the loop. -/
theorem mem_innerSegments_circle {s : (ℝ × ℝ) × (ℝ × ℝ) × ℕ} :
    s ∈ innerSegments U (D.pieceWeb (h.isThinning_circle hD hA hB)) ↔
      s.2.2 ≠ 0 ∧ ∃ w, (s.1, s.2.1, w) ∈ innerSegments U (D.resolution r) ∧ s.2.2 = w -
        if ∃ j, s.1 = D.bigonLoop l false A B j ∧ s.2.1 = D.bigonLoop l false A B (j + 1)
          then 1 else 0 := by
  constructor
  · rintro ⟨i, ht, hh, rfl⟩
    set x := D.supportAt (IsAntiBigon.circleThickness A B l r) i
    have hx0 : IsAntiBigon.circleThickness A B l r x ≠ 0 := thickness_supportAt i
    have hx : D.pieceThickness r x ≠ 0 := fun q =>
      hx0 ((h.isThinning_circle hD hA hB).vanish x q)
    exact ⟨hx0, _, mem_innerSegments_resolution.2 ⟨x, hx, ht, hh, rfl⟩,
      circleThickness_eq h hD hA hB hx⟩
  · obtain ⟨p, q, v⟩ := s
    rintro ⟨hv, w, hw, hs⟩
    obtain ⟨x, hx, ht, hh, e⟩ := mem_innerSegments_resolution.1 hw
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    dsimp only at hv hs
    rw [← circleThickness_eq h hD hA hB hx] at hs
    obtain ⟨i, hi⟩ :=
      exists_supportAt (g := IsAntiBigon.circleThickness A B l r) (x := x) (hs ▸ hv)
    refine ⟨i, ?_, ?_, ?_⟩
    · show D.pieceTail _ ∈ U
      rw [hi]; exact ht
    · show D.pieceHead _ ∈ U
      rw [hi]; exact hh
    · show _ = (D.pieceTail _, D.pieceHead _, IsAntiBigon.circleThickness A B l r _)
      rw [hi, hs]

/-- A piece with an end off a set that has the loop keeps its thickness. -/
theorem circleThickness_of_notMem {V : Set (ℝ × ℝ)}
    (hloop : ∀ j, D.bigonLoop l false A B j ∈ V) {x : D.Piece} (hx : D.pieceThickness r x ≠ 0)
    (hend : D.pieceTail x ∉ V ∨ D.pieceHead x ∉ V) :
    IsAntiBigon.circleThickness A B l r x = D.pieceThickness r x := by
  classical
  rw [circleThickness_eq h hD hA hB hx, if_neg, Nat.sub_zero]
  rintro ⟨j, ht, hh⟩
  rw [ht, hh] at hend
  exact hend.elim (fun q => q (hloop _)) fun q => q (hloop _)

/-- **The segments leaving a set that has the loop are kept.** -/
theorem outerSegments_circle (hloop : ∀ j, D.bigonLoop l false A B j ∈ U) :
    outerSegments U (D.pieceWeb (h.isThinning_circle hD hA hB)) =
      outerSegments U (D.resolution r) := by
  ext ⟨p, q⟩
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨a, ha, ha', -⟩ := ResolutionPieces.exists_segment D r _ fun e =>
      thickness_supportAt (g := IsAntiBigon.circleThickness A B l r) i
        ((h.isThinning_circle hD hA hB).vanish _ e)
    exact ⟨a, by rw [ha, ha']; exact hi, by rw [ha, ha']; exact he⟩
  · rintro ⟨a, ha, he⟩
    set x := D.pieceAt r a
    have h0 := D.pieceThickness_pieceAt r a
    obtain ⟨k, hk⟩ := exists_supportAt (g := IsAntiBigon.circleThickness A B l r) (x := x)
      (by rw [circleThickness_of_notMem h hD hA hB hloop h0 ha]; exact h0)
    refine ⟨k, ?_, ?_⟩
    · show D.pieceTail _ ∉ U ∨ D.pieceHead _ ∉ U
      rw [hk]; exact ha
    · show (p, q) = (D.pieceTail _, D.pieceHead _)
      rw [hk]; exact he

/-- **The ends on the edge of a set with the loop in its interior are kept.** -/
theorem rimPoints_circle (hloop : ∀ j, D.bigonLoop l false A B j ∈ interior U) :
    rimPoints U (D.pieceWeb (h.isThinning_circle hD hA hB)) = rimPoints U (D.resolution r) := by
  ext y
  refine and_congr_right fun hy => ⟨?_, ?_⟩
  · rintro ⟨s, hs, hys⟩
    obtain ⟨-, w, hw, -⟩ := (mem_innerSegments_circle h hD hA hB).1 hs
    exact ⟨_, hw, hys⟩
  · rintro ⟨s, hs, hys⟩
    obtain ⟨x, hx, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    have hend : D.pieceTail x ∉ interior U ∨ D.pieceHead x ∉ interior U :=
      hys.imp (fun (q : y = D.pieceTail x) hm => hy (q.symm ▸ hm))
        fun (q : y = D.pieceHead x) hm => hy (q.symm ▸ hm)
    have e := circleThickness_of_notMem h hD hA hB hloop hx hend
    rw [circleThickness_eq h hD hA hB hx] at e
    exact ⟨_, (mem_innerSegments_circle h hD hA hB).2 ⟨hx, _, hs, e.symm⟩, hys⟩

/-- **Equal resolutions inside and equal loops give equal webs without the circle inside.** -/
theorem innerSegments_circle_congr {F : DrawnDiagram} {A' B' : Fin F.numCrossings}
    (h' : F.IsAntiBigon A' B' l) (hF : ∀ e, F.colour e = 1) {s : F.State}
    (hA' : (s A' : ℕ) = 0) (hB' : (s B' : ℕ) = 0)
    (hloop : ∀ p q, (∃ j, p = D.bigonLoop l false A B j ∧ q = D.bigonLoop l false A B (j + 1)) ↔
      ∃ j, p = F.bigonLoop l false A' B' j ∧ q = F.bigonLoop l false A' B' (j + 1))
    (hin : innerSegments U (D.resolution r) = innerSegments U (F.resolution s)) :
    innerSegments U (D.pieceWeb (h.isThinning_circle hD hA hB)) =
      innerSegments U (F.pieceWeb (h'.isThinning_circle hF hA' hB')) := by
  classical
  ext x
  rw [mem_innerSegments_circle h hD hA hB, mem_innerSegments_circle h' hF hA' hB', hin]
  refine and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => ?_
  rw [if_congr (hloop x.1 x.2.1) rfl rfl]

end Circle

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc bigonNext strandNext InRound intPoint_mem_disc rimCorners
  rimCorners_not_mem intPoint_mem_interior convex_disc interior_disc_nonempty strictConvex_disc)

/-- The state of the standard bigon with given choices at the lower and at the upper crossing. -/
noncomputable abbrev standardState (l : Bool) (a : Fin 2 → Fin 2) : (bigon l false).State :=
  fun c => ⟨a c, by simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour]; omega⟩

/-- The thicknesses of the pieces of the standard bigon for given choices. -/
def pieceWeight (a : Fin 2 → Fin 2) : Fin 10 ⊕ Fin 2 × Fin 8 → ℕ :=
  Sum.elim (fun e => if e ∈ ([0, 2, 5, 7] : List (Fin 10)) then 0 else 1) fun x =>
    ladderLabel 1 1 (a x.1) x.2

/-- The pieces have these thicknesses. -/
theorem piece_weight (l : Bool) (a : Fin 2 → Fin 2) (x : (bigon l false).Piece) :
    (bigon l false).pieceThickness (standardState l a) x = pieceWeight a x := by
  rcases x with e | ⟨c, k⟩
  · change Fin 10 at e
    have key : ∀ (l : Bool) (e : Fin 10),
        (∀ c, overIndex l false c ≠ e ∧ underIndex l false c ≠ e) ↔
          e ∉ ([0, 2, 5, 7] : List (Fin 10)) := by
      decide +kernel
    have h : (bigon l false).IsPlain e ↔ e ∉ ([0, 2, 5, 7] : List (Fin 10)) := key l e
    by_cases he : e ∈ ([0, 2, 5, 7] : List (Fin 10))
    · exact (if_neg fun hp => h.1 hp he).trans (if_pos he).symm
    · exact (if_pos (h.2 he)).trans (if_neg he).symm
  · exact pieceThickness_ladder (fun _ => rfl) _ c k

/-- The pieces in the disc for given choices. -/
def insidePieces (l : Bool) (a : Fin 2 → Fin 2) : Finset (Fin 10 ⊕ Fin 2 × Fin 8) :=
  Finset.univ.filter fun x =>
    pieceWeight a x ≠ 0 ∧ InRound (pieceEnds l false x).1 ∧ InRound (pieceEnds l false x).2

/-- The ends on the rim are the four corners, whatever the choices. -/
theorem rim_table : ∀ (l : Bool) (a : Fin 2 → Fin 2),
    (∀ x ∈ insidePieces l a, ∀ z ∈ [(pieceEnds l false x).1, (pieceEnds l false x).2],
      (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 < 400 ∨ z ∈ rimCorners) ∧
    ∀ z ∈ rimCorners, ∃ x ∈ insidePieces l a,
      z = (pieceEnds l false x).1 ∨ z = (pieceEnds l false x).2 := by
  have near : ∀ (l : Bool) (x : Fin 10 ⊕ Fin 2 × Fin 8),
      InRound (pieceEnds l false x).1 → InRound (pieceEnds l false x).2 →
      ∀ z ∈ [(pieceEnds l false x).1, (pieceEnds l false x).2],
        (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 < 400 ∨ z ∈ rimCorners := by
    decide +kernel
  -- at a corner only the choice at its crossing matters
  have hit : ∀ l : Bool, ∀ z ∈ rimCorners, ∃ c : Fin 2, ∀ v : Fin 2, ∃ j : Fin 8,
      (z = (pieceEnds l false (.inr (c, j))).1 ∨ z = (pieceEnds l false (.inr (c, j))).2) ∧
      ladderLabel 1 1 v j ≠ 0 ∧ InRound (pieceEnds l false (.inr (c, j))).1 ∧
      InRound (pieceEnds l false (.inr (c, j))).2 := by
    decide +kernel
  intro l a
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨-, -, h₁, h₂⟩ := Finset.mem_filter.1 hx
    exact near l x h₁ h₂
  · obtain ⟨c, hc⟩ := hit l z hz
    obtain ⟨j, hj, hw⟩ := hc (a c)
    exact ⟨.inr (c, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, hj⟩

/-- The same for the straight strands. -/
theorem rim_table_strands : ∀ l : Bool,
    (∀ e : Fin 18, InRound (strandPoints l e) → InRound (strandPoints l (strandNext e)) →
      ∀ z ∈ [strandPoints l e, strandPoints l (strandNext e)],
        (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 < 400 ∨ z ∈ rimCorners) ∧
    ∀ z ∈ rimCorners, ∃ e : Fin 18,
      (InRound (strandPoints l e) ∧ InRound (strandPoints l (strandNext e))) ∧
        (z = strandPoints l e ∨ z = strandPoints l (strandNext e)) := by
  have near : ∀ l : Bool, ∀ e : Fin 18, InRound (strandPoints l e) →
      InRound (strandPoints l (strandNext e)) →
      ∀ z ∈ [strandPoints l e, strandPoints l (strandNext e)],
        (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 < 400 ∨ z ∈ rimCorners := by
    decide +kernel
  have hit : ∀ l : Bool, ∀ z ∈ rimCorners, ∃ e : Fin 18,
      (z = strandPoints l e ∨ z = strandPoints l (strandNext e)) ∧
        InRound (strandPoints l e) ∧ InRound (strandPoints l (strandNext e)) := by
    decide +kernel
  exact fun l => ⟨near l, fun z hz => (hit l z hz).imp fun _ => And.symm⟩

/-- **The ends on the rim of the standard bigon.** -/
theorem rimPoints_standard (l : Bool) (a : Fin 2 → Fin 2) :
    rimPoints disc ((bigon l false).resolution (standardState l a)) =
      intPoint '' {z | z ∈ rimCorners} := by
  obtain ⟨hsub, hsur⟩ := rim_table l a
  ext y
  constructor
  · rintro ⟨hy, s, hs, hys⟩
    obtain ⟨x, hx, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    rw [piece_weight] at hx
    rw [(piece_ends l false x).1, intPoint_mem_disc] at ht
    rw [(piece_ends l false x).2, intPoint_mem_disc] at hh
    simp only [(piece_ends l false x).1, (piece_ends l false x).2] at hys
    rcases hys with q | q <;> subst q
    · exact ⟨_, (hsub x (by simp [insidePieces, hx, ht, hh]) _ (by simp)).resolve_left fun k =>
        hy (intPoint_mem_interior k), rfl⟩
    · exact ⟨_, (hsub x (by simp [insidePieces, hx, ht, hh]) _ (by simp)).resolve_left fun k =>
        hy (intPoint_mem_interior k), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hmem, hzx⟩ := hsur z hz
    obtain ⟨hx, ht, hh⟩ := (Finset.mem_filter.1 hmem).2
    refine ⟨rimCorners_not_mem z hz, _, mem_innerSegments_resolution.2
      ⟨x, by rwa [piece_weight], by rwa [(piece_ends l false x).1, intPoint_mem_disc],
        by rwa [(piece_ends l false x).2, intPoint_mem_disc], rfl⟩, ?_⟩
    rw [(piece_ends l false x).1, (piece_ends l false x).2]
    exact hzx.imp (congrArg intPoint) (congrArg intPoint)

/-- **The ends on the rim of the straight strands.** -/
theorem rimPoints_standard_strands (l : Bool) (r : (strands l).State) :
    rimPoints disc ((strands l).resolution r) = intPoint '' {z | z ∈ rimCorners} := by
  obtain ⟨hsub, hsur⟩ := rim_table_strands l
  ext y
  constructor
  · rintro ⟨hy, s, hs, hys⟩
    obtain ⟨x, -, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    rcases x with e | ⟨c, -⟩
    · rcases hys with q | q <;> subst q
      · exact ⟨_, (hsub e ((intPoint_mem_disc _).1 ht) ((intPoint_mem_disc _).1 hh) _
          (by simp)).resolve_left fun k => hy (intPoint_mem_interior k), rfl⟩
      · exact ⟨_, (hsub e ((intPoint_mem_disc _).1 ht) ((intPoint_mem_disc _).1 hh) _
          (by simp)).resolve_left fun k => hy (intPoint_mem_interior k), rfl⟩
    · exact c.elim0
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨e, ⟨ht, hh⟩, hzx⟩ := hsur z hz
    exact ⟨rimCorners_not_mem z hz, _, mem_innerSegments_resolution.2
      ⟨.inl e, by rw [(strand_piece l r (.inl e)).2.2]; exact one_ne_zero,
        (intPoint_mem_disc _).2 ht, (intPoint_mem_disc _).2 hh, rfl⟩,
      hzx.imp (congrArg intPoint) (congrArg intPoint)⟩

variable {E E' : DrawnDiagram} {m : ℕ} {l : Bool}

/-- A diagram fitting the disc has its resolutions clear outside. -/
theorem isClearOutside_fits {D : DrawnDiagram} (hf : FitsDisc D disc m) (r : D.State) :
    IsClearOutside disc (D.resolution r) :=
  isClearOutside_resolution convex_disc interior_disc_nonempty hf
    (hasClearSegments_of_strictConvex strictConvex_disc hf) r

/-- So are webs made of its pieces. -/
theorem isClearOutside_fits_pieceWeb {D : DrawnDiagram} (hf : FitsDisc D disc m)
    {g : D.Piece → ℕ} {r : D.State} (hg : D.IsThinning r g) :
    IsClearOutside disc (D.pieceWeb hg) :=
  isClearOutside_of_pieces convex_disc interior_disc_nonempty hf
    (hasClearSegments_of_strictConvex strictConvex_disc hf) fun _ => ⟨_, rfl, rfl⟩

/-- **The segments inside of the straight strands.** -/
theorem innerSegments_strands (hs : SameInside (strands l) E disc 0 m) (hf : FitsDisc E disc m)
    (hu : E.IsUncoloured) (r : E.State) (r₀ : (strands l).State) :
    innerSegments disc (E.resolution r) = innerSegments disc ((strands l).resolution r₀) :=
  (innerSegments_resolution_congr convex_disc interior_disc_nonempty (fun _ => rfl) hu hs
    (fitsDisc_strands l) hf r₀ r fun i => by
      rw [innerState, innerState, dif_neg (by simp),
        dif_neg (by have := numCrossings_strands hs; omega)]).symm

section Bigon

variable (hs' : SameInside (bigon l false) E' disc 0 m) (hf' : FitsDisc E' disc m)
  (hu' : E'.IsUncoloured)
include hs' hf'

/-- The corners of the cycles are interior. -/
theorem bigonLoop_mem_interior (thick : Bool)
    (j : Fin (E'.bigonPieces l thick (crossingAt hs' 0) (crossingAt hs' 1)).length) :
    E'.bigonLoop l thick (crossingAt hs' 0) (crossingAt hs' 1) j ∈ interior disc := by
  rw [bigonLoop_eq hs' convex_disc interior_disc_nonempty hf' thick j]
  have key : ∀ (l thick : Bool), ∀ p ∈ loopPoints l thick,
      (p.1 - 12) ^ 2 + (p.2 - 16) ^ 2 < (400 : ℤ) := by
    decide +kernel
  exact intPoint_mem_interior (key l thick _ (List.get_mem _ _))

/-- The sides of the loop are those of the polygon. -/
theorem bigonLoop_sides (p q : ℝ × ℝ) :
    (∃ j, p = E'.bigonLoop l false (crossingAt hs' 0) (crossingAt hs' 1) j ∧
        q = E'.bigonLoop l false (crossingAt hs' 0) (crossingAt hs' 1) (j + 1)) ↔
      ∃ j, p = intPoint ((loopPoints l false).get j) ∧
        q = intPoint ((loopPoints l false).get (j + 1)) := by
  have key : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (P : Fin n → ℝ × ℝ)
      (P' : Fin n' → ℝ × ℝ), (∀ j, P j = P' (Fin.cast e j)) →
      ((∃ j, p = P j ∧ q = P (j + 1)) ↔ ∃ j, p = P' j ∧ q = P' (j + 1)) := by
    rintro n n' _ _ rfl P P' h
    rw [show P = P' from funext h]
  exact key (length_bigonPieces hs' convex_disc interior_disc_nonempty hf' false) _ _
    (bigonLoop_eq hs' convex_disc interior_disc_nonempty hf' false)

include hu'

/-- **The segments inside of a standard bigon** are known from the choices at its crossings. -/
theorem innerSegments_bigon (R : E'.State) (a : Fin 2 → Fin 2)
    (h : ∀ c, (R (crossingAt hs' c) : ℕ) = a c) :
    innerSegments disc (E'.resolution R) =
      innerSegments disc ((bigon l false).resolution (standardState l a)) := by
  have hnum := numCrossings_bigon hs'
  refine (innerSegments_resolution_congr convex_disc interior_disc_nonempty (fun _ => rfl) hu' hs'
    (fitsDisc_bigon l false) hf' (standardState l a) R fun i => ?_).symm
  rw [innerState, innerState]
  by_cases hi : i < 2
  · rw [dif_pos (by simpa using hi), dif_pos (by omega)]
    have := h ⟨i, hi⟩
    rw [show crossingAt hs' ⟨i, hi⟩ = ⟨m + i, by omega⟩ from rfl] at this
    rw [this]
    exact congrArg (fun c => (a c : ℕ)) (Fin.ext (Nat.zero_add i))
  · rw [dif_neg (by simpa using hi), dif_neg (by omega)]

/-- The ends on the rim of a standard bigon. -/
theorem rimPoints_bigon (R : E'.State) :
    rimPoints disc (E'.resolution R) = intPoint '' {z | z ∈ rimCorners} := by
  have hlt : ∀ c, (R (crossingAt hs' c) : ℕ) < 2 := fun c => by
    have := (R (crossingAt hs' c)).isLt
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hu' _] at this
    omega
  unfold rimPoints
  rw [innerSegments_bigon hs' hf' hu' R (fun c => ⟨_, hlt c⟩) fun _ => rfl]
  exact rimPoints_standard l _

end Bigon

section Pair

variable (hA : AgreeOutside E E' disc m) (hs : SameInside (strands l) E disc 0 m)
  (hs' : SameInside (bigon l false) E' disc 0 m) (o : Fin E.numCrossings → Fin 2)

/-- The standard pair, with nothing else. -/
noncomputable abbrev standardStraightening (l : Bool) :
    BigonStraightening (strands l) (bigon l false)
      (crossingAt (sameInside_refl (bigon l false) disc 0) 0)
      (crossingAt (sameInside_refl (bigon l false) disc 0) 1) l :=
  straightening (agreeOutside l false) (sameInside_refl (strands l) disc 0)
    (sameInside_refl (bigon l false) disc 0)

/-- The web without the circle of the standard bigon. -/
noncomputable abbrev standardCircleWeb (l : Bool) : PlaneWeb :=
  AntiSquare.circleWeb (standardStraightening l) (fun _ => rfl) Fin.elim0

/-- The choice at the bigon of a state over the straightening. -/
theorem val_choice_crossingAt (a : Fin 2 → Fin 2) (c : Fin 2) :
    (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a (crossingAt hs' c) : ℕ) =
      a c := by
  have h := AntiSquare.val_choice (straightening hA hs hs') hA.2.2.2.2.1 o a
  fin_cases c
  exacts [h 0, h 1]

/-- **The segments inside of the web without the circle.** -/
theorem innerSegments_circleWeb :
    innerSegments disc (AntiSquare.circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o) =
      innerSegments disc (standardCircleWeb l) := by
  have hf' := hA.2.2.2.2.2.2.1
  have hv := AntiSquare.val_choice (straightening hA hs hs') hA.2.2.2.2.1 o ![0, 0]
  have hv₀ := AntiSquare.val_choice (standardStraightening l) (fun _ => rfl) Fin.elim0 ![0, 0]
  refine innerSegments_circle_congr (straightening hA hs hs').bigon hA.2.2.2.2.1 (hv 0) (hv 1)
    (standardStraightening l).bigon (fun _ => rfl) (hv₀ 0) (hv₀ 1)
    (fun p q => (bigonLoop_sides hs' hf' p q).trans
      (bigonLoop_sides (sameInside_refl (bigon l false) disc 0) (fitsDisc_bigon l false) p q).symm)
    ?_
  rw [innerSegments_bigon hs' hf' hA.2.2.2.2.1 _ ![0, 0] (val_choice_crossingAt hA hs hs' o _),
    innerSegments_bigon (sameInside_refl (bigon l false) disc 0) (fitsDisc_bigon l false)
      (fun _ => rfl) _ ![0, 0]
      (val_choice_crossingAt (agreeOutside l false) (sameInside_refl (strands l) disc 0)
        (sameInside_refl (bigon l false) disc 0) Fin.elim0 _)]

/-- The resolutions over one choice outside agree outside. -/
theorem sameOuter_choice (a : Fin 2 → Fin 2) :
    SameOuter E E' m
      (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)
      (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a) :=
  sameOuter_of_forall hs hs' fun d =>
    AntiSquare.val_choice_crossing (straightening hA hs hs') hA.2.2.2.2.1 o a d

/-- Their segments that leave the disc are the same. -/
theorem outerSegments_choice (a : Fin 2 → Fin 2) :
    outerSegments disc (E'.resolution
        (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a)) =
      outerSegments disc (E.resolution
        (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)) :=
  (outerSegments_resolution_congr hA _ _ (sameOuter_choice hA hs hs' o a)).symm

/-- So are those of the web without the circle. -/
theorem outerSegments_circleWeb :
    outerSegments disc (AntiSquare.circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o) =
      outerSegments disc (E.resolution
        (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)) :=
  (outerSegments_circle (straightening hA hs hs').bigon hA.2.2.2.2.1
    (AntiSquare.val_choice (straightening hA hs hs') hA.2.2.2.2.1 o ![0, 0] 0)
    (AntiSquare.val_choice (straightening hA hs hs') hA.2.2.2.2.1 o ![0, 0] 1) fun j =>
    interior_subset (bigonLoop_mem_interior hs' hA.2.2.2.2.2.2.1 false j)).trans
      (outerSegments_choice hA hs hs' o ![0, 0])

/-- **The webs over one choice outside have the same points on and outside the rim.** -/
theorem webSupport_eq :
    (∀ a, webSupport (E'.resolution
          (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a)) \ interior disc =
        webSupport (E.resolution
          (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)) \ interior disc) ∧
      webSupport (AntiSquare.circleWeb (straightening hA hs hs') hA.2.2.2.2.1 o) \ interior disc =
        webSupport (E.resolution
          (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)) \ interior disc := by
  have hrim : rimPoints disc (E.resolution
      (AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o)) =
        intPoint '' {z | z ∈ rimCorners} := by
    unfold rimPoints
    rw [innerSegments_strands hs hA.2.2.2.2.2.1 hA.2.2.2.1 _ fun c => c.elim0]
    exact rimPoints_standard_strands l _
  refine ⟨fun a => webSupport_sdiff_interior_eq strictConvex_disc
    (outerSegments_choice hA hs hs' o a)
    ((rimPoints_bigon hs' hA.2.2.2.2.2.2.1 hA.2.2.2.2.1 _).trans hrim.symm),
    webSupport_sdiff_interior_eq strictConvex_disc (outerSegments_circleWeb hA hs hs' o) ?_⟩
  have hv := AntiSquare.val_choice (straightening hA hs hs') hA.2.2.2.2.1 o ![0, 0]
  exact ((rimPoints_circle (straightening hA hs hs').bigon hA.2.2.2.2.1 (hv 0) (hv 1) fun j =>
    bigonLoop_mem_interior hs' hA.2.2.2.2.2.2.1 false j).trans (rimPoints_bigon hs' hA.2.2.2.2.2.2.1 hA.2.2.2.2.1 _)).trans hrim.symm

end Pair

end StandardAntiBigon

end FloerLinks
