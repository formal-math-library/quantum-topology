/-
The webs of a standard parallel bigon inside its disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.CollapsedWebs
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveInside
import Canon.Lemmas.FoamCategories.Reidemeister.LoopFoams

/-!
# Webs of a standard parallel bigon

Inside the disc the webs of a standard bigon are known from the choices at its crossings.  Those of
the bigon smoothed at both are those of the straight strands, and all of them, the collapsed one
too, reach the edge of the disc in four corners only, so that they agree on and outside it.

* `FoamCat.webSupport_sdiff_interior_eq`: webs that agree on and outside a strictly convex disc.
* `FoamCat.StandardBigon.innerSegments_bigon`, `FoamCat.StandardBigon.innerSegments_strands`: the
  segments inside.
* `FoamCat.StandardBigon.rimPoints_bigon`, `FoamCat.StandardBigon.rimPoints_collapsed`: the four
  corners.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- The ends of segments inside of a web that are on the edge of the set. -/
def rimPoints (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set (ℝ × ℝ) :=
  {x | x ∉ interior U ∧ ∃ s ∈ innerSegments U Γ, x = s.1 ∨ x = s.2.1}

/-- **Webs with the same segments leaving a strictly convex set and the same ends on its edge have
the same points off its interior.** -/
theorem webSupport_sdiff_interior_eq {U : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U) {Γ Γ' : PlaneWeb}
    (hout : outerSegments U Γ = outerSegments U Γ') (hrim : rimPoints U Γ = rimPoints U Γ') :
    webSupport Γ \ interior U = webSupport Γ' \ interior U := by
  suffices key : ∀ {Γ Γ' : PlaneWeb}, outerSegments U Γ ⊆ outerSegments U Γ' →
      rimPoints U Γ ⊆ rimPoints U Γ' → webSupport Γ \ interior U ⊆ webSupport Γ' \ interior U from
    (key hout.le hrim.le).antisymm (key hout.ge hrim.ge)
  intro Γ Γ' hout hrim x hx
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx.1
  refine ⟨?_, hx.2⟩
  by_cases hin : Γ.tail e ∈ U ∧ Γ.head e ∈ U
  · rw [← insert_endpoints_openSegment] at he
    have hend : x = Γ.tail e ∨ x = Γ.head e := by
      rcases he with q | q | q
      · exact .inl q
      · exact .inr q
      · exact absurd (hU.openSegment_subset hin.1 hin.2 (Γ.tail_ne_head e) q) hx.2
    obtain ⟨-, s, ⟨f, -, -, rfl⟩, hs⟩ :=
      hrim (show x ∈ rimPoints U Γ from ⟨hx.2, _, ⟨e, hin.1, hin.2, rfl⟩, hend⟩)
    refine Set.mem_iUnion.2 ⟨f, ?_⟩
    rcases hs with q | q <;> rw [q]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  · obtain ⟨f, -, hf⟩ := hout (show (Γ.tail e, Γ.head e) ∈ _ from ⟨e, not_and_or.1 hin, rfl⟩)
    obtain ⟨q₁, q₂⟩ := Prod.mk.inj hf
    exact Set.mem_iUnion.2 ⟨f, by rw [← q₁, ← q₂]; exact he⟩

/-- The segments inside of a resolution are those of its pieces inside. -/
theorem mem_innerSegments_resolution {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {r : D.State}
    {s : (ℝ × ℝ) × (ℝ × ℝ) × ℕ} :
    s ∈ innerSegments U (D.resolution r) ↔ ∃ x, D.pieceThickness r x ≠ 0 ∧
      D.pieceTail x ∈ U ∧ D.pieceHead x ∈ U ∧
        s = (D.pieceTail x, D.pieceHead x, D.pieceThickness r x) := by
  constructor
  · rintro ⟨i, ht, hh, rfl⟩
    exact ⟨D.pieceAt r i, D.pieceThickness_pieceAt r i, ht, hh, rfl⟩
  · rintro ⟨x, hx, ht, hh, rfl⟩
    obtain ⟨i, it, ih, il⟩ := ResolutionPieces.exists_segment D r x hx
    exact ⟨i, by rwa [it], by rwa [ih],
      Prod.ext it.symm (Prod.ext ih.symm il.symm)⟩

/-- A piece with an end off the interior of a set that has the cycle is not on the cycle, so a
collapsed bigon has the same ends on the edge. -/
theorem rimPoints_pieceWeb {D : DrawnDiagram} {A B : Fin D.numCrossings} {r : D.State}
    {U : Set (ℝ × ℝ)} (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)
    (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hcycle : ∀ j, D.bigonCycle A B j ∈ interior U) :
    rimPoints U (D.pieceWeb (h.isThinning_collapsed hD hA hB)) = rimPoints U (D.resolution r) := by
  classical
  have still : ∀ x : D.Piece, D.pieceTail x ∉ interior U ∨ D.pieceHead x ∉ interior U →
      D.collapsedThickness A B r x = D.pieceThickness r x := fun x hx => by
    have hzero : D.bigonTurn A B x = 0 := by
      refine Finset.sum_eq_zero fun j _ => if_neg fun q => ?_
      have e := h.ends j
      rw [q] at e
      split_ifs at e
      · exact hx.elim (fun hh => hh (e.1 ▸ hcycle _)) fun hh => hh (e.2 ▸ hcycle _)
      · exact hx.elim (fun hh => hh (e.1 ▸ hcycle _)) fun hh => hh (e.2 ▸ hcycle _)
    have := h.collapsedThickness_eq hD hA hB x (r := r)
    rw [hzero, add_zero] at this
    exact_mod_cast this
  ext y
  refine and_congr_right fun hy => ⟨?_, ?_⟩
  · rintro ⟨s, ⟨i, ht, hh, rfl⟩, hs⟩
    set x := D.supportAt (D.collapsedThickness A B r) i
    have hx0 : D.collapsedThickness A B r x ≠ 0 := thickness_supportAt i
    have hx : D.pieceTail x ∉ interior U ∨ D.pieceHead x ∉ interior U :=
      hs.elim (fun q => .inl fun hh => hy (by rw [q]; exact hh))
        fun q => .inr fun hh => hy (by rw [q]; exact hh)
    exact ⟨_, mem_innerSegments_resolution.2 ⟨x, still x hx ▸ hx0, ht, hh, rfl⟩, hs⟩
  · rintro ⟨s, hmem, hs⟩
    obtain ⟨x, hx0, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hmem
    have hx : D.pieceTail x ∉ interior U ∨ D.pieceHead x ∉ interior U :=
      hs.elim (fun q => .inl fun hh => hy (by rw [q]; exact hh))
        fun q => .inr fun hh => hy (by rw [q]; exact hh)
    obtain ⟨k, hk⟩ := exists_supportAt (g := D.collapsedThickness A B r) (x := x)
      (still x hx ▸ hx0)
    refine ⟨_, ⟨k, ?_, ?_, rfl⟩, ?_⟩
    · show D.pieceTail _ ∈ U
      rw [hk]; exact ht
    · show D.pieceHead _ ∈ U
      rw [hk]; exact hh
    · show y = D.pieceTail _ ∨ y = D.pieceHead _
      rw [hk]; exact hs

namespace StandardBigon

/-- The disc is convex. -/
theorem convex_disc : Convex ℝ disc := (strictConvex_roundDisc _ _).convex

/-- The disc has interior points. -/
theorem interior_disc_nonempty : (interior disc).Nonempty := (agreeOutside true).2.2.1

/-- Twenty squared is less the squared distance from the centre: the point is in the disc. -/
def InRound (z : ℤ × ℤ) : Prop := (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 ≤ 400

instance (z : ℤ × ℤ) : Decidable (InRound z) := by
  unfold InRound
  infer_instance

/-- The disc at integer points. -/
theorem intPoint_mem_disc (z : ℤ × ℤ) : intPoint z ∈ disc ↔ InRound z := by
  have e : ((20 : ℝ) ^ 2) = ((400 : ℤ) : ℝ) := by norm_num
  simp only [disc, roundDisc, Set.mem_ofPred_eq, intPoint, InRound, e]
  exact_mod_cast Iff.rfl

/-- An integer point nearer the centre is interior. -/
theorem intPoint_mem_interior {z : ℤ × ℤ} (h : (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 < 400) :
    intPoint z ∈ interior disc := lt_mem_interior (by
  simp only [intPoint]
  norm_num
  exact_mod_cast h)

/-- The octagon is interior. -/
theorem octagon_mem_interior (j : Fin 8) : intPoint (octagon j) ∈ interior disc :=
  intPoint_mem_interior (by revert j; decide)

/-- The four corners of the standard bigon. -/
def rimCorners : List (ℤ × ℤ) := [(0, 0), (24, 0), (0, 32), (24, 32)]

/-- The corners are not interior. -/
theorem rimCorners_not_mem : ∀ z ∈ rimCorners, intPoint z ∉ interior disc := by
  intro z hz hin
  simp only [rimCorners, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact Set.eq_empty_iff_forall_notMem.1 (segment_outside (a := (-24, 16)) (b := (0, 0))
      (by simp)) _ ⟨right_mem_segment ℝ _ _, hin⟩
  · exact Set.eq_empty_iff_forall_notMem.1 (segment_outside (a := (48, 16)) (b := (24, 0))
      (by simp)) _ ⟨right_mem_segment ℝ _ _, hin⟩
  · exact Set.eq_empty_iff_forall_notMem.1 (segment_outside (a := (0, 32)) (b := (-24, 16))
      (by simp)) _ ⟨left_mem_segment ℝ _ _, hin⟩
  · exact Set.eq_empty_iff_forall_notMem.1 (segment_outside (a := (24, 32)) (b := (48, 16))
      (by simp)) _ ⟨left_mem_segment ℝ _ _, hin⟩

/-- The ends of the pieces of the standard bigon. -/
def pieceEnds : Fin 10 ⊕ Fin 2 × Fin 8 → (ℤ × ℤ) × (ℤ × ℤ) :=
  Sum.elim (fun e => (bigonPoints e, bigonPoints (bigonNext e))) fun x =>
    (bigonNodes x.1 (ladderSource x.2), bigonNodes x.1 (ladderTarget x.2))

/-- Their thicknesses for the choices `a` at the lower and at the upper crossing. -/
def pieceWeight (a : Fin 2 → Fin 2) : Fin 10 ⊕ Fin 2 × Fin 8 → ℕ :=
  Sum.elim (fun e => if e ∈ ([0, 2, 5, 7] : List (Fin 10)) then 0 else 1) fun x =>
    ladderLabel 1 1 (a x.1) x.2

/-- The pieces in the disc for the choices `a`. -/
def insidePieces (a : Fin 2 → Fin 2) : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ) :=
  (Finset.univ.filter fun x => pieceWeight a x ≠ 0 ∧ InRound (pieceEnds x).1 ∧
    InRound (pieceEnds x).2).image fun x => ((pieceEnds x).1, (pieceEnds x).2, pieceWeight a x)

/-- The segment with integer ends. -/
noncomputable def realSegment (s : (ℤ × ℤ) × (ℤ × ℤ) × ℕ) : (ℝ × ℝ) × (ℝ × ℝ) × ℕ :=
  (intPoint s.1, intPoint s.2.1, s.2.2)

/-- The state of the standard bigon with the choices `a`. -/
noncomputable abbrev standardState (pos : Bool) (a : Fin 2 → Fin 2) : (bigon pos).State :=
  fun c => ⟨a c, by simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour]; omega⟩

/-- The pieces of the standard bigon have these ends. -/
theorem piece_ends (pos : Bool) (x : (bigon pos).Piece) :
    (bigon pos).pieceTail x = intPoint (pieceEnds x).1 ∧
      (bigon pos).pieceHead x = intPoint (pieceEnds x).2 := by
  rcases x with e | ⟨c, k⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨node_bigon pos c _, node_bigon pos c _⟩

/-- They have these thicknesses. -/
theorem piece_thickness (pos : Bool) (a : Fin 2 → Fin 2) (x : (bigon pos).Piece) :
    (bigon pos).pieceThickness (standardState pos a) x = pieceWeight a x := by
  rcases x with e | ⟨c, k⟩
  · change Fin 10 at e
    have key : ∀ (pos : Bool) (e : Fin 10), (∀ c, (bif pos then firstEdge c else secondEdge c) ≠ e ∧
        (bif pos then secondEdge c else firstEdge c) ≠ e) ↔
          e ∉ ([0, 2, 5, 7] : List (Fin 10)) := by
      decide +kernel
    have h : (bigon pos).IsPlain e ↔ e ∉ ([0, 2, 5, 7] : List (Fin 10)) := key pos e
    by_cases he : e ∈ ([0, 2, 5, 7] : List (Fin 10))
    · exact (if_neg fun hp => h.1 hp he).trans (if_pos he).symm
    · exact (if_pos (h.2 he)).trans (if_neg he).symm
  · exact pieceThickness_ladder (fun _ => rfl) _ c k

/-- **The segments inside of the standard bigon.** -/
theorem innerSegments_standard (pos : Bool) (a : Fin 2 → Fin 2) :
    innerSegments disc ((bigon pos).resolution (standardState pos a)) =
      realSegment '' ↑(insidePieces a) := by
  ext s
  simp only [mem_innerSegments_resolution, piece_thickness, (piece_ends pos _).1,
    (piece_ends pos _).2, intPoint_mem_disc, insidePieces, Finset.coe_image, Set.mem_image,
    Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, h₀, h₁, h₂, rfl⟩
    exact ⟨_, ⟨x, ⟨h₀, h₁, h₂⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, ⟨h₀, h₁, h₂⟩, rfl⟩, rfl⟩
    exact ⟨x, h₀, h₁, h₂, rfl⟩

/-- The ends on the edge are the four corners, whatever the choices. -/
theorem rim_table : ∀ (a : Fin 2 → Fin 2),
    (∀ s ∈ insidePieces a, ∀ z ∈ [s.1, s.2.1],
      (z.1 - 12) ^ 2 + (z.2 - 16) ^ 2 < 400 ∨ z ∈ rimCorners) ∧
    ∀ z ∈ rimCorners, ∃ s ∈ insidePieces a, z = s.1 ∨ z = s.2.1 := by
  decide +kernel

/-- The pieces of the straight strands in the disc are those of the smoothed bigon. -/
theorem strands_table : ((Finset.univ.filter fun e : Fin 18 => InRound (strandPoints e) ∧
    InRound (strandPoints (strandNext e))).image fun e =>
      (strandPoints e, strandPoints (strandNext e), 1)) = insidePieces fun _ => 0 := by
  decide +kernel

variable {E : DrawnDiagram} {m : ℕ} {pos : Bool}

/-- **The segments inside of the straight strands** are those of the smoothed bigon. -/
theorem innerSegments_strands (hs : SameInside strands E disc 0 m) (hf : FitsDisc E disc m)
    (hu : E.IsUncoloured) (r : E.State) :
    innerSegments disc (E.resolution r) = realSegment '' ↑(insidePieces fun _ => 0) := by
  have hnum : E.numCrossings = m := by
    have h : (0 : ℕ) + m = E.numCrossings + 0 := hs.2.1
    omega
  rw [← innerSegments_resolution_congr convex_disc interior_disc_nonempty (fun _ => rfl) hu hs
    fitsDisc_strands hf (fun c : Fin 0 => c.elim0) r fun i => by
      rw [innerState, innerState, dif_neg (by simp), dif_neg (by omega)], ← strands_table]
  have hthick : ∀ (e : Fin 18) (s : strands.State),
      strands.pieceThickness s (.inl e) = 1 := fun e s => by
    simp [DrawnDiagram.pieceThickness, DrawnDiagram.IsPlain]
  ext s
  simp only [mem_innerSegments_resolution, Finset.coe_image, Set.mem_image,
    Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, -, h₁, h₂, rfl⟩
    rcases x with e | ⟨c, -⟩
    · exact ⟨_, ⟨e, ⟨(intPoint_mem_disc _).1 h₁, (intPoint_mem_disc _).1 h₂⟩, rfl⟩,
        Prod.ext rfl (Prod.ext rfl (hthick e fun c => c.elim0).symm)⟩
    · exact c.elim0
  · rintro ⟨_, ⟨e, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
    exact ⟨.inl e, by rw [hthick]; exact one_ne_zero, (intPoint_mem_disc _).2 h₁,
      (intPoint_mem_disc _).2 h₂, Prod.ext rfl (Prod.ext rfl (hthick e fun c => c.elim0).symm)⟩

variable (hs' : SameInside (bigon pos) E disc 0 m) (hf : FitsDisc E disc m) (hu : E.IsUncoloured)
include hs' hf hu

/-- **The segments inside of a standard bigon** are known from the choices at its crossings. -/
theorem innerSegments_bigon (r : E.State) (a : Fin 2 → Fin 2)
    (h : ∀ c, (r (crossingIndex hs' c) : ℕ) = a c) :
    innerSegments disc (E.resolution r) = realSegment '' ↑(insidePieces a) := by
  have hnum := numCrossings_bigon hs'
  rw [← innerSegments_resolution_congr convex_disc interior_disc_nonempty (fun _ => rfl) hu hs'
    (fitsDisc_bigon pos) hf (standardState pos a) r fun i => ?_, innerSegments_standard]
  rw [innerState, innerState]
  by_cases hi : i < 2
  · rw [dif_pos (by simpa using hi), dif_pos (by omega)]
    have := h ⟨i, hi⟩
    rw [show crossingIndex hs' ⟨i, hi⟩ = ⟨m + i, by omega⟩ from rfl] at this
    rw [this]
    exact congrArg (fun c => (a c : ℕ)) (Fin.ext (Nat.zero_add i))
  · rw [dif_neg (by simpa using hi), dif_neg (by omega)]

/-- The ends on the edge of a standard bigon are the four corners. -/
theorem rimPoints_bigon (r : E.State) :
    rimPoints disc (E.resolution r) = intPoint '' {z | z ∈ rimCorners} := by
  have hlt : ∀ c, (r (crossingIndex hs' c) : ℕ) < 2 := fun c => by
    have := (r (crossingIndex hs' c)).isLt
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hu _] at this
    omega
  unfold rimPoints
  rw [innerSegments_bigon hs' hf hu r (fun c => ⟨_, hlt c⟩) fun _ => rfl]
  obtain ⟨hsub, hsur⟩ := rim_table fun c => ⟨_, hlt c⟩
  ext x
  constructor
  · rintro ⟨hx, _, ⟨s, hs, rfl⟩, q | q⟩ <;> subst q
    · exact ⟨s.1, (hsub s hs _ (by simp)).resolve_left fun k => hx (intPoint_mem_interior k), rfl⟩
    · exact ⟨s.2.1, (hsub s hs _ (by simp)).resolve_left fun k => hx (intPoint_mem_interior k),
        rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hs'⟩ := hsur z hz
    exact ⟨rimCorners_not_mem z hz, _, ⟨s, hs, rfl⟩,
      hs'.imp (congrArg intPoint) (congrArg intPoint)⟩

omit hu in
/-- The cycle of a standard bigon is interior. -/
theorem bigonCycle_mem_interior (j) :
    E.bigonCycle (crossingIndex hs' 0) (crossingIndex hs' 1) j ∈ interior disc := by
  have hj : (j : ℕ) < 8 := j.2.trans_eq (bigonSize_eq hs' convex_disc interior_disc_nonempty hf)
  rw [bigonCycle, bigonPoint_eq hs' convex_disc interior_disc_nonempty hf ⟨j, hj⟩]
  exact octagon_mem_interior _

/-- The ends on the edge of a collapsed standard bigon are the four corners. -/
theorem rimPoints_collapsed (r : E.State) (hA : (r (crossingIndex hs' 0) : ℕ) = 1)
    (hB : (r (crossingIndex hs' 1) : ℕ) = 1) :
    rimPoints disc (E.pieceWeb ((isParallelBigon hs' convex_disc interior_disc_nonempty hf
      ).isThinning_collapsed hu hA hB)) = intPoint '' {z | z ∈ rimCorners} := by
  rw [rimPoints_pieceWeb (isParallelBigon hs' convex_disc interior_disc_nonempty hf) hu hA hB
    (bigonCycle_mem_interior hs' hf),
    rimPoints_bigon hs' hf hu r]

omit hs' hf hu

/-- The ends on the edge of straight strands are the four corners. -/
theorem rimPoints_strands (hs : SameInside strands E disc 0 m) (hf : FitsDisc E disc m)
    (hu : E.IsUncoloured) (r : E.State) :
    rimPoints disc (E.resolution r) = intPoint '' {z | z ∈ rimCorners} := by
  rw [← rimPoints_bigon (sameInside_refl (bigon true) disc 0) (fitsDisc_bigon true) (fun _ => rfl)
    (standardState true fun _ => 0)]
  unfold rimPoints
  rw [innerSegments_strands hs hf hu r, innerSegments_standard]

end StandardBigon

end FoamCat
