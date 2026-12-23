/-
Cuts moved along their segments.
-/
import Canon.Lemmas.FloerLinks.SameLink.CutDraws
import Canon.Lemmas.FloerLinks.SameLink.Events
import Canon.Lemmas.FloerLinks.SameLink.RepairedPosition

/-!
# Retimed cuts

Increasing maps of the parameters that fix the ends and the crossings take cuts to cuts and
pieces to pieces, keeping the crossings and the order along the diagram.

## Main definitions

* `FloerLinks.SameLink.IsRetiming`: such maps.
* `FloerLinks.SameLink.IsRetiming.pieceEquiv`: corresponding pieces.

## Main results

* `FloerLinks.SameLink.IsRetiming.isPosition`: the retimed starts are in position.
* `FloerLinks.SameLink.IsRetiming.image_segment`: following a retiming keeps every segment.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

open SmallMove

variable {D : DrawnDiagram} {S S' : Fin D.numEdges → Finset ℝ}

/-! ### Renamed segments -/

/-- A diagram with the combinatorics of another one puts its starts in position. -/
theorem isPosition_of_equiv {E E' : DrawnDiagram} (ε : Fin E.numEdges ≃ Fin E'.numEdges)
    (σ : Fin E.numCrossings ≃ Fin E'.numCrossings)
    (hnext : ∀ e, E'.tail (ε (E.succEdge e)) = E'.head (ε e))
    (ho : ∀ c, E'.overEdge (σ c) = ε (E.overEdge c))
    (hu : ∀ c, E'.underEdge (σ c) = ε (E.underEdge c)) :
    IsPosition E fun e => E'.tail (ε e) where
  injective a b h := by
    obtain ⟨z, hz, -⟩ := E'.existsUnique_prev (ε a)
    exact ε.injective ((E'.existsUnique_next z).unique hz.symm (h.symm.trans hz.symm))
  crosses c := by simpa only [hnext, ← ho, ← hu] using E'.crosses (σ c)
  meet e e' hne hc := by
    simp only [movedSegment, hnext]
    refine E'.meet (ε e) (ε e') (ε.injective.ne hne) fun d => ?_
    obtain ⟨c, rfl⟩ := σ.surjective d
    rw [ho, hu]
    exact ⟨fun h => (hc c).1 ⟨ε.injective h.1, ε.injective h.2⟩,
      fun h => (hc c).2 ⟨ε.injective h.1, ε.injective h.2⟩⟩
  quad_edge c e h h' := by
    simpa only [movedSegment, movedCorners, hnext, ← ho, ← hu] using
      E'.quad_edge (σ c) (ε e) (by rw [ho]; exact ε.injective.ne h)
        (by rw [hu]; exact ε.injective.ne h')
  quad_quad c c' h := by
    simpa only [movedCorners, hnext, ← ho, ← hu] using
      E'.quad_quad (σ c) (σ c') (σ.injective.ne h)

/-- A diagram with renamed segments is a subdivision. -/
theorem isSegmentSubdivision_of_equiv {E E' : DrawnDiagram}
    (ε : Fin E.numEdges ≃ Fin E'.numEdges) (σ : Fin E.numCrossings ≃ Fin E'.numCrossings)
    (hends : ∀ e, E'.tail (ε e) = E.tail e ∧ E'.head (ε e) = E.head e)
    (ho : ∀ c, E'.overEdge (σ c) = ε (E.overEdge c))
    (hu : ∀ c, E'.underEdge (σ c) = ε (E.underEdge c)) :
    IsSegmentSubdivision E E' ε.symm σ := by
  have h' : ∀ e', E'.tail e' = E.tail (ε.symm e') ∧ E'.head e' = E.head (ε.symm e') :=
    ε.surjective.forall.2 fun e => by simpa only [ε.symm_apply_apply] using hends e
  refine ⟨fun e => ?_, fun e => ?_, fun e => ⟨1, one_pos, by rw [(h' e).1, (h' e).2, one_smul]⟩,
    fun a => ⟨ε a, ε.symm_apply_apply a, (hends a).1⟩,
    fun a => ⟨ε a, ε.symm_apply_apply a, (hends a).2⟩, fun c => ?_, fun c => ?_⟩
  · rw [(h' e).1]
    exact left_mem_segment ℝ _ _
  · rw [(h' e).2]
    exact right_mem_segment ℝ _ _
  · rw [ho, ε.symm_apply_apply]
    exact ⟨rfl, hends _⟩
  · rw [hu, ε.symm_apply_apply]
    exact ⟨rfl, hends _⟩

/-! ### Retimings -/

/-- Increasing maps of the parameters of the segments that fix the ends and the crossings and
take the cuts `S` to the cuts `S'`. -/
structure IsRetiming (D : DrawnDiagram) (S S' : Fin D.numEdges → Finset ℝ)
    (g : Fin D.numEdges → ℝ → ℝ) : Prop where
  /-- The maps are continuous. -/
  continuous : ∀ e, Continuous (g e)
  /-- The maps increase. -/
  strictMono : ∀ e, StrictMono (g e)
  /-- The tail is fixed. -/
  zero : ∀ e, g e 0 = 0
  /-- The head is fixed. -/
  one : ∀ e, g e 1 = 1
  /-- Crossings on over segments are fixed. -/
  over : ∀ c, g (D.overEdge c) (overParam D c) = overParam D c
  /-- Crossings on under segments are fixed. -/
  under : ∀ c, g (D.underEdge c) (underParam D c) = underParam D c
  /-- Cuts go to cuts. -/
  cuts : ∀ e, S' e = (S e).image (g e)

namespace IsRetiming

variable {g : Fin D.numEdges → ℝ → ℝ} (hg : IsRetiming D S S' g)
include hg

/-- The retimed cuts are cuts. -/
theorem isCuts (hS : IsCuts D S) : IsCuts D S' where
  zero_mem e := hg.cuts e ▸ Finset.mem_image.2 ⟨0, hS.zero_mem e, hg.zero e⟩
  one_mem e := hg.cuts e ▸ Finset.mem_image.2 ⟨1, hS.one_mem e, hg.one e⟩
  subset e x hx := by
    rw [hg.cuts, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(hg.zero e).symm.trans_le ((hg.strictMono e).monotone (hS.subset e y hy).1),
      ((hg.strictMono e).monotone (hS.subset e y hy).2).trans_eq (hg.one e)⟩
  over_notMem c h := by
    rw [hg.cuts, Finset.mem_image] at h
    obtain ⟨y, hy, hgy⟩ := h
    exact hS.over_notMem c ((hg.strictMono _).injective (hgy.trans (hg.over c).symm) ▸ hy)
  under_notMem c h := by
    rw [hg.cuts, Finset.mem_image] at h
    obtain ⟨y, hy, hgy⟩ := h
    exact hS.under_notMem c ((hg.strictMono _).injective (hgy.trans (hg.under c).symm) ▸ hy)

/-- Part of the way along a retiming is a retiming. -/
theorem partly {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRetiming D S (fun e => (S e).image fun s => (1 - t) * s + t * g e s)
      fun e s => (1 - t) * s + t * g e s where
  continuous e := by have := hg.continuous e; fun_prop
  strictMono e a b hab := by
    have := hg.strictMono e hab
    rcases ht.1.eq_or_lt with rfl | ht'
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left this ht', ht.2]
  zero e := by simp [hg.zero]
  one e := by simp [hg.one]
  over c := by rw [hg.over]; ring
  under c := by rw [hg.under]; ring
  cuts _ := rfl

variable (hS : IsCuts D S)
include hS

/-- The piece after retiming. -/
def piece (q : Fin (cutPieces D S).card) : Fin (cutPieces D S').card :=
  pieceFrom (parent q) (g (parent q) (start q))
    (hg.cuts _ ▸ Finset.mem_image_of_mem _ (hS.piece_spec q).1)
    ((hg.strictMono _ (hS.piece_spec q).2.2.1).trans_eq (hg.one _)).ne

/-- Its segment and ends. -/
theorem piece_spec (q : Fin (cutPieces D S).card) :
    parent (hg.piece hS q) = parent q ∧ start (hg.piece hS q) = g (parent q) (start q) ∧
      stop (hg.piece hS q) = g (parent q) (stop q) := by
  have hp : parent (hg.piece hS q) = parent q := parent_pieceFrom ..
  refine ⟨hp, start_pieceFrom .., ?_⟩
  obtain ⟨-, -, h1, hm, hlt, -, hb⟩ := hS.piece_spec q
  rw [stop, hp, show start (hg.piece hS q) = g (parent q) (start q) from start_pieceFrom ..]
  refine nextCut_eq ((hg.isCuts hS).one_mem _) (hg.cuts _ ▸ Finset.mem_image_of_mem _ hm)
    (hg.strictMono _ hlt) ((hg.strictMono _ h1).trans_eq (hg.one _)) fun z hz => ?_
  rw [hg.cuts, Finset.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact (hb y hy).imp ((hg.strictMono _).monotone ·) ((hg.strictMono _).monotone ·)

/-- Pieces correspond. -/
theorem piece_bijective : Function.Bijective (hg.piece hS) := by
  refine ⟨fun a b h => ?_, fun q' => ?_⟩
  · have hp : parent a = parent b := by
      rw [← (hg.piece_spec hS a).1, h, (hg.piece_spec hS b).1]
    refine piece_ext hp ((hg.strictMono (parent a)).injective ?_)
    rw [← (hg.piece_spec hS a).2.1, h, (hg.piece_spec hS b).2.1, hp]
  · obtain ⟨hm, -, h1, -⟩ := (hg.isCuts hS).piece_spec q'
    rw [hg.cuts, Finset.mem_image] at hm
    obtain ⟨x, hx, hgx⟩ := hm
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact h1.ne (hgx.symm.trans (hg.one _))
    refine ⟨pieceFrom (parent q') x hx hx1, piece_ext ?_ ?_⟩
    · rw [(hg.piece_spec hS _).1, parent_pieceFrom]
    · rw [(hg.piece_spec hS _).2.1, parent_pieceFrom, start_pieceFrom, hgx]

/-- Corresponding pieces. -/
def pieceEquiv : Fin (cutPieces D S).card ≃ Fin (cutPieces D S').card :=
  Equiv.ofBijective _ (hg.piece_bijective hS)

variable (hS' : IsCuts D S')

/-- Consecutive pieces go to consecutive ones. -/
theorem tail_piece_succEdge (q : Fin (cutPieces D S).card) :
    (cutDiagram D S' hS').tail (hg.piece hS ((cutDiagram D S hS).succEdge q)) =
      (cutDiagram D S' hS').head (hg.piece hS q) := by
  rw [succEdge_cutDiagram]
  show point D _ _ = point D _ _
  rw [(hg.piece_spec hS _).1, (hg.piece_spec hS _).2.1, (hg.piece_spec hS q).1,
    (hg.piece_spec hS q).2.2]
  unfold IsCuts.nextPiece
  split_ifs with h
  · rw [parent_pieceFrom, start_pieceFrom, h, hg.zero, hg.one, point_zero, point_one]
    exact D.tail_succEdge _
  · rw [parent_pieceFrom, start_pieceFrom]

/-- The over piece goes to the over piece. -/
theorem piece_overPiece (c : Fin D.numCrossings) :
    hS'.overPiece c = hg.piece hS (hS.overPiece c) := by
  obtain ⟨hp, hs, ht⟩ := hg.piece_spec hS (hS.overPiece c)
  refine (hS'.eq_overPiece (hp.trans (hS.parent_overPiece c)) ?_).symm
  rw [hs, ht, hS.parent_overPiece, ← hg.over c]
  have := hS.overParam_mem_Ioo c
  exact ⟨(hg.strictMono _).monotone this.1.le, (hg.strictMono _).monotone this.2.le⟩

/-- The under piece goes to the under piece. -/
theorem piece_underPiece (c : Fin D.numCrossings) :
    hS'.underPiece c = hg.piece hS (hS.underPiece c) := by
  obtain ⟨hp, hs, ht⟩ := hg.piece_spec hS (hS.underPiece c)
  refine (hS'.eq_underPiece (hp.trans (hS.parent_underPiece c)) ?_).symm
  rw [hs, ht, hS.parent_underPiece, ← hg.under c]
  have := hS.underParam_mem_Ioo c
  exact ⟨(hg.strictMono _).monotone this.1.le, (hg.strictMono _).monotone this.2.le⟩

/-- The retimed starts are in position. -/
theorem isPosition : IsPosition (cutDiagram D S hS)
    fun q => (cutDiagram D S' hS').tail (hg.piece hS q) :=
  isPosition_of_equiv (E := cutDiagram D S hS) (E' := cutDiagram D S' hS') (hg.pieceEquiv hS)
    (Equiv.refl _) (hg.tail_piece_succEdge hS hS') (hg.piece_overPiece hS hS')
    (hg.piece_underPiece hS hS')

end IsRetiming

/-- A placement that follows a cut diagram on its retiming keeps every segment of the diagram. -/
theorem IsRetiming.image_segment {g : Fin D.numEdges → ℝ → ℝ} (hg : IsRetiming D S S' g)
    (hS : IsCuts D S) (hS' : IsCuts D S') {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hfol : IsFollowedBy (cutDiagram D S hS) (cutDiagram D S hS).tail
      (fun q => (cutDiagram D S' hS').tail (hg.piece hS q)) k k') (e : Fin D.numEdges) :
    (k'.trans k.symm) (D.tail e) = D.tail e ∧
      (k'.trans k.symm) '' segment ℝ (D.tail e) (D.head e) =
        segment ℝ (D.tail e) (D.head e) := by
  have hkey : ∀ q, ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (k'.trans k.symm)
        (point D (parent q) (lineMap (g (parent q) (start q)) (g (parent q) (stop q)) s)) =
          point D (parent q) (lineMap (start q) (stop q) (φ s)) := fun q => by
    obtain ⟨φ, hc, hm, h₀, h₁, he⟩ := hfol q
    obtain ⟨hp, hs₀, hs₁⟩ := hg.piece_spec hS q
    have e₀ : (cutDiagram D S' hS').tail (hg.piece hS q) =
        point D (parent q) (g (parent q) (start q)) := congrArg₂ (point D) hp hs₀
    have e₁ : (cutDiagram D S' hS').tail (hg.piece hS ((cutDiagram D S hS).succEdge q)) =
        point D (parent q) (g (parent q) (stop q)) :=
      (hg.tail_piece_succEdge hS hS' q).trans (congrArg₂ (point D) hp hs₁)
    have e₂ : (cutDiagram D S hS).tail ((cutDiagram D S hS).succEdge q) =
        point D (parent q) (stop q) := (cutDiagram D S hS).tail_succEdge q
    refine ⟨φ, hc, mapsTo_of_ends hm h₀ h₁, h₀, h₁, fun s hs => k.symm_apply_eq.2 ?_⟩
    exact (congrArg k' ((lineMap_point _ _ _ s).symm.trans
        (congrArg₂ (fun x y => lineMap x y s) e₀.symm e₁.symm))).trans
      ((he s hs).trans (congrArg k
        ((congrArg (fun y => lineMap ((cutDiagram D S hS).tail q) y (φ s)) e₂).trans
          (lineMap_point _ _ _ _))))
  constructor
  · obtain ⟨φ, -, -, h₀, -, he⟩ := hkey (pieceFrom e 0 (hS.zero_mem e) zero_ne_one)
    simpa [lineMap_apply_zero, hg.zero, h₀] using he 0 (left_mem_Icc.2 zero_le_one)
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_segment_iff.1 hz
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc zero_le_one (hg.continuous e).continuousOn
        ⟨(hg.zero e).trans_le hx.1, hx.2.trans (hg.one e).ge⟩
      obtain ⟨q, rfl, hyq⟩ := exists_piece hS e hy
      have hlt := (hS.piece_spec q).2.2.2.2.1
      have hy' : g (parent q) y ∈
          Icc (g (parent q) (start q)) (g (parent q) (stop q)) :=
        ⟨(hg.strictMono _).monotone hyq.1, (hg.strictMono _).monotone hyq.2⟩
      rw [← segment_eq_Icc (hg.strictMono _ hlt).le, segment_eq_image_lineMap] at hy'
      obtain ⟨r, hr, hry⟩ := hy'
      obtain ⟨φ, -, hmaps, -, -, he⟩ := hkey q
      rw [← hry, he r hr]
      exact mem_segment_iff.2 ⟨_, hS.Icc_subset q ((convex_Icc _ _).lineMap_mem
        (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) (hmaps hr)), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_segment_iff.1 hz
      obtain ⟨q, rfl, hxq⟩ := exists_piece hS e hx
      have hlt := (hS.piece_spec q).2.2.2.2.1
      rw [← segment_eq_Icc hlt.le, segment_eq_image_lineMap] at hxq
      obtain ⟨r, hr, rfl⟩ := hxq
      obtain ⟨φ, hφ, -, h₀, h₁, he⟩ := hkey q
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hφ
        ⟨h₀.trans_le hr.1, hr.2.trans h₁.ge⟩
      refine ⟨point D (parent q) (lineMap (g (parent q) (start q)) (g (parent q) (stop q)) s),
        mem_segment_iff.2 ⟨_, ?_, rfl⟩, he s hs⟩
      have hm := hS.Icc_subset q
      exact (convex_Icc _ _).lineMap_mem
        ⟨(hg.zero _).symm.trans_le ((hg.strictMono _).monotone (hm ⟨le_rfl, hlt.le⟩).1),
          ((hg.strictMono _).monotone (hm ⟨le_rfl, hlt.le⟩).2).trans_eq (hg.one _)⟩
        ⟨(hg.zero _).symm.trans_le ((hg.strictMono _).monotone (hm ⟨hlt.le, le_rfl⟩).1),
          ((hg.strictMono _).monotone (hm ⟨hlt.le, le_rfl⟩).2).trans_eq (hg.one _)⟩ hs

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A diagram with renamed segments is drawn on the same link by the same placement. -/
theorem draws_of_equiv {E E' : DrawnDiagram} (ε : Fin E.numEdges ≃ Fin E'.numEdges)
    (σ : Fin E.numCrossings ≃ Fin E'.numCrossings)
    (hends : ∀ e, E'.tail (ε e) = E.tail e ∧ E'.head (ε e) = E.head e)
    (ho : ∀ c, E'.overEdge (σ c) = ε (E.overEdge c))
    (hu : ∀ c, E'.underEdge (σ c) = ε (E.underEdge c)) (hd : Draws E L k) : Draws E' L k := by
  refine IsCarriedInto.draws (D := E) (h := k) (p := ε.symm) (φ := fun _ => id) (σ := σ)
    ⟨fun _ => continuousOn_id, fun _ => strictMonoOn_id, fun _ => mapsTo_id _,
      ε.surjective.forall.2 fun e s _ => ?_,
      ε.surjective.forall.2 fun e => ε.surjective.forall.2 fun e' he => .inr ⟨?_, rfl, rfl⟩,
      fun a s hs => ⟨ε a, s, hs, ε.symm_apply_apply a, rfl⟩,
      fun c => ?_, fun c => ?_⟩ hd.1 hd
  · rw [ε.symm_apply_apply, (hends e).1, (hends e).2]
    rfl
  · rw [ε.symm_apply_apply, ε.symm_apply_apply]
    rw [(hends e).2, (hends e').1] at he
    exact he
  · rw [ho, ε.symm_apply_apply]
  · rw [hu, ε.symm_apply_apply]

end FloerLinks.SameLink
