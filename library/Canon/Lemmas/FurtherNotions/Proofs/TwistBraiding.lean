/-
Dehn twist moves are paths of braiding moves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PantsPiece
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryTwists
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.MarkedTwist
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsSteps
import Canon.Lemmas.FurtherNotions.TriangleMoves

/-!
# Dehn twist moves and braiding moves

Bakalov and Kirillov write the inverse of the Dehn twist about a boundary circle of a pair of pants
as a product of two braidings.  This holds for all twist moves of all surfaces: two braiding moves
lead back from the end of a twist move to its start.

## Main results

* `FurtherNotions.exists_isBraidingMove_of_isDehnTwistMove`: two braiding moves undo a twist move.
* `FurtherNotions.connected_fromRel_iff`: the graph of the Lego–Teichmüller game is connected if and
  only if it is so without the twist moves.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface Surface.Planar FurtherTheory
open Surface.PantsModel (Pants lift isBoundaryCircle_lift)
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero
open AdditionalLemmas.Lego

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M M' : Surface.Marking X} {c d : Set S} {g n : ℕ}

/-- Every curve of a marking and every boundary circle is a side of a pair of pants. -/
theorem exists_sideCurve_eq (hS : IsOfType S g n 0) (hd : d ∈ M.curves ∨ IsBoundaryCircle I d) :
    ∃ s : Side M, sideCurve s = d := by
  rcases hd with hd | ⟨x, hx, rfl⟩
  · obtain ⟨s, t, h⟩ := exists_areOpposite hd
    exact ⟨s, h.left⟩
  have hr : x ∈ closure (region I M.curves) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closure ((I.dense_interior (M := S)) x)
    exact mem_closure_region M (disjoint_left.1 (I.disjoint_interior_boundary (M := S)) hy)
  have hU : region I M.curves ⊆ ⋃₀ {P | IsPants M P} := fun y hy =>
    (exists_isPants_mem M hy).imp fun P h => h
  obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1
    ((finite_isPants M hS).closure_sUnion.subset (closure_mono hU hr))
  obtain ⟨k, hk⟩ := exists_sideCurve_of_mem_closure hP hxP fun h =>
    (mem_region.1 (subset_region hP h)).1 hx
  obtain ⟨y, -, hy⟩ := (sideCurve_mem ((⟨P, hP⟩, k) : Side M)).resolve_left fun h =>
    disjoint_left.1 (M.disjoint_boundary _ h) hk hx
  exact ⟨(⟨P, hP⟩, k), hy.trans (connectedComponentIn_eq (hy ▸ hk))⟩

variable [FiniteDimensional ℝ E] [T2Space S]

/-- A curve, or a boundary circle, has one left-handed Dehn twist about the curves parallel to
it. -/
theorem eq_of_isLeftDehnTwist_of_side {φ φ' : HomeoMod X.orientation (∅ : Set S)} {c' : Set S}
    (h : IsLeftDehnTwist X.orientation c φ) (h' : IsLeftDehnTwist X.orientation c' φ')
    (hd : d = c ∨ IsBoundaryCircle I d ∧ CoboundAnnulus c d) (hc' : CoboundAnnulus c' d) :
    φ = φ' := by
  have hb {c : Set S} {φ : HomeoMod X.orientation (∅ : Set S)}
      (h : IsLeftDehnTwist X.orientation c φ) : Disjoint c (I.boundary S) :=
    FurtherTheorems.MaximalMarkings.OneHoledTorus.disjoint_boundary_of_isLeftDehnTwist
      X.finrank_eq_two h
  obtain rfl | ⟨⟨x, -, rfl⟩, hc⟩ := hd
  · exact eq_of_isLeftDehnTwist_of_isClosed isClosed_empty h
      (isLeftDehnTwist_of_coboundAnnulus h' hc' (hb h))
  obtain ⟨e, he, hce, hec⟩ := exists_coboundAnnulus X.finrank_eq_two
    (connectedComponentIn_subset _ x) hc hc' (hb h)
  exact eq_of_isLeftDehnTwist_of_isClosed isClosed_empty (isLeftDehnTwist_of_coboundAnnulus
    (isLeftDehnTwist_of_coboundAnnulus h hce he) hec (hb h')) h'

/-- **Two braiding moves undo a twist move** between standard pants decompositions with seams. -/
theorem exists_isBraidingMove_of_isTwistMove (hS : IsOfType S g n 0) (hM : M.IsStandard)
    (h : M.IsTwistMove M') :
    ∃ M₁ M₂ : Surface.Marking X, M₁.IsStandard ∧ M₂.IsStandard ∧ M'.IsBraidingMove M₁ ∧
      M₁.IsBraidingMove M₂ ∧ M₂.toClass = M.toClass := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  -- the curve is a side of a pair of pants, or parallel to one
  obtain ⟨s, hs⟩ : ∃ s : Side M, sideCurve s = c ∨
      IsBoundaryCircle I (sideCurve s) ∧ CoboundAnnulus c (sideCurve s) := by
    rcases hc with hc | ⟨d, hd, hcd⟩
    · exact (exists_sideCurve_eq hS (.inl hc)).imp fun _ => .inl
    · obtain ⟨s, hs⟩ := exists_sideCurve_eq (M := M) hS (.inr hd)
      exact ⟨s, .inr (hs ▸ ⟨hd, hcd⟩)⟩
  have hπ := isInnerModel_of_pantsChart s.1.2.isPieceChart_chart
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl hπ.isAdapted) hM
  obtain ⟨v, hv⟩ := exists_hasTurns_seams hR
  have hC := image_sideModel_mem_circles s.2
  have hd := isBoundaryCircle_lift hC
  have hπd : (fun p : Pants => s.1.2.chart p) '' (lift '' (sideModel s.2 '' sphere 0 1)) =
      sideCurve s := by
    rw [image_image, image_image]
    exact image_congr fun w hw => congrArg s.1.2.chart (PantsModel.val_lift
      (mem_carrier_iff.2 (mem_pants_iff.2 (.inr ⟨_, hC, mem_image_of_mem _ hw⟩))))
  obtain ⟨j, hj⟩ := exists_corner_mem hd
  obtain ⟨R', t', c', hR', -, hv', hcd, ht', he⟩ := exists_twist_push_turns hπ hR hv hd hj
  rw [hπd] at hcd
  have hM' : M'.toClass = (hπ.push R').toClass := by
    rw [eq_imageMarking t hi, ← he, hRM]
    exact toClass_imageMarking_of_mk_eq (eq_of_isLeftDehnTwist_of_side ht ht' hs hcd) M
  -- two braiding moves take the two turns away
  obtain ⟨i, k, hik⟩ := (by decide : ∀ j : Fin 3, ∃ i k,
    (Pi.single i 1 + Pi.single k 1 : Fin 3 → ℤ) = 1 - Pi.single j 1) j
  obtain ⟨R₁, hR₁, h₁, hv₁⟩ := exists_isBraidingMove hR' hv' k
  obtain ⟨R₂, hR₂, h₂, hv₂⟩ := exists_isBraidingMove hR₁ hv₁ i
  rw [← hik, ← add_assoc, add_sub_cancel_right, add_sub_cancel_right] at hv₂
  obtain ⟨q, hq, rfl⟩ := exists_imageMarking_eq hM'.symm
  refine ⟨_, _, isStandard_imageMarking q (hπ.isStandard_push hM hR₁),
    isStandard_imageMarking q (hπ.isStandard_push hM hR₂),
    isBraidingMove_imageMarking q (hπ.isBraidingMove_push h₁),
    isBraidingMove_imageMarking q (hπ.isBraidingMove_push h₂), ?_⟩
  exact ((toClass_imageMarking hq _).trans
    (hπ.toClass_push (toClass_eq_of_hasTurns hR₂ hR hv₂ hv))).trans (congrArg _ hRM)

/-- **Two braiding moves undo a Dehn twist move**, up to isotopy. -/
theorem exists_isBraidingMove_of_isDehnTwistMove (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    {M M' : FurtherTheory.Marking X IsStraightTriangle} (h : IsDehnTwistMove M M') :
    ∃ M₁ M₂ : FurtherTheory.Marking X IsStraightTriangle,
      IsBraidingMove M' M₁ ∧ IsBraidingMove M₁ M₂ ∧ M₂ ≈ M := by
  obtain ⟨A, rfl⟩ := (FurtherTheory.Marking.seamTriangleEquiv hS hgn).surjective M
  obtain ⟨A', rfl⟩ := (FurtherTheory.Marking.seamTriangleEquiv hS hgn).surjective M'
  obtain ⟨c, t, hc, ht, hi⟩ := h
  obtain ⟨A₁, A₂, h₁, h₂, hb₁, hb₂, he⟩ := exists_isBraidingMove_of_isTwistMove hS A.2 (M' := A'.1)
    ⟨c, t, hc, ht, (FurtherTheory.Marking.isImage_iff_of_seams ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩).1 hi⟩
  exact ⟨FurtherTheory.Marking.seamTriangleEquiv hS hgn ⟨A₁, h₁⟩,
    FurtherTheory.Marking.seamTriangleEquiv hS hgn ⟨A₂, h₂⟩,
    TriangleMoves.isBraidingMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hb₁,
    TriangleMoves.isBraidingMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hb₂,
    (FurtherTheory.Marking.seamTriangleEquiv_equiv_iff hS hgn).2 (Quotient.exact he)⟩

/-- **The twist moves may be left out** of the graph of `Surface.legoGraph_connected`, whose edges
are the moves between pants decompositions with seams: it is connected if and only if it is so
without them. -/
theorem connected_fromRel_iff (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    (SimpleGraph.fromRel fun a b : MarkingClass X IsStraightTriangle =>
      ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
        (IsDehnTwistMove M M' ∨ IsBraidingMove M M' ∨ IsAssociativityMove M M' ∨
          IsSMove M M')).Connected ↔
    (SimpleGraph.fromRel fun a b : MarkingClass X IsStraightTriangle =>
      ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
        (IsBraidingMove M M' ∨ IsAssociativityMove M M' ∨ IsSMove M M')).Connected := by
  set R : MarkingClass X IsStraightTriangle → MarkingClass X IsStraightTriangle → Prop :=
    fun a b => ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
      (IsBraidingMove M M' ∨ IsAssociativityMove M M' ∨ IsSMove M M')
  have hR {a b} (h : R a b) : (SimpleGraph.fromRel R).Reachable a b := by
    obtain rfl | hne := eq_or_ne a b
    · exact .refl a
    · exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inl h⟩))
  constructor
  · intro h
    have := h.nonempty
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := h.preconnected a b
    induction p with
    | nil => exact .refl _
    | cons hab _ ih =>
      refine .trans ?_ ih
      have key {a b : MarkingClass X IsStraightTriangle}
          (h : ∃ M M' : FurtherTheory.Marking X IsStraightTriangle, ⟦M⟧ = a ∧ ⟦M'⟧ = b ∧
            (IsDehnTwistMove M M' ∨ IsBraidingMove M M' ∨ IsAssociativityMove M M' ∨
              IsSMove M M')) : (SimpleGraph.fromRel R).Reachable a b := by
        obtain ⟨M, M', rfl, rfl, h | h⟩ := h
        · obtain ⟨M₁, M₂, h₁, h₂, he⟩ := exists_isBraidingMove_of_isDehnTwistMove hS hgn h
          exact (((hR ⟨M', M₁, rfl, rfl, .inl h₁⟩).trans
            (hR ⟨M₁, M₂, rfl, Quotient.sound he, .inl h₂⟩))).symm
        · exact hR ⟨M, M', rfl, rfl, h⟩
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
      exacts [key h, (key h).symm]
  · refine fun h => h.mono fun a b hab => ?_
    obtain ⟨hne, hab⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, hab.imp ?_ ?_⟩ <;>
      exact fun ⟨M, M', hM, hM', h⟩ => ⟨M, M', hM, hM', .inr h⟩

end FurtherNotions
