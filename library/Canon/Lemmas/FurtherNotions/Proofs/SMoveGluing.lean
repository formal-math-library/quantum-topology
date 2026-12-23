/-
The S-moves of a surface are those of tori with one hole, glued in.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Edges
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusPiece

/-!
# S-moves of larger surfaces

An S-move exchanges meridian and longitude of a torus with one hole.  In a larger surface the moves
are those of such a torus, glued in along its boundary circle.

## Main results

* `AdditionalLemmas.Lego.isSMove_iff_exists_torus`: S-moves of pants decompositions with seams.
* `FurtherNotions.isSMove_iff_exists_torus`: S-moves of markings by straight triangles.
-/

open scoped Manifold ContDiff
open Set Metric Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

namespace AdditionalLemmas.Lego

variable {M : Marking X} {c : Set S} {φ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- If both holes of a chart of a pair of pants lie over one curve, then the outer circle does not
meet it: a curve has only two sides. -/
theorem outer_notMem_of_holes
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) (hc : c ∈ M.curves)
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c) {z : ℂ} (hz : ‖z‖ = 2) : φ z ∉ c := by
  intro hzc
  have := X.t2Space
  have hP : IsPants M (φ '' openHoledDisc 2 pantsHoles) := hφ.2.2.1
  -- otherwise all three circles lie over the curve
  have hout : φ '' sphere 0 2 = c := by
    have hz' : φ z ∈ φ '' sphere 0 2 := mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 hz)
    rcases (hφ.2.2.2.2.1 _ outer_mem_circles).2 with h | ⟨y, -, h⟩
    · by_contra hne
      exact disjoint_left.1 (M.pairwise_disjoint h hc hne) hz' hzc
    · exact absurd (connectedComponentIn_subset _ _ (h ▸ hz'))
        (disjoint_left.1 (M.disjoint_boundary c hc) hzc)
  have hcl : closure (φ '' openHoledDisc 2 pantsHoles) ⊆ φ '' openHoledDisc 2 pantsHoles ∪ c := by
    refine (closure_minimal (image_mono (openHoledDisc_subset 2 _))
      (isCompact_closedPants.image_of_continuousOn hφ.1).isClosed).trans ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases open_or_outer_or_hole hw with h | h | h
    · exact Or.inl (mem_image_of_mem φ h)
    · exact Or.inr (hout.subset (mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 h)))
    · exact Or.inr (IsHole.apply_mem hh h)
  obtain ⟨s, t, h⟩ := exists_areOpposite hc
  have key : ∀ k : Fin 3, ((⟨_, hP⟩, k) : Side M) = s ∨ ((⟨_, hP⟩, k) : Side M) = t := fun k => by
    have hx := sideMap_mem_sideCurve ((⟨_, hP⟩, k) : Side M) norm_one
    exact h.eq_or_eq (sideCurve_eq_of_mem hc hx ((hcl (sideCurve_subset_closure _ hx)).resolve_left
      fun hxP => disjoint_left.1 (disjoint_sideCurve_region _) hx (subset_region hP hxP)))
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  grind

variable [T2Space S] {A A' : Marking X}

/-- **A torus with one hole around an S-move.**  Up to isotopy, an S-move is glued from one of the
torus with one hole. -/
theorem exists_torus_of_isSMove (hA : A.IsStandard) (h : A.IsSMove A') :
    ∃ (U : Set S) (F : C(Body, S)) (hF : IsInnerModel eSurface A U F) (R R' : Marking eSurface),
      R.IsStandard ∧ R'.IsStandard ∧ (hF.push R).toClass = A.toClass ∧
        (hF.push R').toClass = A'.toClass ∧ R.IsSMove R' := by
  obtain ⟨c, hc, φ, hφ, hh, tc, tb, t, htc, htb, ht, hi⟩ := h
  -- the mirror matches the holes
  obtain ⟨ψ, hψ, ho, hC, -, hm, hr⟩ := exists_mirrorChart hφ hφ (Or.inl rfl) hc
    (hh 1 (by simp [pantsHoles])) (hh (-1) (by simp [pantsHoles]))
  have hhψ : ∀ a ∈ pantsHoles, ψ '' holeCircle a = c := fun a ha =>
    (hC _ (mem_insert_of_mem _ (mem_image_of_mem _ ha))).trans (hh a ha)
  have key : ∀ z : ℂ, ‖z - 1‖ = 1 / 2 → ψ (Planar.mirror z) = ψ z := fun z hz => by
    have := (hm _ hz).trans (hr _ hz).symm
    rwa [add_sub_cancel] at this
  obtain ⟨F, -, hF⟩ := exists_isInnerModel_torus hψ.1 hc hhψ
    (fun z => outer_notMem_of_holes hψ.1 hc hhψ) fun z hz => hz.elim (key z) fun hz => by
      have := key _ ((norm_mirror z).1.trans hz)
      rwa [FusionWitness.mirror_mirror, eq_comm] at this
  exact ⟨_, F, hF, exists_sMove_lift hF hA hc subset_union_right hφ hh htc htb ht hi⟩

/-- **S-moves are glued in.**  Up to isotopy, the S-moves between standard markings of a surface are
those of a torus with one hole, glued in along its boundary circle. -/
theorem isSMove_iff_exists_torus (hA : A.IsStandard) :
    (∃ B B' : Marking X, B.toClass = A.toClass ∧ B'.toClass = A'.toClass ∧ B.IsSMove B') ↔
      ∃ (C : Marking X) (U : Set S) (F : C(Body, S)) (hF : IsInnerModel eSurface C U F)
        (R R' : Marking eSurface), (hF.push R).toClass = A.toClass ∧
          (hF.push R').toClass = A'.toClass ∧ R.IsSMove R' := by
  constructor
  · rintro ⟨B, B', hB, hB', h⟩
    obtain ⟨t, -, rfl⟩ := exists_imageMarking_eq hB.symm
    obtain ⟨U, F, hF, R, R', -, -, e, e', h⟩ :=
      exists_torus_of_isSMove (isStandard_imageMarking t hA) h
    exact ⟨_, U, F, hF, R, R', e.trans hB, e'.trans hB', h⟩
  · rintro ⟨C, U, F, hF, R, R', e, e', h⟩
    obtain ⟨N, N', hN, hN', h⟩ := exists_rel_push (k := .sMove) hF h
    exact ⟨N, N', hN.trans e, hN'.trans e', h⟩

end AdditionalLemmas.Lego

namespace FurtherNotions

open AdditionalLemmas.Lego
open FurtherTheory FurtherTheory.Marking

variable [T2Space S] {g n : ℕ}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A marking by straight triangles given by curves and seams is the one of the standard marking. -/
theorem exists_eq_seamTriangleEquiv (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    {A : Surface.Marking X} {N : FurtherTheory.Marking X IsStraightTriangle} (h : IsOfSeams A N) :
    ∃ hA : A.IsStandard, N = seamTriangleEquiv hS hgn ⟨A, hA⟩ := by
  have e : ((seamTriangleEquiv hS hgn).symm N).1 = A := Surface.Marking.ext h.1 h.2.1 h.2.2.1
  subst e
  exact ⟨Subtype.prop _, ((seamTriangleEquiv hS hgn).apply_symm_apply N).symm⟩

/-- **S-moves are glued in.**  Up to isotopy, an S-move of a surface leads from the marking glued of
a marking `T` of a torus with one hole and of a marking `C` outside it to the one glued of `T'` and
`C`, for an S-move from `T` to `T'`. -/
theorem isSMove_iff_exists_torus (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    {M M' : FurtherTheory.Marking X IsStraightTriangle} :
    (∃ N N', N ≈ M ∧ N' ≈ M' ∧ IsSMove N N') ↔
      ∃ (C : Surface.Marking X) (U : Set S) (F : C(Body, S)) (hF : IsInnerModel eSurface C U F)
        (R R' : Surface.Marking eSurface) (T T' : FurtherTheory.Marking eSurface IsStraightTriangle)
        (N N' : FurtherTheory.Marking X IsStraightTriangle), IsOfSeams R T ∧ IsOfSeams R' T' ∧
          IsOfSeams (hF.push R) N ∧ IsOfSeams (hF.push R') N' ∧ N ≈ M ∧ N' ≈ M' ∧ IsSMove T T' := by
  have hs : ∀ {A : {A : Surface.Marking X // A.IsStandard}},
      IsOfSeams A.1 (seamTriangleEquiv hS hgn A) := ⟨rfl, rfl, rfl, rfl⟩
  have hex : ∀ {A B : Surface.Marking X}, A.toClass = B.toClass → A ≈ B := Quotient.exact
  constructor
  · rintro ⟨N, N', hN, hN', h⟩
    obtain ⟨⟨A, hA⟩, rfl⟩ := (seamTriangleEquiv hS hgn).surjective N
    obtain ⟨⟨A', hA'⟩, rfl⟩ := (seamTriangleEquiv hS hgn).surjective N'
    rw [isSMove_iff, isSMove_iff_of_seams hs hs] at h
    obtain ⟨U, F, hF, R, R', hR, hR', e, e', h⟩ := exists_torus_of_isSMove hA h
    have ht : ∀ {R : {R : Surface.Marking eSurface // R.IsStandard}},
      IsOfSeams R.1 (seamTriangleEquiv isOfType_body (by norm_num) R) := ⟨rfl, rfl, rfl, rfl⟩
    have key : ∀ {R : Surface.Marking eSurface} {A : Surface.Marking X}, A.IsStandard →
        (hF.push R).toClass = A.toClass → (hF.push R).IsStandard := fun {R A} hA e => by
      obtain ⟨t, -, h⟩ := exists_imageMarking_eq e.symm
      exact h ▸ isStandard_imageMarking t hA
    refine ⟨A, U, F, hF, R, R', _, _, seamTriangleEquiv hS hgn ⟨_, key hA e⟩,
      seamTriangleEquiv hS hgn ⟨_, key hA' e'⟩, ht (R := ⟨R, hR⟩), ht (R := ⟨R', hR'⟩), hs, hs,
      ?_, ?_, ?_⟩
    · exact Setoid.trans ((seamTriangleEquiv_equiv_iff hS hgn).2 (hex e)) hN
    · exact Setoid.trans ((seamTriangleEquiv_equiv_iff hS hgn).2 (hex e')) hN'
    · rwa [isSMove_iff, isSMove_iff_of_seams ht ht]
  · rintro ⟨C, U, F, hF, R, R', T, T', N, N', hT, hT', hN, hN', e, e', h⟩
    rw [isSMove_iff, isSMove_iff_of_seams hT hT'] at h
    obtain ⟨B, B', hB, hB', h⟩ := exists_rel_push (k := .sMove) hF h
    obtain ⟨hA, rfl⟩ := exists_eq_seamTriangleEquiv hS hgn hN
    obtain ⟨hA', rfl⟩ := exists_eq_seamTriangleEquiv hS hgn hN'
    obtain ⟨t, -, rfl⟩ := exists_imageMarking_eq hB.symm
    obtain ⟨t', -, rfl⟩ := exists_imageMarking_eq hB'.symm
    refine ⟨seamTriangleEquiv hS hgn ⟨_, isStandard_imageMarking t hA⟩,
      seamTriangleEquiv hS hgn ⟨_, isStandard_imageMarking t' hA'⟩, ?_, ?_, ?_⟩
    · exact Setoid.trans ((seamTriangleEquiv_equiv_iff hS hgn).2 (hex hB)) e
    · exact Setoid.trans ((seamTriangleEquiv_equiv_iff hS hgn).2 (hex hB')) e'
    · rwa [isSMove_iff, isSMove_iff_of_seams hs hs]

end FurtherNotions
