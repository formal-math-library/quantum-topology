/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FockGoncharov.Atlas.Witnesses.Framed
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Atlas

/-!
# The framed local system on the dual graph of a triangulation

A framed `PGL₂`-local system on a surface gives one on the trivalent ribbon graph that is dual to an
ideal triangulation of the surface: the fibres at the vertices of the graph are those at the centres
of the faces, the transport along an edge goes through the midpoint of the dual edge, and the flags
are the lines at the corners of the faces. Both systems have the same coordinates.

## Main definitions

* `FurtherNotions.CrossRatioFlip.flagPoint`: the point of the projective line given by a flag.
* `FurtherNotions.CrossRatioFlip.graphSystem`: the framed local system on the dual graph.

## Main statements

* `FurtherNotions.CrossRatioFlip.HasCrossRatios.coordinate_graphSystem`: it has the same coordinates.
* `FurtherNotions.CrossRatioFlip.exists_isIsomorphic_graphSystem`: every framed local system on the
  graph whose coordinates are not zero comes from one on the surface.
* `FurtherNotions.CrossRatioFlip.HasCrossRatios.isIsomorphic_flip_graphSystem`: a flip of the graph
  belongs to the exchange of a diagonal.
-/

open Matrix Projectivization FockGoncharov FockGoncharov.AtlasSanity Surface
open GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace FurtherNotions.CrossRatioFlip

universe u v

variable {K : Type v} [Field K]

/-! ### Flags as points of the projective line -/

section Point

/-- The first column of an invertible matrix is not zero. -/
theorem firstColumn_ne_zero (g : GL (Fin 2) K) : (g : Matrix (Fin 2) (Fin 2) K)ᵀ 0 ≠ 0 := by
  intro h
  have hd : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := congrFun h 0
  have h1 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := congrFun h 1
  rw [det_fin_two, h0, h1, zero_mul, mul_zero, sub_zero] at hd
  exact hd rfl

/-- The point of the projective line given by a flag of the plane, which is a line. -/
def flagPoint (F : Flag K 2) : ℙ K (Fin 2 → K) :=
  mk K (flagFrame F 0) (firstColumn_ne_zero _)

/-- The point of the flag of a matrix is its first column. -/
theorem flagPoint_mk (g : GL (Fin 2) K) :
    flagPoint (g : Flag K 2) = mk K _ (firstColumn_ne_zero g) :=
  not_not.1 <| (area_ne_zero_iff _ _).not.1 <| not_not.2 <| sub_eq_zero.2 <|
    flag_eq_iff_det.1 (QuotientGroup.out_eq' _)

/-- Projective transformations act on flags as on points. -/
theorem flagPoint_smul (A : PGL(2, K)) (F : Flag K 2) : flagPoint (A • F) = A • flagPoint F := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective A
  induction F using QuotientGroup.induction_on with | H h
  rw [flagPoint_mk, PGL.mk_smul_mk]
  exact flagPoint_mk (g * h)

/-- The cross-ratios of four flags and of the four points agree. -/
theorem pointCrossRatio_flagPoint (a b c d : Flag K 2) :
    pointCrossRatio (flagPoint a) (flagPoint b) (flagPoint c) (flagPoint d) =
      crossRatio ![a, b, c, d] := by
  rw [crossRatio_eq]
  exact pointCrossRatio_mk _ _ _ _

end Point

/-! ### The system on the dual graph -/

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {F E : Type*} {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {Γ : TrivalentRibbonGraph E}
  {δ : E × Bool ≃ F × Fin 3}

section Centre

variable {m : ℕ} (T) (L : FramedLocalSystem K m P)

/-- The flag at a corner of a face, seen from the centre of the face. -/
def centreFlag (f : F) (i : Fin 3) : Flag K m :=
  (exists_isCornerFlag T L f i triangleCentre).choose

/-- The defining property of `centreFlag`. -/
theorem isCornerFlag_centreFlag (f : F) (i : Fin 3) :
    IsCornerFlag T L f i triangleCentre (centreFlag T L f i) :=
  (exists_isCornerFlag T L f i triangleCentre).choose_spec

/-- The flags seen from the midpoint of a side. -/
theorem flagAt_eq_smul_centreFlag (q : F × Fin 3) (j : Fin 3) :
    flagAt T L q j = classTransport L.localSystem
      (T.faceClass q.1 triangleCentre (triangleMid q.2)) • centreFlag T L q.1 (q.2 + j) :=
  flagAt_eq ((isCornerFlag_centreFlag T L q.1 (q.2 + j)).move _)

end Centre

/-- **The framed local system on the dual graph.** The fibres at the vertices are those at the
centres of the faces, the transport along an oriented edge is that from centre to centre through the
midpoint of the dual edge, and the flag of the hole on the left of an oriented edge is the line at
the corner of the face on the left of this edge. -/
def graphSystem (hΓ : IsDual Γ T δ) (L : FramedLocalSystem K 2 P) : FramedSystem Γ K where
  transport d := centreCrossing T L (δ d) (δ (otherEnd d))
  transport_otherEnd d := by
    rw [otherEnd_otherEnd_eq, centreCrossing_inv, inv_mul_cancel]
    rfl
  flag d := flagPoint (centreFlag T L (δ d).1 ((δ d).2 + 1))
  flag_left d := by
    have h : δ (otherEnd d) = ((δ (Γ.left d)).1, (δ (Γ.left d)).2 + 1) := by
      rw [← hΓ.2, RibbonGraphSanity.rot_left]
    rw [← flagPoint_smul, h, ← Prod.mk.eta (p := δ d)]
    exact congrArg flagPoint (centreCrossing_smul_add_one (isCornerFlag_centreFlag T L)
      (h ▸ hΓ.isMate d)).symm

variable {L : FramedLocalSystem K 2 P} {x : E → K}

/-- The flag at the next corner of a face. -/
theorem flag_graphSystem_rot (hΓ : IsDual Γ T δ) (d : E × Bool) :
    (graphSystem hΓ L).flag (Γ.rot d) = flagPoint (centreFlag T L (δ d).1 ((δ d).2 + 2)) := by
  show flagPoint (centreFlag T L (δ (Γ.rot d)).1 ((δ (Γ.rot d)).2 + 1)) = _
  rw [hΓ.2, fin_three_add_one_add_one]

/-- The cross-ratios of the system on the dual graph, through the lines at the sides. -/
theorem edgeRatio_graphSystem (hΓ : IsDual Γ T δ) (d : E × Bool) :
    (graphSystem hΓ L).edgeRatio d = crossRatio ![flagAt T L (δ d) 1, flagAt T L (δ d) 2,
      flagAt T L (δ d) 0, flagAt T L (δ (otherEnd d)) 2] := by
  set u := classTransport L.localSystem
    (T.faceClass (δ d).1 triangleCentre (triangleMid (δ d).2)) with hu
  have h (j : Fin 3) : flagAt T L (δ d) j = u • centreFlag T L (δ d).1 ((δ d).2 + j) :=
    flagAt_eq_smul_centreFlag T L (δ d) j
  have h' : flagAt T L (δ (otherEnd d)) 2 = u • centreCrossing T L (δ (otherEnd d)) (δ d) •
      centreFlag T L (δ (otherEnd d)).1 ((δ (otherEnd d)).2 + 2) := by
    rw [flagAt_eq_smul_centreFlag, smul_smul, centreCrossing, hu, ← mul_assoc,
      ← classTransport_trans, T.faceClass_trans, T.faceClass_self, classTransport_refl, one_mul]
  rw [← pointCrossRatio_flagPoint, h, h, h, h', flagPoint_smul, flagPoint_smul, flagPoint_smul,
    flagPoint_smul, pointCrossRatio_smul, flagPoint_smul, FramedSystem.edgeRatio,
    flag_graphSystem_rot, flag_graphSystem_rot, flag_graphSystem_rot, hΓ.2]
  have e : (graphSystem hΓ L).transport (otherEnd d) =
      centreCrossing T L (δ (otherEnd d)) (δ d) := by
    show centreCrossing T L _ (δ (otherEnd (otherEnd d))) = _
    rw [otherEnd_otherEnd_eq]
  rw [e]
  exact congrArg (fun i => pointCrossRatio _ _ (flagPoint (centreFlag T L (δ d).1 i)) _)
    ((fin_three_add_one_add_two _).trans (add_zero _).symm)

/-- **The system on the dual graph has the same coordinates.** -/
theorem HasCrossRatios.coordinate_graphSystem (hΓ : IsDual Γ T δ) (hx : HasCrossRatios T L x) :
    (graphSystem hΓ L).coordinate = x := by
  funext e
  have h := (hx.square (hΓ.isMate (e, false))).1
  rw [hΓ.1] at h
  rw [h, ← crossRatio_rotate]
  exact edgeRatio_graphSystem hΓ (e, false)

/-- Cross-ratios are not zero. -/
theorem HasCrossRatios.ne_zero (hΓ : IsDual Γ T δ) (hx : HasCrossRatios T L x) (e : E) :
    x e ≠ 0 := by
  obtain ⟨h, ⟨h1, h2, h3, h4⟩, -⟩ := hx.square (hΓ.isMate (e, false))
  rw [hΓ.1] at h
  rw [h, crossRatio_eq]
  exact div_ne_zero (mul_ne_zero (bracket_eq_zero_iff.not.2 h1) (bracket_eq_zero_iff.not.2 h3))
    (mul_ne_zero (bracket_eq_zero_iff.not.2 h4.symm) (bracket_eq_zero_iff.not.2 h2))

/-- **Every framed local system on the dual graph** whose coordinates are not zero comes from a
framed local system on the surface. -/
theorem exists_isIsomorphic_graphSystem (hΓ : IsDual Γ T δ) (S : FramedSystem Γ K)
    (h : ∀ e, S.coordinate e ≠ 0) :
    ∃ L : FramedLocalSystem K 2 P, HasCrossRatios T L S.coordinate ∧
      S.IsIsomorphic (graphSystem hΓ L) := by
  obtain ⟨L, hL⟩ := exists_hasCrossRatios hΓ h
  exact ⟨L, hL, (S.isIsomorphic_iff _ h).2 (hL.coordinate_graphSystem hΓ)⟩

/-- **The flip of the system on the dual graph** is, up to isomorphism, the system on the graph that
is dual to the triangulation after the exchange of the diagonal. -/
theorem HasCrossRatios.isIsomorphic_flip_graphSystem [DecidableEq E] [DecidableEq F]
    (hΓ : IsDual Γ T δ) (hx : HasCrossRatios T L x) {k : E} (hk : ¬ Γ.IsLoop k) (hX : x k ≠ -1) :
    ((graphSystem hΓ L).flip k).IsIsomorphic (graphSystem (hΓ.flip hk) L) := by
  have h := hx.flip hΓ hk hX
  have e : FramedSystem.coordinate ((graphSystem hΓ L).flip k) = xFlip Γ k x := by
    rw [FramedSystem.coordinate_flip _ (hx.coordinate_graphSystem hΓ ▸ hx.ne_zero hΓ),
      hx.coordinate_graphSystem hΓ]
  exact (FramedSystem.isIsomorphic_iff _ _ (e ▸ h.ne_zero (hΓ.flip hk))).2
    ((h.coordinate_graphSystem (hΓ.flip hk)).trans e.symm)

end FurtherNotions.CrossRatioFlip
