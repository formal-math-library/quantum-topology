/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Tube

/-!
# The orientation of the inserted collar

The inner points of the collar inserted under an annulus are an open connected set.  If the collar
continues an oriented system of the region with the opposite sign at one triangle of the annulus, it
is oriented as well.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.isLocalCycleAt`: the chain of the collar is a
  local cycle.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem
  FieldTheoryResults.PinchCollar AlgebraicTopology Manifold Module
open FieldTheoryResults.CutExterior (cellKind wholeSegment)
open FieldTheoryResults.Orbifold (freeFaces faceMapping)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem isClosed_ends : IsClosed slotPattern.ends := by
  have h : slotPattern.ends = {w | w.1.2 = 0} ∪ {w | w.1.2 = slotPattern.moved w.1.1} :=
    Set.ext fun _ => slotPattern.mem_ends_iff
  rw [h]
  exact (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) (by fun_prop))

/-- The points of the collar off its ends are connected. -/
theorem isPreconnected_compl_ends : IsPreconnected slotPattern.endsᶜ := by
  obtain ⟨A, hA⟩ := exists_slotSolid
  have hK : IsPreconnected (interior wedge) := convex_wedge.interior.isPreconnected
  have : PreconnectedSpace (interior wedge) := isPreconnected_iff_preconnectedSpace.1 hK
  let B : interior wedge × ℝ → slotPattern.Space := fun z =>
    A.symm (⟨z.1, interior_subset z.1.2⟩, Circle.exp z.2)
  have hB : Continuous B := by fun_prop
  convert isPreconnected_range hB using 1
  ext z
  rw [mem_compl_iff, ← exists_slotFace_eq_iff]
  have hf : frontier wedge = wedge \ interior wedge := isCompact_wedge.isClosed.frontier_eq
  constructor
  · intro hz
    have hi : ((A z).1 : ℂ) ∈ interior wedge := by
      by_contra hi
      obtain ⟨o, e, m, q, hq⟩ := exists_wedgeFace_eq (⟨(A z).1, hf ▸ ⟨(A z).1.2, hi⟩⟩, (A z).2)
      exact hz ⟨o, e, m, q, A.injective ((hA o e m q).trans (congrArg wedgeBoundary hq))⟩
    refine ⟨(⟨_, hi⟩, Complex.arg (A z).2), (A.symm_apply_eq).2 (Prod.ext rfl ?_)⟩
    exact Circle.exp_arg _
  · rintro ⟨⟨p, t⟩, rfl⟩ ⟨o, e, m, q, hq⟩
    have h := congrArg (fun w : wedge × Circle => (w.1 : ℂ))
      ((hA o e m q).symm.trans (A.symm_apply_eq.1 hq.symm).symm)
    exact (hf ▸ (wedgeFace o e m q).1.2 : _ ∈ wedge \ interior wedge).2 (h ▸ p.2)

namespace Region.Insertion.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} {h : P.Insertion f} {D : P.Model} (F : h.Filling D)
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- The points of the old annulus are on new triangles. -/
theorem exists_place_eq_face (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ∃ o e m' q',
    (o, e) ≠ (false, h.copy) ∧ F.place (slotFace o e m' q') = P.face (h.index m) q := by
  obtain ⟨o, e, m', q', ho, e'⟩ := (h.isSeries.cover _).1 ⟨m, q, rfl⟩
  exact ⟨o, e, m', q', ho, (F.place_new o e m' q' ho).trans (e'.trans (by rw [h.face_index]))⟩

/-- The pushed region meets the collar in its ends. -/
theorem mem_ends_of_push_eq {p : P.around.W} (hp : p ∈ P.carrier) {z : slotPattern.Space}
    (e : D.push F.depth p = F.place z) : z ∈ slotPattern.ends := by
  obtain ⟨m, q, rfl⟩ := F.exists_face_eq p hp z e
  exact exists_slotFace_eq_iff.1 ⟨_, _, m, q, F.injective_place ((F.place_old m q).trans e)⟩

/-- The collar meets the triangles of the region in its ends. -/
theorem mem_ends_of_mem_rim (hP : P.IsProper) {z : slotPattern.Space} (hz : F.place z ∈ P.rim) :
    z ∈ slotPattern.ends := by
  obtain ⟨i, q, hq⟩ := mem_iUnion.1 hz
  by_cases hi : i ∈ range h.index
  · obtain ⟨m, rfl⟩ := hi
    obtain ⟨o, e, m', q', -, e'⟩ := F.exists_place_eq_face m q
    exact exists_slotFace_eq_iff.1 ⟨o, e, m', q', F.injective_place (e'.trans hq)⟩
  · exact F.mem_ends_of_push_eq (hP.face_mem i q)
      ((D.push_eq_self F.depth (F.depth_old i hi q)).trans hq)

/-- Inner points of the old annulus are pushed into the region. -/
theorem place_slotFace_notMem (hP : P.IsProper) (S : P.System φ) {m : Fin 4}
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, q l ≠ 0) :
    F.place (slotFace false h.copy m q) ∉ P.rim := fun hr => by
  obtain ⟨i, q', hq'⟩ := mem_iUnion.1 hr
  by_cases hi : i ∈ range h.index
  · obtain ⟨m', rfl⟩ := hi
    obtain ⟨o, e, m'', q'', ho, e'⟩ := F.exists_place_eq_face m' q'
    obtain ⟨-, h₁, h₂⟩ := slotFace_eq_iff.1 (F.injective_place (hq'.symm.trans e'.symm))
    exact ho (Prod.ext (h₂.resolve_right (ringHeight_ne hq).1).symm
      (h₁.resolve_right (ringHeight_ne hq).2).symm)
  · refine hi ⟨m, (S.eq_of_face_eq hP hq (D.injOn_push F.depth F.depth_nonneg F.depth_lt
      (hP.face_mem _ q) (hP.face_mem i q') ?_)).1⟩
    rw [← F.place_old, ← hq']
    exact (D.push_eq_self F.depth (F.depth_old i hi q')).symm

/-- **The inner points of the collar** are what the push leaves of the inner points of the
region. -/
theorem image_compl_ends (hP : P.IsProper) :
    F.place '' slotPattern.endsᶜ = (P.carrier \ P.rim) \ D.push F.depth '' P.carrier := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨F.range_subset (mem_range_self z), fun h => hz (F.mem_ends_of_mem_rim hP h)⟩,
      fun ⟨p, hp, e⟩ => hz (F.mem_ends_of_push_eq hp e)⟩
  · rintro ⟨⟨hw, hr⟩, hp⟩
    obtain ⟨z, rfl⟩ := (F.carrier_subset hw).resolve_left hp
    refine ⟨z, fun hz => ?_, rfl⟩
    obtain ⟨o, e, m, q, rfl⟩ := exists_slotFace_eq_iff.2 hz
    by_cases ho : (o, e) = (false, h.copy)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
      exact hp ⟨_, hP.face_mem _ q, (F.place_old m q).symm⟩
    · obtain ⟨m', q', e'⟩ := (h.isSeries.cover _).2 ⟨o, e, m, q, ho, rfl⟩
      exact hr (mem_iUnion.2 ⟨h.index m', q', by rw [h.face_index, e', F.place_new o e m q ho]⟩)

variable (S : P.System φ) {m : Fin 4} {a : Fin S.system.card × Fin 4}

/-- **The chain of the collar is a local cycle** if the collar continues an oriented system of the
region with the opposite sign at a triangle of the annulus. -/
theorem isLocalCycleAt (hP : P.IsRegular) (ha : S.system.mate a = none)
    (haf : ∀ q, S.place (faceMapping S.system a q) = P.face (h.index m) q)
    (hs : S.system.outgoing a = (wholeSegment Nat.one_pos).cellPositive
      ((⟨0, Nat.one_pos⟩, cellKind m), h.copy))
    {z : slotPattern.Space} (hz : F.place z ∉ F.tube.rim) :
    IsLocalCycleAt P.around.orientation.toOrientation
      (singularChainPush 3 F.place (slotPattern.collarSystem id).chain) (F.place z) := by
  let L := D.pushPart F.depth F.depth_nonneg F.depth_lt φ hP F.depth_vertex f
  set i := (wholeSegment Nat.one_pos).doubleIndex ((⟨0, Nat.one_pos⟩, cellKind m), h.copy) with hi
  have hb : ∀ q, F.place (faceMapping (slotPattern.collarSystem id)
      (slotPattern.innerFace id i) q) = D.push F.depth (P.face (h.index m) q) := fun q => by
    refine (congrArg F.place (slotPattern.cell_innerFace id i q)).trans ?_
    rw [hi, Segment.doublePattern_tri]
    exact F.place_old m q
  have hinner : ∀ t y, (∀ l, 0 < y l) →
      (slotPattern.collarSystem id).cell t y ∉ slotPattern.ends := fun t y hy hz => by
    have h0 : (Finset.univ.filter fun l => y l = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun l _ => (hy l).ne'
    obtain ⟨l, hl, -⟩ := ((slotPattern.collarSystem id).mem_boundary t y
      (by rw [h0]; exact zero_le_one)).1 hz
    exact (hy l).ne' hl
  let g : C(S.Space, P.around.W) := L.onSpace S
  have hg : ∀ z, g z = D.push F.depth (S.place z) := fun _ => rfl
  obtain ⟨t, y, hy, hc⟩ := exists_isLocalCycleAt (T := S.system)
    (T' := slotPattern.collarSystem id) (f := g) (f' := F.place)
    (o := P.around.orientation.toOrientation) (a := a) (b := slotPattern.innerFace id i)
    (fun z z' e => S.isEmbedding.injective (D.injOn_push F.depth F.depth_nonneg F.depth_lt
      (S.place_mem z) (S.place_mem z') e)) F.injective_place ha (slotPattern.mate_innerFace id i)
    (fun q => (congrArg (D.push F.depth) (haf q)).trans (hb q).symm)
    (by
      rw [hg, haf, ← F.place_old]
      refine hP.inner_subset ⟨F.range_subset (mem_range_self _), ?_⟩
      exact F.place_slotFace_notMem hP.isProper S barycenter_ne_zero)
    (fun t y hy => L.isLocalCycleAt_place S (S.place_cell_notMem hy))
    (fun t y hy ⟨z, hz⟩ => by
      obtain ⟨m, q, e⟩ := F.exists_face_eq _ (S.place_mem _) z hz.symm
      exact S.place_cell_notMem hy (mem_iUnion.2 ⟨_, q, e⟩))
    (fun t y hy ⟨z, hz⟩ => hinner t y hy (F.mem_ends_of_push_eq (S.place_mem z) hz))
    (hs.trans (((wholeSegment Nat.one_pos).doublePattern_positive [] _).symm.trans
      ((Bool.not_not _).symm.trans (congrArg not (slotPattern.outgoing_innerFace id i)).symm)))
  have hΩ : IsOpen (F.place '' slotPattern.endsᶜ) := by
    rw [F.image_compl_ends hP.isProper]
    refine hP.isOpen_inner.sdiff (IsCompact.isClosed ?_)
    rw [← D.range_place]
    exact (isCompact_range D.place.continuous).image_of_continuousOn
      (D.range_place ▸ D.continuousOn_push F.depth)
  refine hc.of_isPreconnected finrank_euclideanSpace_fin hΩ
    (isPreconnected_compl_ends.image _ F.place.continuous.continuousOn) (fun w hw => ?_) ?_
    (mem_image_of_mem _ (hinner t y hy))
    (mem_image_of_mem _ fun hz' => hz (F.place_mem_rim_iff.2 hz'))
  · rw [F.image_compl_ends hP.isProper] at hw
    exact hP.inner_subset hw.1
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ F.place (T := (F.place '' slotPattern.endsᶜ)ᶜ)
      (fun z hz ⟨z', hz', e⟩ => hz' (F.injective_place e ▸ hz))
      ((slotPattern.collarSystem id).boundary_chain_mem isClosed_ends)

end Region.Insertion.Filling

end FurtherTheorems.GraphHQFT

end
