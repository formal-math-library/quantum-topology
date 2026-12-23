/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Insertion

/-!
# The collar inserted under an annulus as a region

The collar of the double of one slot, placed in a region, is a region with four annuli of triangles.
The region pushed into itself and the collar are glued to the region with three annuli in place of
one.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.tube`: the collar as a region.
* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.gluing`: the gluing.
-/

open Function Set DefectTQFT HQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
  AlgebraicTopology Manifold
open FieldTheoryResults.CutExterior (cellKind wholeSegment)
open FieldTheoryResults.Orbifold (freeFaces faceMapping)
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem compactSpace_slotPattern : CompactSpace slotPattern.Space := by
  let T := slotPattern.collarSystem id
  have h : ⋃ t, range (T.cell t) = univ := eq_univ_of_forall fun z => mem_iUnion.2 <| by
    obtain ⟨t, y, hy⟩ := T.cell_surjective z
    exact ⟨t, y, hy⟩
  exact isCompact_univ_iff.1 (h ▸ isCompact_iUnion fun t => isCompact_range (T.cell t).continuous)

/-- The collar is the solid torus over a triangle, with the triangles on its boundary. -/
theorem exists_slotSolid : ∃ A : slotPattern.Space ≃ₜ wedge × Circle,
    ∀ o e m q, A (slotFace o e m q) = wedgeBoundary (wedgeFace o e m q) := by
  have := compactSpace_slotPattern
  obtain ⟨A, hA, h⟩ := exists_collar_solid (s := wholeSegment Nat.one_pos) [] rfl ⟨0, Nat.one_pos⟩
  exact ⟨(show Continuous (Equiv.ofBijective A hA) from A.continuous).homeoOfEquivCompactToT2,
    fun
    | false, e, m, q => (h e m q).1
    | true, e, m, q => (h e m q).2⟩

theorem wedgeBoundary_injective : Injective wedgeBoundary :=
  (inclusion_injective isCompact_wedge.isClosed.frontier_subset).prodMap injective_id

/-- How the triangles on the ends of the collar meet. -/
theorem slotFace_eq_iff {o e o' e' : Bool} {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} :
    slotFace o e m q = slotFace o' e' m' q' ↔ ring m q = ring m' q' ∧
      (e = e' ∨ ringHeight m q = 1) ∧ (o = o' ∨ ringHeight m q = 0) := by
  obtain ⟨A, hA⟩ := exists_slotSolid
  rw [← A.injective.eq_iff, hA, hA, wedgeBoundary_injective.eq_iff, wedgeFace_eq_iff]

/-- Inner points of the triangles are between the circles of the annulus. -/
theorem ringHeight_ne {m : Fin 4} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, q l ≠ 0) :
    ringHeight m q ≠ 0 ∧ ringHeight m q ≠ 1 := by
  have h : ∀ l, 0 < q l := fun l => (q.2.1 l).lt_of_ne' (hq l)
  have hs := stdSimplex.sum_eq_one q
  rw [Fin.sum_univ_three] at hs
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  fin_cases m <;> simp only [ringHeight, ringWeight] <;> constructor <;> simp <;> linarith

theorem exists_slotFace_eq_iff {z : slotPattern.Space} :
    (∃ o e m q, slotFace o e m q = z) ↔ z ∈ slotPattern.ends := by
  constructor
  · rintro ⟨o, e, m, q, rfl⟩
    cases o
    exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    all_goals
      obtain ⟨e, m, q, rfl⟩ := exists_cell_eq (s := wholeSegment Nat.one_pos) [] rfl
        ⟨0, Nat.one_pos⟩ y
    exacts [⟨false, e, m, q, rfl⟩, ⟨true, e, m, q, rfl⟩]

/-- The triangles on the ends are the free faces of the collar. -/
theorem mem_freeFaces_collarSystem {g : stdSimplex ℝ (Fin 3) → slotPattern.Space} :
    g ∈ freeFaces (slotPattern.collarSystem id) ↔ ∃ o e m, g = slotFace o e m := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := slotPattern.eq_innerFace_or_outerFace id ha
    obtain ⟨⟨⟨j, κ⟩, e⟩, rfl⟩ := (wholeSegment Nat.one_pos).doubleIndex.surjective i
    obtain ⟨m, rfl⟩ := cellKind.surjective κ
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rcases hi with rfl | rfl
    · refine ⟨false, e, m, funext fun q => (slotPattern.cell_innerFace id _ q).trans ?_⟩
      rw [Segment.doublePattern_tri]
      rfl
    · refine ⟨true, e, m, funext fun q => (slotPattern.cell_outerFace id _ q).trans ?_⟩
      rw [Segment.doublePattern_tri]
      rfl
  · rintro ⟨o, e, m, rfl⟩
    cases o
    · refine ⟨_, slotPattern.mate_innerFace id ((wholeSegment Nat.one_pos).doubleIndex
        ((⟨0, Nat.one_pos⟩, cellKind m), e)), funext fun q =>
          (slotPattern.cell_innerFace id _ q).trans ?_⟩
      rw [Segment.doublePattern_tri]
      rfl
    · refine ⟨_, slotPattern.mate_outerFace id ((wholeSegment Nat.one_pos).doubleIndex
        ((⟨0, Nat.one_pos⟩, cellKind m), e)), funext fun q =>
          (slotPattern.cell_outerFace id _ q).trans ?_⟩
      rw [Segment.doublePattern_tri]
      rfl

namespace Region.Insertion.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} {h : P.Insertion f} {D : P.Model} (F : h.Filling D)

/-- **The collar as a region** with the triangles on its ends. -/
def tube : Region X x :=
  { P with
    carrier := range F.place
    Index := Bool × Bool × Fin 4
    face := fun i => F.place.comp (slotFace i.1 i.2.1 i.2.2) }

theorem place_mem_rim_iff {z : slotPattern.Space} :
    F.place z ∈ F.tube.rim ↔ z ∈ slotPattern.ends := by
  rw [← exists_slotFace_eq_iff]
  constructor
  · intro hz
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 hz
    exact ⟨_, _, _, q, F.injective_place hq⟩
  · rintro ⟨o, e, m, q, rfl⟩
    exact mem_iUnion.2 ⟨(o, e, m), q, rfl⟩

theorem isProper_tube : F.tube.IsProper where
  rim_subset := iUnion_subset fun i => by
    rintro - ⟨q, rfl⟩
    exact mem_range_self _
  injective_face i i' e := by
    have e' : slotFace i.1 i.2.1 i.2.2 stdSimplex.barycenter =
        slotFace i'.1 i'.2.1 i'.2.2 stdSimplex.barycenter :=
      F.injective_place (DFunLike.congr_fun e _)
    obtain ⟨h₁, h₂, h₃⟩ := slotFace_eq_iff.1 e'
    have hb := ringHeight_ne (m := i.2.2) barycenter_ne_zero
    exact Prod.ext (h₃.resolve_right hb.1) (Prod.ext (h₂.resolve_right hb.2)
      (eq_of_ring_eq barycenter_ne_zero h₁))

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The collar is a part of the region with three annuli in place of one. -/
def tubePart : F.tube.Part (P.withTriangles f) φ :=
  .ofMap (.id _) injective_id F.range_subset
    (fun q _ c hc => (singularChainPush_id (X := P.around.W) 3 c).symm ▸ hc) (fun _ _ hq => hq)
    (fun _ => 1) (fun _ _ => rfl) fun p p' _ hp => by
      rw [inv_one, one_mul, mul_one]
      exact PathDegree.deg_eq_of_apply_eq _ _ _ fun t => Subtype.ext (hp t)

/-- **The region pushed into itself and the collar** make the region with three annuli in place of
one. -/
def gluing (hP : P.IsRegular) : Gluing P F.tube (P.withTriangles f) φ where
  left := D.pushPart F.depth F.depth_nonneg F.depth_lt φ hP F.depth_vertex f
  right := F.tubePart φ
  carrier_subset := F.carrier_subset.trans (union_subset_union_right _ (image_id _).ge)
  Common := Fin 4
  first := h.index
  second m := (false, h.copy, m)
  injective_first := h.index_injective
  injective_second _ _ e := congrArg (fun i : Bool × Bool × Fin 4 => i.2.2) e
  face_eq m q := (F.place_old m q).symm
  exists_of_eq q hq := by
    rintro - ⟨z, rfl⟩ e
    exact F.exists_face_eq q hq z e
  exists_left i hi := by
    obtain ⟨j, hj⟩ := h.exists_old i hi
    refine ⟨j, fun q => (DFunLike.congr_fun hj q).trans ?_⟩
    exact (D.push_eq_self F.depth (F.depth_old i hi q)).symm
  exists_right i hi := by
    obtain ⟨o, e, m⟩ := i
    have ho : (o, e) ≠ (false, h.copy) := fun ho => hi ⟨m, by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
      rfl⟩
    obtain ⟨j, hj⟩ := h.exists_new o e m ho
    exact ⟨j, fun q => (DFunLike.congr_fun hj q).trans (F.place_new o e m q ho).symm⟩
  face_cases j := by
    rcases h.face_cases j with ⟨i, hi, hj⟩ | ⟨o, e, m, ho, hj⟩
    · exact .inl ⟨i, hi, fun q => (DFunLike.congr_fun hj q).trans
        (D.push_eq_self F.depth (F.depth_old i hi q)).symm⟩
    · refine .inr ⟨(o, e, m), ?_, fun q =>
        (DFunLike.congr_fun hj q).trans (F.place_new o e m q ho).symm⟩
      rintro ⟨m', hm⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hm
      exact ho (Prod.ext h₁.symm (Prod.mk.inj h₂).1.symm)

instance (hP : P.IsRegular) : Fintype (F.gluing φ hP).Common :=
  inferInstanceAs (Fintype (Fin 4))

variable {φ} (T : (P.withTriangles f).System φ)

/-- The collar in the space of a system. -/
def lift : C(slotPattern.Space, T.Space) :=
  ⟨fun z => T.isEmbedding.toHomeomorph.symm
      ⟨F.place z, T.range_place.ge (F.range_subset (mem_range_self z))⟩,
    T.isEmbedding.toHomeomorph.symm.continuous.comp (F.place.continuous.subtype_mk _)⟩

theorem place_lift (z : slotPattern.Space) : T.place (F.lift T z) = F.place z :=
  congrArg Subtype.val (T.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- **The system of the collar**, with the degrees of a system in the region. -/
def system (hT : ∀ z, T.gauge z = 1) (hs : ∀ z, F.place z ∉ F.tube.rim →
    IsLocalCycleAt P.around.orientation.toOrientation
      (singularChainPush 3 F.place (slotPattern.collarSystem id).chain) (F.place z)) :
    F.tube.System φ where
  Space := slotPattern.Space
  place := F.place
  isEmbedding := by
    have := compactSpace_slotPattern
    exact (F.place.continuous.isClosedEmbedding F.injective_place).isEmbedding
  range_place := rfl
  system := { slotPattern.collarSystem id with
    mem_boundary := fun t y hy =>
      F.place_mem_rim_iff.trans ((slotPattern.collarSystem id).mem_boundary t y hy) }
  isGlued := slotPattern.isGlued_collarSystem id
  isLocalCycleAt := hs
  mem_freeFaces g := by
    refine (mem_freeFaces_collarSystem (g := g)).trans ⟨?_, ?_⟩
    · rintro ⟨o, e, m, rfl⟩
      exact ⟨(o, e, m), fun q => rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, _, _, funext fun q => F.injective_place (hi q)⟩
  degree := T.degree.comap (F.lift T)
  gauge _ := 1
  gauge_vertex _ _ _ _ := rfl
  degree_free p := by
    have hj : ∀ q : F.tube.free F.place, F.lift T q.1 ∈ (P.withTriangles f).free T.place :=
      fun q => by
        show T.place _ ∉ P.graph
        rw [place_lift]
        exact q.2
    let j : C(F.tube.free F.place, (P.withTriangles f).free T.place) :=
      ⟨fun q => ⟨F.lift T q.1, hj q⟩,
        ((F.lift T).continuous.comp continuous_subtype_val).subtype_mk hj⟩
    refine (T.degree_free (p.map j.continuous)).trans ?_
    rw [hT, hT]
    refine congrArg (1⁻¹ * · * 1) (PathDegree.deg_eq_of_apply_eq _ _ _ fun t => Subtype.ext ?_)
    exact F.place_lift T _

end Region.Insertion.Filling

end FurtherTheorems.GraphHQFT

end
