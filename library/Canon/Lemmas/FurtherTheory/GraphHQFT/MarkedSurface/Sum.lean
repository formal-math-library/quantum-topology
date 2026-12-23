/-
Disjoint unions of coloured surfaces exist.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.SumMaps

/-!
# Sums of coloured surfaces

## Main definitions

* `MarkedSurface.sum`: the disjoint union of two marked surfaces, with its inclusions.

## Main results

* `ColouredSurface.exists_disjointUnion`: two coloured surfaces have a disjoint union.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

section Sets

variable {A B : Type*} {S : Set A} {T : Set B}

theorem inl_mem_union {m : A} : Sum.inl m ∈ Sum.inl '' S ∪ Sum.inr '' T ↔ m ∈ S := by
  simp

theorem inr_mem_union {m : B} : Sum.inr m ∈ Sum.inl '' S ∪ Sum.inr '' T ↔ m ∈ T := by
  simp

end Sets

variable (M N : MarkedSurface X x)

/-- The marked points of a disjoint union. -/
def sumMarks : Set (M.M ⊕ N.M) :=
  Sum.inl '' M.marks ∪ Sum.inr '' N.marks

variable {M N} in
theorem inl_mem_sumMarks {m : M.M} : .inl m ∈ sumMarks M N ↔ m ∈ M.marks :=
  inl_mem_union

variable {M N} in
theorem inr_mem_sumMarks {m : N.M} : .inr m ∈ sumMarks M N ↔ m ∈ N.marks :=
  inr_mem_union

theorem finite_sumMarks : (sumMarks M N).Finite :=
  (M.finite_marks.image _).union (N.finite_marks.image _)

/-- The map of the complement of the marked points of a disjoint union. -/
def sumMap (g : C(↥M.marksᶜ, X)) (h : C(↥N.marksᶜ, X)) : C(↥(sumMarks M N)ᶜ, X) where
  toFun
    | ⟨.inl m, hm⟩ => g ⟨m, fun h => hm (inl_mem_sumMarks.2 h)⟩
    | ⟨.inr n, hn⟩ => h ⟨n, fun h => hn (inr_mem_sumMarks.2 h)⟩
  continuous_toFun := by
    have hv : ∀ {Y : Type} [TopologicalSpace Y] [T1Space Y] {S : Set Y}, S.Finite →
        IsOpenEmbedding (Subtype.val : ↥Sᶜ → Y) := fun h =>
      h.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    have hi : IsOpenEmbedding fun m : ↥M.marksᶜ =>
        (⟨.inl m, fun h => m.2 (inl_mem_sumMarks.1 h)⟩ : ↥(sumMarks M N)ᶜ) :=
      .of_comp _ (hv (finite_sumMarks M N)) (IsOpenEmbedding.inl.comp (hv M.finite_marks))
    have hj : IsOpenEmbedding fun m : ↥N.marksᶜ =>
        (⟨.inr m, fun h => m.2 (inr_mem_sumMarks.1 h)⟩ : ↥(sumMarks M N)ᶜ) :=
      .of_comp _ (hv (finite_sumMarks M N)) (IsOpenEmbedding.inr.comp (hv N.finite_marks))
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨m | n, hm⟩
    · exact (hi.continuousAt_iff (x := ⟨m, fun h => hm (inl_mem_sumMarks.2 h)⟩)).1
        g.continuous.continuousAt
    · exact (hj.continuousAt_iff (x := ⟨n, fun h => hm (inr_mem_sumMarks.2 h)⟩)).1
        h.continuous.continuousAt

/-- The disjoint union of two marked surfaces. -/
def sum : MarkedSurface X x where
  toPointedClosedManifold :=
    FieldTheoryResults.HQFTUnique.sumPointed M.toPointedClosedManifold N.toPointedClosedManifold
  marks := sumMarks M N
  finite_marks := finite_sumMarks M N
  disjoint_marks := by
    rw [disjoint_left]
    rintro (m | n) hm (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact disjoint_left.1 M.disjoint_marks (inl_mem_sumMarks.1 hm) (Sum.inl_injective h ▸ hp)
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact disjoint_left.1 N.disjoint_marks (inr_mem_sumMarks.1 hm) (Sum.inr_injective h ▸ hp)
  direction
    | ⟨.inl m, h⟩ => M.direction ⟨m, inl_mem_sumMarks.1 h⟩
    | ⟨.inr n, h⟩ => N.direction ⟨n, inr_mem_sumMarks.1 h⟩
  sign
    | ⟨.inl m, h⟩ => M.sign ⟨m, inl_mem_sumMarks.1 h⟩
    | ⟨.inr n, h⟩ => N.sign ⟨n, inr_mem_sumMarks.1 h⟩
  mapClass := .mk ⟨sumMap M N M.mapClass.out.1 N.mapClass.out.1, by
    rintro ⟨_, hm⟩ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact M.mapClass.out.2 ⟨p, _⟩ hp
    · exact N.mapClass.out.2 ⟨p, _⟩ hp⟩

section Derivative

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]

theorem sameRay_inl (a : M) (v : TangentSpace (𝓡 2) a) :
    SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) (Sum.inl : M → M ⊕ N) a v) v := by
  rw [hasMFDerivAt_inl.mfderiv]
  exact .refl _

theorem sameRay_inr (a : N) (v : TangentSpace (𝓡 2) a) :
    SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) (Sum.inr : N → M ⊕ N) a v) v := by
  rw [hasMFDerivAt_inr.mfderiv]
  exact .refl _

end Derivative

/-- The inclusion of the first surface. -/
def inl : M.IsoOnto (M.sum N) (range Sum.inl) where
  toFun := Sum.inl
  isLocalDiffeomorph := isLocalDiffeomorph_inl
  injective := Sum.inl_injective
  range_eq := rfl
  isPreserving := M.orientation.isPreserving_inl N.orientation
  mem_basepoints _ := inl_mem_union
  mem_marks _ := inl_mem_sumMarks
  direction_eq a := sameRay_inl (N := N.M) (a : M.M) (M.direction a).someVector
  sign_eq _ := rfl
  mapClass_comp := (congrArg BasedMap.HomotopyClass.mk (Subtype.ext
    (ContinuousMap.ext fun _ => rfl))).trans M.mapClass.out_eq

/-- The inclusion of the second surface. -/
def inr : N.IsoOnto (M.sum N) (range Sum.inr) where
  toFun := Sum.inr
  isLocalDiffeomorph := isLocalDiffeomorph_inr
  injective := Sum.inr_injective
  range_eq := rfl
  isPreserving := M.orientation.isPreserving_inr N.orientation
  mem_basepoints _ := inr_mem_union
  mem_marks _ := inr_mem_sumMarks
  direction_eq a := sameRay_inr (M := M.M) (a : N.M) (N.direction a).someVector
  sign_eq _ := rfl
  mapClass_comp := (congrArg BasedMap.HomotopyClass.mk (Subtype.ext
    (ContinuousMap.ext fun _ => rfl))).trans N.mapClass.out_eq

theorem exists_track (a : M.marks) : ∃ p, Nonempty (M.Track p a) := by
  obtain ⟨p, ⟨hp, hc⟩, -⟩ := M.existsUnique_basepoint a
  let q : M.Point := ⟨⟨p, fun h => disjoint_left.1 M.disjoint_marks h hp⟩, hp⟩
  obtain ⟨γ⟩ := nonempty_arrival (p := q) (a := a)
    (connectedComponent_eq hc ▸ mem_connectedComponent)
  exact ⟨q, ⟨γ.track⟩⟩

end MarkedSurface

open MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

/-- Two coloured surfaces have a disjoint union. -/
theorem exists_disjointUnion (M N : ColouredSurface S φ) :
    ∃ L : ColouredSurface S φ, Nonempty (M.DisjointUnion N L) := by
  choose p hp using M.exists_track
  choose q hq using N.exists_track
  let L := M.toMarkedSurface.sum N.toMarkedSurface
  let i : M.toMarkedSurface.IsoOnto L (range Sum.inl) := M.toMarkedSurface.inl N.toMarkedSurface
  let j : N.toMarkedSurface.IsoOnto L (range Sum.inr) := M.toMarkedSurface.inr N.toMarkedSurface
  -- a track of every marked point, with its colour
  let d (c : L.marks) : (r : L.Point) × L.Track r c × C :=
    match c with
    | ⟨.inl m, h⟩ =>
      let a : M.marks := ⟨m, inl_mem_sumMarks.1 h⟩
      ⟨i.point (p a), i.track (hp a).some, M.colour (hp a).some⟩
    | ⟨.inr m, h⟩ =>
      let a : N.marks := ⟨m, inr_mem_sumMarks.1 h⟩
      ⟨j.point (q a), j.track (hq a).some, N.colour (hq a).some⟩
  have hm : ∀ (M : ColouredSurface S φ) {p : M.Point} {a : M.marks} (γ : M.Track p a),
      S.grading.component (elem φ γ.meridian) (M.colour γ) := fun M p a γ => by
    induction γ using Quot.ind with | mk γ =>
    exact M.colour_mem γ _ (Track.isMeridian_iff.2 rfl)
  have hU : ∀ c, S.grading.component (elem φ (d c).2.1.meridian) (d c).2.2 := by
    rintro ⟨m | m, h⟩
    · change S.grading.component (elem φ (i.track _).meridian) _
      rw [i.meridian_track, i.elem_loop]
      exact hm M _
    · change S.grading.component (elem φ (j.track _).meridian) _
      rw [j.meridian_track, j.elem_loop]
      exact hm N _
  have hκ : ∀ c, Nonempty ((d c).2.2 ≅ (ofTracks L (fun c => (d c).2.1) (fun c => (d c).2.2)
      hU).colour (d c).2.1) := fun c =>
    ⟨(S.action.unitIso.app _).symm ≪≫ (S.action.congrIso (by
      rw [Track.quot_self, elem_refl])).app _⟩
  exact ⟨ofTracks L (fun c => (d c).2.1) (fun c => (d c).2.2) hU,
    ⟨⟨isCompl_range_inl_range_inr,
      .ofTracks i (fun a => (hp a).some) fun a => (hκ (i.mark a)).some,
      .ofTracks j (fun a => (hq a).some) fun a => (hκ (j.mark a)).some⟩⟩⟩

end ColouredSurface

end FurtherTheory.GraphHQFT
