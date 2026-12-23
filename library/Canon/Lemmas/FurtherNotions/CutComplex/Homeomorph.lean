/-
Homeomorphisms of e-surfaces and the complex of cut systems.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Iso
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Surface.CutSystem.FullComplex

/-!
# Homeomorphisms and the complexes of cut systems

A homeomorphism between e-surfaces maps the complexes of cut systems to each other.  In particular
the complexes depend neither on the smooth structure nor on the orientation.

## Main definitions

* `FurtherNotions.CutComplex.mapFamily f C`: the images of the cuts of a family.
* `Supplements.CutComplex.mapCutHom f X X'`: the map of the complexes `C(Σ)`.
* `FurtherNotions.CutComplex.mapHom f X X'`: the map of the complexes `C̃(Σ)`.

## Main results

* `Supplements.CutComplex.map_mem_cutCells`, `FurtherNotions.CutComplex.map_mem_cells`: they take
  two-cells to two-cells.
* `FurtherNotions.CutComplex.contractible_map`: contractible paths go to contractible paths.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CutComplex

open Surface

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (f : S ≃ₜ S')

/-- The images of the curves of a family. -/
def mapFamily (C : Set (Set S)) : Set (Set S') := (fun c => f '' c) '' C

variable {f} {C D A A' B B' : Set (Set S)} {c d : Set S}

theorem image_injective : Function.Injective fun c : Set S => f '' c :=
  f.injective.image_injective

theorem mem_mapFamily : f '' c ∈ mapFamily f C ↔ c ∈ C :=
  image_injective.mem_set_image

theorem mapFamily_union : mapFamily f (C ∪ D) = mapFamily f C ∪ mapFamily f D :=
  image_union ..

theorem mapFamily_insert : mapFamily f (insert c C) = insert (f '' c) (mapFamily f C) :=
  image_insert_eq ..

theorem mapFamily_singleton : mapFamily f {c} = {f '' c} :=
  image_singleton

theorem mapFamily_sdiff : mapFamily f (C \ {c}) = mapFamily f C \ {f '' c} := by
  rw [mapFamily, image_sdiff image_injective, image_singleton]
  rfl

theorem sUnion_mapFamily : ⋃₀ mapFamily f C = f '' ⋃₀ C :=
  (image_sUnion ..).symm

/-- Images of parts are parts. -/
theorem Separates.map (h : Separates D A B) :
    Separates (mapFamily f D) (mapFamily f A) (mapFamily f B) := by
  obtain ⟨U, V, hU, hV, hd, hUV, hA, hB⟩ := h
  refine ⟨f '' U, f '' V, f.isOpenMap U hU, f.isOpenMap V hV, (disjoint_image_iff f.injective).2 hd,
    ?_, ?_, ?_⟩
  · rw [← image_union, hUV, sUnion_mapFamily, f.image_compl]
  · rw [sUnion_mapFamily]
    exact image_mono hA
  · rw [sUnion_mapFamily]
    exact image_mono hB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' S']

/-- Images of tori with holes are tori with holes. -/
theorem IsHoledTorus.map (hb : f '' I.boundary S = I'.boundary S') {U : Set S} {k : ℕ}
    (h : IsHoledTorus I D U k) : IsHoledTorus I' (mapFamily f D) (f '' U) k := by
  obtain ⟨⟨x, hx, rfl⟩, hU⟩ := h
  have he : f '' (I.boundary S ∪ ⋃₀ D)ᶜ = (I'.boundary S' ∪ ⋃₀ mapFamily f D)ᶜ := by
    rw [f.image_compl, image_union, hb, sUnion_mapFamily]
  exact ⟨⟨f x, he ▸ mem_image_of_mem f hx, by rw [f.image_connectedComponentIn hx, he]⟩,
    hU.of_homeomorph (f.image _)⟩

end FurtherNotions.CutComplex

namespace Supplements.CutComplex

open Surface FurtherNotions.CutComplex

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {f : S ≃ₜ S'}
  {C D : Set (Set S)} {c d e : Set S}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' S']

/-- Images of moves are moves. -/
theorem IsMove.map (hb : f '' I.boundary S = I'.boundary S') (h : IsMove I C D) :
    IsMove I' (mapFamily f C) (mapFamily f D) := by
  obtain ⟨B, c, rfl, rfl | ⟨U, c', hU, hs, hx, rfl⟩⟩ := h
  · exact ⟨mapFamily f D, f '' c, by rw [mapFamily_union, mapFamily_singleton], Or.inl rfl⟩
  · exact ⟨mapFamily f B, f '' c, by rw [mapFamily_union, mapFamily_singleton],
      Or.inr ⟨f '' U, f '' c', hU.map hb, image_union f c c' ▸ image_mono hs,
        (crossOnce_image_homeomorph f).2 hx, by rw [mapFamily_union, mapFamily_singleton]⟩⟩

/-- Images of enclosing curves enclose the images. -/
theorem IsEnclosedBy.map (hb : f '' I.boundary S = I'.boundary S') (h : IsEnclosedBy I D c d e) :
    IsEnclosedBy I' (mapFamily f D) (f '' c) (f '' d) (f '' e) := by
  obtain ⟨hx, U, hU, he, hs⟩ := h
  refine ⟨(crossOnce_image_homeomorph f).2 hx, f '' U, ?_, ?_, image_union f c d ▸ image_mono hs⟩
  · simpa only [mapFamily_union, mapFamily_singleton] using hU.map hb
  · rw [← f.image_closure]
    exact image_mono he

/-- Images of relations are relations. -/
theorem map_mem_relations (hb : f '' I.boundary S = I'.boundary S') {l : List (Set (Set S))}
    (hl : l ∈ relations I S) : l.map (mapFamily f) ∈ relations I' S' := by
  have hx : ∀ {a b : Set S}, CrossOnce a b → CrossOnce (f '' a) (f '' b) := fun h =>
    (crossOnce_image_homeomorph f).2 h
  rcases hl with (((⟨D, c, d, rfl⟩ | ⟨D, U, c, d, hU, hs, h, rfl⟩) |
    ⟨D, U, c, d, e, x, y, hU, hs, hcd, hce, hde, rfl⟩) |
    ⟨D, U, c, d, e, hU, hs, hcd, hde, hec, rfl⟩) | ⟨D, A, A', B, B', hA, hB, hs, rfl⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨mapFamily f D, f '' c, f '' d, by
      simp [mapFamily_insert]⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨mapFamily f D, f '' U, f '' c, f '' d, hU.map hb,
      image_union f c d ▸ image_mono hs, hx h, by simp [mapFamily_insert]⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨mapFamily f D, f '' U, f '' c, f '' d, f '' e, f '' x, f '' y,
      hU.map hb, by simpa only [image_union] using image_mono (f := f) hs,
      (disjoint_image_iff f.injective).2 hcd, hce.map hb, hde.map hb, by
        simp [mapFamily_insert]⟩))
  · exact Or.inl (Or.inr ⟨mapFamily f D, f '' U, f '' c, f '' d, f '' e, hU.map hb,
      by simpa only [image_union] using image_mono (f := f) hs, hx hcd, hx hde, hx hec,
      by simp [mapFamily_insert]⟩)
  · refine Or.inr ⟨mapFamily f D, mapFamily f A, mapFamily f A', mapFamily f B,
      mapFamily f B', ?_, ?_, ?_, by simp [mapFamily_union]⟩
    · simpa only [mapFamily_union] using hA.map hb
    · simpa only [mapFamily_union] using hB.map hb
    · simpa only [mapFamily_union] using hs.map (f := f)

end Supplements.CutComplex

namespace FurtherNotions.CutComplex

open Surface Supplements Supplements.CutComplex

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {f : S ≃ₜ S'}
  {C : Set (Set S)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' S']

variable [IsManifold I ∞ S] [IsManifold I' ∞ S'] (X : ESurface I S) (X' : ESurface I' S')

variable (f) in
include X X' in
/-- A homeomorphism between e-surfaces maps boundary to boundary. -/
theorem image_boundary : f '' I.boundary S = I'.boundary S' := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_eq_succ X'.finrank_eq_two
  rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two,
    boundary_eq_setOf_not_isPlanarAt I' X'.finrank_eq_two]
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  simp [isPlanarAt_homeomorph_iff]

variable {X} in
/-- Images of cut systems are cut systems. -/
theorem isCutSystem_map (hC : X.IsCutSystem C) : X'.IsCutSystem (mapFamily f C) where
  finite := hC.finite.image _
  isSimpleClosedCurve := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hC.isSimpleClosedCurve c hc).image f.isEmbedding
  disjoint_boundary := by
    rintro _ ⟨c, hc, rfl⟩
    rw [← image_boundary f X X']
    exact (disjoint_image_iff f.injective).2 (hC.disjoint_boundary c hc)
  pairwise_disjoint := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    exact (disjoint_image_iff f.injective).2
      (hC.pairwise_disjoint hc hd fun e => hne (e ▸ rfl))
  planar := by
    intro y hy
    rw [sUnion_mapFamily, ← f.image_compl] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨e, he⟩ := hC.planar x hx
    have h1 : f '' connectedComponentIn (⋃₀ C)ᶜ x =
        connectedComponentIn (⋃₀ mapFamily f C)ᶜ (f x) := by
      rw [f.image_connectedComponentIn hx, sUnion_mapFamily, f.image_compl]
    exact ⟨_, he.comp (((f.image _).trans (Homeomorph.setCongr h1)).symm.isEmbedding)⟩

variable (f) in
/-- The image of a cut system. -/
def mapSystem : X.CutSystem → X'.CutSystem :=
  Quotient.map (fun C => ⟨mapFamily f C.1, isCutSystem_map X' C.2⟩) fun C D h =>
    show IsotopicWithCompactSupport _ _ by
      rw [sUnion_mapFamily, sUnion_mapFamily]
      exact IsotopicWithCompactSupport.image h f

theorem mapSystem_mk (hC : X.IsCutSystem C) : mapSystem f X X' (ESurface.CutSystem.mk C hC) =
    ESurface.CutSystem.mk (mapFamily f C) (isCutSystem_map X' hC) :=
  rfl

theorem mapSystem_injective : Function.Injective (mapSystem f X X') := by
  refine Function.LeftInverse.injective (g := mapSystem f.symm X' X) fun s => ?_
  induction s using Quotient.inductionOn with
  | h C => exact congrArg (Quotient.mk _) (Subtype.ext (by simp [mapFamily, image_image]))

variable (f) in
/-- The map of the complexes `C(Σ)`. -/
def _root_.Supplements.CutComplex.mapCutHom :
    (cutComplex X).toSimpleGraph →g (cutComplex X').toSimpleGraph where
  toFun := mapSystem f X X'
  map_rel' := by
    have key : ∀ {s t : X.CutSystem}, (∃ C C' : {C // X.IsCutSystem C}, IsMove I C.1 C'.1 ∧
        ESurface.CutSystem.mk C.1 C.2 = s ∧ ESurface.CutSystem.mk C'.1 C'.2 = t) →
        ∃ C C' : {C // X'.IsCutSystem C}, IsMove I' C.1 C'.1 ∧
          ESurface.CutSystem.mk C.1 C.2 = mapSystem f X X' s ∧
          ESurface.CutSystem.mk C'.1 C'.2 = mapSystem f X X' t := by
      rintro _ _ ⟨C, C', h, rfl, rfl⟩
      exact ⟨⟨_, isCutSystem_map X' C.2⟩, ⟨_, isCutSystem_map X' C'.2⟩,
        h.map (image_boundary f X X'), rfl, rfl⟩
    rintro s t ⟨hne, h⟩
    exact ⟨fun e => hne (mapSystem_injective X X' e), h.imp key key⟩

/-- Images of two-cells of `C(Σ)` are two-cells. -/
theorem _root_.Supplements.CutComplex.map_mem_cutCells {s : X.CutSystem}
    {p : (cutComplex X).Walk s s} (hp : p ∈ (cutComplex X).cells s) :
    p.map (mapCutHom f X X') ∈ (cutComplex X').cells (mapSystem f X X' s) := by
  obtain ⟨l, hl, hs⟩ := hp
  refine ⟨l.map fun C => ⟨mapFamily f C.1, isCutSystem_map X' C.2⟩, ?_, ?_⟩
  · have := map_mem_relations (f := f) (image_boundary f X X') hl
    simpa [Function.comp_def] using this
  · refine (SimpleGraph.Walk.support_map (mapCutHom f X X') p).trans
      ((congrArg (List.map (mapCutHom f X X')) hs).trans ?_)
    simp [mapCutHom, mapSystem_mk]

variable (f) in
/-- The map of the complexes `C̃(Σ)`. -/
def mapHom : (fullComplex X).toSimpleGraph →g (fullComplex X').toSimpleGraph where
  toFun := mapSystem f X X'
  map_rel' := by
    have key : ∀ {s t : X.CutSystem}, (∃ (D : Set (Set S)) (c d : Set S)
        (h : X.IsCutSystem (D ∪ {c})) (h' : X.IsCutSystem (D ∪ {d})), CrossOnce c d ∧
          ESurface.CutSystem.mk _ h = s ∧ ESurface.CutSystem.mk _ h' = t) →
        ∃ (D : Set (Set S')) (c d : Set S') (h : X'.IsCutSystem (D ∪ {c}))
          (h' : X'.IsCutSystem (D ∪ {d})), CrossOnce c d ∧
          ESurface.CutSystem.mk _ h = mapSystem f X X' s ∧
          ESurface.CutSystem.mk _ h' = mapSystem f X X' t := by
      rintro _ _ ⟨D, c, d, h, h', hx, rfl, rfl⟩
      have e : ∀ x, mapFamily f (D ∪ {x}) = mapFamily f D ∪ {f '' x} := fun x => by
        rw [mapFamily_union, mapFamily_singleton]
      refine ⟨mapFamily f D, f '' c, f '' d, e c ▸ isCutSystem_map X' h, e d ▸ isCutSystem_map X' h',
        (crossOnce_image_homeomorph f).2 hx, ?_, ?_⟩
      · simp only [mapSystem_mk, e]
      · simp only [mapSystem_mk, e]
    rintro s t (h | ⟨hne, h⟩)
    · exact Or.inl ((mapCutHom f X X').map_adj h)
    · exact Or.inr ⟨fun e => hne (mapSystem_injective X X' e), h.imp key key⟩

/-- Images of two-cells are two-cells. -/
theorem map_mem_cells {s : X.CutSystem} {p : (fullComplex X).Walk s s}
    (hp : p ∈ (fullComplex X).cells s) :
    p.map (mapHom f X X') ∈ (fullComplex X').cells (mapSystem f X X' s) := by
  obtain ⟨q, hq, rfl⟩ | ⟨D, c, d, e, l, hx, hl, hs⟩ := hp
  · exact Or.inl ⟨_, map_mem_cutCells X X' hq, (SimpleGraph.Walk.map_map _ _ _).trans
      (SimpleGraph.Walk.map_map (.ofLE le_sup_left) (mapHom f X X') q).symm⟩
  · refine Or.inr ⟨mapFamily f D, f '' c, f '' d, f '' e,
      l.map fun C => ⟨mapFamily f C.1, isCutSystem_map X' C.2⟩, hx.map (image_boundary f X X'),
        ?_, ?_⟩
    · have := congrArg (List.map (mapFamily f)) hl
      simpa [Function.comp_def, mapFamily_insert] using this
    · refine (SimpleGraph.Walk.support_map (mapHom f X X') p).trans
        ((congrArg (List.map (mapHom f X X')) hs).trans ?_)
      simp [mapHom, mapSystem_mk]

/-- Images of contractible paths are contractible. -/
theorem contractible_map {s : X.CutSystem} {p : (fullComplex X).Walk s s}
    (hp : SimpleGraph.WalkHomotopic (fullComplex X).cells p .nil) :
    SimpleGraph.WalkHomotopic (fullComplex X').cells (p.map (mapHom f X X')) .nil := by
  have h := hp.mapWalk (K := (fullComplex X').cells) (mapHom f X X')
    (fun _ _ h => .cons ((mapHom f X X').map_adj h) .nil) (fun _ _ h => .step_back _)
    fun s c hc => .of_mem (SimpleGraph.mapWalk_eq_map (mapHom f X X') c ▸ map_mem_cells X X' hc)
  rwa [SimpleGraph.mapWalk_eq_map] at h

end FurtherNotions.CutComplex
