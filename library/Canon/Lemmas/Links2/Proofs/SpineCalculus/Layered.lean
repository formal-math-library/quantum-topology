/-
Tetrahedra laid on a front are the official layered triangulations of a pillow.
-/
import Canon.Lemmas.Checks.ThreeDIndex.LayeredFlips
import Canon.Lemmas.Links2.Proofs.SpineCalculus.PolygonFlip
import Canon.Lemmas.SpineCalculus.PolygonFlips.Fronts
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.LaySteps

/-!
# Layered triangulations

`SpineCalculus.PolygonFlips.IsLaid` says that tetrahedra with named vertices, whose sides are glued
in pairs, are laid one after another on exposed sides.  The official
`TuraevViro.GluedTetrahedra.IsLayered` says this of the lifts of the tetrahedra of a triangulation
to hyperbolic space, from a triangulation of an ideal polygon to another one.  With the ideal
vertices and the gluing of these lifts the two agree: laying always leads from a triangulation of
the polygon to another one, so the official notion only adds that the two ends triangulate it.

## Main results

* `Published2.Links.LayeredPillow.isLayered_iff_isLaid`
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra SpineCalculus SpineCalculus.Realisation
open scoped Manifold

namespace Published2.Links.LayeredPillow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M}
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
include hv

/-- The side glued to a side has the same ideal vertices. -/
theorem sideVertices_nextSide (p : T.Lift S × Fin 4) :
    sideVertices v (nextSide p) = sideVertices v p := by
  obtain ⟨L, b⟩ := p
  have hg := isGlued_neighbourLift L b
  have hb := T.gluingPerm_apply_self L.tet b
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hne : (T.gluingPerm L.tet b).symm i ≠ b := fun e => hi <| by
      rw [Equiv.symm_apply_eq, hb] at e
      exact e
    exact ⟨_, hne, by
      have := vert_eq_of_isGlued hv hg hne
      rwa [Equiv.apply_symm_apply, eq_comm] at this⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨T.gluingPerm L.tet b i, fun e => hi ?_, vert_eq_of_isGlued hv hg hi⟩
    exact (T.gluingPerm L.tet b).injective (e.trans hb.symm)

/-- A side is glued to the next side. -/
theorem isGluedSide_iff {s s' : T.Lift S × Fin 4} : IsGluedSide v s s' ↔ nextSide s = s' := by
  constructor
  · exact fun h => nextSide_eq h.1 h.2.1
  · rintro rfl
    exact ⟨isGlued_neighbourLift s.1 s.2, rfl, (sideVertices_nextSide hv s).symm⟩

/-- Laying a tetrahedron by two of its sides on a triangulated polygon leads to a triangulated
polygon. -/
theorem isPolygonTriangulation_nextSides {F : Set (OnePoint ℂ)} {X : Set (T.Lift S × Fin 4)}
    (hX : IsPolygonTriangulation v F X) {L : T.Lift S} {a a' : Fin 4} (ha : nextSide (L, a) ∈ X)
    (ha' : nextSide (L, a') ∈ X) (hne : a ≠ a') :
    IsPolygonTriangulation v F (PolygonFlips.nextSides nextSide X L a a') := by
  have hg : ∀ c, IsGluedSide v (nextSide (L, c)) (L, c) := fun c =>
    (isGluedSide_iff hv).2 (nextSide_involutive _)
  have hinj := (injective_and_range_subset_of_isGluedSide hX ha ha' hne (hg a) (hg a')).1
  obtain ⟨b, b', hnd, hbb⟩ : ∃ b b', [a', a, b, b'].Nodup ∧
      ∀ i, (i ≠ a ∧ i ≠ a') ↔ (i = b ∨ i = b') := by
    clear * - hne
    revert a a'
    decide +kernel
  have hside : ∀ i j k l : Fin 4, [i, j, k, l].Nodup →
      sideVertices v (L, l) = {v L i, v L j, v L k} := by
    intro i j k l h
    have : ({x | x ≠ l} : Set (Fin 4)) = {i, j, k} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      clear * - h
      revert x i j k l
      decide +kernel
    rw [sideVertices, this, image_insert_eq, image_pair]
  have hset : {x : T.Lift S × Fin 4 | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'} = {(L, b'), (L, b)} := by
    ext ⟨K, i⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, hbb]
    tauto
  have h1 : [a', b, b', a].Nodup ∧ [a, b, b', a'].Nodup ∧ [a', a, b', b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto
  rw [PolygonFlips.nextSides, hset]
  refine isPolygonTriangulation_flip (p := v L a') (q := v L a) (r := v L b) (s := v L b') hX ha ha'
    ((List.nodup_map_iff hinj).2 hnd) ?_ ?_ ?_ ?_
  · rw [sideVertices_nextSide hv]
    exact hside _ _ _ _ h1.1
  · rw [sideVertices_nextSide hv]
    exact hside _ _ _ _ h1.2.1
  · exact hside _ _ _ _ hnd
  · exact hside _ _ _ _ h1.2.2

open Classical in
/-- **Laid tetrahedra are the official layered triangulations of a polygonal pillow.**  For the
lifts of the tetrahedra of `T`, with their ideal vertices `v` and the gluing `nextSide` of their
sides, the list `l` is a layered triangulation between `X` and `Y` exactly when `X` and `Y`
triangulate the polygon with vertices `F` and `l` is laid on the sides `X` so that the sides glued
to `Y` are exposed at the end. -/
theorem isLayered_iff_isLaid {F : Finset (OnePoint ℂ)} {X Y : Set (T.Lift S × Fin 4)}
    {l : List (T.Lift S)} :
    TuraevViro.GluedTetrahedra.IsLayered v (F : Set (OnePoint ℂ)) X l Y ↔
      IsPolygonTriangulation v (F : Set (OnePoint ℂ)) X ∧
        IsPolygonTriangulation v (F : Set (OnePoint ℂ)) Y ∧
          SpineCalculus.PolygonFlips.IsLaid v nextSide F X l (nextSide '' Y) := by
  constructor
  · intro h
    induction h with
    | @nil X Y hX hY hXY =>
      refine ⟨hX, hY, ?_⟩
      have hnext : ∀ s ∈ X, nextSide s ∈ Y := fun s hs => by
        obtain ⟨s', hs', hg⟩ := hXY s hs
        rwa [(isGluedSide_iff hv).1 hg]
      have he := Checks.ThreeDIndex.image_sideVertices_eq hX hY (by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨_, hnext s hs, sideVertices_nextSide hv s⟩)
      have : nextSide '' Y = X := by
        ext s
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨x, hx, hxy⟩ := he.ge (mem_image_of_mem _ hy)
          have : nextSide x = y := hY.2.1 (hnext x hx) hy ((sideVertices_nextSide hv x).trans hxy)
          rwa [← this, nextSide_involutive]
        · exact fun hs => ⟨_, hnext s hs, nextSide_involutive s⟩
      rw [this]
      exact .nil X
    | @cons X Y L l s s' a a' hX hs hs' hne hg hg' _ ih =>
      obtain rfl : nextSide (L, a) = s := by rw [← (isGluedSide_iff hv).1 hg, nextSide_involutive]
      obtain rfl : nextSide (L, a') = s' := by
        rw [← (isGluedSide_iff hv).1 hg', nextSide_involutive]
      refine ⟨hX, ih.2.1, .cons hs hs' hne ?_ ih.2.2⟩
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (injective_and_range_subset_of_isGluedSide hX hs hs' hne hg hg').2 ⟨i, rfl⟩
  · rintro ⟨hX, hY, h⟩
    generalize hZ : nextSide '' Y = Z at h
    induction h with
    | nil X =>
      refine .nil hX hY fun s hs => ?_
      obtain ⟨y, hy, rfl⟩ := hZ.ge hs
      exact ⟨y, hy, (isGluedSide_iff hv).2 (nextSide_involutive y)⟩
    | cons ha ha' hne _ _ ih =>
      exact .cons hX ha ha' hne ((isGluedSide_iff hv).2 (nextSide_involutive _))
        ((isGluedSide_iff hv).2 (nextSide_involutive _))
        (ih (isPolygonTriangulation_nextSides hv hX ha ha' hne) hZ)

end Published2.Links.LayeredPillow

end
