/-
A compact 3-manifold is known by its interior.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.TowerTop
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Manifold
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.Bijection

/-!
# Compact 3-manifolds and their interiors

If a finite complex without some cone points is the interior of a compact 3-manifold, the manifold
is the part of the complex below a level near the greatest value of a linear function that takes
this value at the cone points.  So compact 3-manifolds with homeomorphic interiors are
homeomorphic.

## Main results

* `FurtherNotions.ToManifold.exists_homeomorph_level`: the part below a level.
* `FurtherNotions.ToManifold.nonempty_homeomorph_of_interior`: manifolds with one interior.
-/

open Set Geometry Canon Canon.Ends TopManifold
open Geometry.SimplicialComplex (IsCompactPolyhedron)
open NormalSurfaces NormalSurfaces.Haken NormalSurfaces.Haken.Capping

namespace FurtherNotions.ToManifold

universe u v

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]

/-- A continuous bijection of compact sets is a homeomorphism. -/
theorem nonempty_homeomorph_of_bijOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] {f : E → F} {s : Set E} {t : Set F} (hs : IsCompact s) (hf : ContinuousOn f s)
    (h : BijOn f s t) : Nonempty (s ≃ₜ t) := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := h.equiv f)
    ((hf.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _)⟩

/-- A complex spanned on unit vectors is compact. -/
theorem isCompact_spanComplex {N : ℕ} {F : Set (Finset (Fin N))} :
    IsCompact (spanComplex F).space :=
  finite_faces_spanComplex.isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- A compact 3-manifold is spanned on unit vectors, and its interior is the space with capped
boundary without the apexes of the caps. -/
theorem exists_homeomorph_spanComplex (hM : IsTopologicalManifold 3 M) :
    ∃ (N : ℕ) (_ : NeZero N) (F : Set (Finset (Fin N))),
      IsPLManifoldSet 3 (spanComplex F).space ∧ Nonempty (M ≃ₜ (spanComplex F).space) ∧
        Nonempty (↥((capComplex F).space \ (apexes F : Set (Fin (N + N) → ℝ))) ≃ₜ
          ↥(boundary 3 M)ᶜ) := by
  classical
  obtain ⟨E, _, _, K, -, -, -, ⟨e⟩⟩ := Manifold3.exists_triangulation_proved hM
  have : CompactSpace K.Polyhedron := e.symm.compactSpace
  obtain ⟨n, A, ⟨L, hL, rfl⟩, ⟨f⟩⟩ := Manifold3.Hyperbolisation.exists_polyhedron_homeomorph
    (M := K.Polyhedron) (hM.of_isOpenEmbedding e.isOpenEmbedding)
  obtain ⟨N, hN, F, l, hl⟩ := Manifold3.Hyperbolisation.exists_linearMap_bijOn_spanComplex hL
  obtain ⟨k⟩ := nonempty_homeomorph_of_bijOn isCompact_spanComplex
    l.continuous_of_finiteDimensional.continuousOn hl
  let g := e.symm.trans (f.trans k.symm)
  have hT := hM.of_homeomorph g
  have hX := GluingSpines.isPLManifoldSet_of_links
    (ShortProofs.TuraevViroExtended.isCombinatorialManifoldWithBoundary_of_topological
      (finite_faces_spanComplex (F := F)) hT.toOther)
  have hb : ∀ x : M, x ∈ boundary 3 M ↔
      (g x : Fin N → ℝ) ∈ plBoundary 3 (spanComplex F).space := fun x => by
    rw [GluingSpines.plBoundary_eq_space_boundary finite_faces_spanComplex hX,
      ← GluingSpines.mem_manifoldBoundary_iff_mem_space_boundary finite_faces_spanComplex
        hT.toOther, ← hT.boundary_eq_other]
    exact (mem_boundary_iff_of_isOpenEmbedding g.isOpenEmbedding x).symm
  obtain ⟨h⟩ := nonempty_homeomorph_interior hX
  exact ⟨N, hN, F, hX, ⟨g⟩, ⟨h.trans
    { toFun := fun y => ⟨g.symm ⟨y.1, y.2.1⟩, fun h => y.2.2 <| by simpa using (hb _).1 h⟩
      invFun := fun x => ⟨g x, (g x).2, fun h => x.2 ((hb x).2 h)⟩
      left_inv := fun y => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩⟩

/-- **Levels near the cone points.**  Let a finite complex without cone points over surfaces be the
interior of a compact 3-manifold.  For a linear function that is one at the cone points and less
elsewhere, the part below every level near one is the manifold. -/
theorem exists_homeomorph_level (hM : IsTopologicalManifold 3 M) {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder E]
    {K : SimplicialComplex ℝ E} {V : Finset E} (hK : HasConeStars K V) (l : E →ₗ[ℝ] ℝ)
    (hone : ∀ a ∈ V, l a = 1) (hlt : ∀ x ∈ K.space, x ∉ V → l x < 1)
    (e : ↥(K.space \ (V : Set E)) ≃ₜ ↥(boundary 3 M)ᶜ) :
    ∃ t₀ < (1 : ℝ), ∀ t, t₀ < t → t < 1 → Nonempty ({x ∈ K.space | l x ≤ t} ≃ₜ M) := by
  classical
  obtain ⟨N, _, F, hX, ⟨f⟩, ⟨h⟩⟩ := exists_homeomorph_spanComplex hM
  let : LinearOrder (Fin (N + N) → ℝ) := linearOrderOfSTO WellOrderingRel
  obtain ⟨_⟩ := nonempty_chartedSpace_punctured hX
  let := (h.trans e.symm).chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  obtain ⟨g, hg, hgV⟩ := exists_bijOn_of_homeomorph (hasConeStars_capComplex hX) hK (h.trans e.symm)
  have hmem : ∀ {x}, x ∈ apexes F → x ∈ (capComplex F).space := fun ha =>
    (capComplex F).convexHull_subset_space (singleton_mem_capComplex ha)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
  have hlg : IsPiecewiseAffineOn (l ∘ g) (capComplex F).space := by
    let a : E →ᴬ[ℝ] ℝ := l.toContinuousLinearMap.toContinuousAffineMap
    refine ⟨a.continuous.comp_continuousOn hg.isPiecewiseAffineOn.1, fun x hx => ?_⟩
    obtain ⟨U, hU, A, hA, h⟩ := hg.isPiecewiseAffineOn.2 x hx
    exact ⟨U, hU, a.comp '' A, hA.image _, fun y hy => (h y hy).elim fun b hb =>
      ⟨_, mem_image_of_mem _ hb.1, congrArg l hb.2⟩⟩
  obtain ⟨t₀, ht₀, ht⟩ := exists_levelBijection hX (φ := l ∘ g) hlg
    (fun a ha => hone _ (Finset.mem_coe.1 (hgV.subset (mem_image_of_mem g (Finset.mem_coe.2 ha)))))
    (fun x hx hxV => hlt _ (hg.bijOn.mapsTo hx) fun h => by
      obtain ⟨a, ha, hax⟩ := hgV.superset (Finset.mem_coe.2 h)
      exact hxV (hg.bijOn.injOn (hmem (Finset.mem_coe.1 ha)) hx hax ▸ Finset.mem_coe.1 ha))
  refine ⟨t₀, ht₀, fun t h0 h1 => ?_⟩
  obtain ⟨-, ψ, -, hψ⟩ := ht t h0 h1
  obtain ⟨j⟩ := nonempty_homeomorph_of_bijOn isCompact_spanComplex
    (hg.isPiecewiseAffineOn.1.comp hψ.isPiecewiseAffineOn.1 fun x hx => (hψ.bijOn.mapsTo hx).1)
    (BijOn.comp (g := g) (t := {x ∈ (capComplex F).space | (l ∘ g) x ≤ t})
      (p := {x ∈ K.space | l x ≤ t}) ⟨fun x hx => ⟨hg.bijOn.mapsTo hx.1, hx.2⟩,
        hg.bijOn.injOn.mono fun x hx => hx.1, fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hg.bijOn.surjOn hy.1
          exact ⟨x, ⟨hx, hy.2⟩, rfl⟩⟩ hψ.bijOn)
  exact ⟨j.symm.trans f.symm⟩

/-- **A compact 3-manifold is known by its interior.** -/
theorem nonempty_homeomorph_of_interior {M' : Type v} [TopologicalSpace M'] [CompactSpace M']
    (hM : IsTopologicalManifold 3 M) (hM' : IsTopologicalManifold 3 M')
    (e : ↥(boundary 3 M)ᶜ ≃ₜ ↥(boundary 3 M')ᶜ) : Nonempty (M ≃ₜ M') := by
  classical
  obtain ⟨N, _, F, hX, -, ⟨h⟩⟩ := exists_homeomorph_spanComplex hM
  let : LinearOrder (Fin (N + N) → ℝ) := linearOrderOfSTO WellOrderingRel
  have hone : ∀ a ∈ apexes F, height N a = 1 := fun a ha => by
    obtain ⟨t, -, v, -, rfl⟩ := mem_apexes.1 ha
    exact height_apex v
  have hlt : ∀ x ∈ (capComplex F).space, x ∉ apexes F → height N x < 1 := fun x hx hxV => by
    obtain ⟨b, hb, s, hs, -, rfl⟩ := exists_capPoint hX ⟨hx, fun h => hxV (Finset.mem_coe.1 h)⟩
    rw [height_capPoint hb]
    exact hs.2
  have hcone := hasConeStars_capComplex hX
  obtain ⟨t₁, ht₁, h₁⟩ := exists_homeomorph_level hM hcone (height N) hone hlt h
  obtain ⟨t₂, ht₂, h₂⟩ := exists_homeomorph_level hM' hcone (height N) hone hlt (h.trans e)
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt ht₁ ht₂)
  obtain ⟨f⟩ := h₁ t ((le_max_left _ _).trans_lt ht) ht1
  obtain ⟨f'⟩ := h₂ t ((le_max_right _ _).trans_lt ht) ht1
  exact ⟨f.symm.trans f'⟩

end FurtherNotions.ToManifold
