/-
Piecewise-linear discs of subsets of a vector space and the official proper discs.
-/
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Basic
import Canon.Lemmas.Port.Manifold.PL.Polyhedron
import Canon.Published2.Polyhedra.ProperDisc

/-!
# Piecewise-linear proper discs

`Port.IsPLDiscIn X R j` says that the map `j` parametrises a piecewise-linear disc of the subset `X`
of a vector space that meets the boundary of `X` exactly in its own boundary curve, and that this
curve lies in `R`.  The images of these maps are the official discs that are properly embedded
relative to the boundary of `X`, lie in `X` and have their boundary curve in `R`.

## Main results

* `Published2.Links.PiecewiseLinear.isPLDiscIn_iff`: the parametrisations.
* `Published2.Links.PiecewiseLinear.exists_isPLDiscIn_iff`: the discs.
-/

open Set Topology
open scoped Manifold

namespace Published2.Links.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X R D : Set E}

/-- A map is a parametrisation as in `Port.IsPLDiscIn X R` exactly when it is an official
piecewise-linear embedding of the square into `X` that sends to the boundary of `X` the boundary
curve of the square and no other point, and this curve to `R`. -/
theorem isPLDiscIn_iff {j : (Fin 2 → ℝ) → E} :
    Port.IsPLDiscIn X R j ↔
      Polyhedra.IsEmbedding 𝓘(ℝ, E) ((Polyhedra.ball 2).domRestrict j) ∧
      (∀ z ∈ Polyhedra.ball 2,
        j z ∈ Port.plBoundary 3 X ↔ z ∈ frontier (Polyhedra.ball 2)) ∧
      j '' Polyhedra.ball 2 ⊆ X ∧ j '' Polyhedra.ball 2 ∩ Port.plBoundary 3 X ⊆ R := by
  have hb : Port.plBall 2 = Polyhedra.ball 2 := PLBasic.plBall_eq 2
  have hs : Port.plSphere 1 = frontier (Polyhedra.ball 2) := PLBasic.plSphere_eq 1
  have hsb : frontier (Polyhedra.ball 2) ⊆ Polyhedra.ball 2 := isClosed_Icc.frontier_subset
  have : CompactSpace (Polyhedra.ball 2) := isCompact_iff_compactSpace.1 isCompact_Icc
  constructor
  · rintro ⟨hp, hi, hX, hrim, hR⟩
    rw [hb] at hp hi hX hrim
    rw [hs] at hrim hR
    refine ⟨⟨PLBasic.isPiecewiseAffineOn_iff.1 hp,
      (hp.1.domRestrict.isClosedEmbedding hi.injective).isEmbedding⟩, fun z hz => ?_,
      hX.image_subset, hrim.subset.trans hR⟩
    rw [← hi.mem_image_iff hsb hz, ← hrim]
    exact (and_iff_right (mem_image_of_mem j hz)).symm
  · rintro ⟨⟨hp, he⟩, hΓ, hX, hR⟩
    have hrim : j '' Polyhedra.ball 2 ∩ Port.plBoundary 3 X = j '' frontier (Polyhedra.ball 2) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        exact mem_image_of_mem j ((hΓ z hz).1 hy)
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_image_of_mem j (hsb hz), (hΓ z (hsb hz)).2 hz⟩
    refine ⟨hb ▸ PLBasic.isPiecewiseAffineOn_iff.2 hp, hb ▸ injOn_iff_injective.2 he.injective,
      hb ▸ mapsTo_iff_image_subset.2 hX, ?_, ?_⟩
    · rw [hb, hs, hrim]
    · rw [hs, ← hrim]
      exact hR

/-- **The discs.**  The images of the maps of `Port.IsPLDiscIn X R` are the subsets of `X` that are
official piecewise-linear discs, properly embedded relative to the boundary of `X`, whose boundary
curve lies in `R`. -/
theorem exists_isPLDiscIn_iff :
    (∃ j, Port.IsPLDiscIn X R j ∧ j '' Port.plBall 2 = D) ↔
      Polyhedra.IsProperDisc 𝓘(ℝ, E) (Port.plBoundary 3 X) D ∧ D ⊆ X ∧
        D ∩ Port.plBoundary 3 X ⊆ R := by
  classical
  have hb : Port.plBall 2 = Polyhedra.ball 2 := PLBasic.plBall_eq 2
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨he, hΓ, hX, hR⟩ := isPLDiscIn_iff.1 hj
    rw [hb]
    exact ⟨⟨_, he, range_domRestrict _ _, fun z => hΓ z z.2⟩, hX, hR⟩
  · rintro ⟨⟨g, hg, rfl, hΓ⟩, hX, hR⟩
    set j : (Fin 2 → ℝ) → E := fun z => if hz : z ∈ Polyhedra.ball 2 then g ⟨z, hz⟩ else 0
    have hj : (Polyhedra.ball 2).domRestrict j = g := funext fun z => dif_pos z.2
    have hD : j '' Polyhedra.ball 2 = range g := by rw [← hj, range_domRestrict]
    refine ⟨j, isPLDiscIn_iff.2 ⟨hj.symm ▸ hg, fun z hz => ?_, hD ▸ hX, hD ▸ hR⟩,
      by rw [hb, hD]⟩
    rw [← hΓ ⟨z, hz⟩, ← hj]
    rfl

end Published2.Links.PiecewiseLinear
