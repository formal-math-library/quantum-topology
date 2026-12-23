/-
The points just outside a planar handlebody.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Bicollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct

/-!
# The points just outside a planar handlebody

A planar handlebody is a compact sublevel set.  The points a little outside it lie on the lines of
its collar, continued outside.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_shell`: the points outside, up to a level.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} [T2Space F] [IsManifold (𝓡 2) ∞ F]
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}

/-- **The points just outside a planar handlebody** lie on the lines of the continued collar. -/
theorem IsFlatPresentation.exists_shell (hκ : IsFlatPresentation G o point P H κ) {ρ : F → ℝ}
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {β : ℝ × S.surface.carrier → F × ℝ} {s : ℝ} (hs : 0 < s)
    (hβ : ∀ p : ℝ × S.surface.carrier, |p.1| < s →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p)
    (hβκ : ∀ y, β (0, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y)))
    (hβr : ∀ p : ℝ × S.surface.carrier, |p.1| < s → (β p ∈ range κ ↔ 0 ≤ p.1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : F × ℝ, q.2 ^ 2 - ρ q.1 ≤ c →
      q ∈ range κ ∨ ∃ p : ℝ × S.surface.carrier, -s < p.1 ∧ p.1 < 0 ∧ β p = q := by
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨A, hA, -⟩ := hκ.preserves y
    rw [← show (A : _ → _) = _ from funext hA]
    exact A.bijective
  have hcont : Continuous fun q : F × ℝ => ρ q.1 - q.2 ^ 2 := (contMDiff_sub_sq hρ).continuous
  set O : Set (F × ℝ) := {q | 0 < ρ q.1 - q.2 ^ 2} ∪ β '' {p | |p.1| < s} with hO
  have hOo : IsOpen O := by
    refine (isOpen_lt continuous_const hcont).union (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨p, hp, rfl⟩
    rw [← (hβ p hp).map_nhds_eq']
    exact image_mem_map ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds hp)
  have hsub : ∀ q : F × ℝ, 0 ≤ ρ q.1 - q.2 ^ 2 → q ∈ O := fun q hq => by
    obtain ⟨x, rfl⟩ : q ∈ range κ := hr.superset (show q.2 ^ 2 ≤ ρ q.1 by linarith)
    by_cases hx : (𝓡∂ (2 + 1)).IsInteriorPoint x
    · exact Or.inl (sub_pos.2 ((isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective
        hbij hρ hr h0 x).1 hx))
    · have hb : x ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier :=
        ((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
      rw [H.toBordismB.boundary_eq] at hb
      rcases hb with ⟨p, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩
      · exact isEmptyElim p.2
      · obtain rfl : t = Manifold.halfLineMk 0 :=
          (Manifold.halfLineMk_coord t).symm.trans (congrArg _ ht)
        exact Or.inr ⟨(0, y), by simpa using hs, hβκ y⟩
  obtain ⟨m, hm, hmO⟩ := ((isCompact_le_sub_sq hρ.continuous hc (-1)).diff hOo).exists_forall_le'
    (f := fun q => -(ρ q.1 - q.2 ^ 2)) (a := 0) hcont.neg.continuousOn fun q hq => by
      by_contra h
      exact hq.2 (hsub q (by linarith))
  refine ⟨min 1 (m / 2), lt_min one_pos (half_pos hm), fun q hq => ?_⟩
  have h1 : q ∈ O := by
    by_contra h
    have h2 := hmO q ⟨show -1 ≤ ρ q.1 - q.2 ^ 2 by linarith [hq.trans (min_le_left _ _)], h⟩
    have h3 := hq.trans (min_le_right _ _)
    linarith
  rcases h1 with h1 | ⟨p, hp, rfl⟩
  · exact Or.inl (hr.superset (show q.2 ^ 2 ≤ ρ q.1 by linarith [show 0 < ρ q.1 - q.2 ^ 2 from h1]))
  · rcases le_or_gt 0 p.1 with h2 | h2
    · exact Or.inl ((hβr p hp).2 h2)
    · exact Or.inr ⟨p, (abs_lt.1 hp).1, h2, rfl⟩

end FurtherTheorems.GraphLikeBasis
