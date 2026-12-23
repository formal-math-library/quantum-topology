/-
The tetrahedral points of a foam.
-/
import Canon.Lemmas.InstantonFloer.Webs.StandardPosition
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata

/-!
# Corners of foams

Near its ends a foam is a product of a web with a line.  So its tetrahedral points are off the ends,
and there are finitely many of them.

## Main definition

* `FoamBifolds.corners`: points which are neither on a facet nor on a seam.

## Main results

* `FoamBifolds.isSurfaceAt_or_seamModel_of_web`: products have no corners.
* `FoamBifolds.mem_tetrahedralPoints_of_mem_corners`: corners are tetrahedral points.
-/

open scoped Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁}

/-- The product of a web with a line has no corners. -/
theorem isSurfaceAt_or_seamModel_of_web {S : Set SpaceTime} {K : Web} {q : SpaceTime} (hq : q ∈ S)
    (h : ∀ᶠ r in 𝓝 q, r.2 ∈ K.carrier ↔ r ∈ S) : IsSurfaceAt S q ∨
      ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel S q (seamModel d) := by
  obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 h
  exact (StandardPosition.hasSeamModel_of_web hVo hqV (fun x hx => (hV x hx).symm) hq).imp_left
    isSurfaceAt_of_facetModel

/-- The tetrahedral points of a foam are off its ends. -/
theorem exists_forall_mem_Icc (F : Foam K₀ K₁) :
    ∃ ε > 0, ∀ q ∈ F.tetrahedralPoints, q.1 ∈ Icc ε (1 - ε) := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q ∈ F.tetrahedralPoints, q.1 ∈ Icc ε (1 - ε) :=
    (eventually_all_finite (StandardPosition.finite_tetrahedralPoints F)).2 fun q hq => by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hq.2.1.1 (sub_pos.2 hq.2.1.2)))]
        with ε hε
      have h1 := lt_min_iff.1 (mem_Iio.1 hε)
      exact ⟨h1.1.le, by linarith [h1.2]⟩
  obtain ⟨ε, h, hε⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, h⟩

/-- The points of the foam which are neither on a facet nor on a seam. -/
def corners (S : Set SpaceTime) : Set SpaceTime :=
  {q | q ∈ S ∧ ¬ IsSurfaceAt S q ∧ ¬ IsSeamAt S (seams S) q}

/-- The corners of a foam are tetrahedral points. -/
theorem mem_tetrahedralPoints_of_mem_corners {q : SpaceTime} (hq : q ∈ corners F.carrier)
    (hq1 : q.1 ∈ Ioo 0 1) : q ∈ F.tetrahedralPoints := by
  obtain h | ⟨d, hd, hd', h⟩ | h := F.model q hq.1 hq1.1 hq1.2
  exacts [(hq.2.1 (isSurfaceAt_of_facetModel h)).elim,
    (hq.2.2 (isSeamAt_of_seamModel hd hd' h)).elim, ⟨hq.1, hq1, h⟩]

/-- **A foam has finitely many corners.** -/
theorem finite_corners (F : Foam K₀ K₁) : {q ∈ corners F.carrier | q.1 ∈ Ioo 0 1}.Finite :=
  (StandardPosition.finite_tetrahedralPoints F).subset fun _ hq =>
    mem_tetrahedralPoints_of_mem_corners hq.1 hq.2

end FoamBifolds
