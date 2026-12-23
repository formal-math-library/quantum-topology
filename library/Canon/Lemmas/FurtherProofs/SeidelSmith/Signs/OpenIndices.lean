/-
Indices of holomorphic discs in an open subset.
-/
import Canon.Lemmas.FloerApplications.Sutured.SystemRestriction
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenParts

/-!
# Indices in an open subset

A holomorphic disc in an open subset of a manifold is cut out there with the index with which it is
cut out in the manifold.

## Main results

* `SeidelSmith.HasIndices.opens`: discs keep their indices.
-/

open Set Metric TopologicalSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Sutured
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {deg : X → ℤ}

/-- **Discs keep their indices in an open subset.** -/
theorem HasIndices.opens (h : HasIndices J Tα Tβ deg) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (W : Opens X) :
    HasIndices (restrictPath W J) (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ)
      fun w => deg w := by
  intro x hx y hy φ w hw
  have hext : ∀ z, ((diskExtension w z : W) : X) = diskExtension (inclDisk w) z := fun z =>
    (MaslovTransport.diskExtension_comp (inclMap W) w z).symm
  obtain ⟨⟨n, r', b, hr', hm', hl', hb₀, rfl, hb⟩, hdeg⟩ := h x hx y hy (inclClass W φ) (inclDisk w)
    (inclDisk_mem_moduliSpace (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hJ.1 hw)
  refine ⟨?_, fun k ⟨r, b, hr, hm, hl, hb⟩ => hdeg k ⟨inclRep r, b, isOver_inclRep hr, fun p hp =>
    (congrArg Subtype.val (hm p hp)).trans (hext _), (isLinearization_inclRep J).2 hl, hb⟩⟩
  -- the linearised equation in the subset
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hT' := hT.opens W
  have hJ' := isTamedPath_restrictPath W hJ
  obtain ⟨-, hv, rfl, hh⟩ := hw
  have hD : IsDiscBetween (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) (restrictPath W J) x y w :=
    ⟨hx, hy, hv, hh⟩
  obtain ⟨Φ, Ψ, U, V, ρ, R, hΦ, ξ, hξ⟩ := hT'.exists_sectionChart hJ' (3 : ℝ≥0∞) hx hy hv hh
  obtain ⟨hr, -⟩ := hT'.linearisation_eq hJ' hp (by norm_num) hD hΦ hξ
  obtain ⟨hm, hl⟩ := hT'.isLinearization_section hJ' hp (by norm_num) hD hΦ hξ
  refine ⟨b.n, _, b.transport _ _, hr, hm, hl, hb₀, rfl, isFraming_transport (c := 0)
    (isSmoothlyOver_of_isOver hr') (isSmoothlyOver_of_isOver (isOver_inclRep hr)) (fun p hp => ?_)
    hJ.1 hl' ((isLinearization_inclRep J).2 hl) hb⟩
  rw [sub_zero]
  exact (congrArg Subtype.val (hm p hp)).trans ((hext _).trans (hm' p hp).symm)

end SeidelSmith
