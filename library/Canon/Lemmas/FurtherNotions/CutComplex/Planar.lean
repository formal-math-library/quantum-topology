/-
Curves on surfaces whose pieces have genus zero.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Surface.ESurfaceCutSystem

/-!
# Curves on planar surfaces

On an e-surface for which no cuts are a cut system, every curve separates its piece.

## Main results

* `FurtherNotions.CutComplex.not_crossOnce`: no two simple closed curves cross once there.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- On a surface whose pieces have genus zero no two curves cross once. -/
theorem not_crossOnce (h0 : X.IsCutSystem ∅) {a b : Set S} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) : ¬ CrossOnce a b := by
  rintro ⟨φ, hφ, hab, hφa, hφb⟩
  obtain ⟨f, hf⟩ := h0.planar (φ (0, 0)) (by simp)
  have hsub : ∀ {A : Set S}, IsPreconnected A → φ (0, 0) ∈ A →
      A ⊆ connectedComponentIn (⋃₀ ∅)ᶜ (φ (0, 0)) := fun hA h =>
    hA.subset_connectedComponentIn h (by simp)
  have hmem : φ (0, 0) ∈ a ∩ b := hab ▸ rfl
  obtain ⟨γ, hγ, rfl⟩ := ha
  obtain ⟨δ, hδ, rfl⟩ := hb
  have hγU := hsub (isPreconnected_range hγ.continuous) hmem.1
  have hδU := hsub (isPreconnected_range hδ.continuous) hmem.2
  have hφU := hsub (isPreconnected_range hφ.continuous) (mem_range_self _)
  -- the curves and the chart in the sphere
  have hemb : ∀ {Y : Type} [TopologicalSpace Y] {κ : Y → S} (hκ : IsEmbedding κ)
      (h : range κ ⊆ connectedComponentIn (⋃₀ ∅)ᶜ (φ (0, 0))),
      IsEmbedding fun y => f ⟨κ y, h (mem_range_self y)⟩ := fun hκ h =>
    hf.comp (hκ.codRestrict _ _)
  have hpre : ∀ {κ : Circle → S} (h : range κ ⊆ connectedComponentIn (⋃₀ ∅)ᶜ (φ (0, 0))),
      (fun p => f ⟨φ p, hφU (mem_range_self p)⟩) ⁻¹'
        (range fun y => f ⟨κ y, h (mem_range_self y)⟩) = φ ⁻¹' range κ := fun h => by
    ext p
    simp [hf.injective.eq_iff]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hx : CrossOnce (range fun z => f ⟨γ z, hγU (mem_range_self z)⟩)
      (range fun z => f ⟨δ z, hδU (mem_range_self z)⟩) := by
    refine ⟨fun p => f ⟨φ p, hφU (mem_range_self p)⟩, ?_, ?_, (hpre hγU).trans hφa,
      (hpre hδU).trans hφb⟩
    · refine .of_continuous_injective_isOpenMap (hemb hφ.isEmbedding hφU).continuous
        (hemb hφ.isEmbedding hφU).injective ?_
      exact Brouwer.isOpenMap_of_continuous_of_injective (E := ℝ × ℝ)
        (F := EuclideanSpace ℝ (Fin 2)) (by simp) (ι := id) continuous_id Function.injective_id
        (fun p => ⟨(Homeomorph.refl _).toOpenPartialHomeomorph, trivial⟩)
        (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩)
        (hemb hφ.isEmbedding hφU).continuous (hemb hφ.isEmbedding hφU).injective
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, rfl⟩, w, hw⟩
        have h1 : γ z ∈ range γ ∩ range δ :=
          ⟨mem_range_self z, w, congrArg Subtype.val (hf.injective hw)⟩
        exact congrArg f (Subtype.ext (hab ▸ h1 : γ z ∈ ({φ (0, 0)} : Set S)))
      · rintro _ rfl
        obtain ⟨⟨z, hz⟩, w, hw⟩ := hmem
        exact ⟨⟨z, congrArg f (Subtype.ext hz)⟩, w, congrArg f (Subtype.ext hw)⟩
  have hS : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ, x ∈ e.source :=
    fun x => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, by simp⟩
  have hγ' : IsSimpleClosedCurve (range fun z => f ⟨γ z, hγU (mem_range_self z)⟩) :=
    ⟨_, hemb hγ hγU, rfl⟩
  refine not_isPreconnected_diff_sphere isOpen_univ hγ' (subset_univ _) ?_
  rw [← compl_eq_univ_sdiff]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact isPreconnected_compl_of_crossOnce hS hγ' ⟨_, hemb hδ hδU, rfl⟩ hx

end FurtherNotions.CutComplex
