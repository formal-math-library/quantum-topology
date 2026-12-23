/-
Products and images of straight subsets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedProduct
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Products of straight pairs

In the product of two manifolds, with joined charts, the product of two flattened subsets is
flattened and the product of two straight pairs is a straight pair.  Diffeomorphisms carry
flattened subsets to such subsets.

## Main results

* `SeidelSmith.joined_mem_maximalAtlas`: products of smooth charts are smooth.
* `SeidelSmith.isFlattened_prod`, `SeidelSmith.IsStraightPair.prod`: products.
* `SeidelSmith.isFlattened_preimage`: diffeomorphisms.
-/

open Set HeegaardFloer FloerAnalysis Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Product

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]

/-- The product of two smooth charts, with its two tuples joined, is smooth. -/
theorem joined_mem_maximalAtlas {φ : OpenPartialHomeomorph M (Fin d → ℂ)}
    {ψ : OpenPartialHomeomorph B (Fin n → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) M)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℂ) (∞ : ℕ∞ω) B) :
    (φ.prod ψ).transHomeomorph (joinEquiv d n).toHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Fin (d + n) → ℂ) (∞ : ℕ∞ω) (M × B) := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · have h1 : ContMDiffOn (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ))
        𝓘(ℝ, (Fin d → ℂ) × (Fin n → ℂ)) ∞ (fun q : M × B => (φ q.1, ψ q.2))
        (φ.source ×ˢ ψ.source) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (contMDiffOn_of_mem_maximalAtlas hφ).prodMap (contMDiffOn_of_mem_maximalAtlas hψ)
    exact (joinEquiv d n).contDiff.contMDiff.comp_contMDiffOn
      (h1.comp contMDiff_ofJoined.contMDiffOn fun q hq => hq)
  · have h1 : ContMDiffOn 𝓘(ℝ, (Fin d → ℂ) × (Fin n → ℂ))
        (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) ∞ (fun v => (φ.symm v.1, ψ.symm v.2))
        (φ.target ×ˢ ψ.target) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).prodMap
        (contMDiffOn_symm_of_mem_maximalAtlas hψ)
    exact contMDiff_toJoined.comp_contMDiffOn
      (h1.comp (joinEquiv d n).symm.contDiff.contMDiff.contMDiffOn fun q hq => hq)

/-- A joined tuple is real when both tuples are. -/
theorem joinEquiv_mem_realVectors {v : (Fin d → ℂ) × (Fin n → ℂ)} :
    joinEquiv d n v ∈ realVectors (d + n) ↔ v.1 ∈ realVectors d ∧ v.2 ∈ realVectors n := by
  refine ⟨fun h => ⟨fun k => ?_, fun k => ?_⟩, fun h k => ?_⟩
  · simpa using h (Fin.castAdd n k)
  · simpa using h (Fin.natAdd d k)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa using h.1 k
    · simpa using h.2 k

/-- The product of flattened subsets is flattened. -/
theorem isFlattened_prod {S : Set M} {T : Set B} (hS : GLUB.IsFlattened (d := d) S)
    (hT : GLUB.IsFlattened (d := n) T) : GLUB.IsFlattened (d := d + n) (S ×ˢ T) := by
  rintro ⟨m, b⟩ ⟨hm, hb⟩
  obtain ⟨φ, hφ, hmφ, hφS⟩ := hS m hm
  obtain ⟨ψ, hψ, hbψ, hψT⟩ := hT b hb
  exact ⟨_, joined_mem_maximalAtlas hφ hψ, ⟨hmφ, hbψ⟩, fun q hq =>
    (and_congr (hφS _ hq.1) (hψT _ hq.2)).trans
      (joinEquiv_mem_realVectors (v := (φ q.1, ψ q.2))).symm⟩

/-- **The product of two straight pairs is a straight pair.** -/
theorem IsStraightPair.prod {S S' : Set M} {T T' : Set B} (hS : IsStraightPair (d := d) S S')
    (hT : IsStraightPair (d := n) T T') : IsStraightPair (d := d + n) (S ×ˢ T) (S' ×ˢ T') where
  flattened_fst := isFlattened_prod hS.flattened_fst hT.flattened_fst
  flattened_snd := isFlattened_prod hS.flattened_snd hT.flattened_snd
  exists_chart := by
    rintro ⟨m, b⟩ ⟨⟨hm, hb⟩, hm', hb'⟩
    obtain ⟨φ, hφ, hmφ, hφ0, hφS⟩ := hS.exists_chart m ⟨hm, hm'⟩
    obtain ⟨ψ, hψ, hbψ, hψ0, hψT⟩ := hT.exists_chart b ⟨hb, hb'⟩
    refine ⟨_, joined_mem_maximalAtlas hφ hψ, ⟨hmφ, hbψ⟩, ?_, fun q hq => ⟨?_, ?_⟩⟩
    · change joinEquiv d n (φ m, ψ b) = 0
      rw [hφ0, hψ0]
      exact map_zero (joinEquiv d n)
    · exact (and_congr (hφS _ hq.1).1 (hψT _ hq.2).1).trans
        (joinEquiv_mem_realVectors (v := (φ q.1, ψ q.2))).symm
    · change _ ↔ Complex.I • joinEquiv d n (φ q.1, ψ q.2) ∈ _
      rw [← joinEquiv_smul]
      exact (and_congr (hφS _ hq.1).2 (hψT _ hq.2).2).trans
        (joinEquiv_mem_realVectors (v := Complex.I • (φ q.1, ψ q.2))).symm

end Product

section Diffeomorphism

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]

/-- The preimage of a flattened subset under a diffeomorphism is flattened. -/
theorem isFlattened_preimage {g : X → Y} {g' : Y → X}
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g)
    (hg' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g') (hl : LeftInverse g' g)
    (hr : RightInverse g' g) {T : Set Y} (hT : GLUB.IsFlattened (d := d) T) :
    GLUB.IsFlattened (d := d) (g ⁻¹' T) := by
  intro x hx
  obtain ⟨φ, hφ, hxφ, hφT⟩ := hT (g x) hx
  let e : X ≃ₜ Y := ⟨⟨g, g', hl, hr⟩, hg.continuous, hg'.continuous⟩
  refine ⟨e.toOpenPartialHomeomorph ≫ₕ φ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ?_ ?_, ⟨mem_univ _, hxφ⟩, fun z hz => hφT _ hz.2⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp hg.contMDiffOn fun z hz => hz.2
  · exact hg'.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun z hz => hz.1)

end Diffeomorphism

end SeidelSmith
