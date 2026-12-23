/-
The output pair of a triangle step, read on the surface of the first diagram.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageClassCarried
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Surface.TypeGenus

/-!
# The output pair of a triangle step

Two diagrams of one splitting whose surfaces are identified over the manifold have one genus, and
the circles of the second, carried to the surface of the first in any numbering and
parametrisation, form a pointed diagram in which a tuple carried to a generator of the second
diagram of the structure `s` has that structure.

## Main results

* `FloerTheory.TriangleEdges.isPointedHeegaardDiagram_carried`: the pointed diagram.
* `FloerTheory.TriangleEdges.exists_isGeneratorSpinClass_carried`: the structure of a tuple.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

/-- A pointed diagram with its circles renumbered is one. -/
theorem isPointedHeegaardDiagram_renumber {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (τ σ : Equiv.Perm (Fin (g + 1 - 1))) :
    Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ (α ∘ τ) (β ∘ σ) w := by
  have cα : Manifold3.circleSet (α ∘ τ) = Manifold3.circleSet α :=
    τ.surjective.iUnion_comp fun i => range (α i)
  have cβ : Manifold3.circleSet (β ∘ σ) = Manifold3.circleSet β :=
    σ.surjective.iUnion_comp fun i => range (β i)
  exact
    { isHeegaardSplitting := h.isHeegaardSplitting
      lower_isEmbedding := fun i => h.lower_isEmbedding _
      upper_isEmbedding := fun i => h.upper_isEmbedding _
      lower_subset := fun i => h.lower_subset _
      upper_subset := fun i => h.upper_subset _
      lower_disjoint := fun i j hij => h.lower_disjoint (τ.injective.ne hij)
      upper_disjoint := fun i j hij => h.upper_disjoint (σ.injective.ne hij)
      lower_bounds := fun i => h.lower_bounds _
      upper_bounds := fun i => h.upper_bounds _
      transverse := by rw [cα, cβ]; exact h.transverse
      basepoint_pos := h.basepoint_pos
      basepoint_injective := h.basepoint_injective
      basepoint_mem := by rw [cα, cβ]; exact h.basepoint_mem
      lower_component := by rw [cα]; exact h.lower_component
      upper_component := by rw [cβ]; exact h.upper_component }

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o}

/-- Diagrams with homeomorphic surfaces have one genus. -/
theorem genus_eq_of_homeomorph (e : D.Surface ≃ₜ D'.Surface) : D'.genus = D.genus := by
  have h : ∀ E : AnalyticDiagram o, Surface.IsOfType E.Surface E.genus 0 0 := fun E => by
    have hsp := E.isDiagram.isPointed.isHeegaardSplitting
    obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
    exact Surface.isOfType_of_homeomorph_standard
      ((E.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr E.isDiagram.complexStructure.range_eq)).trans eS)
  exact (h D').genus_unique ((h D).of_homeomorph e)

variable {A B : Fin (D.genus + 1 - 1) → Circle → D.Surface} {e : D.Surface ≃ₜ D'.Surface}
  (hA : ∀ i, Topology.IsEmbedding (A i)) (hB : ∀ i, Topology.IsEmbedding (B i))
  (hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
  (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
  (hι : D'.inclusion ∘ e = D.inclusion) (hz : e D.basepoint = D'.basepoint)
  (hbody : D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody)
  (hA' : (range fun i => range (e ∘ A i)) = range (range ∘ D'.lower))
  (hB' : (range fun i => range (e ∘ B i)) = range (range ∘ D'.upper))

include hι in
/-- One family of circles of the second diagram, matched with its carried family. -/
theorem exists_matching {A : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    {A' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface}
    (hA'd : Pairwise fun i j =>
      Disjoint (range (D'.inclusion ∘ A' i)) (range (D'.inclusion ∘ A' j)))
    (hA' : (range fun i => range (e ∘ A i)) = range (range ∘ A')) :
    ∃ τ : Fin (D.genus + 1 - 1) ≃ Fin (D'.genus + 1 - 1),
      ∀ i, range (D.inclusion ∘ A i) = range (D'.inclusion ∘ A' (τ i)) := by
  have hd : Pairwise fun i j => Disjoint (range (e ∘ A i)) (range (e ∘ A j)) := fun i j hij => by
    show Disjoint (range (e ∘ A i)) (range (e ∘ A j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective e.injective (hAd hij)
  have hd' : Pairwise fun i j => Disjoint (range (A' i)) (range (A' j)) := fun i j hij =>
    Set.disjoint_left.2 fun p hp hq => Set.disjoint_left.1 (hA'd hij)
      (by rw [range_comp]; exact mem_image_of_mem _ hp)
      (by rw [range_comp]; exact mem_image_of_mem _ hq)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles hd' hd hA'
  refine ⟨τ, fun i => ?_⟩
  rw [range_comp D'.inclusion, ← hτ i, ← range_comp, ← comp_assoc, hι]

include hA hB hAd hBd hι hz hbody hA' hB' in
/-- **The pointed diagram of the output pair.** -/
theorem isPointedHeegaardDiagram_carried :
    Manifold3.IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ A i) (fun i => D.inclusion ∘ B i)
      fun _ => D.inclusion D.basepoint := by
  have hι' := D.isDiagram.complexStructure.isEmbedding
  have hp := D'.isDiagram.isPointed
  obtain ⟨τ, hτ⟩ := exists_matching hι hAd hp.lower_disjoint hA'
  obtain ⟨σ, hσ⟩ := exists_matching hι hBd hp.upper_disjoint hB'
  rw [hbody.1, hbody.2, show D'.inclusion D'.basepoint = D.inclusion D.basepoint by
    rw [← hz]; exact congrFun hι _] at hp
  have key : ∀ {g' : ℕ}, g' = D.genus → ∀ {α β : Fin (g' + 1 - 1) → Circle → M},
      Manifold3.IsPointedHeegaardDiagram g' 1 D.lowerBody D.upperBody α β
        (fun _ => D.inclusion D.basepoint) →
      ∀ τ σ : Fin (D.genus + 1 - 1) ≃ Fin (g' + 1 - 1),
      (∀ i, range (D.inclusion ∘ A i) = range (α (τ i))) →
      (∀ i, range (D.inclusion ∘ B i) = range (β (σ i))) →
      Manifold3.IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ A i) (fun i => D.inclusion ∘ B i)
        fun _ => D.inclusion D.basepoint := by
    rintro g' rfl α β h τ σ hτ hσ
    exact (isPointedHeegaardDiagram_renumber h τ σ).congr (fun i => hι'.comp (hA i))
      (fun i => hι'.comp (hB i)) hτ hσ
  exact key (genus_eq_of_homeomorph e) hp τ σ hτ hσ

include hAd hBd hι hz hbody hA' hB' in
/-- **The structure of a carried tuple.** -/
theorem exists_isGeneratorSpinClass_carried {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v : SymmetricProductSpace D.Surface (D.genus + 1 - 1)} {y : D'.Generator}
    (hy : y ∈ D'.spinGenerators s) (hvy : Carries e v y.1) :
    ∃ p, SymmetricProductSpace.mk p = v ∧
      IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ A i)
        (fun i => D.inclusion ∘ B i) (D.inclusion D.basepoint) (D.inclusion ∘ p) s := by
  have hp := D'.isDiagram.isPointed
  obtain ⟨τ, hτ⟩ := exists_matching hι hAd hp.lower_disjoint hA'
  obtain ⟨σ, hσ⟩ := exists_matching hι hBd hp.upper_disjoint hB'
  obtain ⟨q, hq, hs⟩ := hy
  obtain ⟨p, π, hpv, hpy⟩ := hvy
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq.trans hpy.symm)
  refine ⟨p, hpv, ?_⟩
  rw [hbody.1, hbody.2, show D'.inclusion D'.basepoint = D.inclusion D.basepoint by
    rw [← hz]; exact congrFun hι _] at hs
  refine SpinClass.isGeneratorSpinClass_of_range_eq τ σ (π.symm.trans ρ) hτ hσ (fun k => ?_) hs
  have h1 := congrArg D'.inclusion (congrFun hρ (π.symm k))
  simp only [comp_apply, Equiv.apply_symm_apply] at h1
  exact ((congrFun hι (p k)).symm.trans h1)

end FloerTheory.TriangleEdges

end
