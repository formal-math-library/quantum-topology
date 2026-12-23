/-
Winding makes a pointed Heegaard diagram strongly admissible for one Spin^c structure.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.StrongWinding
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.FurtherNotions.SpinAdmissible.WoundDiagram

/-!
# Strongly admissible diagrams by winding

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, wind
the circles of a pointed Heegaard diagram to make it strongly admissible for a `Spin^c` structure.
Here the upper circles move by an isotopy of the Heegaard surface that fixes the basepoint, and the
result is a pointed diagram on the same Heegaard splitting.

## Main results

* `HeegaardFloer.IsComplexHeegaardDiagram.exists_isotopy_isStronglyAdmissible`.
-/

open Set Topology Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (AmbientIsotopy)
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {S : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
  {a b : Fin (g + 1 - 1) → Circle → S} {z : S} {ι : S → M}

/-- **Winding for one class.**  An isotopy of the Heegaard surface that fixes the basepoint carries
the upper circles of a pointed Heegaard diagram to circles that form, with the old lower circles
and on the same Heegaard splitting, a pointed diagram which is admissible and strongly admissible
for a given class. -/
theorem IsComplexHeegaardDiagram.exists_isotopy_isStronglyAdmissible
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) {z},
      IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i)
          (fun _ => ι z) ι ∧
        IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i) {ι z} ∧
        IsStronglyAdmissible o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ Φ.map 1 ∘ b i) (ι z) s := by
  have hC := h.complexStructure
  obtain ⟨_, _⟩ := hC.riemannSurface_compactSpace
  have : ConnectedSpace S := (hC.isHeegaardSplitting.isOfType_inter.of_homeomorph
    (hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)).symm).connectedSpace
  obtain ⟨hfa, hfb, -⟩ := DiagramClasses.isCurveFamily_and_crosses h fun i u => ⟨rfl, rfl⟩
  have ha := fun i => PointedDiagram.isSmoothEmbedding_lift hC (fun _ => rfl)
    (h.lower_isSmoothEmbedding i)
  have hb := fun i => PointedDiagram.isSmoothEmbedding_lift hC (fun _ => rfl)
    (h.upper_isSmoothEmbedding i)
  have hz : z ∉ circleSet a ∪ circleSet b := fun hz => by
    refine (h.isPointed.basepoint_mem 0).2 ?_
    rw [circleSet_comp, circleSet_comp, ← image_union]
    exact mem_image_of_mem ι hz
  have hsys : ∀ {c : Fin (g + 1 - 1) → Circle → S},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) → CurveFamily.IsCurveFamily c →
      z ∉ circleSet c →
      (∀ x ∉ circleSet c, ∃! _i : Fin 1, z ∈ connectedComponentIn (circleSet c)ᶜ x) →
      MOV.IsSystem {z} c := by
    intro c hc hfc hzc hcomp
    refine ⟨hc, hfc.disjoint, fun i => disjoint_singleton_right.2 fun hi =>
      hzc (mem_iUnion.2 ⟨i, hi⟩), ?_⟩
    have he : (circleSet c)ᶜ = connectedComponentIn (circleSet c)ᶜ z := by
      refine (connectedComponentIn_subset _ _).antisymm' fun x hx => ?_
      obtain ⟨-, hx', -⟩ := hcomp x hx
      rw [← connectedComponentIn_eq hx']
      exact mem_connectedComponentIn hx
    show IsPreconnected (circleSet c)ᶜ
    rw [he]
    exact isPreconnected_connectedComponentIn
  have hiff := fun c : Fin (g + 1 - 1) → Circle → S => forall_existsUnique_mem_component_iff
    (w := fun _ : Fin 1 => z) (c := c) hC.isEmbedding hC.range_eq
  have hsa := hsys ha hfa (fun h => hz (Or.inl h)) ((hiff a).1 h.isPointed.lower_component)
  have hsb := hsys hb hfb (fun h => hz (Or.inr h)) ((hiff b).1 h.isPointed.upper_component)
  have hl := SpinAdmissible.liftsFromSurface_of_isHeegaardSplitting hC.isHeegaardSplitting
    hC.isEmbedding hC.range_eq
  obtain ⟨b', hb', hiso, hA⟩ := MOV.exists_isSmoothCircleIsotopy_stronglyAdmissible hC.isEmbedding
    hC.range_eq.symm hl o s (finite_singleton z) (mem_singleton z) (α := fun _ : Unit => a)
    (fun _ => hsa) hsb
  obtain ⟨hx, ⟨had, -⟩, hst, -⟩ := hA ()
  obtain ⟨D, hD, hD', hD0, hDfix, hDrange⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    isClosed_singleton isCompact_univ (subset_univ _) hiso
  let Φ : AmbientIsotopy 𝓘(ℝ, ℂ) {z} :=
    { map := D
      contMDiff_map := hD
      contMDiff_symm := hD'
      map_zero := hD0
      map_eq_self := hDfix }
  set c : Fin (g + 1 - 1) → Circle → S := fun i => Φ.map 1 ∘ b i
  have hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i) := fun i =>
    (hb i).diffeomorph_comp (D 1)
  have hcr : ∀ i, range (c i) = D 1 '' range (b i) := fun i => range_comp (D 1) (b i)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles (α := b') (α' := c) hb'.disjoint (fun i j hij => by
    simp only [hcr]
    exact disjoint_image_of_injective (D 1).injective (hfb.disjoint hij)) (by
    simp only [hcr]
    exact hDrange)
  have hcs : circleSet c = circleSet b' := by
    simp only [circleSet, hτ]
    exact τ.surjective.iUnion_comp fun i => range (b' i)
  have hxc : CurveFamily.Crosses a c := fun i j _ _ hst =>
    HS.transverse_of_range_eq (ha i) (hb'.isSmoothEmbedding (τ j)) (hc j) (hτ j)
      (hx i (τ j)) hst
  have hm := h.map_upper (w := fun _ => z) (Φ.restrict range_const.subset) hxc
  refine ⟨Φ, hm, ?_, ?_⟩
  · rw [← hC.range_eq, ← image_univ, ← image_singleton]
    refine (isAdmissibleDiagram_image_iff hC.isEmbedding).2 ?_
    unfold IsAdmissibleDiagram at had ⊢
    rwa [hcs]
  · have he : ∀ {d : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d →
        IsEmbedding (ι ∘ d) := fun hd => hC.isEmbedding.comp hd.isEmbedding
    exact hst.congr_range (fun i => he (ha i)) (fun i => he (ha i))
      (fun i => he (hb'.isSmoothEmbedding i)) (fun i => he (hc i)) (τ := Equiv.refl _) (σ := τ)
      (fun _ => rfl) fun i => by rw [range_comp, range_comp ι, hτ]

end HeegaardFloer
