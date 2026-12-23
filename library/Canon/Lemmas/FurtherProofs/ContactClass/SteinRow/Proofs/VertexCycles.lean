/-
Cycles of the lower circles and a third family from the classes at the vertices.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Proofs.Boundary
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.ClassCycles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.RelatedCore
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.PageIn

/-!
# Cycles from the classes at the vertices

Let a complex Heegaard diagram have the lower circles of a frame and a third family as circles.  If
at every vertex with these circles some class on the middles of strips is not zero, then for generic
paths some cycle on these generators, all of one structure, is no boundary.

## Main result

* `FurtherProofs.ContactClass.exists_cycle_of_vertices`: the cycle.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open KnotFloer.SurgeryFormula (analyticDiagramOfData isAdmissible_analyticDiagramOfData_iff)
open scoped Manifold ContDiff Real ENNReal Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : BasedThreeManifold} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : ℕ} {F : WindingFrame S d} {n : ℕ} {V : Fin d → Circle → S}
  {s : Y.SpinClass} {κ : Type*} {G : κ → ℂ → Y.carrier}

/-- **Cycles from classes at the vertices**, for generic paths near the complex structure. -/
theorem exists_cycle_of_vertices (h : IsThirdFamily F n V)
    {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core} (hadm : (h.triple hw).IsAdmissible) {H₁ H₂ : Set Y.carrier}
    {ι : S → Y.carrier} {p : S}
    (hp : p ∈ connectedComponentIn (circleSet F.lower ∪ circleSet V)ᶜ (F.bumpPoint n 1))
    (hD : IsComplexHeegaardDiagram Y.orientation d 1 H₁ H₂
      (fun i : Fin (d + 1 - 1) => ι ∘ F.lower i) (fun i : Fin (d + 1 - 1) => ι ∘ V i)
      (fun _ => ι p) ι)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ V) → ∀ z, u z = u 0)
    (hb : ι p = Y.basepoint)
    (hC : ∀ v : FloerVertex Y Flavour.hat s, v.diagram.lowerBody = H₁ → v.diagram.upperBody = H₂ →
      (range fun i => range (v.diagram.inclusion ∘ v.diagram.lower i)) =
        (range fun i => range (ι ∘ F.lower i)) →
      (range fun i => range (v.diagram.inclusion ∘ v.diagram.upper i)) =
        (range fun i => range (ι ∘ V i)) →
      ∃ e, IsVertexClassOn v (middles v.diagram G) e ∧ e ≠ 0)
    (Δ : MultiAnalyticData (h.triple hw)) (hpΔ : p ∈ Δ.marked) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun P => P ∈ O →
        ∃ a : (h.triple hw).Generator 0 1 →₀ ZMod 2,
          (∀ x ∈ a.support, (∀ k, ∃ q ∈ SymmetricProductSpace.points x.1, ι q = G k (1 / 2)) ∧
            ∃ q, SymmetricProductSpace.mk q = x.1 ∧ IsGeneratorSpinClass H₁ H₂
              (fun i => ι ∘ F.lower i) (fun i => ι ∘ V i) (ι p) (ι ∘ q) s) ∧
          ((h.triple hw).pair 0 1 (by decide)).hatDifferential P a = 0 ∧
          a ∉ LinearMap.range (((h.triple hw).pair 0 1 (by decide)).hatDifferential P) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hd0 : 0 < d := F.μ.pos
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  let D₁ : AnalyticDiagram Y.orientation :=
    analyticDiagramOfData (g := d) (lower := F.lower) (upper := V) (w := p) hD hs
      ⟨J, hJ 0 1⟩ (Δ.pairData 0 1 h01).meetsEveryRegion hpΔ
      (Δ.pairData 0 1 h01).disjoint_closure
  have hadm₁ : D₁.IsAdmissible := (isAdmissible_analyticDiagramOfData_iff _ _ _ _ _ _).2 (by
    have := (Grid.isAdmissible_moveBasepoints ((h.triple hw).pair 0 1 h01) (fun _ => p)
      fun _ => hp).2 (hadm.pair h01)
    exact range_const (ι := Fin 1) (c := p) ▸ this)
  obtain ⟨O, hO, hOP⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D₁ hd0
    (holdsForGenericPath_mem_genericPaths D₁)
  obtain ⟨V', hV', hVd, hVP⟩ := hOP
  refine ⟨O, hO, V', hV', hVd, fun P hP hPO => ?_⟩
  let v : FloerVertex Y Flavour.hat s :=
    ⟨D₁, _, hb, ⟨fun h => absurd h (by simp [Flavour.hat]),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm₁ s⟩, hVP P hP hPO⟩
  obtain ⟨e, he, he0⟩ := hC v rfl rfl rfl rfl
  obtain ⟨a, ha, h0, hne⟩ := exists_cycle_of_isVertexClassOn v he he0
  have hd := Grid.hatDifferential_moveBasepoints ((h.triple hw).pair 0 1 h01) (fun _ => p)
    (fun _ => hp) P.1
  refine ⟨a, ha, (LinearMap.congr_fun hd a).symm.trans h0, ?_⟩
  rintro ⟨b, h'⟩
  exact hne ⟨b, (LinearMap.congr_fun hd b).trans h'⟩

end FurtherProofs.ContactClass

end
