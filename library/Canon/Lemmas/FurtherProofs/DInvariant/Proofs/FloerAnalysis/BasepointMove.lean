import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.TorusData

/-!
# Moving the basepoint of the standard diagram

The complement of the circles in the standard diagram of genus one is connected, so the basepoint
may be put anywhere off the circles.

## Main results

* `FurtherProofs.DInvariant.Manifold3.IsPointedHeegaardDiagram.move_basepoint`: with one
  basepoint, any point of the surface off the circles may serve as the basepoint. -/

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open Set

/-- With one basepoint, any point of the surface off the circles may serve as the basepoint. -/
theorem IsPointedHeegaardDiagram.move_basepoint {M : Type*} [TopologicalSpace M] [T2Space M]
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w w' : Fin 1 → M}
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hw' : w' 0 ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) :
    IsPointedHeegaardDiagram g 1 H₁ H₂ α β w' := by
  have key : ∀ {A : Set M}, w' 0 ∈ A →
      (∀ x ∈ A, ∃! i, w i ∈ connectedComponentIn A x) →
      ∀ x ∈ A, ∃! i, w' i ∈ connectedComponentIn A x := by
    intro A hA hw x hx
    obtain ⟨i, hi, -⟩ := hw x hx
    obtain ⟨j, hj, -⟩ := hw _ hA
    obtain rfl : j = i := Subsingleton.elim j i
    refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn hA
  exact { h with
    basepoint_injective := Function.injective_of_subsingleton _
    basepoint_mem := fun i => by rw [Subsingleton.elim i 0]; exact hw'
    lower_component := key ⟨hw'.1, fun h' => hw'.2 (Or.inl h')⟩ h.lower_component
    upper_component := key ⟨hw'.1, fun h' => hw'.2 (Or.inr h')⟩ h.upper_component }

end FurtherProofs.DInvariant.Manifold3

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

open scoped Manifold ContDiff Real

open Metric HeegaardFloer TorusSphereMaps

/-- The pairs of angles with both cosines above minus one half, as tuples of one point. -/
def awayFromCircles : Set (Fin 1 → AngleTorus) :=
  {p | -(1 / 2) < ((p 0).1 : ℂ).re ∧ -(1 / 2) < ((p 0).2 : ℂ).re}

/-- A cosine of minus one half or more is not that of the angle `π`. -/
theorem ne_exp_pi {u : Circle} (hu : -(1 / 2) ≤ (u : ℂ).re) : u ≠ Circle.exp π := by
  rintro rfl
  rw [TorusData.coe_exp_pi] at hu
  norm_num at hu

/-- A point away from the circles, with its neighbourhood and the flat metric, gives data whose
open set has closure off the two tori. -/
theorem data_awayFromCircles {y : AngleTorus} (hy : (fun _ => y) ∈ awayFromCircles) :
    (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {y}
      ((SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
        awayFromCircles) AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {y} ∧
    Disjoint
      (closure ((SymmetricProductSpace.mk :
        (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) '' awayFromCircles))
      (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) :=
  have hc₁ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).1 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0)))
  have hc₂ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).2 : ℂ).re :=
    Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0)))
  TorusData.data_of_subset
    (P := {p | -(1 / 2) ≤ ((p 0).1 : ℂ).re ∧ -(1 / 2) ≤ ((p 0).2 : ℂ).re})
    ((isOpen_lt continuous_const hc₁).inter (isOpen_lt continuous_const hc₂))
    ((isClosed_le continuous_const hc₁).inter (isClosed_le continuous_const hc₂))
    (fun _ hp => ⟨hp.1.le, hp.2.le⟩) hy (fun _ hp => ne_exp_pi hp.1) fun _ hp => ne_exp_pi hp.2

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {z : AngleTorus}

/-- The standard diagram of the three-sphere with its basepoint put at a point away from the
circles. -/
noncomputable def diagramAt
    (hz : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂
      (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) (fun _ => ι z) ι)
    (y : AngleTorus) (hy : (fun _ => y) ∈ awayFromCircles) :
    AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 1
  lowerBody := H₁
  upperBody := H₂
  Surface := AngleTorus
  nonemptySurface := ⟨y⟩
  inclusion := ι
  lower := lowerCircle
  upper := upperCircle
  basepoint := y
  isDiagram := { hz with isPointed := hz.isPointed.move_basepoint (by
    have hsc := hz.complexStructure
    refine ⟨hsc.range_eq ▸ Set.mem_range_self _, ?_⟩
    rintro (h | h) <;> obtain ⟨k, u, hu⟩ := Set.mem_iUnion.1 h <;>
      have h' := hsc.isEmbedding.injective hu
    · exact ne_exp_pi hy.2.le (congrArg Prod.snd h').symm
    · exact ne_exp_pi hy.1.le (congrArg Prod.fst h').symm) }
  sphere_eq_const := fun u v hu hv huv _ =>
    have : Nonempty AngleTorus := ⟨y⟩
    sphere_eq_const hu hv huv
  marked := {y}
  nearDiagonal :=
    (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
      awayFromCircles
  metric := AngleTorus.flatMetric
  exists_isNearlySymmetric := (data_awayFromCircles hy).1
  meetsEveryRegion := (data_awayFromCircles hy).2.1
  basepoint_mem_marked := rfl
  disjoint_closure := (data_awayFromCircles hy).2.2

end FurtherProofs.DInvariant.FloerAnalysis
