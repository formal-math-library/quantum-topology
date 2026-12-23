/-
The triple of a twist.
-/
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# The triple of two diagrams with common lower circles

Two diagrams on one surface with the same lower circles and basepoint, whose upper circles cross
off the lower ones, form a triple.

## Main definitions

* `FurtherProofs.ContactClass.tripleOfDiagrams`: the triple.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {θ : S → M} {θ' : S → N} {H₁ H₂ : Set M} {H₁' H₂' : Set N}

/-- The pointed diagram of a diagram with circles and basepoint on the surface. -/
abbrev pairDiagram (hd : 0 < d) (h : IsComplexHeegaardDiagram o d 1 H₁ H₂
    (fun i : Fin (d + 1 - 1) => θ ∘ a i) (fun i : Fin (d + 1 - 1) => θ ∘ b i) (fun _ => θ z) θ) :
    PointedDiagram :=
  PointedDiagram.ofComplex (a := a) (b := b) (w' := fun _ : Fin 1 => z) h hd
    (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl

/-- **The triple of two diagrams** with common lower circles and basepoint. -/
abbrev tripleOfDiagrams (hd : 0 < d)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ b i) (fun _ => θ z) θ)
    (hc : IsComplexHeegaardDiagram o' d 1 H₁' H₂' (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ' ∘ c i) (fun _ => θ' z) θ')
    (hbc : Crosses b c) (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅) :
    FarFloer.Based.MultiDiagram 3 where
  two_le := by norm_num
  genus := d
  k := 1
  d := d
  d_pos := hd
  Surface := S
  isOfType := (pairDiagram hd hb).isOfType
  curve := ![a, b, c]
  w := fun _ => z
  curve_isSmoothEmbedding i := by
    fin_cases i
    exacts [(pairDiagram hd hb).lower_isSmoothEmbedding,
      (pairDiagram hd hb).upper_isSmoothEmbedding, (pairDiagram hd hc).upper_isSmoothEmbedding]
  curve_disjoint i := by
    fin_cases i
    exacts [(pairDiagram hd hb).lower_disjoint, (pairDiagram hd hb).upper_disjoint,
      (pairDiagram hd hc).upper_disjoint]
  transverse i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact (pairDiagram hd hb).transverse
      | exact (pairDiagram hd hc).transverse
      | exact hbc
      | exact Isotopy.crosses_swap (pairDiagram hd hb).transverse
      | exact Isotopy.crosses_swap (pairDiagram hd hc).transverse
      | exact Isotopy.crosses_swap hbc
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨h1, h2⟩, h3'⟩ => ?_
    have key : ∀ r : Fin 3, x ∈ circleSet (![a, b, c] r) := fun r => by
      rcases (by omega : r = i ∨ r = j ∨ r = l) with rfl | rfl | rfl
      exacts [mem_iUnion.2 ⟨m, h1⟩, mem_iUnion.2 ⟨m', h2⟩, mem_iUnion.2 ⟨m'', h3'⟩]
    exact h3.le ⟨⟨key 0, key 1⟩, key 2⟩
  w_injective := injective_of_subsingleton _
  w_notMem m i := by
    fin_cases i
    exacts [fun h => (pairDiagram hd hb).w_notMem m (Or.inl h),
      fun h => (pairDiagram hd hb).w_notMem m (Or.inr h),
      fun h => (pairDiagram hd hc).w_notMem m (Or.inr h)]
  component i := by
    fin_cases i
    exacts [(pairDiagram hd hb).lower_component, (pairDiagram hd hb).upper_component,
      (pairDiagram hd hc).upper_component]

end FurtherProofs.ContactClass

end
