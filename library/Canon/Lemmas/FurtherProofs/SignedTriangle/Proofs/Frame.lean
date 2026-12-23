/-
Lemmas only: a frame of the surgery triangle without spheres through its generators.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.GenericFrame
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleCoordinatesTransport

/-!
# A sphere-free frame of the surgery triangle

A knot has a frame of the surgery triangle on a surface with a generic complex structure, whose
pairs with the lower circles at small widths are diagrams of the manifold and of its two surgeries
with no spheres through their generators.

## Main results

* `FurtherProofs.SignedTriangle.exists_sphereFreeFrame`: the frame.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold3 Manifold3.TunnelFilling HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.SignedTriangle

open _root_.FloerTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}

/-- **A sphere-free frame of the triangle**: generic, with admissible coarse picture, and at small
widths with pairs of the lower circles that are diagrams of any two surgeries with coefficients
`0`, `1` and of the manifold, with no sphere through their generators. -/
theorem exists_sphereFreeFrame (hT : T.PreservesOrientation oY)
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
    [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀}
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁}
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (n : ℕ) (F : TriangleFrame S n)
      (hS : _root_.Surface.IsOfType S (n + 1) 0 0), F.IsAuxGeneric ∧
      (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
        (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
        ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) ∧
      ∃ ε₀ > 0, ∀ (Q K : Set S) (circ : S → Fin (n + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S) (ε : ℝ)
        (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K circ lo hi ch q' hε hε'), ε < ε₀ →
        ∃ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
          (∀ j : Fin 4, j ≠ 0 → ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
            u 0 ∈ torus (range ∘ (F.quadruple hs hS hc).curve 0) ∩
              torus (range ∘ (F.quadruple hs hS hc).curve j) → ∀ z, u z = u 0) ∧
          (∃ (A B : Set M₀) (ι : S → M₀), IsComplexHeegaardDiagram o₀ (n + 1) 1 A B
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 0 k)
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 1 k)
            (fun _ => ι F.base) ι) ∧
          (∃ (A B : Set M₁) (ι : S → M₁), IsComplexHeegaardDiagram o₁ (n + 1) 1 A B
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 0 k)
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 2 k)
            (fun _ => ι F.base) ι) ∧
          ∃ (A B : Set Y) (ι : S → Y), IsComplexHeegaardDiagram oY (n + 1) 1 A B
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 0 k)
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 3 k)
            (fun _ => ι F.base) ι := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S₀, _, _, _, _, _, _, oS₀, Φ₀, a₀, θ₀, R, F₀, hφ, hH,
    hC, hoS₀, hΦ₀, -, H₀, hFr, hαD, ⟨U, T', -, -, hfing, hU⟩, haux⟩ :=
    exists_triangleFrame (oY := oY) hT
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, e, hpos, hoS, hΦ, hS, hΦe, ε₀, hε₀, hsph⟩ :=
    NegativeDefinite.exists_generic_transport (hC.isOfType hT hφ hH) hoS₀ hΦ₀ F₀
  have hι : (level C ∘ Φ) ∘ ⇑e = level C ∘ Φ₀ := by
    rw [comp_assoc, hΦe]
  have hD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range ((F₀.transport e hpos).lower k)) := fun k => by
    rw [show (level C ∘ Φ) '' range ((F₀.transport e hpos).lower k) =
        (level C ∘ Φ₀) '' range (F₀.lower k) by rw [← range_comp, ← range_comp, ← hι]; rfl]
    exact hαD k
  obtain ⟨G₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0) h₀ (by norm_num)
  obtain ⟨G₁⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := 0) (s := 1) h₁ (by norm_num)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, n,
    F₀.transport e hpos, hS, NegativeDefinite.isAuxGeneric_transport e F₀ hpos haux,
    fun ψ hψ hψ0 => TriangleFrame.coarse_eq_zero_transport e F₀ hpos
      (fun χ hχ hχ0 => F₀.coarse_eq_zero hfing hU hχ hχ0) hψ hψ0,
    ε₀, hε₀, fun Q K circ lo hi ch q' ε hε hε' hs hlt => ?_⟩
  obtain ⟨hc, d₀, d₁, d₃⟩ := (H₀.transport e hpos hι).complexDiagrams hC hφ hH hoS hΦ hFr hD G₀ G₁
    (Filling.meridian (oY := oY) hT) hs
  refine ⟨hc, fun j hj => hsph ε hε hε' hlt _ ?_, ⟨_, _, _, d₀⟩, ⟨_, _, _, d₁⟩, ⟨_, _, _, d₃⟩⟩
  fin_cases j
  exacts [(hj rfl).elim, subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left, subset_union_right]

end FurtherProofs.SignedTriangle

end
