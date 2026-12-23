/-
The cylinder over a slice with a Hopf map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder

/-!
# Cylinders with a Hopf map

The cylinder over a slice of an orbifold is a part of the cylinder over a three-manifold with a Hopf
map which contains the slice.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.IsHopf.exists_isCylinder`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open Manifold3 (realLine)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {ψ : Y → ℂ × ℂ} {b : ℝ}

/-- **The cylinder** over a slice as a part of the cylinder over a three-manifold. -/
theorem FloerSlice.IsHopf.exists_isCylinder [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {F : QuaternionBundle T}
    {U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : F.IsHopfOver (realLine.prod o) (fun p => ψ p.2) U)
    {N : FloerSlice} {a : N.Space → Y} {m : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : N.IsHopf o ψ a m)
    (ha : Bijective a) (hb : 0 ≤ b) :
    ∃ X : Bordism (fun _ : Unit => N) fun _ : Unit => N, X.IsCylinder ∧
      X.IsHopfPart F U univ (fun _ p => (p.1 - b, a p.2)) (fun _ p => (p.1 + b, a p.2)) (fun _ => m)
        fun _ => m := by
  obtain ⟨X, hX⟩ := N.exists_isCylinder
  have h1 : ∃ f : N.Space ≃ₜ Y, ∀ y, f y = a y := by
    obtain ⟨_, _, -, h1, -, -⟩ := h
    exact ⟨(h1.diffeomorphOfBijective ha).toHomeomorph, fun _ => rfl⟩
  obtain ⟨f, hf⟩ := h1
  obtain rfl : ⇑f = a := funext hf
  set c : OpenPartialHomeomorph (ℝ × N.Space) (ℝ × Y) :=
    ((Homeomorph.refl ℝ).prodCongr f).toOpenPartialHomeomorph
  have h2 : IsMark F N c (hopfMark m U c) := h.isMark hF (c₀ := id) (fun _ _ => rfl)
    (fun p _ => (Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) ∞).isLocalDiffeomorph _)
    (fun p _ => Orientation.preservesAt_id _ _) fun _ _ => rfl
  obtain ⟨a, S, h3⟩ := h2.exists_isPart rfl hb hX
  exact ⟨X, hX, h3.isHopfPart (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl⟩

end FurtherProofs.Orbifold
