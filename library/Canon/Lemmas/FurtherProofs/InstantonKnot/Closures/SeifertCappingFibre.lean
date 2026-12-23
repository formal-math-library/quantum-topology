/-
The fibre of the function dual to a capped Seifert surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedTrace
import Canon.Sutured.KnotExterior

/-!
# The fibre of the function dual to a capped Seifert surface
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z} {θ : Y → ℂ}

/-- A Seifert surface is capped off along the map of the exterior of the knot. -/
theorem isKnotExterior_of_isSeifertCapping (h : C.IsSeifertCapping K j F θ oZ) :
    γ.IsKnotExterior K j oZ :=
  let ⟨_, _, _, ⟨⟨hj, _⟩, _⟩, _⟩ := h
  hj

/-- The tube and the arc of a capped Seifert surface of a knot. -/
theorem exists_isCappedFibre_of_isSeifertCapping (h : C.IsSeifertCapping K j F θ oZ) :
    ∃ (T : Knot.Tube K) (a : C(unitInterval, C.T)) (i k : Fin γ.numAnnuli) (z w : Circle),
      IsCappedFibre C T j F a θ ∧ T.PreservesOrientation oZ ∧
        TurnsPositively T j (fun x => θ (C.inclM x)) ∧ i ≠ k ∧ a 0 = C.edge i z ∧
          a 1 = C.edge k w := by
  obtain ⟨-, h4, h5, h6, -⟩ := isKnotExterior_of_isSeifertCapping h
  obtain ⟨T, a, ⟨hr, hT⟩, ⟨⟨-, hF⟩, hR⟩, ⟨ha, hab, i, k, hik, ⟨z, h0⟩, w, h1⟩, ⟨hs, hn, h2, h3⟩,
    hg⟩ := h
  refine ⟨T, a, i, k, z, w, ⟨⟨hs, hn⟩, h3, fun y => ?_, h4, h5, bijective_mfderiv_of_preserves h6,
    hr, hF, hR, ha, hab⟩, hT, hg, hik, h0.symm, h1.symm⟩
  rw [h2]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [⟨.inl x, hx, rfl⟩, ⟨.inr p, hp, rfl⟩]
  · rintro ⟨x | p, hx, rfl⟩
    exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨p, hx, rfl⟩]

end FurtherProofs.InstantonKnot
