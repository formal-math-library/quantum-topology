/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FewerPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledUnique

/-!
# The classes of webs with given tangles over the faces

The class of a web in standard position depends only on the classes of the tangles over the faces.

## Main definitions

* `FurtherTheorems.SLnInjective.faceClass`: the class as a function of the tangle over one face, modulo
  webs with fewer points on the edges.

## Main results

* `FurtherTheorems.SLnInjective.IsFilled.fillValue_eq`: the value is the class of every such web.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {R : Type*} [CommRing R]

/-- The class of a web with given tangles over the faces is determined by them. -/
theorem IsFilled.fillValue_eq [Finite F] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} (v : Rˣ)
    {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
    (hk : IsFaceCharts o lam κ) {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}
    {x : ∀ f, FaceTangle n (portWord (w f))} {W : FramedWeb (𝓡∂ 2) S n}
    (h : IsFilled lam κ ε w x W) :
    fillValue o v lam κ ε w x = StatedSLnSkein.mk o R v W := by
  have h' : ∃ W, IsFilled lam κ ε w x W := ⟨W, h⟩
  rw [fillValue, dif_pos h']
  exact RingQuot.mkAlgHom_rel R (.inl ⟨_, _, h'.choose_spec.isotopic hk h, rfl, rfl⟩)

open Classical in
/-- The class of the web with the tangle `y` over the face `f` and the tangles `x` over the other
faces, modulo webs with fewer points on the edges. -/
def faceClass [Fintype F] (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    (lam : Surface.IdealTriangulation S F E) (κ : F → EuclideanSpace ℝ (Fin 2) → S)
    (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool) (x : ∀ f, FaceTangle n (portWord (w f))) (f : F)
    (y : FaceTangle n (portWord (w f))) :
    StatedSLnSkein n o R v ⧸ fewerPoints n o v lam (strandNumber w) :=
  Submodule.Quotient.mk (fillValue o v lam κ ε w (Function.update x f y))

end FurtherTheorems.SLnInjective
