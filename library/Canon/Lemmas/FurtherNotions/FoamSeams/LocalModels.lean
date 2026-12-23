/-
Local models of sets in a normed space: linear coordinates and transport along charts.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.InstantonFloer.Webs.Foam

/-!
# Local models in coordinates

A set that near a point is carried to a model by an affine map has this local model there.  A chart
that carries one set onto another carries the local models of the points of the first to those of
the points of the second.

## Main results

* `FurtherNotions.FoamSeams.hasLocalModel_of_eventually`: affine coordinates.
* `FurtherNotions.FoamSeams.hasLocalModel_comap`,
  `FurtherNotions.FoamSeams.hasLocalModel_of_isLocalDiffeomorphAt`: local diffeomorphisms.
* `FurtherNotions.FoamSeams.hasLocalModel_iff_of_chart`: transport along a chart.
-/

open Set Filter Topology InstantonWeb
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.FoamSeams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y S : Set E} {p : E}

/-- A point lies on the set when the origin lies on its model. -/
theorem mem_iff_of_hasLocalModel (h : HasLocalModel X p S) : p ∈ X ↔ (0 : E) ∈ S := by
  obtain ⟨φ, hp, h0, -, -, hm⟩ := h
  rw [hm p hp, h0]

/-- A set that near `p` is carried to `S` by an affine map with `p` at the origin has the local
model `S` at `p`. -/
theorem hasLocalModel_of_eventually (L : E ≃L[ℝ] E) (h : ∀ᶠ q in 𝓝 p, q ∈ X ↔ L (q - p) ∈ S) :
    HasLocalModel X p S := by
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h
  let T : E ≃ₜ E := (Homeomorph.subRight p).trans L.toHomeomorph
  refine ⟨T.toOpenPartialHomeomorph.restrOpen V hVo, ⟨mem_univ _, hpV⟩, ?_, ?_, ?_,
    fun q hq => hV q hq.2⟩
  · change L (p - p) = 0
    rw [sub_self, map_zero]
  · exact (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  · exact (L.symm.contDiff.add contDiff_const).contDiffOn

/-- A chart that carries `X` onto `Y` carries the local models of `Y` back to those of `X`. -/
theorem hasLocalModel_of_chart {φ : OpenPartialHomeomorph E E} (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) (hX : ∀ x ∈ φ.source, x ∈ X ↔ φ x ∈ Y)
    (hp : p ∈ φ.source) (h : HasLocalModel Y (φ p) S) : HasLocalModel X p S := by
  obtain ⟨ψ, hψp, h0, hψ, hψ', hY⟩ := h
  refine ⟨φ.trans ψ, ⟨hp, hψp⟩, h0, hψ.comp (hφ.mono fun x hx => hx.1) fun x hx => hx.2,
    hφ'.comp (hψ'.mono fun x hx => hx.1) fun x hx => hx.2, fun x hx => ?_⟩
  exact (hX x hx.1).trans (hY _ hx.2)

/-- A local diffeomorphism that near `p` carries `X` onto `Y` carries the local models of `Y` back
to those of `X`. -/
theorem hasLocalModel_comap {f : E → E} (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f p)
    (hX : ∀ᶠ x in 𝓝 p, x ∈ X ↔ f x ∈ Y) (h : HasLocalModel Y (f p) S) : HasLocalModel X p S := by
  obtain ⟨Φ, hp, he⟩ := hf
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hX
  refine (hasLocalModel_of_chart (φ := Φ.toOpenPartialHomeomorph) (X := f ⁻¹' Y) (Y := Y)
    Φ.contMDiffOn.contDiffOn Φ.symm.contMDiffOn.contDiffOn (fun x hx => ?_) hp ?_).congr hVo hpV
      fun x hx => (hV x hx).symm
  · change f x ∈ Y ↔ Φ x ∈ Y
    rw [he hx]
  · change HasLocalModel Y (Φ p) S
    rwa [← he hp]

/-- A set that near `f x` is the image of the model `S` under a local diffeomorphism, up to an
affine map, has this local model there. -/
theorem hasLocalModel_of_isLocalDiffeomorphAt {f : E → E} {x : E}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x) (L : E ≃L[ℝ] E)
    (h : ∀ᶠ q in 𝓝 x, f q ∈ X ↔ L (q - x) ∈ S) : HasLocalModel X (f x) S := by
  obtain ⟨Φ, hx, he⟩ := hf
  have hp : Φ.symm (f x) = x := by
    rw [he hx]
    exact Φ.left_inv' hx
  refine hasLocalModel_of_chart (φ := Φ.symm.toOpenPartialHomeomorph) (Y := f ⁻¹' X)
    Φ.symm.contMDiffOn.contDiffOn Φ.contMDiffOn.contDiffOn (fun y hy => ?_) ?_ ?_
  · change y ∈ X ↔ f (Φ.symm y) ∈ X
    rw [he (Φ.symm.map_source' hy)]
    exact (congrArg (· ∈ X) (Φ.right_inv' hy).symm).to_iff
  · rw [he hx]
    exact Φ.map_source' hx
  · change HasLocalModel (f ⁻¹' X) (Φ.symm (f x)) S
    rw [hp]
    exact hasLocalModel_of_eventually L h

/-- **Transport along a chart:** a chart that carries `X` onto `Y` carries local models of `X` to
those of `Y` and back. -/
theorem hasLocalModel_iff_of_chart {φ : OpenPartialHomeomorph E E}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hX : ∀ x ∈ φ.source, x ∈ X ↔ φ x ∈ Y) (hp : p ∈ φ.source) :
    HasLocalModel X p S ↔ HasLocalModel Y (φ p) S := by
  refine ⟨fun h => ?_, hasLocalModel_of_chart hφ hφ' hX hp⟩
  refine hasLocalModel_of_chart (φ := φ.symm) (X := Y) (Y := X) hφ' hφ (fun y hy => ?_)
    (φ.map_source hp) (by rwa [φ.left_inv hp])
  rw [hX _ (φ.map_target hy), φ.right_inv hy]

end FurtherNotions.FoamSeams
