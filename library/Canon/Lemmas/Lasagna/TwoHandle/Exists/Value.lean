/-
Transverse fillings have values.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Extract
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Stretch

/-!
# Existence of values

A filling transverse to the cocores is, through transverse fillings and moving only points of a
compact set in the interior, isotopic to a standard one, so it has a value.

## Main results

* `Lasagna.HandleChart.exists_isStandard_supportedIsotopic`.
* `Lasagna.HandleChart.exists_hasValue`.
* `Lasagna.HandleChart.finite_cocore_inter`: transverse fillings meet each cocore finitely often.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {R : Type w} [CommRing R] {N : ℕ}

namespace HandleChart

/-- **A transverse filling is isotopic to a standard one**, through transverse fillings and with
all points outside a compact set of the interior fixed. -/
theorem exists_isStandard_supportedIsotopic (H : HandleChart o g η T) (hm : IsHandleMaps o T g η)
    {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    (hT : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) :
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ) (D : Diagram Ls (cable T k))
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      H.SupportedIsotopic F G ∧ H.IsStandard r D G := by
  obtain ⟨k, ε, z, ν, hs, hB⟩ := H.exists_isSheets hm F hT
  obtain ⟨ε', F', hF', hs', hB'⟩ := hs.exists_flat hB
  obtain ⟨r, D, G, hG, hD⟩ := hs'.exists_stretched hm hB'
  exact ⟨k, r, D, G, hF'.trans hG, hD⟩

/-- **Transverse fillings have values.** -/
theorem exists_hasValue (H : HandleChart o g η T) (hm : IsHandleMaps o T g η) {ι : Type}
    [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink} (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    (hT : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) (A : Theory.{v} R N)
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) : ∃ x, H.HasValue A F d v x := by
  obtain ⟨k, r, D, G, hG, hD⟩ := H.exists_isStandard_supportedIsotopic hm F hT
  exact ⟨_, k, r, D, G, hG.transverseIsotopic, hD, rfl⟩

/-- A filling transverse to the cocores meets each of them in finitely many points. -/
theorem finite_cocore_inter (H : HandleChart o g η T) (hm : IsHandleMaps o T g η)
    {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    (hT : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) (i : Fin m) :
    {x : ℂ | ‖x‖ < 1 ∧ H i (0, x) ∈ F.surface.carrier}.Finite := by
  obtain ⟨k, ε, z, ν, hs, -⟩ := H.exists_isSheets hm F hT
  refine (Set.finite_range fun a => z a 0).subset fun x hx => ?_
  obtain ⟨a, -, e⟩ := (hs.carrier_iff i 0 (mem_ball_self hs.pos) x hx.1).1 hx.2
  exact ⟨a, e⟩

end HandleChart

end Lasagna

end
