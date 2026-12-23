/-
Values of fillings with reparametrised balls.
-/
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass

/-!
# Reparametrised balls

A filling with the surface of another and the same balls, parametrised differently and numbered
differently, follows every isotopy of the other through transverse fillings.  So its values are
those of the other on the transported labels, up to the sign of the renumbering.

## Main results

* `Lasagna.HandleChart.HasValue.of_isCarriedTo`: the values.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T} {A : Theory.{v} R N} {ι ι' : Type} [Fintype ι]
  [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {Ls : ι → SphereLink} {Ls' : ι' → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'} {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ}
  {v : ∀ i, A.space (Ls i) (d i)} {v' : ∀ i, A.space (Ls' i) (d' i)} {e : ι ≃ ι'}
  {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **Reparametrised balls.**  A filling carried by the identity to one with the value `x` has
that value, up to the sign of the renumbering, for the labels carried back. -/
theorem HasValue.of_isCarriedTo (hm : IsHandleMaps o T g η)
    (hC : IsCarriedTo (Diffeomorph.refl (𝓡∂ 4) W ∞) e c F.ball Ls F.surface F'.ball Ls' F'.surface)
    (hv : ∀ i, DirectSum.of (fun p => A.space (Ls' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => A.space (Ls' (e i)) p) (d i)
        (A.transport (c i) (hC.2.2.2.2.2.1 i) (Ls i) (Ls' (e i)) (hC.2.2.2.2.2.2 i) (d i) (v i)))
    {x : ⨁ α : Fin m → ℤ, CabledHomology A T α} (h : H.HasValue A F' d' v' x) :
    H.HasValue A F d v ((koszulSign e d : ℤ) • x) := by
  obtain ⟨k, r, D', G', ⟨χ, hχ, htr⟩, hD', rfl⟩ := h
  obtain ⟨φ, G, D, hφ, hD, hCD, rfl⟩ := hD'.exists_of_isCarriedTo hm
    (ψ := fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞) contMDiff_snd (fun _ => rfl) (fun _ _ _ => rfl)
    hC hχ
  refine ⟨k, r, D, G, ⟨_, hφ, fun u _ => ?_⟩, hD, ?_⟩
  · set u' := Real.smoothTransition (2 * u - 1) with hu'
    have hs : ⇑(Filling.thenIsotopy (fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞) χ u) = ⇑(χ u') := rfl
    have hf : F.surface.frames = F'.surface.frames := by
      simpa [Diffeomorph.coe_refl, tangentMap_id] using hC.2.1
    have hb : ∀ i, (F.ball i).image = (F'.ball (e i)).image := fun i => by
      simpa [Diffeomorph.coe_refl] using hC.2.2.2.1 i
    obtain ⟨h1, h2⟩ := htr u'
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    simp only [hs, hf, hb]
    exact ⟨fun i => h1 (e i), h2⟩
  · rw [cabledValue_natural D D' _ e c hCD (Manifold.Orientation.preserves_diffeomorph_refl _)
      (image_id _) (fun _ => rfl) d d' v v' hv, smul_smul, koszulSign_mul_self, one_smul]

end Lasagna.HandleChart

end
