/-
The second variation of loops over the plane without two points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.TermEstimate

/-!
# The second variation of loops over the plane without two points

On the covering of a product of the plane without `0` and `1` and a surface, on which `z` and
`1 - z` have square roots, the second variation of a layer of loops in one of the three ends is
bounded by the exterior derivative.

## Main results

* `FurtherProofs.PropertyP.IsPlaneCoordinates.exists_hasVariationBound`: the bound.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [I.Boundaryless] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {a : RootData (Fin 2) W}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : a.Cover) → TangentSpace I x}
  {τ : W → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) a.Cover}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace a.Cover] [BorelSpace a.Cover]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

/-- **The second variation** of a layer of loops over the plane without two points. -/
theorem IsPlaneCoordinates.exists_hasVariationBound {Ψ : ℂ × ℂ → W} {S L : Set ℂ} {v : ℂ}
    (hΨ : IsPlaneCoordinates I a Ψ S v)
    (h : IsProductEnd (Fin 2 → ℤˣ) f e (fun x => τ (a.proj x)) R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht : IsTwist e pairTwist) (ht' : IsTwist f pairTwist) (hτ : IsCompact {x | τ x ≤ 1})
    (hτz : ∀ z ∈ pants, pantsTime z ≤ 1 → ∀ ζ ∈ S, τ (Ψ (z, ζ)) ≤ 1)
    {c : ℝ × ℂ → N} {D : Set (ℝ × ℂ)} {b : Fin 3 → ℝ × ℂ} {k : Fin 3} {V : ℝ × ℂ → ℝ}
    (hc : IsLoopCoordinates pairTwist f c D b k 1) (hbk : b k = (0, v))
    (hV : IsLoopWeight (Fin 2 → ℤˣ) c D (b k) (Icc 0 1 ×ˢ L) V) (hL0 : L.Nonempty) (hLS : L ⊆ S)
    (ψ : (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℂ) (hψ : ∀ i, ψ (Pi.single i 1) = b i) (l : Fin 3)
    (hj : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ S, a.proj (j (t, c (θ, ζ))) =
      Ψ (pantsMap l (endPoint (t + 2) (Circle.exp (2 * Real.pi * θ))), ζ)) :
    ∃ C : ℝ≥0, ((hc.loopLayer hf ht' hV).sliceTerm ht').HasVariationBound he
      (fun x => τ (a.proj x)) R j C := by
  have hL : IsCompact L := by
    have h1 := hV.isCompact.image continuous_snd
    rwa [snd_image_prod (nonempty_Icc.2 zero_le_one)] at h1
  obtain ⟨O, Q, hQ, hQΨ⟩ := hΨ.exists_isLoopMotion l hL hL0 hLS (K := {x | τ x ≤ 1}) hτz
  refine h.exists_hasVariationBound he hf ht ht' hc one_ne_zero hV ψ hψ
    (RootData.isCompact_preimage_proj hτ) hQ fun t ht0 x hx => ?_
  have h1 : ∀ s : ℝ, ContinuousAt (fun s => j (t, c (x + (1 * s) • b k))) s := fun s =>
    ContinuousAt.comp (f := fun s => (t, c (x + (1 * s) • b k)))
      (h.contMDiffAt (p := (t, c (x + (1 * s) • b k))) ht0.1).continuousAt
      (continuousAt_const.prodMk (hc.hasMFDerivAt_line (hV.subset hx) s).continuousAt)
  have h2 : ∀ s : ℝ, a.proj (Q 0 ((s, 0), (t, x))) = a.proj (j (t, c (x + (1 * s) • b k))) := by
    intro s
    have h3 : x + (1 * s) • b k = (x.1, x.2 + s • v) := by
      rw [one_mul, hbk]
      exact Prod.ext (by simp) rfl
    rw [hQΨ t (Ioc_subset_Icc_self ht0) x.1 hx.1 x.2 hx.2 s, h3,
      hj t ht0 x.1 hx.1 _ (hΨ.add_mem _ _ (hLS hx.2))]
  obtain ⟨g, hg⟩ := RootData.proj_eq_iff.1 (h2 (1 / 2)).symm
  have h3 : EqOn (fun s => Q 0 ((s, 0), (t, x))) (fun s => g • j (t, c (x + (1 * s) • b k)))
      (Ioo 0 1) := by
    refine (T2Space.isSeparatedMap a.proj).eqOn_of_comp_eqOn
      RootData.isLocalHomeomorph_proj.isLocallyInjective isPreconnected_Ioo ?_ ?_ (fun s hs => ?_)
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) hg.symm
    · refine ((hQ.contMDiffOn 0).continuousOn.comp (f := fun s : ℝ => ((s, 0), (t, x)))
        (by fun_prop) fun s hs => hQ.subset ?_)
      exact ⟨⟨⟨hs.1.le, le_rfl⟩, hs.2.le, zero_le_one⟩, Ioc_subset_Icc_self ht0, hx⟩
    · exact fun s _ => ((RootData.contMDiff_smul (I := I) (n := ∞) g).continuous.continuousAt.comp
        (h1 s)).continuousWithinAt
    · exact (h2 s).trans (RootData.proj_eq_iff.2 ⟨g, rfl⟩)
  exact ⟨g, fun s hs => h3 hs⟩

end FurtherProofs.PropertyP
