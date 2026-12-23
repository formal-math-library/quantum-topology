/-
Every meridian and longitude of a knot exterior is that of a tube.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.BoundarySurface
import Canon.Manifold.Intersection
import Mathlib.Analysis.Convex.Contractible

/-!
# The meridians and longitudes of a knot exterior

Let `μ` and `λ` be closed curves on the oriented boundary of the exterior of a tube of a knot, with
a common base point, such that `μ` bounds a disc in the tube and `μ` and `λ` have the algebraic
intersection number `+1`.  Then there is a tube with the same exterior whose meridian and reversed
parallel are homotopic to `μ` and `λ`, with the same base point.

## Main results

* `GaugeAnalysis.KnotExterior.exists_tube_of_curves`
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

omit [T2Space M] in
/-- A closed curve on the boundary torus that bounds a disc in the tube does not run along the
knot. -/
theorem degree_snd_eq_zero {F : C(Circle, Circle × Circle)} {D : ℂ → M}
    (hDc : ContinuousOn D (Metric.closedBall 0 1))
    (hD : MapsTo D (Metric.closedBall 0 1) T.closedTube)
    (hF : ∀ z : Circle, D z = T.phasePoint 0 (F z)) : Circle.degree (.comp .snd F) = 0 := by
  have hr (x : Metric.closedBall (0 : ℂ) 1) : D x ∈ range (T 0) := by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 (hD x.2)
    exact ⟨p, Subsingleton.elim i 0 ▸ hp⟩
  let G : C(Metric.closedBall (0 : ℂ) 1, Circle) := ⟨fun x => angleCoord T (D x),
    continuous_iff_continuousAt.2 fun x => (contMDiffAt_angleCoord T (hr x)).continuousAt.comp
      (f := (Metric.closedBall (0 : ℂ) 1).domRestrict D)
      (continuousOn_iff_continuous_domRestrict.1 hDc).continuousAt⟩
  let i : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩, by fun_prop⟩
  have hG : G.comp i = .comp ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ (.comp .snd F) := by
    ext1 z
    change angleCoord T (D z) = (F z).2 ^ (-1 : ℤ)
    rw [hF]
    change angleCoord T (T 0 (-Complex.arg (F z).2, _)) = _
    rw [angleCoord_apply, Circle.exp_neg, Circle.exp_arg, zpow_neg_one]
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h := Circle.degree_eq_zero_iff_nullhomotopic.2
    (((id_nullhomotopic (Metric.closedBall (0 : ℂ) 1)).comp_right G).comp_left i)
  change Circle.degree (G.comp i) = 0 at h
  rw [hG, Circle.degree_comp, Circle.degree_zpow] at h
  omega

variable [CompactSpace M]
  {oM : Orientation (𝓡 3) M} (hT : T.PreservesOrientation oM)
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
  {oW : Orientation (𝓡∂ 3) W} {ι : W → M} (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (hιe : IsEmbedding ι)
  (hιr : range ι = T.exterior) (hιo : oW.Preserves oM ι)
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Orientation (𝓡 2) S} {j : S → W}
  (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hjo : oS.IsBoundary j oW)

include hT hι hιe hιr hιo hj hjo in
/-- **Every meridian and longitude of a knot exterior is that of a tube.** -/
theorem exists_tube_of_curves {x₀ : T.exterior} (m l : Path x₀ x₀) {f g : C(Circle, S)}
    (hm : ∀ s : unitInterval, (m s : M) = ι (j (f (Circle.exp (2 * Real.pi * s)))))
    (hl : ∀ s : unitInterval, (l s : M) = ι (j (g (Circle.exp (2 * Real.pi * s)))))
    {D : ℂ → M} (hDc : ContinuousOn D (Metric.closedBall 0 1))
    (hD : MapsTo D (Metric.closedBall 0 1) T.closedTube)
    (hDf : ∀ z : Circle, D z = ι (j (f z)))
    (hfg : ∃ f' g' : C(Circle, S), f.Homotopic f' ∧ g.Homotopic g' ∧
      ContMDiff (𝓡 1) (𝓡 2) ∞ f' ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ g' ∧
      Transverse (𝓡 1) (𝓡 1) (𝓡 2) f' g' ∧
      intersectionNumber Surface.circleOrientation Surface.circleOrientation oS f' g' = 1) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K') (m' l' : Path x₀ x₀),
      T'.PreservesOrientation oM ∧ T'.exterior = T.exterior ∧
      (∀ s : unitInterval,
        (m' s : M) = T' 0 (0, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))) ∧
      (∀ s : unitInterval, (l' s : M) = T' 0 (-(2 * Real.pi * (s : ℝ)), 1)) ∧
      m.Homotopic m' ∧ l.Homotopic l' := by
  obtain ⟨e, heo, he⟩ := exists_diffeomorph_boundary hT hι hιe hιr hιo hj hjo
  obtain ⟨f', g', hf, hg, hf', hg', ht, hn⟩ := hfg
  let E : C(S, Circle × Circle) := ⟨e, e.continuous⟩
  have hd₁ := degree_snd_eq_zero (F := E.comp f) hDc hD fun z => (hDf z).trans (he _)
  have hd₂ : Circle.degree (.comp .fst (E.comp f)) * Circle.degree (.comp .snd (E.comp g)) = 1 := by
    have hid := Surface.circleOrientation.preservesAt_id
    have hEf : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ (E.comp f') := e.contMDiff.comp hf'
    have hEg : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ (E.comp g') := e.contMDiff.comp hg'
    have h := Surface.intersectionNumber_torus hEf hEg ((transverse_iff_of_diffeomorph (hN := e)
      (hA := Diffeomorph.refl (𝓡 1) Circle ∞) (hB := Diffeomorph.refl (𝓡 1) Circle ∞)
      rfl rfl).1 ht)
    rw [← intersectionNumber_eq_of_diffeomorph (hN := e) (hA := Diffeomorph.refl (𝓡 1) Circle ∞)
      (hB := Diffeomorph.refl (𝓡 1) Circle ∞) (f' := f') (g' := g') rfl rfl hid hid heo, hn] at h
    have hh (p : C(Circle × Circle, Circle)) {u u' : C(Circle, S)} (hu : u.Homotopic u') :
        Circle.degree (p.comp (E.comp u')) = Circle.degree (p.comp (E.comp u)) :=
      (Circle.degree_eq_of_homotopic (.comp (.refl p) (.comp (.refl E) hu))).symm
    change 1 = Circle.degree (.comp .fst (E.comp f')) * Circle.degree (.comp .snd (E.comp g')) -
      Circle.degree (.comp .snd (E.comp f')) * Circle.degree (.comp .fst (E.comp g')) at h
    rw [hh _ hf, hh _ hf, hh _ hg, hh _ hg, hd₁, zero_mul, sub_zero] at h
    exact h.symm
  obtain ⟨ε, hε, h₁, h₂⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Circle.degree (.comp .fst (E.comp f)) = ε ∧ Circle.degree (.comp .snd (E.comp g)) = ε := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd₂ with h | h
    exacts [⟨1, .inl rfl, h⟩, ⟨-1, .inr rfl, h⟩]
  refine T.exists_tube_of_degrees hT 0 m l (f := E.comp f) (g := E.comp g) ?_ hε
    (fun s => Subtype.ext ((hm s).trans (he _))) (fun s => Subtype.ext ((hl s).trans (he _)))
    h₁ hd₁ h₂
  have h := (hm 0).symm.trans ((congrArg Subtype.val (m.source.trans l.source.symm)).trans (hl 0))
  simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero] at h
  exact congrArg e (hjo.2.1.injective (hιe.injective h))

end GaugeAnalysis.KnotExterior

end
