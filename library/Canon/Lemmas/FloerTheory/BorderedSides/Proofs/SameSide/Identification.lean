/-
The identification of the surfaces of two diagrams placed at one side.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.LevelDisc
import Canon.Lemmas.FloerTheory.BorderedSides.Placed
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SideFrames
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SideFunction
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CappedOrientation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Manifold.ImmersionRetraction

/-!
# One surface for two placed diagrams

Diagrams placed at one locally flat side have one surface, and the identification preserves
orientation, since both surfaces are cooriented by a field out of the side.  It carries the
α-circles of the one diagram to a system on the surface of the other.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_identification`.
* `FloerTheory.BorderedSides.isSystem_comp_alpha`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- A diffeomorphism of the surfaces carries the α-circles to a system of the closed surface. -/
theorem isSystem_comp_alpha (g : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface) :
    MOV.IsSystem ∅ fun i => g ∘ H.alpha i := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  set K := ⋃ i, range (H.alpha i)
  set T := {H.puncture} ∪ ⋃ i, range (H.arc i)
  have hcl : ∀ i, IsClosed (range (H.arc i)) := fun i =>
    (isCompact_range (H.arc_spec.1 i).1.continuous).isClosed
  have hT : Dense Tᶜ := by
    rw [compl_union, compl_iUnion]
    exact (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton H.puncture)).inter_of_isOpen_left
      (dense_iInter_of_isOpen (fun i => (hcl i).isOpen_compl) fun i =>
        Manifold.dense_compl_range_of_isEmbedding (H.arc_spec.1 i).1)
      isClosed_singleton.isOpen_compl
  have hA : ({H.puncture} ∪ K ∪ ⋃ i, range (H.arc i))ᶜ = Kᶜ ∩ Tᶜ := by
    ext x
    simp only [T, mem_inter_iff, mem_compl_iff, mem_union]
    tauto
  have hK : IsPreconnected Kᶜ := by
    refine (hA ▸ H.connected.1.isPreconnected).subset_closure inter_subset_left ?_
    exact hT.open_subset_closure_inter (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed).isOpen_compl
  refine ⟨fun i => (H.circle_spec.2.1 i).1.diffeomorph_comp g, fun i j hij => ?_,
    fun i => disjoint_empty _, ?_⟩
  · show Disjoint (range (g ∘ H.alpha i)) (range (g ∘ H.alpha j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective g.injective (H.circle_spec.2.2.2 hij)
  · simp only [range_comp, ← image_iUnion]
    rw [← image_compl_eq (f := ⇑g) g.bijective]
    exact hK.image _ g.continuous.continuousOn

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  {ι : P → Y} {U : Set P} {e : H.Surface → P} {e' : H'.Surface → P}

/-- **The identification of the surfaces preserves orientation.** -/
theorem IsPlaced.exists_identification [CompactSpace Y]
    (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι) (hU : Bridge.Stable.IsLocallyFlat U)
    (h : IsPlaced H o φ ι U e) (h' : IsPlaced H' o φ ι U e') :
    ∃ g : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface,
      (∀ x, e' (g x) = e x) ∧ IsOrientationPreservingOn g univ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_of_range_eq h.contMDiff h'.contMDiff h.isEmbedding
    h'.isEmbedding h.injective_mfderiv h'.injective_mfderiv (h.range_eq.trans h'.range_eq.symm)
  refine ⟨g, hg, ?_⟩
  obtain ⟨f, w, hf, -, hUf, hpos⟩ := exists_sideFunction hι hU
    (h.range_eq ▸ isCompact_range h.contMDiff.continuous)
  obtain ⟨x, hx⟩ : ({H.puncture, g.symm H'.puncture}ᶜ : Set H.Surface).Nonempty :=
    have : Nonempty H.Surface := ⟨H.puncture⟩
    (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (toFinite _)).nonempty
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  set c' := ι ∘ e'
  have hc' : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ c' := hι.contMDiff.comp h'.contMDiff
  have heq : ι ∘ e = c' ∘ g := funext fun z => congrArg ι (hg z).symm
  have hzero' : ∀ z, f (c' z) = 0 := fun z =>
    (hUf (e' z)).2.1 (h'.range_eq ▸ mem_range_self z)
  have hzero : ∀ z, f ((c' ∘ g) z) = 0 := fun z => hzero' (g z)
  have hside : ∀ q : Y, ∀ᶠ y in 𝓝[ι '' Uᶜ] q, 0 ≤ f y := fun q =>
    eventually_nhdsWithin_of_forall fun _ ⟨y, hy, hyq⟩ =>
      hyq ▸ not_lt.1 fun hlt => hy ((hUf y).1.2 hlt)
  have hw : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c' (g x)) (w (c' (g x)))) :=
    hpos _ (hι.mem_interior _) (hzero' (g x))
  have hF := isPositiveFrame_of_isCooriented (heq ▸ h.oriented) hf hx.1
    ((hc'.comp g.contMDiff).mdifferentiableAt (by simp)) (Eventually.of_forall hzero) (hside _)
    (w := w) hw
  have hF' := isPositiveFrame_of_isCooriented (g := c') h'.oriented hf
    (x := g x) (fun he => hx.2 (he ▸ (g.symm_apply_apply x).symm))
    (hc'.mdifferentiableAt (by simp)) (Eventually.of_forall hzero') (hside _) (w := w) hw
  rw [mfderiv_comp x (hc'.mdifferentiableAt (by simp)) (g.mdifferentiable (by simp) x)] at hF
  have hdet := (Sutured.isPositiveFrame_map_iff hF'
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ)).1 hF
  exact MOV.isOrientationPreservingOn_of_isPreconnected g.toHomeomorph.toOpenPartialHomeomorph
    g.contMDiff.contMDiffOn g.symm.contMDiff.contMDiffOn isPreconnected_univ (mem_univ x) hdet

end FloerTheory.BorderedSides

end
