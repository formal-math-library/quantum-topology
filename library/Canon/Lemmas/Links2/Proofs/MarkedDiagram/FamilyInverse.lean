import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# The inverses of a smooth family of diffeomorphisms

The inverses of a smooth family of diffeomorphisms of a manifold, which may have boundary and
corners, form a smooth family.  The isotopies of the official definitions are smooth families of
diffeomorphisms, those of the proofs are pairs of smooth families inverse to each other.

## Main results

* `Published2.Links.MarkedDiagram.contMDiff_inverse`: a continuous inverse of a smooth map with
  invertible differentials is smooth.
* `Published2.Links.MarkedDiagram.contMDiff_symm_family`: the inverses of a smooth family.
-/

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Published2.Links.MarkedDiagram

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inverse of a map with invertible derivatives is as smooth as the map. -/
theorem contDiffOn_inverse {f : E → F} {g : F → E} {s : Set E} {t : Set F}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {n : ℕ} (hf : ContDiffOn ℝ (n + 1) f s)
    (hinv : ∀ x ∈ s, (fderivWithin ℝ f s x).IsInvertible) (hg : ContinuousOn g t)
    (hgs : MapsTo g t s) (hfg : ∀ y ∈ t, f (g y) = y) : ContDiffOn ℝ n g t := by
  have hder : ∀ y ∈ t, HasFDerivWithinAt g (fderivWithin ℝ f s (g y)).inverse t y := by
    intro y hy
    obtain ⟨e, he⟩ := hinv _ (hgs hy)
    have h := (hf.differentiableOn (by simp) _ (hgs hy)).hasFDerivWithinAt
    rw [← he] at h ⊢
    rw [ContinuousLinearMap.inverse_equiv]
    exact HasFDerivWithinAt.of_local_left_inverse
      ((hg y hy).tendsto_nhdsWithin hgs) h hy (eventually_mem_nhdsWithin.mono hfg)
  suffices H : ∀ m : ℕ, m ≤ n → ContDiffOn ℝ m g t from H n le_rfl
  intro m
  induction m with
  | zero => exact fun _ => contDiffOn_zero.2 hg
  | succ m ih =>
    intro hm
    have hm' : ContDiffOn ℝ m g t := ih (by omega)
    push_cast
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ht).2
      ⟨fun h => by simp at h, _, fun y hy => ?_, hder⟩
    have h₁ : ContDiffOn ℝ m (fderivWithin ℝ f s) s :=
      ((contDiffOn_succ_iff_fderivWithin hs).1
        (hf.of_le (by exact_mod_cast Nat.succ_le_succ (by omega)))).2.2
    exact (hinv _ (hgs hy)).contDiffAt_map_inverse.comp_contDiffWithinAt y
      ((h₁.comp hm' hgs) y hy)

/-- A local version: near a point where the derivative is invertible a continuous inverse is
smooth. -/
theorem contDiffWithinAt_inverse {f : E → F} {g : F → E} {s : Set E} {t : Set F} {y : F}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hy : y ∈ t)
    (hf : ContDiffWithinAt ℝ ∞ f s (g y)) (hinv : (fderivWithin ℝ f s (g y)).IsInvertible)
    (hg : ∀ᶠ z in 𝓝[t] y, ContinuousWithinAt g t z ∧ g z ∈ s ∧ f (g z) = z) :
    ContDiffWithinAt ℝ ∞ g t y := by
  rw [contDiffWithinAt_infty]
  intro n
  have hgy := hg.self_of_nhdsWithin hy
  obtain ⟨u, huo, hyu, hu⟩ := hf.contDiffOn' (m := ((n + 1 : ℕ) : WithTop ℕ∞))
    (by exact_mod_cast le_top) (by simp)
  rw [insert_eq_of_mem hgy.2.1] at hu
  have hsu : UniqueDiffOn ℝ (s ∩ u) := hs.inter huo
  -- the derivative is invertible near the point
  have h₁ : ContinuousOn (fderivWithin ℝ f (s ∩ u)) (s ∩ u) :=
    hu.continuousOn_fderivWithin hsu (by simp)
  have h₂ : fderivWithin ℝ f (s ∩ u) (g y) = fderivWithin ℝ f s (g y) :=
    fderivWithin_inter (huo.mem_nhds hyu)
  have h₃ : {x | (fderivWithin ℝ f (s ∩ u) x).IsInvertible} ∈ 𝓝[s ∩ u] (g y) := by
    obtain ⟨e, he⟩ := hinv
    have h₄ : {L : E →L[ℝ] F | L.IsInvertible} ∈ 𝓝 (fderivWithin ℝ f (s ∩ u) (g y)) := by
      rw [h₂, ← he]
      exact e.nhds
    exact (h₁ (g y) ⟨hgy.2.1, hyu⟩) h₄
  obtain ⟨v, hvo, hyv, hv⟩ := mem_nhdsWithin.1 h₃
  -- a neighbourhood of `y` mapped there
  have h₄ : ∀ᶠ z in 𝓝[t] y, (ContinuousWithinAt g t z ∧ g z ∈ s ∧ f (g z) = z) ∧ g z ∈ v ∩ u :=
    hg.and (hgy.1 ((hvo.inter huo).mem_nhds ⟨hyv, hyu⟩))
  obtain ⟨w, hwo, hyw, hw⟩ := mem_nhdsWithin.1 h₄
  have hsub : s ∩ (u ∩ v) ⊆ s ∩ u := fun x hx => ⟨hx.1, hx.2.1⟩
  have key : ContDiffOn ℝ n g (t ∩ w) := by
    refine contDiffOn_inverse (s := s ∩ (u ∩ v)) (f := f) (hs.inter (huo.inter hvo)) (ht.inter hwo)
      (by exact_mod_cast hu.mono hsub) (fun x hx => ?_) (fun z hz => ?_) (fun z hz => ?_)
      fun z hz => ?_
    · have h₅ : fderivWithin ℝ f (s ∩ (u ∩ v)) x = fderivWithin ℝ f (s ∩ u) x := by
        rw [← inter_assoc]
        exact fderivWithin_inter (hvo.mem_nhds hx.2.2)
      rw [h₅]
      exact hv ⟨hx.2.2, hx.1, hx.2.1⟩
    · exact (hw ⟨hz.2, hz.1⟩).1.1.mono inter_subset_left
    · exact ⟨(hw ⟨hz.2, hz.1⟩).1.2.1, (hw ⟨hz.2, hz.1⟩).2.2, (hw ⟨hz.2, hz.1⟩).2.1⟩
    · exact (hw ⟨hz.2, hz.1⟩).1.2.2
  exact (contDiffWithinAt_inter (hwo.mem_nhds hyw)).1 (key y ⟨hy, hyw⟩)

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- A continuous inverse of a smooth map with invertible differentials is smooth, also at the
boundary of manifolds with corners. -/
theorem contMDiff_inverse {f : M → N} {g : N → M} (hf : ContMDiff I J ∞ f) (hg : Continuous g)
    (hfg : ∀ y, f (g y) = y) (hinv : ∀ y, (mfderiv I J f (g y)).IsInvertible) :
    ContMDiff J I ∞ g := by
  intro y
  refine contMDiffAt_iff.2 ⟨hg.continuousAt, ?_⟩
  have hy : (extChartAt J y).symm (extChartAt J y y) = y := extChartAt_to_inv y
  have hF := (contMDiffAt_iff.1 (hf (g y))).2
  have hd := ((hf (g y)).mdifferentiableAt (by simp)).mfderiv
  have hi := hinv y
  rw [hd] at hi
  simp only [writtenInExtChartAt] at hi
  rw [hfg] at hF hi
  have hgy : (extChartAt I (g y) ∘ g ∘ (extChartAt J y).symm) (extChartAt J y y) =
      extChartAt I (g y) (g y) := by
    simp only [comp_apply, hy]
  refine contDiffWithinAt_inverse (f := extChartAt J y ∘ f ∘ (extChartAt I (g y)).symm)
    (s := range I) I.uniqueDiffOn J.uniqueDiffOn (extChartAt_target_subset_range y
      (mem_extChartAt_target y)) ?_ ?_ ?_
  · rw [hgy]
    exact hF
  · rw [hgy]
    exact hi
  · have h₁ : ∀ᶠ z in 𝓝[range J] (extChartAt J y y), z ∈ (extChartAt J y).target :=
      extChartAt_target_mem_nhdsWithin y
    have h₂ : ∀ᶠ z in 𝓝[range J] (extChartAt J y y),
        g ((extChartAt J y).symm z) ∈ (extChartAt I (g y)).source := by
      have hc : ContinuousAt (fun z => g ((extChartAt J y).symm z)) (extChartAt J y y) :=
        ContinuousAt.comp (g := g) hg.continuousAt (continuousAt_extChartAt_symm y)
      refine (hc.eventually ?_).filter_mono nhdsWithin_le_nhds
      show ∀ᶠ z in 𝓝 (g ((extChartAt J y).symm (extChartAt J y y))), _
      rw [hy]
      exact (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
    have h₃ : ∀ᶠ z in 𝓝[range J] (extChartAt J y y),
        ContinuousWithinAt (extChartAt J y).symm (range J) z := by
      filter_upwards [h₁] with z hz
      exact (continuousAt_extChartAt_symm'' hz).continuousWithinAt
    filter_upwards [h₁, h₂, h₃] with z hz hz' hz₃
    refine ⟨?_, ?_, ?_⟩
    · have h₄ : ContinuousAt g ((extChartAt J y).symm z) := hg.continuousAt
      exact ContinuousAt.comp_continuousWithinAt (f := g ∘ (extChartAt J y).symm)
        (continuousAt_extChartAt' hz') (h₄.comp_continuousWithinAt hz₃)
    · exact extChartAt_target_subset_range _ ((extChartAt I (g y)).map_source hz')
    · simp only [comp_apply]
      rw [(extChartAt I (g y)).left_inv hz', hfg, (extChartAt J y).right_inv hz]

omit [CompleteSpace E] in
/-- A manifold modelled on a normed space is locally connected, as the range of its model is
convex. -/
theorem locallyConnectedSpace_of_modelWithCorners (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : LocallyConnectedSpace M := by
  have h : LocallyConnectedSpace (range I) := by
    refine locallyConnectedSpace_of_connected_bases (fun x r => Metric.ball x r)
      (fun _ r => 0 < r) (fun x => Metric.nhds_basis_ball) fun x r _ => ?_
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have : (Subtype.val '' Metric.ball x r : Set E) = range I ∩ Metric.ball (x : E) r := by
      ext y
      simp [and_comm]
    rw [this]
    exact (I.convex_range.inter (convex_ball _ _)).isPreconnected
  have := I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace H M

/-- A bijective linear map between normed spaces of finite dimension is invertible. -/
private theorem isInvertible_of_bijective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] {L : V →L[ℝ] W}
    (h : Bijective L) : L.IsInvertible :=
  have : FiniteDimensional ℝ W := Module.Finite.of_surjective L.toLinearMap h.2
  ⟨(LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv, rfl⟩

/-- **The inverses of a smooth family of diffeomorphisms form a smooth family**, also at the
boundary of a manifold with corners. -/
theorem contMDiff_symm_family [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => (θ q.1).symm q.2 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have := locallyConnectedSpace_of_modelWithCorners I M
  have hc : Continuous fun q : ℝ × M => (θ q.1).symm q.2 :=
    Teichmuller.continuous_symm_family (fun t => (θ t).toHomeomorph) hθ.continuous
  have key : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      fun q : ℝ × M => (q.1, (θ q.1).symm q.2) := by
    refine contMDiff_inverse (f := fun q : ℝ × M => (q.1, θ q.1 q.2)) (contMDiff_fst.prodMk hθ)
      (continuous_fst.prodMk hc) (fun q => by simp) fun q => ?_
    exact isInvertible_of_bijective (V := ℝ × E) (W := ℝ × E)
      (Manifold.bijective_mfderiv_prodMk_fst hθ (q.1, (θ q.1).symm q.2))
  exact contMDiff_snd.comp key

end Published2.Links.MarkedDiagram
