import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Flow
import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Surface
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The product neighbourhood of a sheet

In the official sutured manifold that is a copy of a piece, the flow across a sheet gives a product
neighbourhood of the surface.

## Main results

* `Published2.Links.Sutured.exists_tube`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open Canon Canon.Sutured OpenPartialHomeomorph

namespace Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N}
  {P : Piece N} {φ : N → ℂ} {G : ℝ → N → N} {Y : N → EuclideanSpace ℝ (Fin 3)} {a : ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {ι : S → N}

/-- **The product neighbourhood of a sheet.** -/
theorem exists_tube (hc : γ.IsSideCopy o₀ P.height P.sign e) (hφ : P.IsSheet φ)
    (hG : IsFlowOf G Y) (ha : 0 < a)
    (hf : ∀ z ∈ P.side, |(φ z).im| ≤ a → 0 ≤ (φ z).re → ∀ τ, |τ| ≤ a →
      (φ (G τ z)).im = (φ z).im + τ ∧ 0 < (φ (G τ z)).re ∧ 0 ≤ P.height (G τ z))
    (hι : IsEmbedding ι) (hιr : range ι = P.sheet φ) (hιs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ ι)
    (hιd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) ι x)) :
    ∃ tube : S × ℝ → M, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ tube ∧ IsOpenEmbedding tube ∧
      (∀ p, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p)) ∧
      ∀ p, e (tube p) = G (univBall (0 : ℝ) a p.2) (ι p.1) := by
  set β := univBall (0 : ℝ) a
  have hβt : β.target = ball 0 a := univBall_target 0 ha
  have hβ : ∀ t, |β t| < a := fun t => by
    have := β.map_source (x := t) (by simp [β])
    rwa [hβt, mem_ball_zero_iff, Real.norm_eq_abs] at this
  have hβc : ContDiff ℝ ∞ β := contDiff_univBall
  have hsheet : ∀ x, ι x ∈ P.sheet φ := fun x => hιr.subset (mem_range_self x)
  have hmove : ∀ x t, (φ (G (β t) (ι x))).im = β t ∧ 0 < (φ (G (β t) (ι x))).re ∧
      0 ≤ P.height (G (β t) (ι x)) := fun x t => by
    obtain ⟨h0, h1⟩ := hsheet x
    have := hf (ι x) h0 (by simp [h1, ha.le]) (by simp [h1]) (β t) (hβ t).le
    rwa [h1, Complex.one_im, zero_add] at this
  -- the map to the ambient manifold
  let T : S × ℝ → N := fun p => G (β p.2) (ι p.1)
  have hT : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T :=
    hG.contMDiff.comp ((hβc.contMDiff.comp contMDiff_snd).prodMk (hιs.comp contMDiff_fst))
  -- the inverse
  let O : Set N := {z | |(φ z).im| < a ∧ 0 < (φ z).re}
  have hu := hφ.contMDiff_im
  have hO : IsOpen O := (isOpen_lt hu.continuous.abs continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
  let L : N → N × ℝ := fun z => (G (-(φ z).im) z, β.symm (φ z).im)
  have hL : ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ L O := by
    refine ContMDiffOn.prodMk (ContMDiff.contMDiffOn ?_) ?_
    · exact hG.contMDiff.comp ((contDiff_neg.contMDiff.comp hu).prodMk contMDiff_id)
    · refine (contMDiffOn_iff_contDiffOn.2 (contDiffOn_univBall_symm (c := (0 : ℝ)) (r := a))).comp
        hu.contMDiffOn fun z hz => ?_
      rw [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs]
      exact hz.1
  have hLT : ∀ p, L (T p) = (ι p.1, p.2) := fun p => by
    show (G (-(φ (G (β p.2) (ι p.1))).im) (G (β p.2) (ι p.1)),
      β.symm (φ (G (β p.2) (ι p.1))).im) = _
    rw [(hmove p.1 p.2).1, ← hG.map_add, neg_add_cancel, hG.map_zero, β.left_inv (by simp [β])]
  have hTO : ∀ p, T p ∈ O := fun p => by
    refine ⟨?_, (hmove p.1 p.2).2.1⟩
    show |(φ (G (β p.2) (ι p.1))).im| < a
    rw [(hmove p.1 p.2).1]
    exact hβ p.2
  -- the lift
  choose tube htube using fun p : S × ℝ =>
    (hc.range_eq.superset (hmove p.1 p.2).2.2 : T p ∈ range e)
  have hcont : Continuous tube :=
    hc.isEmbedding.continuous_iff.2 ((funext htube : e ∘ tube = T) ▸ hT.continuous)
  have hsm : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ tube :=
    Manifold.contMDiff_of_comp_immersion hc.contMDiff hc.injective_mfderiv hcont
      ((funext htube : e ∘ tube = T) ▸ hT)
  have hmem : ∀ p, tube p ∈ e ⁻¹' O := fun p => by
    rw [mem_preimage, htube]
    exact hTO p
  refine ⟨tube, hsm, ⟨?_, ?_⟩, fun p => ?_, htube⟩
  · have hLc : Continuous fun m : e ⁻¹' O => L (e m.1) :=
      hL.continuousOn.comp_continuous (hc.contMDiff.continuous.comp continuous_subtype_val)
        fun m => m.2
    refine IsEmbedding.subtypeVal.comp (f := fun p => (⟨tube p, hmem p⟩ : e ⁻¹' O))
      (IsEmbedding.of_comp (hcont.subtype_mk _) hLc ?_)
    rw [show (fun m : e ⁻¹' O => L (e m.1)) ∘ (fun p => (⟨tube p, hmem p⟩ : e ⁻¹' O)) =
      Prod.map ι id from funext fun p => (congrArg L (htube p)).trans (hLT p)]
    exact hι.prodMap .id
  · suffices range tube = e ⁻¹' O from this ▸ hO.preimage hc.contMDiff.continuous
    refine Subset.antisymm (range_subset_iff.2 hmem) fun m hm => ?_
    have hside : e m ∈ P.side := hc.range_eq.subset (mem_range_self m)
    obtain ⟨h1, h2, h3⟩ := hf _ hside (le_of_lt hm.1) hm.2.le (-(φ (e m)).im)
      (by rw [abs_neg]; exact le_of_lt hm.1)
    obtain ⟨x, hx⟩ := hιr.superset (⟨h3, hφ.eq_one_of_im_eq_zero h3 (by rw [h1]; ring) h2.le⟩ :
      G (-(φ (e m)).im) (e m) ∈ P.sheet φ)
    refine ⟨(x, β.symm (φ (e m)).im), hc.isEmbedding.injective ?_⟩
    rw [htube]
    show G (β (β.symm (φ (e m)).im)) (ι x) = e m
    rw [β.right_inv (by rw [hβt, mem_ball_zero_iff, Real.norm_eq_abs]; exact hm.1), hx,
      ← hG.map_add, add_neg_cancel, hG.map_zero]
  · have h1 : Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) T p) := by
      have h := mfderiv_comp p ((hL.contMDiffAt (hO.mem_nhds (hTO p))).mdifferentiableAt (by simp))
        ((hT p).mdifferentiableAt (by simp))
      rw [show L ∘ T = Prod.map ι id from funext hLT, mfderiv_prodMap
        ((hιs _).mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id] at h
      have h2 := (hιd p.1).prodMap (injective_id (α := TangentSpace 𝓘(ℝ, ℝ) p.2))
      exact Injective.of_comp (f := mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) L (T p))
        (congrArg (fun F => Injective F) (congrArg DFunLike.coe h) ▸ h2)
    have h3 := mfderiv_comp p ((hc.contMDiff (tube p)).mdifferentiableAt (by simp))
      ((hsm p).mdifferentiableAt (by simp))
    rw [show e ∘ tube = T from funext htube] at h3
    rw [h3] at h1
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p
    have hD : Injective D := Injective.of_comp (f := mfderiv (𝓡∂ 3) (𝓡 3) e (tube p)) h1
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hD⟩

end Published2.Links.Sutured

end
