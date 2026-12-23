/-
A bordism which realises an embedded handlebody lies in space as the standard handlebody.
-/
import Canon.Lemmas.FusionFieldTheory.Closed.HeegaardWord
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold

/-!
# The image of a realised handlebody in space

The inclusion of a region has bijective differentials also on the boundary, where it is the
bicollar after the coordinate of the half line.  Followed by the inverse of a parametrisation of
an embedded handlebody, it carries a bordism which realises the handlebody onto the standard
one in space by an orientation-preserving immersion of the bordism.

## Main results

* `FusionFieldTheory.bijective_mfderiv_region`: the differentials of the inclusion.
* `FusionFieldTheory.exists_immersion_of_isSmoothHandlebody`: **the image in space.**
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB Manifold3

noncomputable section

namespace FusionFieldTheory

/-- The inclusion of a region has bijective differentials. -/
theorem bijective_mfderiv_region {m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X} {L : ClosedOrientedManifold m}
    {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}
    (h : IsOutgoingRegion o P W j) (w : W.carrier) :
    Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w) := by
  by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := IsOutgoingRegion.exists_eq_outCollar_zero hw
    obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    obtain ⟨A, hA, -⟩ :
        (BordismB.halfLine.prod L.orientation).PreservesAt
          (Manifold.lineOrientation.prod L.orientation) (Prod.map Manifold.halfLineCoord id)
          (Manifold.halfLineMk 0, y) :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.preservesAt_halfLineCoord (Manifold.halfLineMk 0))
        (Manifold.Orientation.preservesAt_id L.orientation y)
        (Manifold.hasMFDerivAt_halfLineCoord _).mdifferentiableAt mdifferentiableAt_id
    have hc := W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, y)
    have hcb := (hc.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hβ' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β
        (Prod.map Manifold.halfLineCoord id (Manifold.halfLineMk 0, y)) := by
      simpa [h0] using hβ
    have hβb := (hβ'.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hAb : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
        (Prod.map Manifold.halfLineCoord id) (Manifold.halfLineMk 0, y)) := by
      have e : ⇑A = mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
          (Prod.map Manifold.halfLineCoord id) (Manifold.halfLineMk 0, y) := funext hA
      exact e ▸ A.bijective
    have hev' : j ∘ W.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)]
        β ∘ Prod.map Manifold.halfLineCoord id := hev
    have hd : (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j
        (W.outCollar (Manifold.halfLineMk 0, y))).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (Manifold.halfLineMk 0, y)) =
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β
          (Prod.map Manifold.halfLineCoord id (Manifold.halfLineMk 0, y))).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
            (Prod.map Manifold.halfLineCoord id) (Manifold.halfLineMk 0, y)) := by
      refine ((mfderiv_comp _ (h.contMDiff.mdifferentiable (by simp) _)
        (hc.mdifferentiableAt (by simp))).symm.trans hev'.mfderiv_eq).trans ?_
      exact mfderiv_comp _ (hβ'.mdifferentiableAt (by simp))
        ((Manifold.hasMFDerivAt_halfLineCoord _).mdifferentiableAt.prodMap mdifferentiableAt_id)
    refine (Bijective.of_comp_iff _ hcb).1 ?_
    exact (congrArg Bijective (congrArg DFunLike.coe hd)).mpr (hβb.comp hAb)
  · exact ((h.isLocalDiffeomorphAt w hw).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- **The image in space.** A bordism which realises an embedded handlebody is carried onto the
standard handlebody, its end into the standard surface, by a smooth injective map to space which
preserves orientation at every point. -/
theorem exists_immersion_of_isSmoothHandlebody {D : ClosedOrientedManifold 3} {g : ℕ}
    {H : Set D.carrier} (hH : IsSmoothHandlebody g H) {L : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) L} {j : W.carrier → D.toBordism.carrier}
    (hW : IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 D.orientation) H W j) :
    ∃ φ : W.carrier → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ φ ∧ Injective φ ∧ range φ = smoothHandlebody g ∧
      (∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) φ w)) ∧
      (∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) φ w) ∧
      ∀ y, φ (W.outEnd y) ∈ Surface.StandardModel.carrier g := by
  obtain ⟨f, hf, hinj, rfl, hfo⟩ := exists_param_preservesAt D.orientation hH
  obtain ⟨ψ, hψ⟩ := exists_leftInverse_param hf hinj hfo
  let ψ' : D.toBordism.carrier → EuclideanSpace ℝ (Fin 3) := fun z =>
    ψ ((Manifold.OverHalfSpace.diffeomorph 3 D.carrier ∞).symm z)
  have hmem : ∀ w, ∃ q ∈ smoothHandlebody g, j w = (f q : D.toBordism.carrier) := fun w => by
    obtain ⟨q, hq, hqw⟩ := (hW.range_eq ▸ mem_range_self w : j w ∈ f '' smoothHandlebody g)
    exact ⟨q, hq, hqw.symm⟩
  have hloc : ∀ w, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ ψ' (j w) := fun w => by
    obtain ⟨q, hq, hqw⟩ := hmem w
    rw [hqw]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) _
      (((Manifold.OverHalfSpace.diffeomorph 3 D.carrier ∞).symm).isLocalDiffeomorph _)
      (hψ q hq).2.1
  have hval : ∀ w, ψ' (j w) ∈ smoothHandlebody g ∧
      (f (ψ' (j w)) : D.toBordism.carrier) = j w := fun w => by
    obtain ⟨q, hq, hqw⟩ := hmem w
    have h : ψ' (j w) = q := by
      rw [hqw]
      exact (hψ q hq).1
    exact ⟨h ▸ hq, by rw [h, hqw]⟩
  have hd : ∀ w, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) j w := fun w =>
    hW.contMDiff.mdifferentiable (by simp) w
  have hsmooth : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (ψ' ∘ j) := fun w =>
    (hloc w).contMDiffAt.comp w (hW.contMDiff w)
  have hbij : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (ψ' ∘ j) w) := fun w => by
    rw [mfderiv_comp w ((hloc w).mdifferentiableAt (by simp)) (hd w)]
    exact ((hloc w).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_region hW w)
  have hint : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) (ψ' ∘ j) w := fun w hw => by
    refine Manifold.Orientation.PreservesAt.comp
      (o' := Manifold.OverHalfSpace.orientation 3 D.orientation) ?_ (hW.preservesAt w hw)
      ((hloc w).mdifferentiableAt (by simp)) (hd w)
    obtain ⟨q, hq, hqw⟩ := hmem w
    rw [hqw]
    exact (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
      ((hψ q hq).2.1.mdifferentiableAt (by simp))).2 (hψ q hq).2.2
  refine ⟨ψ' ∘ j, hsmooth, fun a b hab => hW.injective ?_, ?_, hbij, fun w => ?_, fun y => ?_⟩
  · rw [← (hval a).2, ← (hval b).2]
    exact congrArg f hab
  · refine Subset.antisymm (range_subset_iff.2 fun w => (hval w).1) fun q hq => ?_
    obtain ⟨w, hw⟩ : (f q : D.toBordism.carrier) ∈ range j :=
      hW.range_eq.symm ▸ mem_image_of_mem f hq
    exact ⟨w, hinj (hval w).1 hq ((hval w).2.trans hw)⟩
  · by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := IsOutgoingRegion.exists_eq_outCollar_zero hw
      refine Manifold.Orientation.PreservesAt.of_isPreconnected
        (U := (fun t : ℝ => W.outCollar (Manifold.halfLineMk t, y)) '' Ici 0)
        (isPreconnected_Ici.image _ (W.continuous_outCollar.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const)).continuousOn)
        (fun v _ => (hsmooth v).of_le (by simp)) (fun v _ => hbij v)
        (x₀ := W.outCollar (Manifold.halfLineMk 1, y)) ⟨1, mem_Ici.2 zero_le_one, rfl⟩ ?_
        ⟨0, mem_Ici.2 le_rfl, rfl⟩
      refine hint _ ?_
      rintro ⟨p, hp, hpe⟩
      have h2 : Manifold.halfLineCoord p.1 = 1 := by
        rw [W.injective_outCollar hpe, Manifold.halfLineCoord_mk_of_nonneg zero_le_one]
      exact one_ne_zero (h2.symm.trans hp)
    · exact hint w hw
  · have hfr : (j (W.outEnd y)) ∈ frontier (f '' smoothHandlebody g) := outEnd_mem_frontier hW y
    rw [IsSmoothHandlebody.frontier_eq hf hinj] at hfr
    obtain ⟨q, hq, hqy⟩ := hfr
    have e : ψ' (j (W.outEnd y)) = q :=
      hinj (hval _).1 (le_of_eq hq : q ∈ smoothHandlebody g) ((hval _).2.trans hqy.symm)
    exact (congrArg (· ∈ Surface.StandardModel.carrier g) e).mpr hq

end FusionFieldTheory
