/-
Mapping classes which extend over the first handlebody, in the action by mapping cylinders.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Conjugate
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CylinderGluing
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Exterior
import Canon.Lemmas.FurtherNotions.MappingCylinder.FirstHandlebody
import Canon.Lemmas.FurtherNotions.MappingCylinder.FlatTheory
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkConjugation

/-!
# Mapping classes which extend over the first handlebody

If a diffeomorphism of the splitting surface extends over the first handlebody, then gluing its
mapping cylinder to the handlebody gives the handlebody again, and each link moves to its image.

## Main results

* `FurtherNotions.MappingCylinder.exists_forall_apply_eq`: the action of such a mapping class.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Function Set Skein WRT FurtherNotions.QuantumAction
open FurtherNotions.IsBHMVRepresentation
  FurtherTheory.TwistEigenvalue

noncomputable section

namespace FurtherNotions.MappingCylinder

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}

/-- **A mapping class which extends over the first handlebody moves its links.**  This holds in the
action of every theory. -/
theorem exists_forall_apply_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {w : FramedLink (𝓡 3) s.lower → W} {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)]
    {v : ∀ {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S),
      FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → V S}
    {ρ : Surface.Mod oF (∅ : Set F) →* (W ≃ₗ[ℂ] W) ⧸ Subgroup.center (W ≃ₗ[ℂ] W)}
    (h : IsSplittingRepresentation s w v ρ) {f : Surface.diffeoGroup oF (∅ : Set F)}
    {Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : ∀ x ∉ s.upper, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x ∧
      s.orientation.PreservesAt s.orientation Φ x)
    (hb : BijOn Φ (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ (s.upper)ᶜ)
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ x t, -ε < t → t ≤ 0 →
      Φ (s.bicollar (x, t)) = s.bicollar ((f : F ≃ₜ F) x, t)) :
    ∃ T : W ≃ₗ[ℂ] W, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
      ∀ L L' : FramedLink (𝓡 3) s.lower,
        Subtype.val '' (L' : Set s.lower) = Φ '' (Subtype.val '' (L : Set s.lower)) →
          T (w L) = w L' := by
  obtain ⟨S, e, H, j, hj, hlag, ε, hε, hc⟩ := exists_isFirstHandlebody s
  obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq hj.1 f
  obtain ⟨Θ, hΘ, h⟩ := h S e ⟨H, 0⟩ j hj
  obtain ⟨T, hT, hop⟩ := h f f' hf' hff'
  have ⟨he, hjs, hji, hjo, hjr, hjb⟩ := hj
  have hmem : ∀ w, j w ∉ s.upper := fun w hw => (hjr.le (mem_range_self w)) hw
  -- the extension, as a diffeomorphism of the closed handlebody
  obtain ⟨φ, hφ, hjφ, hφc⟩ : ∃ φ : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H.carrier,
      H.orientation.Preserves H.orientation φ ∧ (∀ w, j (φ w) = Φ (j w)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
        φ (H.outCollar q) = H.outCollar (q.1, f' q.2) := by
    refine exists_diffeomorph_comp_eq (I := 𝓡 3) hjs.continuous hji (fun w hw => ⟨?_, hjo w⟩)
      (fun w _ => hΦ _ (hmem w)) (hjr ▸ hb) ?_
    · exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        ((ColouredCylinder.isInteriorPoint_iff_notMem_outCollar H w).2 hw)
        (Filter.Eventually.of_forall fun y => hjs.contMDiffAt) (hjo w).bijective_mfderiv
    · obtain ⟨δ, hδ, hf⟩ := hf
      refine ⟨min ε δ, lt_min hε hδ, fun q hq => ?_⟩
      have hq0 : 0 ≤ q.1.1 0 := q.1.2
      rw [hc q (hq.trans_le (min_le_left _ _)), hf _ _ (neg_lt_neg (hq.trans_le (min_le_right _ _)))
        (neg_nonpos.2 hq0), hc (q.1, f' q.2) (hq.trans_le (min_le_left _ _))]
      have h := hff' (e.symm q.2)
      rw [e.apply_symm_apply] at h
      rw [h, e.symm_apply_apply]
  -- it keeps the Lagrangian subspace of the classes which extend over the handlebody
  have hr : S.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 H.outEnd) :=
    hlag.symm.trans (FlatTheory.pushLagrangian_of_isEmpty H _)
  have hφe : H.outEnd.comp ⟨f', f'.continuous⟩ =
      (φ.toHomeomorph : C(H.carrier, H.carrier)).comp H.outEnd := by
    obtain ⟨ε, hε, h⟩ := hφc
    exact ContinuousMap.ext fun x => (h (Manifold.halfLineMk 0, x)
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)).symm
  have hS : S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f', f'.continuous⟩) =
      S.lagrangian := by
    have hs : Surjective (singularCohomologyB.map ℝ ℝ 1
        (φ.toHomeomorph : C(H.carrier, H.carrier))) := fun x =>
      ⟨FlatTheory.pullback φ.toHomeomorph.symm x, by
        show FlatTheory.pullback φ.toHomeomorph (FlatTheory.pullback φ.toHomeomorph.symm x) = x
        rw [← FlatTheory.pullback_trans, φ.toHomeomorph.self_trans_symm, FlatTheory.pullback_refl]⟩
    rw [hr, ← LinearMap.range_comp, ← singularCohomologyB.map_comp, hφe,
      singularCohomologyB.map_comp, LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 hs)]
  refine ⟨T, hT, fun L L' hL => Θ.injective ?_⟩
  obtain ⟨ι, hjι, hι⟩ := exists_isInside s hjs hji hjo hjr hjb
  have hK : ∀ L : FramedLink (𝓡 3) s.lower, ((L.map ι : FramedLink (𝓡∂ (2 + 1)) H.carrier) :
      Set H.carrier) = ι '' L := fun L =>
    FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves L
  have hjK : ∀ L : FramedLink (𝓡 3) s.lower, j '' ((L.map ι : FramedLink (𝓡∂ (2 + 1)) H.carrier) :
      Set H.carrier) = Subtype.val '' (L : Set s.lower) := fun L => by
    rw [hK, image_image]
    exact image_congr fun y _ => hjι y
  obtain ⟨-, δ, hδ, hoff⟩ := (PointStateSpace.isTangle_empty_outCollar_iff
    (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S) _).2 ⟨L.map ι, rfl⟩
  obtain ⟨i₁, i₂, hg, hi⟩ := FurtherTheory.TwistEigenvalue.exists_isGluing_mappingCylinder
    (E := ExtendedSurface.empty) hf' hS φ hφ hφc
    (L := ((L.map ι : FramedLink (𝓡∂ (2 + 1)) H.carrier) : Set H.carrier))
    ⟨δ, hδ, fun q hq hq' => by
      have h := (hoff q hq).1 hq'
      rwa [BandedPoints.cableSet_empty] at h⟩ 0 0
  have hU := hop ⟨H, 0⟩ ⟨H, 0⟩ (L.map ι) (L'.map ι) i₁ i₂ hg (hji.image_injective ?_)
  · rw [← hΘ L _ (hjK L), ← hΘ L' _ (hjK L')] at hU
    rwa [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hU
  · rw [hi, hjK, hL, ← hjK, image_image, image_image]
    exact image_congr fun y _ => (hjφ y).symm

end FurtherNotions.MappingCylinder
