/-
The complex structure on a Heegaard surface that is a regular level.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain

/-!
# Heegaard surfaces that are regular levels

A Heegaard surface which is a regular level of a smooth function is a closed surface with a collar;
it is diffeomorphic to a Riemann surface, which parametrises it.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSurfaceComplexStructure`.
-/

noncomputable section

open Set Function Topology Module FloerAnalysis
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {h : M → ℝ}

/-- A Heegaard surface which is a regular level has a complex structure. -/
theorem exists_isSurfaceComplexStructure (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hs : Manifold3.IsHeegaardSplitting g {p | h p ≤ 0} {p | 0 ≤ h p}) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (ι : S → M),
      HeegaardFloer.IsSurfaceComplexStructure o g {p | h p ≤ 0} {p | 0 ≤ h p} ι := by
  let F : Fin 1 → M → ℝ := fun _ => h
  have hF : Manifold.IsRegularZeroSet (𝓡 3) 2 F :=
    { contMDiff := fun _ => hh
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      finrank_eq := by simp
      surjective := fun x hx w => by
        let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
          (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x).toLinearMap
        have hD : D ≠ 0 := fun h0 => hreg x (hx 0)
          (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)
        obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero hD (w 0)
        exact ⟨v, fun l => hv.trans (congrArg w (Subsingleton.elim 0 l))⟩ }
  let _ := hF.chartedSpace
  have := hF.isManifold
  have : CompactSpace (Manifold.zeroSet F) :=
    isCompact_iff_compactSpace.1 hF.isClosed.isCompact
  obtain ⟨δ, U, hδ, -, hU, hU0, hUl, -, -, -⟩ := hF.exists_tube one_pos
    (IsClosed.isCompact (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le hh.continuous.abs continuous_const))
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have hinj : ∀ y : Manifold.zeroSet F,
      Injective (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Manifold.zeroSet F → M) y) := by
    intro y
    have hl := hUl ((0 : Fin 1 → ℝ), y) fun l => by simpa using hδ
    have hcomp := HasMFDerivAt.comp (g := U) (f := fun z => ((0 : Fin 1 → ℝ), z)) y
      ((hU _).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
      ((hasMFDerivAt_const (0 : Fin 1 → ℝ) y).prodMk (hasMFDerivAt_id y))
    rw [show U ∘ (fun z => ((0 : Fin 1 → ℝ), z)) = Subtype.val from funext hU0] at hcomp
    rw [hcomp.mfderiv]
    refine Injective.comp (g := mfderiv (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (𝓡 3) U (0, y)) ?_
      fun a b e => congrArg Prod.snd e
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hl (by simp)]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective
  have hzero : Manifold.zeroSet F = {p | h p ≤ 0} ∩ {p | 0 ≤ h p} := by
    ext x
    exact ⟨fun hx => ⟨(hx 0).le, (hx 0).ge⟩, fun hx _ => le_antisymm hx.1 hx.2⟩
  have hrange : range (Subtype.val : Manifold.zeroSet F → M) = h ⁻¹' {0} := by
    rw [Subtype.range_coe]
    ext x
    exact ⟨fun hx => hx 0, fun hx _ => hx⟩
  obtain ⟨η, hη, C, hC, hCi, hC0, hCh⟩ := Canon.exists_levelCollar hh hF.contMDiff_val
    Subtype.val_injective hinj hrange fun y => hreg _ (hrange.le (mem_range_self y))
  have hX : Surface.IsOfType (Manifold.zeroSet F) g 0 0 :=
    hs.isOfType_inter.of_homeomorph (Homeomorph.setCongr hzero).symm
  have := hX.connectedSpace
  have : LocallyConnectedSpace (Manifold.zeroSet F) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨R, -⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o
    (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 1 → ℝ)
      (Module.finBasis ℝ (Fin 1 → ℝ)).orientation) hδ hUl
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar R o hC
  obtain ⟨S, i₁, i₂, i₃, -, i₅, -, -, oS, Φ, hoS, -, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure hX oX finite_empty
  have hC' : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ (C ∘ Prod.map Φ id) :=
    (Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2 hC
  have hP : (oS.prod Diag.lineOrientation).Preserves (oX.prod Diag.lineOrientation)
      (Prod.map Φ id) :=
    fun p => (hΦ p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
      (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
  refine ⟨S, i₁, i₂, i₃, i₅, _, Diag.isSurfaceComplexStructure_of_collar o hoS
    (oR := Diag.lineOrientation) (fun _ => rfl) hC'
    (hCi.comp (Φ.injective.prodMap injective_id))
    (fun p => Manifold.Orientation.PreservesAt.comp (hoX _) (hP p)
      (hC.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) p))
    hs (fun p t => ?_) (fun p t => ?_) fun x hx => ?_⟩
  · exact (by rw [hCh] : h (C (Φ p, t)) ≤ 0 ↔ _).trans (Canon.collarHeight_nonpos_iff hη)
  · exact (by rw [hCh] : 0 ≤ h (C (Φ p, t)) ↔ _).trans (Canon.collarHeight_nonneg_iff hη)
  · exact ⟨Φ.symm ⟨x, hzero.ge hx⟩, by simp [hC0]⟩

end FurtherProofs.KuperbergFramed

end
