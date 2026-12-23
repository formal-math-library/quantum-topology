/-
A collar of the boundary of the region between two strands.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandSurface
import Canon.Lemmas.Surface.DiscType

/-!
# The tube of the boundary of the region between two strands

## Main definitions

* `FurtherProofs.PropertyP.IsStrandTube c ρ T`: the map `T` carries the product of a surface and
  an interval to the tube, where the parameter is `strandHeight`.

## Main results

* `FurtherProofs.PropertyP.exists_isStrandTube`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The map `T` gives coordinates of a tube about the boundary of the region. -/
structure IsStrandTube {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (c ρ : ℝ) (T : S × ℝ → ℝ × ℂ) : Prop where
  pos : 0 < ρ
  contMDiff : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ T
  injOn : InjOn T (univ ×ˢ Ioo (-ρ) ρ)
  isLocalDiffeomorphAt (s : S) {u : ℝ} : u ∈ Ioo (-ρ) ρ →
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ T (s, u)
  height_eq (s : S) {u : ℝ} : u ∈ Ioo (-ρ) ρ → strandHeight c (T (s, u)) = u
  exists_eq {p : ℝ × ℂ} : |strandHeight c p| < ρ → ∃ s, T (s, strandHeight c p) = p

/-- **The boundary has a tube**, and it contains a circle around the upper strand. -/
theorem exists_isStrandTube {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : Manifold.Orientation (𝓡 2) S) (T : S × ℝ → ℝ × ℂ) (ρ : ℝ) (γ : C(Circle, S)),
      Surface.IsOfType S 2 0 0 ∧ IsStrandTube c ρ T ∧
        ∀ z : Circle, T (γ z, 0) = (0, Complex.I + √c * z) := by
  let f : Fin 1 → ℝ × ℂ → ℝ := fun _ => strandHeight c
  have hf : ∀ l, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ (f l) := fun _ =>
    (contDiff_strandHeight c).contMDiff
  have H : IsRegularZeroSet 𝓘(ℝ, ℝ × ℂ) 2 f := by
    refine ⟨hf, fun _ _ => BoundarylessManifold.isInteriorPoint, by
      simp [Module.finrank_prod, Complex.finrank_real_complex], fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := LinearMap.surjective (f := (fderiv ℝ (strandHeight c) x).toLinearMap)
      (fun e => fderiv_strandHeight_ne_zero hc hc' (hx 0)
        (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (w 0)
    refine ⟨v, fun l => ?_⟩
    obtain rfl := Subsingleton.elim l 0
    rw [mfderiv_eq_fderiv]
    exact hv
  let _ := H.chartedSpace
  have := H.isManifold
  have hK : IsCompact {x | ∀ l, |f l x| ≤ 1} := by
    refine (isCompact_le_strandHeight hc hc').of_isClosed_subset ?_ fun x hx => (abs_le.1 (hx 0)).1
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le (hf l).continuous.abs continuous_const
  obtain ⟨ρ, T, hρ, hρ1, hT, hT0, hTl, hTi, hTr, hTf⟩ := H.exists_tube one_pos hK
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have hS : CompactSpace (zeroSet f) :=
    isCompact_iff_compactSpace.1 (hK.of_isClosed_subset H.isClosed fun x hx l => by
      rw [hx l, abs_zero]
      exact zero_le_one)
  have h1 : zeroSet f = {p | strandHeight c p = 0} :=
    Set.ext fun x => ⟨fun h => h 0, fun h _ => h⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (zeroSet f)
  obtain ⟨o, -⟩ := Manifold.Orientation.exists_preservesAt_cube_prod
    (.ofModel 𝓘(ℝ, ℝ × ℂ) (Module.finBasis ℝ (ℝ × ℂ)).orientation)
    (.ofModel 𝓘(ℝ, Fin 1 → ℝ) (Module.finBasis ℝ (Fin 1 → ℝ)).orientation) hρ hTl
  let Ψ : (zeroSet f × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)⟯
      ((Fin 1 → ℝ) × zeroSet f) := (Diffeomorph.prodComm _ _ _ _ _).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toDiffeomorph.prodCongr
      (Diffeomorph.refl _ _ _))
  have hΨ : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, ∀ l, |(Ψ (s, t)).1 l| < ρ := fun s t ht _ => abs_lt.2 ht
  have h2 : ∀ z : Circle, (0, Complex.I + √c * z) ∈ zeroSet f := fun z l => by
    have h3 : ‖Complex.I + √c * z - Complex.I‖ ^ 2 = c := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
    show strandProfile c (Complex.I + √c * z) - 0 ^ 2 = 0
    rw [strandProfile, h3, sub_self]
    ring
  refine ⟨zeroSet f, inferInstance, inferInstance, inferInstance, inferInstance, hS, o,
    fun p => T (Ψ p), ρ, ⟨fun z => ⟨_, h2 z⟩, by fun_prop⟩,
    (isOfType_strandSurface hc hc').of_homeomorph (Homeomorph.setCongr h1.symm), ?_, fun z => hT0 _⟩
  refine ⟨hρ, hT.comp Ψ.contMDiff, ?_, fun s t ht => (Ψ.isLocalDiffeomorph (s, t)).comp _ _
    (hTl _ (hΨ s t ht)), fun s t ht => hTf _ (hΨ s t ht) 0, fun {p} hp => ?_⟩
  · rintro ⟨s, t⟩ ⟨-, ht⟩ ⟨s', t'⟩ ⟨-, ht'⟩ h
    exact Ψ.injective (hTi (hΨ s t ht) (hΨ s' t' ht') h)
  · obtain ⟨⟨u, s⟩, hq, hqx⟩ := hTr.ge (show p ∈ {x | ∀ l, |f l x| < ρ} from fun _ => hp)
    have h3 : Ψ (s, strandHeight c p) = (u, s) := Prod.ext (funext fun l => by
      have h4 := hTf _ hq l
      rw [hqx] at h4
      exact h4) rfl
    exact ⟨s, by rw [h3, hqx]⟩

end FurtherProofs.PropertyP
