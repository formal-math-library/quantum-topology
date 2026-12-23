/-
Bundles with split circles over the product of a circle and a sphere.
-/
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Over
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Split
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Pillow
import Canon.Lemmas.FurtherProofs.SplitCircles.Discs
import Canon.Lemmas.FurtherProofs.SplitCircles.PoleMap

/-!
# The product of a circle and a sphere with split circles

## Main results

* `FurtherProofs.Orbifold.IsSplitMap.comp_diffeomorph`: split coordinates on diffeomorphic
  manifolds.
* `FurtherProofs.SplitCircles.exists_isSplit_poleMap`: **the bundle** of the functions `poleMap g`
  has split coordinates.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Function

noncomputable section

namespace FurtherProofs

open Orbifold Orbifold.OrbifoldSpace SkeinTriangle

namespace Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ψ : M → ℂ × ℂ}

/-- Split coordinates and diffeomorphisms. -/
theorem IsSplitMap.comp_diffeomorph [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {D : Set (ℝ × ℝ)}
    {q : ℝ × ℝ × ℝ → M} (h : IsSplitMap o ψ D q) (a : N ≃ₘ^∞⟮I', I⟯ M) (ha : o.Preserves o' a.symm)
    (hE : Module.finrank ℝ E = Module.finrank ℝ E') :
    IsSplitMap o' (ψ ∘ a) D (a.symm ∘ q) where
  contMDiff := a.symm.contMDiff.comp h.contMDiff
  frameSign_eq hn p := by
    have h1 := Manifold.frameSign_mfderiv_of_preservesAt (ha (q p)) hE.symm
      fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p (![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        (Fin.cast (hE.trans hn) i))
    refine Eq.trans ?_ (h1.trans (h.frameSign_eq (hE.trans hn) p))
    rw [mfderiv_comp p (a.symm.mdifferentiable (by simp) _)
      (h.contMDiff.mdifferentiable (by simp) p)]
    rfl
  eq_iff := a.symm.injective.eq_iff.trans h.eq_iff
  exists_eq {x} h1 h2 := by
    obtain ⟨p, hp⟩ := h.exists_eq h1 h2
    exact ⟨p, (congrArg a.symm hp).trans (a.symm_apply_apply x)⟩
  exists_fst_eq := by
    simpa only [comp_apply, a.apply_symm_apply] using h.exists_fst_eq
  exists_snd_eq p := by
    simpa only [comp_apply, a.apply_symm_apply] using h.exists_snd_eq p

end Orbifold

namespace SplitCircles

instance : ConnectedSpace CircleSphere := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 h
  exact inferInstanceAs (ConnectedSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- **Bundles with split circles** over the product of a circle and a sphere. -/
theorem exists_isSplit_poleMap {K : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ} (hg : IsRowBump K r R g)
    (hR : R < 1) (o : Manifold.Orientation (𝓡 3) CircleSphere) :
    ∃ (_ : OrbifoldSpace (𝓡 3) CircleSphere) (_ : CompactSpace (Cover (𝓡 3) CircleSphere))
      (_ : IsInvolutive (𝓡 3) CircleSphere)
      (T : MetricFrame (𝓡 3) CircleSphere 3) (F : QuaternionBundle T)
      (U : CircleSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (q : ℝ × ℝ × ℝ → RegularPart (𝓡 3) CircleSphere)
      (V : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.IsHopfOver o (poleMap g ∘ Remodel.diffeomorph productChange _) U ∧
        F.IsSplit (discs K r) q V := by
  let a := Remodel.diffeomorph productChange (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hψ := (isHopfMap_poleMap hg hR).comp a.isLocalDiffeomorph
  obtain ⟨_, h, -, hc, T, F, U, hT, hF, hF'⟩ := hψ.exists_isFlatBy o (n := 3) (by simp) (by simp)
  let o' := o.comap a.symm (a.symm.contMDiff.of_le (by simp)) fun x =>
    ((a.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨q, hq⟩ := exists_isSplitMap_poleMap hg hR o'
  obtain ⟨q', V, hV, -⟩ := (hq.comp_diffeomorph a
    (Manifold.Orientation.preserves_comap _ _ _ _) (by simp)).exists_isSplit hψ h
      (isOpen_discs _ _) hT hF hF'
  obtain ⟨_, _⟩ := hc inferInstance
  exact ⟨_, ‹_›, ‹_›, T, F, U, q', V, ⟨hF, hψ, h, hT⟩, hV⟩

end SplitCircles

end FurtherProofs
