/-
Charts of a symmetric product off the tuples with a repeated point.
-/
import Canon.FloerAnalysis.Naturality.Deformation
import Canon.Lemmas.FurtherTheory.SymmetricProduct.TotallyRealTori
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Tuples of coordinates

Coordinates of the points are coordinates of an unordered tuple of distinct points of a Riemann
surface.  So a diffeomorphism of surfaces gives a map of the symmetric products that is a local
diffeomorphism off the tuples with a repeated point.

## Main results

* `FurtherTheory.FloerNaturality.isLocalDiffeomorphAt_mk_tuple`: the coordinates.
* `FurtherTheory.FloerNaturality.isLocalDiffeomorphAt_map`: maps of symmetric products.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

open SymmetricProductSpace

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] {d : ℕ} {ψ : Fin d → ℂ → R}
  {y : Fin d → ℂ}

/-- A product of smooth maps of the plane is smooth. -/
theorem contMDiffAt_pi_plane (hψ : ∀ k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ k) (y k)) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) ∞
      (fun (y : Fin d → ℂ) k => ψ k (y k)) y := by
  have hk : ∀ k, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : Fin d → ℂ => ψ k (y k)) y :=
    fun k => (hψ k).comp y (contDiff_apply ℝ ℂ k).contMDiff.contMDiffAt
  refine contMDiffAt_iff.2 ⟨continuousAt_pi.2 fun k => (hk k).continuousAt, ?_⟩
  exact contDiffWithinAt_pi.2 fun k => (contMDiffAt_iff.1 (hk k)).2

variable [RiemannSurface R] [Nonempty R]

/-- Smooth functions of the plane give a smooth map into the symmetric product. -/
theorem contMDiffAt_mk_tuple (hψ : ∀ k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ k) (y k)) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun y : Fin d → ℂ => (mk fun k => ψ k (y k) : SymmetricProductSpace R d)) y :=
  (SymmetricProductSpace.contMDiff_mk_real _).comp y (contMDiffAt_pi_plane hψ)

/-- The derivative of this map. -/
theorem mfderiv_mk_tuple (hψ : ∀ k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ k) (y k)) (v : Fin d → ℂ) :
    (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (fun y : Fin d → ℂ => (mk fun k => ψ k (y k) : SymmetricProductSpace R d)) y v) =
      mkDeriv (fun k => ψ k (y k)) fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ k) (y k) (v k) := by
  set L : ∀ k, ℂ →L[ℝ] ℂ := fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ k) (y k)
  have hproj : ∀ k, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y : Fin d → ℂ => y k) y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k).hasMFDerivAt
  have hk : ∀ k, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun y : Fin d → ℂ => ψ k (y k)) y
      ((L k).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)) := fun k =>
    ((hψ k).mdifferentiableAt (by simp)).hasMFDerivAt.comp y (hproj k)
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      (fun (y : Fin d → ℂ) k => ψ k (y k)) y
      (ContinuousLinearMap.pi fun k => (L k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)) :=
    Stab.hasMFDerivAt_pi_iff.2 fun k => hk k
  have h2 := ((SymmetricProductSpace.contMDiff_mk_real (S := R) (d := d) fun k =>
    ψ k (y k)).mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (h2.comp y h1).mfderiv v

/-- **Tuples of coordinates.**  Local diffeomorphisms of the plane with distinct values give a local
diffeomorphism into the symmetric product. -/
theorem isLocalDiffeomorphAt_mk_tuple
    (hψ : ∀ k, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ k) (y k))
    (hinj : Injective fun k => ψ k (y k)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun y : Fin d → ℂ => (mk fun k => ψ k (y k) : SymmetricProductSpace R d)) y := by
  have hs := fun k => (hψ k).contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · have h1 : ∀ k, ∀ᶠ y' : Fin d → ℂ in 𝓝 y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ k) (y' k) :=
      fun k => (continuous_apply k).continuousAt.eventually ?_
    · exact (eventually_all.2 h1).mono fun y' hy' => contMDiffAt_mk_tuple hy'
    · obtain ⟨Φ, hz, hΦ⟩ := hψ k
      filter_upwards [Φ.open_source.mem_nhds hz] with z hz
      exact (show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ k) z from ⟨Φ, hz, hΦ⟩).contMDiffAt
  · have hb : ∀ k, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ k) (y k)) := fun k =>
      ((hψ k).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y : Fin d → ℂ =>
      (mk fun k => ψ k (y k) : SymmetricProductSpace R d)) y : (Fin d → ℂ) → Fin d → ℂ) =
        mkDeriv (fun k => ψ k (y k)) ∘ fun v k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ k) (y k) (v k) from
      funext (mfderiv_mk_tuple hs)]
    exact (bijective_mkDeriv hinj).comp (Bijective.piMap hb)

omit [Nonempty R] in
/-- The inverse of a chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_chartAt_symm (p : R) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p).symm w :=
  Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt ℂ p).symm
    (contMDiffOn_chart_symm (x := p)) (contMDiffOn_chart (x := p)) hw

/-- **Maps of symmetric products** that come from diffeomorphisms of the surfaces are local
diffeomorphisms off the tuples with a repeated point. -/
theorem isLocalDiffeomorphAt_map {R' : Type*} [TopologicalSpace R'] [ChartedSpace ℂ R']
    [RiemannSurface R'] [Nonempty R'] (h : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R')
    {x : SymmetricProductSpace R d} (hx : x ∉ repeatedTuples R d) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (SymmetricProductSpace.map h : SymmetricProductSpace R d → SymmetricProductSpace R' d) x := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  have hp : Injective p := not_not.1 fun hp => hx ⟨p, hp, rfl⟩
  have hc := fun k => isLocalDiffeomorphAt_chartAt_symm (p k) (mem_chart_target ℂ (p k))
  have hpt : (fun k => (chartAt ℂ (p k)).symm (chartAt ℂ (p k) (p k))) = p :=
    funext fun k => (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))
  have h1 := isLocalDiffeomorphAt_mk_tuple hc (by rwa [hpt])
  have h2 := isLocalDiffeomorphAt_mk_tuple (ψ := fun k => h ∘ (chartAt ℂ (p k)).symm)
    (fun k => (hc k).comp (hg := h.isLocalDiffeomorph _)) (h.injective.comp (by rwa [hpt]))
  have h3 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2
    (ψ := SymmetricProductSpace.map h) (Eventually.of_forall fun y => map_mk _ _)
  rwa [hpt] at h3

end FurtherTheory.FloerNaturality
