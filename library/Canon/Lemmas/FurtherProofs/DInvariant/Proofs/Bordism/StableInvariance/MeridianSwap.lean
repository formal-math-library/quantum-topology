import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Radial
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.SurgeryModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CircleSphere

/-!
# The exchange of meridians

## Main results

* `FurtherProofs.DInvariant.Manifold.preservesAt_meridianSwap`: the map `(a, θ) ↦ (a / |a|, |a|
  θ)` preserves orientation.
* `FurtherProofs.DInvariant.Manifold.Orientation.preserves_of_connected`: on a connected manifold
  a local diffeomorphism preserving orientation at one point preserves it everywhere. -/

open Set Function Metric Module

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

/-- A local diffeomorphism of a connected manifold preserves orientation as soon as it does so at
one point. -/
theorem Orientation.preserves_of_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] [PreconnectedSpace M] {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} (hf : IsLocalDiffeomorph I I' ∞ f) {x₀ : M}
    (h₀ : o.PreservesAt o' f x₀) : o.Preserves o' f := by
  set S := {x | o.PreservesAt o' f x} with hS
  have hbij : ∀ x, Bijective (mfderiv I I' f x) := fun x =>
    ((hf x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hc : ∀ x, ContMDiffAt I I' 1 f x := fun x => (hf x).contMDiffAt.of_le (by simp)
  have hSc : IsClopen S := ⟨isClosed_of_closure_subset fun x hx =>
      Orientation.preservesAt_of_mem_closure (hc x) (hbij x) hx,
    isOpen_iff_mem_nhds.2 fun x hx => hx.eventually (hc x)⟩
  exact fun x => Set.eq_univ_iff_forall.1 (hSc.eq_univ ⟨x₀, h₀⟩) x

/-- The map `(a, θ) ↦ (a / |a|, |a| θ)` preserves the product orientations off `a = 0`. -/
theorem preservesAt_meridianSwap {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : p.1 ≠ 0) :
    ((Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
      ((sphereOrientation 2).prod (Orientation.euclidean 2))
      (fun p : EuclideanSpace ℝ (Fin 3) × Circle =>
        (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • CircleSurgery.circleVector p.2)) p := by
  set F : EuclideanSpace ℝ (Fin 3) × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) := fun p =>
    (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • CircleSurgery.circleVector p.2)
  let x : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Circle :=
    ((‖p.1‖ - 1, Schoenflies.sphereRetraction 2 p.1), p.2)
  have hxs : -1 < x.1.1 := by
    show -1 < ‖p.1‖ - 1
    linarith [norm_pos_iff.2 hp]
  have hxp : Prod.map radial id x = p :=
    Prod.ext (radial_sub_one_retraction hp) rfl
  have hq : ((lineOrientation.prod (sphereOrientation 2)).prod
      Surface.circleOrientation).PreservesAt
        ((Orientation.euclidean 3).prod Surface.circleOrientation) (Prod.map radial id) x :=
    Orientation.PreservesAt.prodMap (preservesAt_radial two_pos hxs)
      (Orientation.preservesAt_id _ _) (contMDiff_radial.mdifferentiableAt (by simp))
      mdifferentiableAt_id
  have hFd : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) F
      p := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    exact ((contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).prodMk
      ((((contDiffAt_norm ℝ hp).contMDiffAt).comp p contMDiffAt_fst).smul
        (CircleSurgery.contMDiff_circleVector.contMDiffAt.comp p contMDiffAt_snd))
  let g : ℝ × Circle → EuclideanSpace ℝ (Fin 2) :=
    fun q => radial (q.1, circlePoint q.2)
  have hg : (lineOrientation.prod Surface.circleOrientation).PreservesAt
      (Orientation.euclidean 2) g (x.1.1, x.2) :=
    Orientation.PreservesAt.comp (g := radial) (f := Prod.map id circlePoint)
      (preservesAt_radial one_pos (p := (x.1.1, circlePoint x.2)) hxs)
      (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _)
        (Surface.preserves_circlePoint _) mdifferentiableAt_id
        (Surface.contMDiff_circlePoint.mdifferentiableAt one_ne_zero))
      (contMDiff_radial.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap (Surface.contMDiff_circlePoint.mdifferentiableAt one_ne_zero))
  have hgd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g
      (x.1.1, x.2) :=
    (contMDiff_radial.mdifferentiableAt (by simp)).comp (x.1.1, x.2)
      (mdifferentiableAt_id.prodMap (Surface.contMDiff_circlePoint.mdifferentiableAt one_ne_zero))
  let r : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map id g ∘ Equiv.prodAssoc _ _ _ ∘ Prod.map Prod.swap id
  have hswap := Orientation.preserves_prod_swap_of_even lineOrientation (sphereOrientation 2)
    (by rw [finrank_euclideanSpace_fin, finrank_self]; decide)
  have hswapd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) Prod.swap x.1 :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hassd : ∀ z, MDifferentiableAt (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod (𝓡 1))
      ((𝓡 2).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      (Equiv.prodAssoc (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ Circle) z := fun z =>
    (mdifferentiableAt_fst.comp z mdifferentiableAt_fst).prodMk
      ((mdifferentiableAt_snd.comp z mdifferentiableAt_fst).prodMk mdifferentiableAt_snd)
  have hr : ((lineOrientation.prod (sphereOrientation 2)).prod
      Surface.circleOrientation).PreservesAt
        ((sphereOrientation 2).prod (Orientation.euclidean 2)) r x := by
    refine Orientation.PreservesAt.comp
      (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) hg mdifferentiableAt_id hgd)
      (Orientation.PreservesAt.comp (Orientation.preserves_prodAssoc _ _ _ _)
        (Orientation.PreservesAt.prodMap (hswap x.1) (Orientation.preservesAt_id _ _) hswapd
          mdifferentiableAt_id) (hassd _) (hswapd.prodMap mdifferentiableAt_id))
      (mdifferentiableAt_id.prodMap hgd) ?_
    exact (hassd _).comp x (hswapd.prodMap mdifferentiableAt_id)
  have hcirc : ∀ θ : Circle, (circlePoint θ : EuclideanSpace ℝ (Fin 2)) =
      CircleSurgery.circleVector θ := fun θ => by
    ext i
    fin_cases i <;>
      simp [circlePoint, CircleSurgery.circleVector, Complex.orthonormalBasisOneI_repr_apply]
  rw [← hxp]
  refine Orientation.PreservesAt.of_comp_right hq (hr.congr_of_eventuallyEq ?_)
    (by rw [hxp]; exact hFd) (contMDiff_radial.mdifferentiableAt (by simp) |>.prodMap
      mdifferentiableAt_id)
  filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).mem_nhds hxs]
    with y (hy : -1 < y.1.1)
  have hne : radial y.1 ≠ 0 := fun e => by
    have := norm_radial hy
    rw [e, norm_zero] at this
    linarith
  refine Prod.ext ?_ ?_
  · show y.1.2 = Schoenflies.sphereRetraction 2 (radial y.1)
    refine Subtype.ext ?_
    rw [Schoenflies.coe_sphereRetraction hne, norm_radial hy, radial, smul_smul,
      inv_mul_cancel₀ (by linarith), one_smul]
  · show g (y.1.1, y.2) = ‖radial y.1‖ • CircleSurgery.circleVector y.2
    rw [norm_radial hy]
    show (1 + y.1.1) • (circlePoint y.2 : EuclideanSpace ℝ (Fin 2)) = _
    rw [hcirc]

end FurtherProofs.DInvariant.Manifold
