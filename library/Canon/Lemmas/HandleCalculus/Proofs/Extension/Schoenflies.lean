/-
Collared spheres in a manifold which is space and one more point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Manifold.SphereCone
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Sphere

/-!
# Spheres in the three-sphere

In a 3-manifold in which the complement of a point is a copy of space every collared sphere off
the point is, by Alexander's theorem, the image of the round sphere of that copy under an isotopy
which keeps the point.

## Main results

* `HandleCalculus.IsSphereChart.exists_isIsotopicToIdIn_round`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SigmaCompactSpace F] [ChartedSpace E3 F]
  [IsManifold (𝓡 3) ∞ F]

/-- A collared sphere off a point whose complement is a copy of space is the image of the round
sphere of the copy under an isotopy which keeps the point. -/
theorem IsSphereChart.exists_isIsotopicToIdIn_round {c : S2 × ℝ → F} (hc : IsSphereChart c)
    {p : F} {ι : E3 → F} (hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (hinj : Injective ι)
    (hrange : range ι = {p}ᶜ) (hp : p ∉ core c) :
    ∃ h : F → F, Canon.IsIsotopicToIdIn (𝓡 3) {p}ᶜ h ∧ h '' (ι '' sphere 0 1) = core c := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty E3 := ⟨0⟩
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let G : E3 → S2 × ℝ := fun x => (Manifold.SphereCone.radial v₀ x, ‖x‖ - 1)
  let Gi : S2 × ℝ → E3 := fun q => (1 + q.2) • (q.1 : E3)
  have hGi : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Gi :=
    (contMDiff_const.add contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)
  have hG : ∀ x : E3, x ≠ 0 → ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G x := fun x hx =>
    ((Manifold.SphereCone.contMDiffOn_radial v₀).contMDiffAt (isOpen_ne.mem_nhds hx)).prodMk
      ((contDiffAt_norm ℝ hx).sub contDiffAt_const).contMDiffAt
  have hGG : ∀ x : E3, x ≠ 0 → Gi (G x) = x := fun x hx => by
    show (1 + (‖x‖ - 1)) • (Manifold.SphereCone.radial v₀ x : E3) = x
    rw [add_sub_cancel, Manifold.SphereCone.norm_smul_radial v₀ hx]
  set ιi := invFunOn ι univ
  have hιi : ∀ y, y ≠ p → ι (ιi y) = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ιi y := fun y hy => by
    obtain ⟨x, rfl⟩ : y ∈ range ι := hrange ▸ hy
    exact ⟨invFunOn_eq ⟨x, mem_univ x, rfl⟩,
      isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ x) (hι x)⟩
  have hne : ∀ x ∈ sphere (0 : E3) 1, x ≠ 0 := fun x hx h => by simp [h] at hx
  have hG0 : ∀ (x : E3) (hx : x ∈ sphere (0 : E3) 1), G x = (⟨x, hx⟩, 0) := fun x hx =>
    Prod.ext (Manifold.SphereCone.radial_coe v₀ ⟨x, hx⟩)
      (sub_eq_zero.2 (mem_sphere_zero_iff_norm.1 hx))
  have hoff : ∀ x ∈ sphere (0 : E3) 1, c (G x) ≠ p := fun x hx h =>
    hp (h ▸ hG0 x hx ▸ mem_core c ⟨x, hx⟩)
  let f : E3 → E3 := fun x => ιi (c (G x))
  have hfs : ∀ x ∈ sphere (0 : E3) 1, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x := fun x hx =>
    (hιi _ (hoff x hx)).2.contMDiffAt.comp x
      ((hc.isLocalDiffeomorph _).contMDiffAt.comp x (hG x (hne x hx)))
  have hfim : ∀ x ∈ sphere (0 : E3) 1, Injective (fderiv ℝ f x) := fun x hx => by
    have hGd := (hG x (hne x hx)).mdifferentiableAt (n := ∞) (by simp)
    have h1 : Injective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G x) := by
      have he : (Gi ∘ G) =ᶠ[𝓝 x] id :=
        eventually_of_mem (isOpen_ne.mem_nhds (hne x hx)) fun y hy => hGG y hy
      have h2 := he.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
      rw [mfderiv_comp x (hGi.mdifferentiableAt (by simp)) hGd, mfderiv_id] at h2
      intro u w huw
      have h3 : ∀ z, (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Gi (G x))
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G x z) = z := fun z => DFunLike.congr_fun h2 z
      exact (h3 u).symm.trans ((congrArg _ huw).trans (h3 w))
    have hcd := hc.isLocalDiffeomorph (G x)
    have hid := (hιi _ (hoff x hx)).2
    have h4 : mfderiv (𝓡 3) (𝓡 3) f x = (mfderiv (𝓡 3) (𝓡 3) ιi (c (G x))).comp
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c (G x)).comp
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G x)) := by
      rw [show f = ιi ∘ c ∘ G from rfl, mfderiv_comp x (hid.mdifferentiableAt (by simp))
        ((hcd.mdifferentiableAt (by simp)).comp x hGd),
        mfderiv_comp x (hcd.mdifferentiableAt (by simp)) hGd]
      rfl
    have h5 : Injective (mfderiv (𝓡 3) (𝓡 3) f x) := h4 ▸
      (hid.mfderivToContinuousLinearEquiv (by simp)).injective.comp
        ((hcd.mfderivToContinuousLinearEquiv (by simp)).injective.comp h1)
    rw [mfderiv_eq_fderiv] at h5
    exact h5
  have hfι : ∀ x ∈ sphere (0 : E3) 1, ι (f x) = c (G x) := fun x hx => (hιi _ (hoff x hx)).1
  obtain ⟨Ψ, hΨ⟩ := Canon.Alexander.exists_isotopy_image_sphere
    (fun x hx => contMDiffAt_iff_contDiffAt.1 (hfs x hx))
    (fun x hx y hy hxy => by
      have h := hc.injective ((hfι x hx).symm.trans ((congrArg ι hxy).trans (hfι y hy)))
      rw [hG0 x hx, hG0 y hy] at h
      exact congrArg Subtype.val (Prod.mk.inj h).1)
    (fun x hx v _ hv => hfim x hx (hv.trans (map_zero _).symm))
  have hΨt : ∀ t, ∀ x : E3, Injective (fderiv ℝ (Ψ.toFun t) x) := fun t x u w huw => by
    have h1 : ContDiff ℝ ∞ (Ψ.toFun t) := Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
    have h2 : ContDiff ℝ ∞ (Ψ.invFun t) := Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have h3 := fderiv_comp x ((h2.differentiable (by simp)) (Ψ.toFun t x))
      ((h1.differentiable (by simp)) x)
    rw [show Ψ.invFun t ∘ Ψ.toFun t = id from funext (Ψ.left_inv t), fderiv_id] at h3
    calc u = fderiv ℝ (Ψ.invFun t) (Ψ.toFun t x) (fderiv ℝ (Ψ.toFun t) x u) :=
          DFunLike.congr_fun h3 u
      _ = w := by rw [huw]; exact (DFunLike.congr_fun h3 w).symm
  obtain ⟨h, hh, hhe⟩ := Isotopy.exists_isIsotopicToIdIn_of_family
    (F := fun q : ℝ × E3 => ι (Ψ.toFun q.1 q.2)) (N := univ) isOpen_univ
    (hι.contMDiff.comp (Ψ.smooth.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))).contMDiffOn
    (isCompact_closedBall (0 : E3) 1) (subset_univ _)
    (fun t _ x _ y _ hxy => (Function.LeftInverse.injective (Ψ.left_inv t)) (hinj hxy))
    (fun t _ x _ => by
      have h1 : ContDiff ℝ ∞ (Ψ.toFun t) := Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
      rw [show (fun y => ι (Ψ.toFun t y)) = ι ∘ Ψ.toFun t from rfl,
        mfderiv_comp x ((hι _).mdifferentiableAt (by simp))
          (h1.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact ((hι _).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hΨt t x))
    isOpen_compl_singleton fun t _ x _ => hrange ▸ mem_range_self _
  refine ⟨h, hh, ?_⟩
  have h0 : h '' (ι '' sphere 0 1) = ι '' (f '' sphere 0 1) := by
    rw [← hΨ, image_image, image_image]
    refine image_congr fun x hx => ?_
    have := hhe x (sphere_subset_closedBall hx)
    simpa only [Ψ.map_zero] using this
  rw [h0, image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    beta_reduce
    rw [hfι x hx, hG0 x hx]
    exact mem_core c _
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, v.2, by beta_reduce; rw [hfι _ v.2, hG0 _ v.2]⟩

end HandleCalculus
