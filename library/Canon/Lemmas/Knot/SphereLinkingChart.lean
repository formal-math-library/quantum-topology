/-
A stereographic chart of the 3-sphere in general position, for computing linking numbers.
-/
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Analysis.SphereGeneralPosition

/-!
# Linking numbers of the 3-sphere in a stereographic chart

Countably many continuously differentiable maps of the plane into `ℝ⁴` miss a point `p` of the
unit sphere.  The stereographic projection from `p` is a continuous injective map `φ` from the
sphere minus `p` to `ℝ³`, it carries every link of the sphere that misses `p` to a link of `ℝ³`,
and the linking numbers of the link of the sphere are those of its image
(`Knot.Link.exists_stereographic_chart`).  This reduces statements about linking numbers of
curves, bands and discs in the 3-sphere to statements in `ℝ³`.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot

namespace Link

/-- **A stereographic chart in general position.** Let `G i` be countably many continuously
differentiable maps of the plane into `ℝ⁴`.  Then there are a point `p` of the unit sphere on none
of their images and a map `φ` from the 3-sphere to `ℝ³`, continuous and injective away from `p`,
such that every link `L` of the 3-sphere that misses `p` is carried by `φ` to a link `k` of `ℝ³`
with the same linking numbers. -/
theorem exists_stereographic_chart {ι : Type*} [Countable ι]
    {G : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hG : ∀ i, ContDiff ℝ 1 (G i)) :
    ∃ (p : EuclideanSpace ℝ (Fin 4))
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)),
      ‖p‖ = 1 ∧ (∀ i, p ∉ range (G i)) ∧
      ContinuousOn φ {x | (x : EuclideanSpace ℝ (Fin 4)) ≠ p} ∧
      InjOn φ {x | (x : EuclideanSpace ℝ (Fin 4)) ≠ p} ∧
      ∀ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        (∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) ≠ p) →
        ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, (∀ i t, k i t = φ (L i t)) ∧
          ∀ i j, L.sphereLinkingNumber i j = k.linkingNumber i j := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hdim : Module.finrank ℝ (ℝ × ℝ) + 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    norm_num
  have hx : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  obtain ⟨p, hp, -, hpG⟩ := GeneralPosition.exists_mem_sphere_notMem_range hG hdim hx one_pos
  obtain ⟨B, hB, hiso⟩ := exists_isometry_pole_forall_isotopic p hp
  -- the rotation that carries `p` to the pole
  set Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Manifold.sphereEquiv B.symm with hΦdef
  have hΦc : Continuous Φ := (Manifold.contMDiff_sphereEquiv (n := 3) B.symm).continuous
  have hΦcoe : ∀ x, (Φ x : EuclideanSpace ℝ (Fin 4)) = B.symm x := fun x =>
    Manifold.coe_sphereEquiv B.symm x
  have hpole : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ≠ p → Φ x ≠ spherePole := by
    intro x hx hxp
    apply hx
    have h0 : ((spherePole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 := rfl
    have h1 : B.symm (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 := by
      rw [← hΦcoe, hxp, h0]
    rw [← hB, ← h1, LinearIsometryEquiv.apply_symm_apply]
  let φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) := fun x =>
    stereoProj (Φ x : EuclideanSpace ℝ (Fin 4))
  have hinv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ≠ p → stereoInv (φ x) = Φ x := fun x hx =>
    stereoInv_stereoProj_of_ne_spherePole (hpole x hx)
  refine ⟨p, φ, hp, hpG, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          stereoProj (y : EuclideanSpace ℝ (Fin 4))) {spherePole}ᶜ :=
      contMDiffOn_stereoProj_coe.continuousOn
    exact h1.comp hΦc.continuousOn fun x hx => hpole x hx
  · intro x hx y hy hxy
    have h := congrArg stereoInv hxy
    rw [hinv x hx, hinv y hy] at h
    exact Φ.injective h
  · intro n L hL
    have hrot : ∀ i t, L.rotate B.symm i t = Φ (L i t) := fun i t => Subtype.ext (by
      rw [coe_rotate_apply, hΦcoe])
    have hmiss : ∀ i t, L.rotate B.symm i t ≠ spherePole := fun i t => by
      rw [hrot]
      exact hpole _ (hL i t)
    obtain ⟨k, hk, hproj⟩ := (L.rotate B.symm).exists_toSphere_eq hmiss
    refine ⟨k, fun i t => by rw [hproj, hrot], fun i j => ?_⟩
    obtain ⟨K', hK', hKiso⟩ := hiso n (L.rotate B.symm)
    have hKL : K' = L := Link.ext fun i t => Subtype.ext (by
      rw [hK', coe_rotate_apply, LinearIsometryEquiv.apply_symm_apply])
    rw [hKL] at hKiso
    rw [hKiso.sphereLinkingNumber_eq, ← hk, sphereLinkingNumber_toSphere]

end Link

end Knot
