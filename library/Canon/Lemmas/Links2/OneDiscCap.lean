import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# One disc closes one end only

A compact part of a surface, such as a circle round an annulus, may leave a part that is not compact
on either side. Then the surface is not an open piece of a closed surface whose remaining part is a
single disc.

## Main result

* `Published2.Links.OneDiscCap.compl_target_ne_disc`
-/

open Set Topology Metric

namespace Published2.Links.OneDiscCap

/-- An open annulus in the plane is connected. -/
private theorem isPreconnected_annulus (R : ℝ) :
    IsPreconnected (ball (0 : ℂ) R \ closedBall 0 1) := by
  have h := (isPreconnected_Ioo (a := (1 : ℝ)) (b := R)).prod
    (isPreconnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) 0 1)
  convert h.image (fun p : ℝ × ℂ => p.1 • p.2) (by fun_prop) using 1
  ext z
  simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
    mem_Ioo, mem_sphere_zero_iff_norm, Prod.exists]
  constructor
  · intro ⟨h1, h2⟩
    have h0 : ‖z‖ ≠ 0 := (one_pos.trans h2).ne'
    exact ⟨‖z‖, ‖z‖⁻¹ • z, ⟨⟨h2, h1⟩, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]⟩,
      by rw [smul_inv_smul₀ h0]⟩
  · rintro ⟨t, w, ⟨⟨h1, h2⟩, hw⟩, rfl⟩
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (one_pos.trans h1).le]
    exact ⟨h2, h1⟩

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace T]
  (φ : OpenPartialHomeomorph S T) {c A B : Set S} {u : ℂ → T} {R : ℝ}

/-- If the collar of a disc that closes a surface lies on one side `A` of `c`, the other side `B`
is compact. -/
private theorem isCompact_of_collar (hA : IsOpen A) (hABc : Disjoint A (B ∪ c))
    (hcov : A ∪ (B ∪ c) = univ) (hR : 1 < R) (hu : IsOpenEmbedding u)
    (h : φ.targetᶜ = u '' closedBall 0 1)
    (hN : φ.symm '' (u '' (ball 0 R \ closedBall 0 1)) ⊆ A) :
    IsCompact ((B ∪ c) ∩ φ.source) := by
  have hV : φ '' ((B ∪ c) ∩ φ.source) = (u '' ball 0 R ∪ φ '' (A ∩ φ.source))ᶜ := by
    ext y
    constructor
    · rintro ⟨p, ⟨hp, hps⟩, rfl⟩ (⟨z, hz, hzp⟩ | ⟨q, ⟨hq, hqs⟩, hqp⟩)
      · refine disjoint_left.1 hABc (hN ⟨u z, ⟨z, ⟨hz, fun hz' => ?_⟩, rfl⟩, ?_⟩) hp
        · exact h.superset (mem_image_of_mem u hz') (hzp ▸ φ.map_source hps)
        · rw [hzp, φ.left_inv hps]
      · exact disjoint_left.1 hABc (φ.injOn hqs hps hqp ▸ hq) hp
    · intro hy
      have hyt : y ∈ φ.target := by
        by_contra hyt
        obtain ⟨z, hz, rfl⟩ := h.subset hyt
        exact hy (Or.inl ⟨z, closedBall_subset_ball hR hz, rfl⟩)
      refine ⟨φ.symm y, ⟨(hcov.superset trivial).resolve_left fun hyA => hy (Or.inr ?_),
        φ.map_target hyt⟩, φ.right_inv hyt⟩
      exact ⟨φ.symm y, ⟨hyA, φ.map_target hyt⟩, φ.right_inv hyt⟩
  have hK : IsCompact (φ '' ((B ∪ c) ∩ φ.source)) := by
    rw [hV]
    exact ((hu.isOpenMap _ isOpen_ball).union (φ.isOpen_image_of_subset_source
      (hA.inter φ.open_source) inter_subset_right)).isClosed_compl.isCompact
  have := hK.image_of_continuousOn (φ.symm.continuousOn.mono
    (image_subset_iff.2 fun p hp => φ.map_source hp.2))
  rwa [(φ.leftInvOn.mono inter_subset_right).image_image] at this

/-- **One disc closes one end only.** Let a compact part `c` of a surface `S` divide it into two
parts `A` and `B`. If neither part, with `c` and cut down to the source of `φ`, is compact, then the
complement of the target of `φ` in a closed surface is not a disc. -/
theorem compl_target_ne_disc [T2Space T] (hc : IsCompact c) (hcs : c ⊆ φ.source) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = cᶜ)
    (hA' : ¬ IsCompact ((A ∪ c) ∩ φ.source)) (hB' : ¬ IsCompact ((B ∪ c) ∩ φ.source))
    (hu : IsOpenEmbedding u) : φ.targetᶜ ≠ u '' closedBall 0 1 := by
  intro h
  -- a larger disc misses the image of `c`
  have hcc : IsCompact (φ '' c) := hc.image_of_continuousOn (φ.continuousOn.mono hcs)
  obtain ⟨δ, hδ, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hcc.isClosed.preimage hu.continuous).isOpen_compl (fun z hz hzc => by
      obtain ⟨p, hp, hpz⟩ := hzc
      exact (h.superset (mem_image_of_mem u hz)) (hpz ▸ φ.map_source (hcs hp)))
  rw [thickening_closedBall hδ zero_le_one] at hR
  have hNt : u '' (ball 0 (δ + 1) \ closedBall 0 1) ⊆ φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hzt
    obtain ⟨z', hz', he⟩ := h.subset hzt
    exact hz.2 (hu.injective he ▸ hz')
  have hN : IsPreconnected (φ.symm '' (u '' (ball 0 (δ + 1) \ closedBall 0 1))) :=
    ((isPreconnected_annulus _).image u hu.continuous.continuousOn).image _
      (φ.symm.continuousOn.mono hNt)
  have hsub : φ.symm '' (u '' (ball 0 (δ + 1) \ closedBall 0 1)) ⊆ A ∪ B := by
    rw [hcov]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hzc
    exact hR hz.1 ⟨_, hzc, φ.right_inv (hNt ⟨z, hz, rfl⟩)⟩
  have hu' : A ∪ B ∪ c = univ := by rw [hcov, compl_union_self]
  have hAc : Disjoint A c := disjoint_left.2 fun x hx => hcov.subset (Or.inl hx)
  have hBc : Disjoint B c := disjoint_left.2 fun x hx => hcov.subset (Or.inr hx)
  rcases hN.subset_or_subset hA hB hAB hsub with hs | hs
  · exact hB' (isCompact_of_collar φ hA (hAB.union_right hAc) (by rw [← union_assoc, hu'])
      (by linarith) hu h hs)
  · exact hA' (isCompact_of_collar φ hB (hAB.symm.union_right hBc)
      (by rw [← union_assoc, union_comm B, hu']) (by linarith) hu h hs)

end Published2.Links.OneDiscCap
