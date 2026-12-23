/-
Links with an arc in the 3-sphere from a link in space with balls in which it is a given picture.
-/
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCube
import Canon.Lemmas.FurtherProofs.SingularCube.StrandDisk
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing
import Canon.Lemmas.FurtherProofs.SingularModel.MeridianRing

/-!
# The cube of links of the smoothings

A link in space is one of the three pictures of a crossing and of its smoothings in each of several
balls.  The links with any of the pictures in these balls, with a small circle around a strand and a
radius of it, are a cube of links with an arc in the 3-sphere.

## Main result

* `FurtherProofs.SingularCube.IsBallSystem.exists_saddleCube`: the cube.
-/

open Filter Metric Set Topology
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- **The links of the smoothings** in balls of space, with a small circle around a strand. -/
theorem IsBallSystem.exists_saddleCube {n N : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {s : Fin N → ZMod 3}
    (h : IsBallSystem K φ s) {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsStrandChart K ψ) (hd : ∀ i q, ‖q‖ ≤ 2 → ∀ w : ℂ, ‖w‖ ≤ 1 → φ i q ≠ crossDisk ψ w) :
    ∃ X : SaddleCube N, (∀ i q, X.ball i q = Knot.stereoInv (φ i q)) ∧
      (∀ v, (X.link v).link.carrier =
        Knot.stereoInv '' (smoothing K φ (cubeIndex v) ∪ crossDisk ψ '' sphere 0 1)) ∧
      ∀ v (r : ℝ), (X.link v).arc r = Knot.stereoInv (crossDisk ψ r) := by
  have hd' (w : ℂ) (hw : ‖w‖ ≤ 1) : crossDisk ψ w ∉ ⋃ i, φ i '' closedBall 0 1 := by
    rw [mem_iUnion]
    rintro ⟨i, q, hq, e⟩
    exact hd i q ((mem_closedBall_zero_iff.1 hq).trans one_le_two) w hw e
  have h1 (w : ℂ) : crossDisk ψ w ∈ K.carrier ↔ w = 0 := by
    rw [crossDisk, hψ.mem_iff, Complex.ext_iff, and_comm]
    rfl
  have h0 : crossDisk ψ 0 = ψ 0 := congrArg ψ (by ext i; fin_cases i <;> rfl)
  choose m L hL using fun v : Fin N → Fin 3 => h.exists_link (cubeIndex v)
  have h2 (v : Fin N → Fin 3) : ψ 0 ∈ (L v).carrier := by
    rw [hL, ← h0, SingularCube.mem_smoothing_iff_of_notMem _ (hd' 0 (by simp)), h1]
  choose j hj using fun v => mem_iUnion.1 (h2 v)
  choose t ht using hj
  have h3 : ∀ᶠ x in 𝓝 (ψ 0), x ∉ ⋃ i, φ i '' closedBall 0 1 := by
    refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl.mem_nhds (h0 ▸ hd' 0 (by simp))
    exact ((isCompact_closedBall _ _).image (h.isOrientedBall i).1.continuous).isClosed
  choose u D hD using fun v => hψ.exists_meridianDisk (L := L v)
    (h3.mono fun x hx => by rw [hL, SingularCube.mem_smoothing_iff_of_notMem _ hx])
    (fun w hw hw' => by
      rwa [hL, SingularCube.mem_smoothing_iff_of_notMem _ (hd' w hw), h1] at hw') (ht v)
  have h4 (v : Fin N → Fin 3) : (D v).arcLink.link.carrier =
      Knot.stereoInv '' (smoothing K φ (cubeIndex v) ∪ crossDisk ψ '' sphere 0 1) := by
    rw [carrier_arcLink, Knot.Link.carrier_toSphere, hL, image_union, image_image]
    simp_rw [hD]
  have h5 (v : Fin N → Fin 3) (r : ℝ) : (D v).arcLink.arc r = Knot.stereoInv (crossDisk ψ r) :=
    hD v r
  have h6 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖(r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  refine ⟨⟨_, fun v => (D v).arcLink, fun i q => Knot.stereoInv (φ i q), fun i => ?_,
    fun i i' hi => ?_, fun v i q hq => ?_, fun v w => ?_, fun v w => ?_, fun v i => ?_, ?_,
    fun v => SingularModel.exists_isSingularModel (D v)⟩, fun i q => rfl, h4, h5⟩
  · have h7 := h.isOrientedBall i
    exact ⟨Knot.contMDiff_stereoInv.comp h7.1, Knot.preserves_stereoInv.comp h7.2.1
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp)) (h7.1.mdifferentiable (by simp)),
      Knot.stereoInv_injective.comp_injOn h7.2.2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, e⟩
    exact hi (h.eq_of_apply_eq _ _ _ _ (Knot.stereoInv_injective e)).1.symm
  · rw [h4, Knot.stereoInv_injective.mem_set_image, mem_union, h.mem_smoothing_iff, or_iff_left]
    rintro ⟨w, hw, e⟩
    exact hd i q hq w (mem_sphere_zero_iff_norm.1 hw).le e.symm
  · simp_rw [h4, ← image_image, ← image_iUnion, ← image_sdiff Knot.stereoInv_injective]
    congr 1
    ext x
    exact and_congr_left fun hx => or_congr_left
      ((SingularCube.mem_smoothing_iff_of_notMem _ hx).trans
        (SingularCube.mem_smoothing_iff_of_notMem _ hx).symm)
  · simp_rw [h5]
  · rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ ⟨q, hq, e⟩
    exact hd i q (mem_closedBall_zero_iff.1 hq) r (h6 r hr)
      (Knot.stereoInv_injective (e.trans (h5 v r)))
  · obtain ⟨Ψ, τ, hτ, hτφ, -⟩ := SingularModel.exists_isRingTube (D 0)
      (O := (⋃ i, (fun q => Knot.stereoInv (φ i q)) '' closedBall 0 2)ᶜ)
      (isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image
        (Knot.contMDiff_stereoInv.continuous.comp
          (h.isOrientedBall i).1.continuous)).isClosed).isOpen_compl fun a ha => by
        obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 ha
        exact hd i q (mem_closedBall_zero_iff.1 hq) a a.norm_coe.le
          (Knot.stereoInv_injective (e.trans (hD 0 a)))
    exact ⟨Ψ, τ, hτ, fun i => disjoint_left.2 fun x hx hi =>
      hτφ (subset_closure hx) (mem_iUnion.2 ⟨i, hi⟩)⟩

end FurtherProofs.SingularCube
