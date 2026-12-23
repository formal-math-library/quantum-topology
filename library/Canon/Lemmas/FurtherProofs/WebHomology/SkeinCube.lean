/-
The cube of a skein triple of links, with a Hopf link beside them.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.HopfBallCarrier
import Canon.Lemmas.FurtherProofs.SingularModel.MeridianRing
import Canon.Lemmas.FurtherProofs.TightWeb.Link
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions
import Canon.Lemmas.FurtherProofs.WebHomology.SkeinTriple

/-!
# The cube of a skein triple

The three links of a skein triple, each with a Hopf link and its arc beside the ball, are a cube of
links with an arc in the 3-sphere.

## Main result

* `FurtherProofs.WebHomology.IsSkeinTriple.exists_saddleCube`: the cube.
-/

open scoped Manifold ContDiff
open Set Metric Function

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (hopfLink ThreeSphere)
open SingularCube (cubeIndex SaddleCube)
open SingularInstanton
open TightWeb

/-- The exchange of the last two coordinates of space. -/
private def swapLast : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (.swap 1 2)

/-- The place of the standard Hopf link of a ball in the ball beside. -/
private def place (x : Space) : Space := EuclideanSpace.single 0 (1 / 8) - swapLast x

private theorem place_apply (x : Space) : place x = !₂[1 / 8 - x 0, -x 2, -x 1] := by
  ext i
  fin_cases i
  · simp [place, swapLast, Equiv.swap_apply_of_ne_of_ne]
  · simp [place, swapLast]
  · simp [place, swapLast]

private theorem norm_place_le (x : Space) : ‖place x‖ ≤ 1 / 8 + ‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [swapLast.norm_map, PiLp.norm_single]
  norm_num

/-- The Hopf link is the standard one. -/
private theorem place_hopfLink :
    place '' (range ballCircle ∪ ballDisk '' sphere 0 1) = hopfLink 1 := by
  ext x
  rw [image_union, ← range_comp, image_image, union_comm]
  refine or_congr ⟨?_, fun h => ?_⟩ ⟨?_, fun h => ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      Complex.sq_norm, Complex.normSq_apply] at hw
    beta_reduce
    rw [place_apply]
    simp [ballDisk]
    nlinarith
  · refine ⟨⟨-4 * (x 0 + 1 / 8), 4 * x 1⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
        Complex.sq_norm, Complex.normSq_apply]
      linear_combination 16 * h.2
    · beta_reduce
      rw [place_apply]
      ext i
      fin_cases i
      · simp [ballDisk]
        ring
      · simp [ballDisk]
        ring
      · simp [ballDisk, h.1]
  · rintro ⟨t, rfl⟩
    rw [comp_apply, place_apply]
    simp [ballCircle]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff ⟨-4 * (x 0 - 1 / 8), -4 * x 2⟩).1 (by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
        Complex.sq_norm, Complex.normSq_apply]
      linear_combination 16 * h.2)
    have h1 := congrArg Complex.re ht
    have h2 := congrArg Complex.im ht
    rw [Complex.exp_ofReal_mul_I_re] at h1
    rw [Complex.exp_ofReal_mul_I_im] at h2
    refine ⟨t, ?_⟩
    rw [comp_apply, place_apply]
    ext i
    fin_cases i
    · simp [ballCircle, h1]
      ring
    · simp [ballCircle, h.1]
    · simp [ballCircle, h2]
      ring

private theorem place_arc : (fun r : ℝ => place (ballDisk r)) '' Icc 0 1 =
    {x | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ hopfFunctions x = ((r : ℂ), (s : ℂ))} := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h0 : place (ballDisk r) 0 = 1 / 8 - (1 + r) / 4 := by simp [place_apply, ballDisk]
    have h1 : place (ballDisk r) 1 = 0 := by simp [place_apply, ballDisk]
    have h2 : place (ballDisk r) 2 = 0 := by simp [place_apply, ballDisk]
    refine ⟨_, _, ?_, ?_, Prod.ext (Complex.ext rfl h2) (Complex.ext rfl h1)⟩
    · simp only [hopfFunctions, h0, h1, h2]
      nlinarith [hr.1, hr.2]
    · simp only [hopfFunctions, h0, h1, h2]
      nlinarith [hr.1, hr.2]
  · rintro ⟨r, s, hr, hs, h⟩
    have h1 := congrArg (fun p => p.1.re) h
    have h2 : x 2 = 0 := congrArg (fun p => p.1.im) h
    have h3 := congrArg (fun p => p.2.re) h
    have h4 : x 1 = 0 := congrArg (fun p => p.2.im) h
    simp [hopfFunctions, h2, h4] at h1 h3
    refine ⟨-4 * (x 0 + 1 / 8), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    beta_reduce
    rw [place_apply]
    ext i
    fin_cases i
    · simp [ballDisk]
      ring
    · simp [ballDisk, h4]
    · simp [ballDisk, h2]

/-- The standard Hopf link in the ball beside the links. -/
private theorem IsSkeinTriple.exists_hopfBall {A : ZMod 3 → Set ThreeSphere}
    {b : Space → ThreeSphere} {φ : OpenPartialHomeomorph ThreeSphere Space}
    (h : IsSkeinTriple A b φ) {n : ℕ} {K : Knot.Link (𝓡 3) ThreeSphere n} {j : ZMod 3}
    (hK : K.carrier = A j) :
    ∃ B : HopfBall K, ∀ x, B x = φ.symm (place x) := by
  have h1 (x : Space) : HasFDerivAt (fun x => place x + EuclideanSpace.single 0 4)
      (-(swapLast : Space →L[ℝ] Space)) x :=
    ((swapLast : Space →L[ℝ] Space).hasFDerivAt.const_sub _).add_const _
  have h2 : ContDiff ℝ ∞ fun x => place x + EuclideanSpace.single 0 4 :=
    (contDiff_const.sub swapLast.contDiff).add contDiff_const
  exact ⟨{
    toFun x := b (place x + EuclideanSpace.single 0 4)
    contMDiff' := h.isLocalDiffeomorph.contMDiff.comp h2.contMDiff
    mfderiv_injective' p hp := by
      rw [Knot.Link.mfderiv_comp_map_of_hasFDerivAt
        (h.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _) (h1 p)]
      refine ((h.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
      exact neg_injective.comp swapLast.injective
    injOn' x _ y _ he := swapLast.injective (sub_right_injective (add_left_injective _
      (h.injective he)))
    apply_ne' p hp i s h3 := by
      refine h.apply_notMem j ?_ (h3 ▸ hK.subset (mem_iUnion.2 ⟨i, s, rfl⟩))
      rw [add_sub_cancel_right]
      linarith [norm_place_le p] }, fun x => (h.symm_apply _).symm⟩

/-- **The cube of a skein triple**: the links, each with a Hopf link beside the ball and its arc. -/
theorem IsSkeinTriple.exists_saddleCube {A : ZMod 3 → Set ThreeSphere} {b : Space → ThreeSphere}
    {φ : OpenPartialHomeomorph ThreeSphere Space} (h : IsSkeinTriple A b φ) : ∃ X : SaddleCube 1,
      (∀ i, X.ball i = b) ∧
        (∀ v, (X.link v).link.carrier = A (cubeIndex v 0) ∪ φ.symm '' hopfLink 1) ∧
        ∀ v, (X.link v).arc '' Icc 0 1 =
          φ.symm '' {x | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ hopfFunctions x = ((r : ℂ), (s : ℂ))} := by
  choose K hK using fun v : Fin 1 → Fin 3 => (h.isWeb (cubeIndex v 0)).exists_link
  choose B hB using fun v => h.exists_hopfBall (hK v)
  have h1 (v : Fin 1 → Fin 3) :
      (B v).arcLink.link.carrier = A (cubeIndex v 0) ∪ φ.symm '' hopfLink 1 := by
    rw [SingularCube.carrier_arcLink_hopfBall, hK, ← place_hopfLink, image_union, image_union,
      ← range_comp, ← range_comp, image_image, image_image]
    simp_rw [hB]
    rfl
  have h2 (v : Fin 1 → Fin 3) : (B v).arcLink.arc '' Icc 0 1 =
      φ.symm '' {x | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ hopfFunctions x = ((r : ℂ), (s : ℂ))} := by
    rw [← place_arc, image_image]
    exact image_congr fun r _ => hB v _
  have h3 (x : Space) (hx : ‖x‖ < 2) : φ.symm x ∉ b '' closedBall 0 2 := by
    rintro ⟨q, hq, he⟩
    rw [h.symm_apply] at he
    have h4 := norm_sub_norm_le (EuclideanSpace.single 0 4 : Space) (-x)
    rw [norm_neg, sub_neg_eq_add, add_comm, ← h.injective he, PiLp.norm_single] at h4
    norm_num at h4
    linarith [mem_closedBall_zero_iff.1 hq]
  have h4 (v : Fin 1 → Fin 3) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      (B v).meridianDisk w ∉ b '' closedBall 0 2 := by
    refine fun h5 => h3 (place (ballDisk w)) ?_ (hB v _ ▸ h5)
    linarith [norm_place_le (ballDisk w), norm_ballDisk hw]
  refine ⟨⟨_, fun v => (B v).arcLink, fun _ => b, fun i => ⟨h.isLocalDiffeomorph.contMDiff,
    h.preserves, h.injective.injOn⟩, fun i i' hi => (hi (Subsingleton.elim _ _)).elim,
    fun v i q hq => ?_, fun v w => ?_, fun v w => (h2 v).trans (h2 w).symm, fun v i => ?_, ?_,
    fun v => SingularModel.exists_isSingularModel (B v).meridianDisk⟩, fun _ => rfl, h1, h2⟩
  · rw [h1, mem_union, or_iff_left, h.mem_iff, Subsingleton.elim i 0]
    rintro ⟨x, hx, he⟩
    exact h3 x (by linarith [norm_lt_of_mem_hopfLink hx]) ⟨q, mem_closedBall_zero_iff.2 hq, he.symm⟩
  · rw [iUnion_const, h1, h1, union_sdiff_distrib, union_sdiff_distrib, h.sdiff_eq]
  · rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩
    refine h4 v r ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  · obtain ⟨Ψ, τ, hτ, hτb, -⟩ := SingularModel.exists_isRingTube (B 0).meridianDisk
      (O := (b '' closedBall 0 2)ᶜ) ((isCompact_closedBall _ _).image
        h.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl
      fun a => h4 0 a a.norm_coe.le
    exact ⟨Ψ, τ, hτ, fun _ => disjoint_left.2 fun x hx => hτb (subset_closure hx)⟩

end FurtherProofs.WebHomology
