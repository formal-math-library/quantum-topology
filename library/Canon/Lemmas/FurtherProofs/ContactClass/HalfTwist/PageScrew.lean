/-
The screw of one half twist, with the time measured from a given page.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Plane
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewTurn
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TwistScrew

/-!
# The screw of a half twist, from a given page

The page of the angle `θ` gets the angle `π`, which a screw has over the segment between its strands
at the time `0`.

## Main definitions

* `HalfTwist.pageFunction θ F`: the function `F`, turned in this way.
* `HalfTwist.IsPageScrew o F Φ ε θ Ψ`: the coordinates of the screw.

## Main results

* `HalfTwist.IsTwistBox.exists_pageScrew`: the coordinates exist.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ : ℝ} {χ a : ℝ → ℝ}

/-- The function `F`, turned such that the page of the angle `θ` gets the angle `π`. -/
def pageFunction (θ : ℝ) (F : M → ℂ) (x : M) : ℂ := -(Complex.exp (-(θ * Complex.I)) * F x)

/-- `Ψ` are oriented *screw coordinates* in the box `Φ`: in them the function `F`, turned such that
the page of the angle `θ` gets the angle `π`, is `exp (i τ) (z ^ 2 - 1)` for a little more than one
turn. -/
structure IsPageScrew (o : Manifold.Orientation (𝓡 3) M) (F : M → ℂ) (Φ : ℝ × ℂ → M) (ε θ : ℝ)
    (Ψ : ℝ × ℂ → M) : Prop where
  /-- The coordinates have smooth inverses. -/
  isLocalDiffeomorphAt : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ q
  /-- Different coordinates belong to different points. -/
  injOn : InjOn Ψ (screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3)
  /-- The coordinates are oriented. -/
  preservesAt : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o Ψ q
  /-- The screw lies in the box. -/
  mem_image : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3, Ψ q ∈ Φ '' box ε
  /-- The function in the screw. -/
  apply_eq : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3,
    pageFunction θ F (Ψ q) = Complex.exp (q.1 * Complex.I) * (q.2 ^ 2 - 1)

/-- The plane of a screw is connected. -/
theorem isPreconnected_screwRegion (c d : ℝ) : IsPreconnected (screwRegion c d 3) := by
  have h0 : StarConvex ℝ (0 : ℂ) {z : ℂ | ‖z ^ 2 - 1‖ < 3} := fun z hz x y hx hy hxy => by
    have h1 : (x • (0 : ℂ) + y • z) ^ 2 - 1 = (y ^ 2 : ℝ) * (z ^ 2 - 1) - (1 - y ^ 2 : ℝ) := by
      simp only [smul_zero, zero_add, Complex.real_smul]
      push_cast
      ring
    have h2 : y ^ 2 ≤ 1 := by nlinarith
    rw [mem_ofPred_eq, h1]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y),
      Real.norm_of_nonneg (sub_nonneg.2 h2)]
    nlinarith [show ‖z ^ 2 - 1‖ < 3 from hz, norm_nonneg (z ^ 2 - 1)]
  exact isPreconnected_Ioo.prod (h0.isPathConnected (by simp)).isConnected.isPreconnected

/-- The time in the box at which the screw has a given time. -/
theorem IsTwist.exists_time (h : IsTwist 1 ε χ a) (hε : 0 < ε) {q : ℝ × ℂ}
    (hq : q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3) :
    ∃ t, (t, q.2) ∈ box ε ∧ t + a t - (Real.pi + θ) = q.1 := by
  obtain ⟨b, hb, -⟩ := h.exists_homeomorph
  obtain ⟨t, ht⟩ := b.surjective (q.1 + (Real.pi + θ))
  rw [hb] at ht
  have h2 := norm_add_le (q.2 ^ 2 - 1) 1
  rw [sub_add_cancel, norm_one, norm_pow] at h2
  refine ⟨t, ⟨⟨?_, ?_⟩, mem_ball_zero_iff.2 ?_⟩, sub_eq_iff_eq_add.2 ht⟩
  · by_contra! h1
    have := h.angle_eq_zero t (h1.trans (neg_le_neg (half_le_self hε.le)))
    linarith [hq.1.1]
  · by_contra! h1
    have := h.angle_eq t ((half_le_self hε.le).trans h1)
    push_cast at this
    linarith [hq.1.2]
  · nlinarith [norm_nonneg q.2, show ‖q.2 ^ 2 - 1‖ < 3 from hq.2]

/-- **The screw of a half twist.**  After one half twist there are screw coordinates. -/
theorem IsTwistBox.exists_pageScrew (hΦ : IsTwistBox o s Φ ε) (h : IsTwist 1 ε χ a) (θ : ℝ) :
    ∃ Ψ : ℝ × ℂ → M, IsPageScrew o (twist χ a s Φ ε) Φ ε θ Ψ ∧
      ∀ p, Ψ (p.1 + a p.1 - (Real.pi + θ), p.2) = Φ (strandTurn a p) := by
  obtain ⟨Ψ, hΨ, hloc, hinj⟩ := hΦ.exists_screw h
  have hε := hΦ.pos
  let S : ℝ × ℂ → ℝ × ℂ := fun q => (q.1 + (Real.pi + θ), q.2)
  have hS : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3,
      S q ∈ Ioo (-ε) ((1 : ℕ) * (2 * Real.pi) + ε) ×ˢ {z : ℂ | ‖z ^ 2 - 1‖ < 3} := fun q hq =>
    ⟨⟨by simp only [S]; linarith [hq.1.1], by simp only [S]; push_cast; linarith [hq.1.2]⟩, hq.2⟩
  have hSd : ∀ q, HasFDerivAt S ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)) q := fun q =>
    (hasFDerivAt_fst.add_const (Real.pi + θ)).prodMk hasFDerivAt_snd
  have hSloc : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ S q := fun q =>
    isLocalDiffeomorphAt_of_injective isOpen_univ
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn (mem_univ q) (hSd q)
      fun _ => id
  have hloc' : ∀ q ∈ screwRegion (-(Real.pi + θ) - ε) (Real.pi - θ + ε) 3,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Ψ ∘ S) q := fun q hq =>
    IsLocalDiffeomorphAt.comp _ _ (hSloc q) (hloc _ (hS q hq)).1
  refine ⟨Ψ ∘ S, ⟨hloc', fun q hq q' hq' he => ?_, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_⟩, fun p => ?_⟩
  · have h1 := Prod.ext_iff.1 (hinj (hS q hq) (hS q' hq') he)
    exact Prod.ext (add_right_cancel h1.1) h1.2
  · refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (isPreconnected_screwRegion _ _) hloc' (x₀ := (-(Real.pi + θ) - 3 * ε / 4, 1)) ?_ ?_
        hq
    · exact ⟨⟨by linarith, by linarith [Real.pi_pos]⟩, by simp⟩
    · -- before the half twist the coordinates are those of the box
      have hp : ((-(3 * ε / 4), 1) : ℝ × ℂ) ∈ box ε := ⟨⟨by linarith, by linarith⟩, by simp⟩
      have hSp : S (-(Real.pi + θ) - 3 * ε / 4, 1) = (-(3 * ε / 4), 1) :=
        Prod.ext (by simp only [S]; ring) rfl
      have he : Φ =ᶠ[𝓝 (-(3 * ε / 4), 1)] Ψ := by
        filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
          (show -(3 * ε / 4) < -(ε / 2) by linarith)] with q hq
        have h1 := hΨ q
        rw [strandTurn, h.angle_eq_zero _ (le_of_lt hq)] at h1
        simpa using h1.symm
      refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) ?_
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_) ?_
        ((hSd _).differentiableAt.mdifferentiableAt)
      · rw [hSp]
        exact (hΦ.preservesAt _ hp).congr_of_eventuallyEq he
      · rw [(hSd _).fderiv]
        refine (det_triangular_real_complex (b := 1) (c := 1) 0 fun v => ?_).symm.subst
          (motive := fun x => 0 < x) (by norm_num)
        exact Prod.ext (by simp) (by simp)
      · rw [hSp]
        exact (hloc _ ⟨⟨by linarith, by push_cast; linarith [Real.pi_pos]⟩,
          by simp⟩).1.mdifferentiableAt (by simp)
  · obtain ⟨t, ht, ht'⟩ := h.exists_time hε hq
    refine ⟨_, strandTurn_mem_box a ht, ?_⟩
    rw [← hΨ]
    exact congrArg Ψ (Prod.ext (sub_eq_iff_eq_add.1 ht') rfl)
  · rw [pageFunction, comp_apply, (hloc _ (hS q hq)).2]
    have h1 : Complex.exp ((S q).1 * Complex.I) =
        -(Complex.exp (θ * Complex.I) * Complex.exp (q.1 * Complex.I)) := by
      rw [← Complex.exp_add, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
      congr 1
      simp only [S]
      push_cast
      ring
    have h2 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [h1]
    simp only [S]
    linear_combination Complex.exp (q.1 * Complex.I) * (q.2 ^ 2 - 1) * h2
  · rw [← hΨ p, comp_apply]
    exact congrArg Ψ (Prod.ext (sub_add_cancel _ _) rfl)

end FurtherProofs.ContactClass.HalfTwist
