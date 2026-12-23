/-
The numbers of the framed Heegaard diagram of the glued manifold.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.AngleCrossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LevelSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Crossings
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedCircles

/-!
# The framed diagram of the glued manifold

The two meridians of the glued manifold cross as often as one is twisted around the other. For a
suitable slope of the framing they cross perpendicularly, and all crossings have the same numbers.

## Main results

* `IsRegluing.isFramedHeegaardCode`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Kuperberg Kuperberg.SphereCircle
open FurtherProofs.KuperbergHennings

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- A smooth closed curve without double points whose velocity never vanishes is a smooth embedding
of the circle. -/
theorem isSmoothEmbedding_of_frameVelocity {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : Circle → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s))
    (hv : ∀ s, frameVelocity F c s ≠ 0) (hinj : Injective c) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c := by
  have h := Manifold.isSmoothEmbedding_circleDescent (γ := c ∘ Circle.exp) (by simp) hc
    (Circle.periodic_exp.comp c) (fun s h0 => hv s ?_) fun s t hst => ?_
  · rwa [Manifold.circleDescent_comp_exp] at h
  · rw [frameVelocity, show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) s = 0 from h0]
    exact map_zero _
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hst)
    exact ⟨m, by rw [hm]; ring⟩

theorem contMDiff_circleAt {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, ℝ) model ∞ fun s : ℝ => circleAt R ρ (Circle.exp s) := by
  simp only [circleAt_exp]
  have h1 : ContDiff ℝ ∞ (circleDir ρ) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const
  exact fun s => (contMDiffAt_proj (smul_circleDir_ne_zero hR hρ s)).comp s
    (h1.const_smul R).contMDiff.contMDiffAt

theorem circleTangent_ne_zero {ρ : ℝ} (hρ : ρ ^ 2 = 1) (τ : ℝ) : circleTangent ρ τ ≠ 0 := by
  intro h
  have h0 : ρ * Real.sin τ = 0 := by simpa [circleTangent] using congrArg (· 0) h
  have h1 : ρ * Real.cos τ = 0 := by simpa [circleTangent] using congrArg (· 1) h
  have h2 := Real.sin_sq_add_cos_sq τ
  have h3 : ρ ^ 2 * (Real.sin τ ^ 2 + Real.cos τ ^ 2) = 0 := by
    linear_combination ρ * Real.sin τ * h0 + ρ * Real.cos τ * h1
  rw [h2, hρ] at h3
  norm_num at h3

/-- The coordinates in a slanted frame near the fibre over `(0, -1, 0)`. -/
theorem direct_symm_apply (f : ℝ → ℝ) {p : Space} {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (h1 : n 1 < 1) (hp : (p.1 : EuclideanSpace ℝ (Fin 3)) = n) (h : n 1 ≤ -(97 / 100))
    (w : EuclideanSpace ℝ (Fin 3)) :
    (direct f p).symm w = (turnTo n hn h1).symm (w - (slopeForm n w * f (n 0)) • n) := by
  have hr : radial p = n := (radial_of_le (by rw [hp]; linarith)).trans hp
  have h2 : direct f p = (turnTo n hn h1).trans (slant (amount f p) p.1) := by
    rw [show direct f p = (turnTo (radial p) (norm_radial p) (radial_one_lt p)).trans
      (slant (amount f p) p.1) from rfl]
    simp only [hr]
  have h3 : amount f p = f (n 0) := by
    rw [amount, cap_of_le (by norm_num) (by rw [hp]; exact h), one_mul, hp]
  rw [h2, h3, LinearEquiv.trans_symm, LinearEquiv.trans_apply, slant_symm_apply, slant_apply, hp,
    mul_neg, neg_smul, sub_eq_add_neg]

/-- The velocities of the two circles at a crossing are perpendicular in the frame. -/
theorem inner_velocity_eq_zero {a b y : ℝ} (hy : |y| < 1 / 7) {f g : ℝ → ℝ} (ha : f y = a)
    (hb : g y = b) (hab : a * b * (1 - y ^ 2) = -1) :
    inner ℝ (frameVelocity (frameOf (direct f)) (circleAt 7 1) (lowerAngle y))
      (frameVelocity (frameOf (direct g)) (circleAt 8 (-1)) (upperAngle y)) = 0 := by
  have hr := lt_sqrt hy
  have hr2 : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs y, abs_nonneg y])
  have hn : ‖(!₂[y, -√(1 - y ^ 2), 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [← circleDir_lowerAngle hy, norm_circleDir (by norm_num)]
  have h1 : circleTangent 1 (lowerAngle y) = !₂[√(1 - y ^ 2), y, 0] := by
    rw [circleTangent, sin_lowerAngle, cos_lowerAngle hy, one_mul, one_mul, neg_neg]
  have h2 : circleTangent (-1) (upperAngle y) = !₂[√(1 - y ^ 2), y, 0] := by
    rw [circleTangent, sin_upperAngle, cos_upperAngle hy, neg_one_mul, neg_neg, neg_mul_neg,
      one_mul]
  rw [frameVelocity_frameOf (by norm_num) (by norm_num), frameVelocity_frameOf (by norm_num)
    (by norm_num), h1, h2, direct_symm_apply f hn (by simp; linarith)
      ((circleAt_fst (by norm_num) (by norm_num) _).trans (circleDir_lowerAngle hy))
      (by simp; linarith), direct_symm_apply g hn (by simp; linarith)
      ((circleAt_fst (by norm_num) (by norm_num) _).trans (circleDir_upperAngle hy))
      (by simp; linarith), inner_turnTo_symm]
  generalize √(1 - y ^ 2) = r at *
  subst ha hb
  simp [slopeForm_apply, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (r ^ 2 + y ^ 2) * hab + (r ^ 2 + y ^ 2) * (f y * g y) * hr2

variable {G f : ℝ → ℝ} {d : ℕ} {x : Fin d → ℝ} {N : BordismB.ClosedOrientedManifold 3}
  {j₁ j₂ : Space → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- **The code of the framed diagram of the glued manifold.** Both circles pass the crossings in the
same order, and the crossings have the same numbers. These depend on the direction of the twist. -/
theorem IsRegluing.isFramedHeegaardCode (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwistProfile G x)
    (hf : Continuous f)
    (hfx : ∀ i, f (x i) * (f (x i) + deriv G (x i)) * (1 - x i ^ 2) = -1) {n : ℤ}
    (hn : (n = -3 ∧ ∀ i, 0 < f (x i)) ∨ (n = -2 ∧ ∀ i, f (x i) < 0)) :
    IsFramedHeegaardCode N.orientation F {q | k q ≤ 0} {q | 0 ≤ k q} (fun i => j₁ ∘ lowerCircle i)
      (fun i => j₂ ∘ upperCircle i) (fun _ => (-(1 / 2), List.finRange d))
      (fun _ => (1 / 2, List.finRange d)) (fun _ : Fin d => n) fun _ => -1 := by
  obtain ⟨ϑ, ψ, hl, hlτ⟩ := H.exists_isLowerCircle h.toIsTwist hf
  obtain ⟨ϑ', ψ', hu, huτ⟩ := H.exists_isUpperCircle h.toIsTwist hf
  have hD := H.isHeegaardDiagram
  have hv₁ : ∀ i τ, frameVelocity F (j₁ ∘ lowerCircle i) τ =
      frameVelocity (frameOf (direct fun t => f t + deriv G t)) (circleAt 7 1) τ := fun i τ =>
    frameVelocity_comp H.isLocalDiffeomorphAt_fst H.frame_fst
      (contMDiff_circleAt (by norm_num) (by norm_num)) (by
        show height (lowerCircle i _) < 1 / 6
        rw [height_lowerCircle]
        norm_num)
  have hv₂ : ∀ i τ, frameVelocity F (j₂ ∘ upperCircle i) τ =
      frameVelocity (frameOf (direct f)) (circleAt 8 (-1)) τ := fun i τ =>
    frameVelocity_comp H.isLocalDiffeomorphAt_snd H.frame_snd
      (contMDiff_circleAt (by norm_num) (by norm_num)) (by
        show -(1 / 6) < height (upperCircle i _)
        rw [height_upperCircle]
        norm_num)
  have hmeet : ∀ i, (j₁ ∘ lowerCircle 0) (Circle.exp (lowerAngle (x i))) =
      (j₂ ∘ upperCircle 0) (Circle.exp (upperAngle (x i))) := fun i => by
    refine ((H.snd_eq _ ?_).trans (congrArg j₁ (twist_circleAt h i))).symm
    rw [height_circleAt (by norm_num) (by norm_num)]
    norm_num
  have hs : ∀ i, lowerAngle (x i) ∈ Ioo 0 (2 * π) ∧ upperAngle (x i) ∈ Ioo 0 (2 * π) := fun i => by
    obtain ⟨h1, h2⟩ := arccos_mem_Ioo (h.abs_point_lt i)
    rw [lowerAngle, upperAngle]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith [Real.pi_pos]⟩
  have hang : ∀ i, ϑ (lowerAngle (x i)) - ϑ' (upperAngle (x i)) = (2 * n + 1) / 4 ∧
      ψ (lowerAngle (x i)) = 5 / 4 ∧ ψ' (upperAngle (x i)) = 1 / 4 := fun i => by
    have hr := lt_sqrt (h.abs_point_lt i)
    obtain ⟨a1, a2, a3⟩ := hlτ _ (hs i).1 (by rw [sin_lowerAngle]; linarith)
    obtain ⟨b1, b2, b3⟩ := huτ _ (hs i).2 (by rw [sin_upperAngle]; linarith)
    rw [cos_lowerAngle (h.abs_point_lt i), sin_lowerAngle] at a2
    rw [cos_upperAngle (h.abs_point_lt i), sin_upperAngle, neg_neg] at b2
    have h2 := hfx i
    have hr2 : √(1 - x i ^ 2) ^ 2 = 1 - x i ^ 2 := Real.sq_sqrt (by
      nlinarith [sq_abs (x i), abs_nonneg (x i), h.abs_point_lt i])
    have h3 : (f (x i) + deriv G (x i)) * -√(1 - x i ^ 2) * (f (x i) * -√(1 - x i ^ 2)) = -1 := by
      linear_combination h2 + f (x i) * (f (x i) + deriv G (x i)) * hr2
    refine ⟨?_, a3, b3⟩
    rcases hn with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · have h4 : 0 < (f (x i) + deriv G (x i)) * -√(1 - x i ^ 2) := by
        by_contra hc
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc)
          (mul_neg_of_pos_of_neg (hn i) (neg_lt_zero.2 (by linarith : 0 < √(1 - x i ^ 2)))).le]
      rw [sub_eq_of_perpendicular h4 h3 a2 b2 a1 b1]
      norm_num
    · have h4 : (f (x i) + deriv G (x i)) * -√(1 - x i ^ 2) < 0 := by
        by_contra hc
        nlinarith [mul_nonneg (not_lt.1 hc)
          (mul_pos_of_neg_of_neg (hn i) (neg_lt_zero.2 (by linarith : 0 < √(1 - x i ^ 2)))).le]
      rw [sub_eq_of_perpendicular_of_neg h4 h3 a2 b2 a1 b1]
      norm_num
  obtain ⟨S, _, _, _, _, ι, hι⟩ := exists_isSurfaceComplexStructure N.orientation H.contMDiff
    (fun q hq h0 => by
      obtain ⟨i, hi⟩ := H.exists_frameGradient_ne_zero hq
      rw [frameGradient, h0] at hi
      exact hi rfl) hD.isHeegaardSplitting
  have hε : ∀ i, ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing N.orientation {q | k q ≤ 0} {q | 0 ≤ k q}
      (j₁ ∘ lowerCircle 0) (j₂ ∘ upperCircle 0) (Circle.exp (lowerAngle (x i)))
      (Circle.exp (upperAngle (x i))) ε := fun i => by
    refine exists_isHeegaardCrossing_of_isAngle hι
      (isSmoothEmbedding_of_frameVelocity (F := F) (hl 0).1.1 (fun s => ?_)
        (hD.lower_isEmbedding 0).injective)
      (isSmoothEmbedding_of_frameVelocity (F := F) (hu 0).1.1 (fun s => ?_)
        (hD.upper_isEmbedding 0).injective) (hD.lower_subset 0) (hD.upper_subset 0) (hmeet i)
      ((hl 0).1.2.2.2.1 _ (hs i).1).1 ((hu 0).1.2.2.2.1 _ (hs i).2).1 fun m hm => ?_
    · rw [hv₁, frameVelocity_frameOf (by norm_num) (by norm_num)]
      exact (map_ne_zero_iff _ (LinearEquiv.injective _)).2 (circleTangent_ne_zero (by norm_num) s)
    · rw [hv₂, frameVelocity_frameOf (by norm_num) (by norm_num)]
      exact (map_ne_zero_iff _ (LinearEquiv.injective _)).2 (circleTangent_ne_zero (by norm_num) s)
    · rw [(hang i).1] at hm
      have h1 : (2 * m : ℝ) = 2 * n + 1 := by linarith
      have h2 : 2 * m = 2 * n + 1 := by exact_mod_cast h1
      omega
  have hcount : ∀ i, IsCrossingCount (ϑ (lowerAngle (x i))) (ϑ' (upperAngle (x i)))
      (ψ (lowerAngle (x i))) (3 / 4) (ψ' (upperAngle (x i))) (1 / 4) n (-1) := fun i => by
    obtain ⟨h1, h2, h3⟩ := hang i
    rw [IsCrossingCount, h1, h2, h3]
    refine ⟨by ring, fun z hz => ?_, by norm_num⟩
    have h4 : (4 * z : ℝ) = 5 := by linarith
    have h5 : 4 * z = 5 := by exact_mod_cast h4
    omega
  have hcos : ∀ i,
      ((lowerCircle 0 (Circle.exp (lowerAngle (x i)))).1 : EuclideanSpace ℝ (Fin 3)) 0 = x i := by
    intro i
    rw [lowerCircle, circleAt_fst (by norm_num) (by norm_num),
      circleDir_lowerAngle (h.abs_point_lt i)]
    rfl
  have hperp : ∀ i, inner ℝ (frameVelocity F (j₁ ∘ lowerCircle 0) (lowerAngle (x i)))
      (frameVelocity F (j₂ ∘ upperCircle 0) (upperAngle (x i))) = 0 := fun i => by
    rw [hv₁, hv₂]
    exact inner_velocity_eq_zero (f := fun t => f t + deriv G t) (h.abs_point_lt i) rfl rfl
      (by linear_combination hfx i)
  have harc : ∀ i j, i < j → Real.arccos (x j) < Real.arccos (x i) := fun i j hij =>
    Real.strictAntiOn_arccos (abs_le.1 ((h.abs_point_lt i).le.trans (by norm_num)))
      (abs_le.1 ((h.abs_point_lt j).le.trans (by norm_num))) (h.strictMono hij)
  choose ε hε using hε
  refine ⟨H.isFraming, hD, k, H.contMDiff, rfl, rfl, fun q hq => H.exists_frameGradient_ne_zero hq,
    fun _ => ϑ, fun _ => ψ, fun _ => ϑ', fun _ => ψ', fun _ => 3 / 4, fun _ => 1 / 4, hl, hu,
    ⟨ε, fun _ => 0, fun _ => 0, fun i => lowerAngle (x i), fun i => upperAngle (x i),
      fun i => ⟨⟨_, ⟨(hs i).1, rfl⟩, (hs i).2, (hmeet i).symm⟩, hε i, hperp i, hcount i⟩,
      fun i j hij => ?_, fun i j z w hzw => ?_, fun i => ⟨?_, fun j => ?_⟩,
      fun i => ⟨?_, fun j => ?_⟩⟩,
    H.exists_isIndexTwoChart h.toIsTwist⟩
  · have h1 : lowerCircle 0 (Circle.exp (lowerAngle (x i))) =
        lowerCircle 0 (Circle.exp (lowerAngle (x j))) :=
      H.injOn_fst (by simp [height_lowerCircle]) (by simp [height_lowerCircle]) hij
    exact h.strictMono.injective (by rw [← hcos i, h1, hcos j])
  · have h1 : lowerCircle i z = twist G (upperCircle j w) :=
      H.injOn_fst (by simp [height_lowerCircle]) (by simp [height_upperCircle])
        (hzw.trans (H.snd_eq _ (by simp [height_upperCircle])))
    obtain ⟨m, rfl⟩ := exists_eq_lowerAngle h h1
    exact ⟨m, rfl⟩
  · exact (List.pairwise_lt_finRange d).imp fun {i j} hij => by
      simpa only [lowerAngle] using sub_lt_sub_left (harc i j hij) _
  · simp [Subsingleton.elim i 0]
  · exact (List.pairwise_lt_finRange d).imp fun {i j} hij => by
      simpa only [upperAngle] using sub_lt_sub_left (harc i j hij) _
  · simp [Subsingleton.elim i 0]

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
