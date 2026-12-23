/-
The direction of a tangent vector of the Heegaard surface against the combing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding

/-!
# Directions against the combing

The rotation of a framing along a circle of the Heegaard surface is the angle from the combing, the
projection of the first vector of the frame, to the velocity of the circle. Away from the zeros of
the combing the tangent planes of the surface are in this way identified with the plane.

## Main definitions

* `combingTurn F h p V`: the direction against the combing of the vector with the coordinates `V`.
* `frameImage F G w x`: the coordinates of the image of `w` under the differential of `G` at `x`.

## Main results

* `combingTurn_ne_zero`: it does not vanish away from the zeros of the combing.
* `im_combingTurn_mul_conj_ne_zero`: independent vectors have independent directions.
* `frameVelocity_eq_frameImage_of_eventuallyEq`: velocities of circles are such images.
* `continuous_combingTurn_frameImage`: the directions of the images are continuous.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {p : M}
  {V W : EuclideanSpace ℝ (Fin 3)}

/-- The direction against the combing, as a vector of the plane, of the tangent vector at `p` with
the coordinates `V` in the frame. -/
noncomputable def combingTurn (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (h : M → ℝ) (p : M) (V : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨V 0 * √(∑ i, frameGradient F h p i ^ 2),
    V 1 * frameGradient F h p 2 - V 2 * frameGradient F h p 1⟩

/-- The direction is linear. -/
theorem combingTurn_smul_add_smul (a b : ℝ) :
    combingTurn F h p (a • V + b • W) = a * combingTurn F h p V + b * combingTurn F h p W := by
  apply Complex.ext
  · simp [combingTurn]
    ring
  · simp [combingTurn]
    ring

/-- Tangent vectors of the surface have a direction away from the zeros of the combing. -/
theorem combingTurn_ne_zero (hV : V ≠ 0) (hVN : ∑ i, V i * frameGradient F h p i = 0)
    (hp : ¬IsCombingZero F h p) : combingTurn F h p V ≠ 0 := by
  intro h0
  have h1 : V 0 * √(∑ i, frameGradient F h p i ^ 2) = 0 := congrArg Complex.re h0
  have h2 : V 1 * frameGradient F h p 2 - V 2 * frameGradient F h p 1 = 0 := congrArg Complex.im h0
  rw [Fin.sum_univ_three] at hVN
  have hpos : 0 < frameGradient F h p 1 ^ 2 + frameGradient F h p 2 ^ 2 := by
    by_contra hle
    refine hp ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (frameGradient F h p 1),
      sq_nonneg (frameGradient F h p 2)]
  have h3 : V 0 = 0 := (mul_eq_zero.1 h1).resolve_right (Real.sqrt_pos.2 (by
    rw [Fin.sum_univ_three]
    nlinarith [sq_nonneg (frameGradient F h p 0)])).ne'
  rw [h3, zero_mul, zero_add] at hVN
  have h4 : V 1 * (frameGradient F h p 1 ^ 2 + frameGradient F h p 2 ^ 2) = 0 := by
    linear_combination frameGradient F h p 1 * hVN + frameGradient F h p 2 * h2
  have h5 : V 2 * (frameGradient F h p 1 ^ 2 + frameGradient F h p 2 ^ 2) = 0 := by
    linear_combination frameGradient F h p 2 * hVN - frameGradient F h p 1 * h2
  refine hV ?_
  ext i
  fin_cases i
  exacts [h3, (mul_eq_zero.1 h4).resolve_right hpos.ne', (mul_eq_zero.1 h5).resolve_right hpos.ne']

/-- **Independent tangent vectors have independent directions.** -/
theorem im_combingTurn_mul_conj_ne_zero (hVW : LinearIndependent ℝ ![V, W])
    (hVN : ∑ i, V i * frameGradient F h p i = 0) (hWN : ∑ i, W i * frameGradient F h p i = 0)
    (hp : ¬IsCombingZero F h p) :
    (combingTurn F h p W * conj (combingTurn F h p V)).im ≠ 0 := by
  intro h0
  have hV0 : combingTurn F h p V ≠ 0 := combingTurn_ne_zero (hVW.ne_zero 0) hVN hp
  set r := (combingTurn F h p W * conj (combingTurn F h p V)).re /
    Complex.normSq (combingTurn F h p V) with hr
  have h1 : combingTurn F h p W = r * combingTurn F h p V := by
    have h2 : combingTurn F h p W * conj (combingTurn F h p V) =
        (combingTurn F h p W * conj (combingTurn F h p V)).re := Complex.ext rfl (by simpa using h0)
    have h3 := Complex.normSq_eq_conj_mul_self (z := combingTurn F h p V)
    have h4 : (Complex.normSq (combingTurn F h p V) : ℂ) ≠ 0 := by simpa using hV0
    rw [hr, Complex.ofReal_div, ← h2, h3]
    rw [h3] at h4
    field_simp
    rw [mul_div_cancel_right₀ _ (left_ne_zero_of_mul h4)]
  have h2 : combingTurn F h p ((-r) • V + (1 : ℝ) • W) = 0 := by
    rw [combingTurn_smul_add_smul, h1]
    push_cast
    ring
  have hne : (-r) • V + (1 : ℝ) • W ≠ 0 := fun h3 =>
    one_ne_zero (LinearIndependent.pair_iff.1 hVW _ _ h3).2
  refine combingTurn_ne_zero hne ?_ hp h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, hVN, hWN, mul_zero, add_zero]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {G : E → M}

/-- The coordinates in the frame of the image of the vector `w` under the differential of the map
`G`. -/
noncomputable def frameImage (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (G : E → M) (w x : E) : EuclideanSpace ℝ (Fin 3) :=
  (F (G x)).symm (mfderiv 𝓘(ℝ, E) I G x w)

omit [IsManifold I ∞ M] in
/-- The velocity of a circle which is near one point the image of a curve with the velocity `v`. -/
theorem frameVelocity_eq_frameImage_of_eventuallyEq {c : Circle → M} {q : ℝ → E} {v : E} {τ : ℝ}
    (hG : ContMDiff 𝓘(ℝ, E) I ∞ G) (hq : HasDerivAt q v τ)
    (hc : (fun s : ℝ => c (Circle.exp s)) =ᶠ[𝓝 τ] G ∘ q) :
    frameVelocity F c τ = frameImage F G v (q τ) := by
  have h1 := (((hG.mdifferentiableAt (x := q τ) (by simp)).hasMFDerivAt.comp τ
    hq.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hc).mfderiv
  have h2 : ∀ {p p' : M}, p = p' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F p).symm w = (F p').symm w := by
    rintro p _ rfl w
    rfl
  refine (h2 hc.eq_of_nhds _).trans (congrArg (F (G (q τ))).symm ?_)
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h1).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, E) I G (q τ)) (one_smul ℝ v)

omit [IsManifold I ∞ M] in
/-- The images are linear. -/
theorem frameImage_smul (r : ℝ) (w x : E) : frameImage F G (r • w) x = r • frameImage F G w x :=
  (congrArg (F (G x)).symm ((mfderiv 𝓘(ℝ, E) I G x).map_smul r w)).trans
    ((F (G x)).symm.map_smul r _)

/-- **The images of a vector under the differentials of a smooth map** depend continuously on the
point. -/
theorem continuous_frameImage (hF : IsFraming o F) (hG : ContMDiff 𝓘(ℝ, E) I ∞ G) (w : E) :
    Continuous (frameImage F G w) := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, E) I G) := hG.continuous_tangentMap (by simp)
  have h2 : Continuous fun x : E => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp (Continuous.prodMk_left w)
  exact hF.continuous_symm.comp (h1.comp h2)

omit [IsManifold I ∞ M] in
/-- Vectors in the surface `h = 0` are orthogonal to its normal. -/
theorem sum_frameImage_mul_frameGradient (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hG : ContMDiff 𝓘(ℝ, E) I ∞ G) (h0 : ∀ x, h (G x) = 0) (w x : E) :
    ∑ i, frameImage F G w x i * frameGradient F h (G x) i = 0 := by
  refine (mfderiv_eq_sum_frameGradient F h (G x) _).symm.trans ?_
  have h1 := mfderiv_comp x (g := h) (f := G) (hh.mdifferentiableAt (by simp))
    (hG.mdifferentiableAt (by simp))
  rw [show h ∘ G = fun _ => (0 : ℝ) from funext h0, mfderiv_const] at h1
  exact (congrArg (fun L : E →L[ℝ] ℝ => L w) h1).symm

/-- The directions of the images against the combing are continuous. -/
theorem continuous_combingTurn_frameImage (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hG : ContMDiff 𝓘(ℝ, E) I ∞ G) (w : E) :
    Continuous fun x => combingTurn F h (G x) (frameImage F G w x) := by
  have h1 : ∀ i : Fin 3, Continuous fun x => frameImage F G w x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_frameImage hF hG w)
  have h2 : ∀ i : Fin 3, Continuous fun x => frameGradient F h (G x) i := fun i =>
    (continuous_frameGradient hF hh i).comp hG.continuous
  exact continuous_complex_mk ((h1 0).mul (continuous_finsetSum _ fun i _ => (h2 i).pow 2).sqrt)
    (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1)))

end FurtherProofs.KuperbergFramed
