/-
A full turn of the Hopf link: a track that is isotopic to the cylinder only if the isotopy may move
the ends.
-/
import Canon.Lemmas.Knot.Cobordism.FullTurn.HopfFrames
import Canon.Lemmas.Knot.Cobordism.SwapTrack
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# The track of a full turn of the Hopf link

A full turn of three-space about an axis carries the Hopf link to itself.  Both the cylinder over
the link and the track of the turn are link cobordisms from the Hopf link to itself, and the
diffeomorphism of space-time that turns each level carries the first onto the second with its
orientation.  It fixes all points of height at most `0` or at least `1`, and it is joined to the
identity by diffeomorphisms that fix the points of height at most `0`.  No isotopy that fixes both
ends carries one cobordism onto the other: together with the turn it would give a diffeomorphism
that keeps the cylinder and turns the frames along a line of it once around.

## Main results

* `Knot.FullTurn.exists_not_isotopicB`: the two cobordisms are not isotopic relative to both ends,
  though a diffeomorphism that fixes both ends carries one onto the other.
-/

open scoped Manifold ContDiff
open Set Matrix FieldTheoryResults.FramedCurves FurtherNotions.SpinReduction

noncomputable section

namespace Knot

namespace FullTurn

/-- The rotation of space by the angle `2 π a` about the first axis. -/
def turn (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, Real.cos (2 * Real.pi * a) * x 1 - Real.sin (2 * Real.pi * a) * x 2,
    Real.sin (2 * Real.pi * a) * x 1 + Real.cos (2 * Real.pi * a) * x 2]

/-- Rotations about one axis compose by adding the angles. -/
theorem turn_turn (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    turn a (turn b x) = turn (a + b) x := by
  ext j
  fin_cases j <;> simp [turn, mul_add, Real.cos_add, Real.sin_add] <;> ring

/-- The rotations by the angles `0` and `2 π` are the identity. -/
theorem turn_zero_one (x : EuclideanSpace ℝ (Fin 3)) : turn 0 x = x ∧ turn 1 x = x := by
  constructor <;> ext j <;> fin_cases j <;> simp [turn]

/-- The motion by the rotations about the first axis, a full turn from the time `0` to `1`. -/
def motion : AmbientMotion where
  toFun := turn
  invFun a := turn (-a)
  contDiff_toFun := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [turn] <;> fun_prop
  contDiff_invFun := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [turn] <;> fun_prop
  left_inv a x := by rw [turn_turn, neg_add_cancel, (turn_zero_one x).1]
  right_inv a x := by rw [turn_turn, add_neg_cancel, (turn_zero_one x).1]
  map_zero x := (turn_zero_one x).1

/-- The surface swept out by the Hopf link during a full turn. -/
def turned : LinkCobordism hopfLink hopfLink := motion.track fun _ _ => (turn_zero_one _).2

/-- The diffeomorphism that turns each level. -/
def levelTurn (u : ℝ) : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  motion.levelDiffeo LinkCobordism.contDiff_trackProfile u

/-- The values of the diffeomorphism that turns each level. -/
theorem levelTurn_apply (u : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    levelTurn u p = (turn (u * LinkCobordism.trackProfile p.2) p.1, p.2) := rfl

/-- The full turn fixes the points of height at most `0` or at least `1`. -/
theorem levelTurn_one_of_height {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 ≤ 0 ∨ 1 ≤ p.2) :
    levelTurn 1 p = p := by
  rw [levelTurn_apply, one_mul]
  rcases hp with hp | hp
  · rw [LinkCobordism.trackProfile_of_le (by linarith), (turn_zero_one _).1]
  · rw [LinkCobordism.trackProfile_of_ge (by linarith), (turn_zero_one _).2]

/-- The rotations fix the points of the first axis. -/
theorem levelTurn_ray (t : ℝ) : levelTurn 1 (ray 0, t) = (ray 0, t) := by
  rw [levelTurn_apply]
  refine Prod.ext ?_ rfl
  ext j
  fin_cases j <;> simp [turn, ray]

/-- The differential of the full turn at the points over the first axis. -/
theorem matrixOf_fderiv_levelTurn (t : ℝ) : matrixOf (fderiv ℝ (levelTurn 1) (ray 0, t)) =
    planeRotation 2 0 (Circle.exp (2 * Real.pi * LinkCobordism.trackProfile t)) := by
  set a := LinkCobordism.trackProfile t with ha
  have hd := ((levelTurn 1).contDiff.differentiable (by simp) (ray 0, t)).hasFDerivAt
  have key : ∀ v w : EuclideanSpace ℝ (Fin 3) × ℝ,
      (∀ s : ℝ, levelTurn 1 ((ray 0, t) + s • v) = (ray 0, t) + s • w) →
        fderiv ℝ (levelTurn 1) (ray 0, t) v = w := fun v w h => by
    have h1 : HasDerivAt (fun s : ℝ => (ray 0, t) + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ray 0, t)
    have h2 : HasDerivAt (fun s : ℝ => (ray 0, t) + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (ray 0, t)
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (ray 0, t) + s • v) 0
      (by simpa using hd) h1
    rw [show levelTurn 1 ∘ (fun s : ℝ => (ray 0, t) + s • v) = fun s : ℝ => (ray 0, t) + s • w from
      funext h] at h3
    exact h3.unique h2
  ext i j
  rw [matrixOf_apply, key _ (coords.symm fun i => planeRotation 2 0 _ i j) ?_,
    coords.apply_symm_apply]
  intro s
  rw [levelTurn_apply, one_mul]
  refine Prod.ext (PiLp.ext fun k => ?_) ?_
  · fin_cases j <;> fin_cases k <;>
      simp [coords, turn, ray, planeRotation_apply, Complex.exp_re, Complex.exp_im, ← ha] <;> ring
  · fin_cases j <;> simp [coords, planeRotation_apply]

/-- **No isotopy relative to both ends undoes the full turn.** -/
theorem not_isotopicB : ¬ turned.IsotopicB (LinkCobordism.cylinder hopfLink) := by
  rintro ⟨ψ, hψ, hψ0, hfix, him, -⟩
  -- the isotopy does not turn the frames along the line
  set D : ℝ × ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun x => matrixOf (fderiv ℝ (ψ x.1) (ray 0, x.2))
    with hD
  have hDc : Continuous D := by
    refine continuous_matrixOf.comp ?_
    have h1 : (fun x : ℝ × ℝ => fderiv ℝ (ψ x.1) (ray 0, x.2)) = fun x =>
        (fderiv ℝ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) (x.1, ray 0, x.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) := funext fun x =>
      ((hψ.differentiable (by simp) (x.1, ray 0, x.2)).hasFDerivAt.comp (ray 0, x.2)
        (hasFDerivAt_prodMk_right x.1 (ray 0, x.2))).fderiv
    rw [h1]
    exact ((hψ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_comp continuous_const
  have hD1 : ∀ u t, t ≤ 0 ∨ 1 ≤ t → D (u, t) = 1 := fun u t ht => by
    simp only [hD]
    rw [fderiv_eq_id (ψ u).contDiff (hfix u) ht, matrixOf_id]
  have hD0 : ∀ t, D (0, t) = 1 := fun t => by
    have h1 : (ψ 0 : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) = id :=
      funext hψ0
    simp only [hD]
    rw [h1, fderiv_id, matrixOf_id]
  have hDp : ∀ x, D x ∈ DetPos (Fin 4) := pos_of_ne_zero (X := ℝ × ℝ) (f := fun x => (D x).det)
    hDc.matrix_det (fun x => det_matrixOf_fderiv_ne_zero (ψ x.1) _) (x₀ := (0, 0))
    (by rw [hD0, det_one]; exact one_pos)
  have h1 : HasTurning (fun t => D (1, t)) 1 :=
    HasTurning.of_homotopy_of_ends hDc hDp
      (Or.inl fun s => by simp only [hD1 _ 1 (Or.inr le_rfl), hD1 _ 0 (Or.inl le_rfl), and_self])
      (s := 0) (by simpa only [hD0] using hasTurning_const_one) 1
  -- followed by the full turn it does
  have h2 := h1.mul_planeRotation (fun t => hDp (1, t)) (i := 2) (j := 0) (by decide)
  have hθ : Continuous LinkCobordism.trackProfile := LinkCobordism.contDiff_trackProfile.continuous
  have h3 := HasTurning.of_homotopy_of_ends
    (H := fun x : ℝ × ℝ => D (1, x.2) * planeRotation 2 0 (Circle.exp (2 * Real.pi *
      ((1 - x.1) * projIcc (0 : ℝ) 1 zero_le_one x.2 + x.1 * LinkCobordism.trackProfile x.2))))
    ((hDc.comp (by fun_prop)).matrix_mul ((continuous_planeRotation 2 0).comp
      (Circle.exp.continuous.comp (continuous_const.mul
        (((continuous_const.sub continuous_fst).mul
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))).add
            (continuous_fst.mul (hθ.comp continuous_snd)))))))
    (fun x => by
      show (0 : ℝ) < det _
      rw [det_mul]
      exact mul_pos (hDp _) (det_planeRotation_pos (by decide) _))
    (Or.inl fun s => by
      simp [LinkCobordism.trackProfile_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
        LinkCobordism.trackProfile_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)])
    (s := 0) (by
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact h2) 1
  -- but the composite keeps the cylinder
  set φ := (levelTurn 1).trans (ψ 1) with hφ
  have him' : φ '' (LinkCobordism.cylinder hopfLink).carrier =
      (LinkCobordism.cylinder hopfLink).carrier :=
    calc φ '' (LinkCobordism.cylinder hopfLink).carrier =
          ψ 1 '' (levelTurn 1 '' (LinkCobordism.cylinder hopfLink).carrier) :=
          image_comp (ψ 1) (levelTurn 1) _
      _ = ψ 1 '' turned.carrier := congrArg (ψ 1 '' ·)
          (motion.image_levelDiffeo hopfLink LinkCobordism.contDiff_trackProfile)
      _ = (LinkCobordism.cylinder hopfLink).carrier := him
  have h4 : HasTurning (fun t => matrixOf (fderiv ℝ φ (ray 0, t))) 1 :=
    hasTurning_one (fun p hp => by
      show ψ 1 (levelTurn 1 p) = p
      rw [levelTurn_one_of_height hp, hfix 1 p hp]) fun p => by
        show φ p ∈ (LinkCobordism.cylinder hopfLink).carrier ↔
          p ∈ (LinkCobordism.cylinder hopfLink).carrier
        conv_lhs => rw [← him']
        exact φ.injective.mem_set_image
  have h5 : ∀ t, matrixOf (fderiv ℝ φ (ray 0, t)) = D (1, t) *
      planeRotation 2 0 (Circle.exp (2 * Real.pi * LinkCobordism.trackProfile t)) := fun t => by
    have h6 := ((ψ 1).contDiff.differentiable (by simp) (levelTurn 1 (ray 0, t))).hasFDerivAt.comp
      (ray 0, t) ((levelTurn 1).contDiff.differentiable (by simp) (ray 0, t)).hasFDerivAt
    have h7 : fderiv ℝ φ (ray 0, t) = _ := h6.fderiv
    rw [h7, matrixOf_comp, matrixOf_fderiv_levelTurn, levelTurn_ray]
  simp only [h5] at h4
  simp only [sub_self, zero_mul, one_mul, zero_add, mul_one] at h3
  have h6 := h4.unique h3
  rw [← map_one (spinSign 4)] at h6
  exact absurd (spinSign_injective 4 h6) (by decide)

/-- A smooth family of diffeomorphisms that starts at the identity, fixes the bottom at all times
and the top at the time `1`, carries one link cobordism onto another one with its orientation at
the time `1`, and these cobordisms are not isotopic relative to both ends. -/
theorem exists_not_isotopicB :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (S S' : LinkCobordism L L)
      (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ u p, p.2 ≤ 0 → ψ u p = p) ∧ (∀ p, 1 ≤ p.2 → ψ 1 p = p) ∧
      ψ 1 '' S.carrier = S'.carrier ∧
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) ∧
      ¬ S.IsotopicB S' := by
  have hθ := LinkCobordism.contDiff_trackProfile
  refine ⟨hopfLink, LinkCobordism.cylinder hopfLink, turned, levelTurn,
    (motion.contDiff_toFun.comp
      ((contDiff_fst.mul (hθ.comp (contDiff_snd.comp contDiff_snd))).prodMk
        (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd),
    fun p => ?_, fun u p hp => ?_, fun p hp => levelTurn_one_of_height (Or.inr hp),
    motion.image_levelDiffeo hopfLink hθ, fun V φ hφ =>
      motion.isPositiveChart_levelDiffeo hopfLink hθ turned (fun _ _ => Iff.rfl) (fun _ => rfl) hφ,
    fun h => not_isotopicB h.symm⟩
  · rw [levelTurn_apply, zero_mul, (turn_zero_one _).1]
  · rw [levelTurn_apply, LinkCobordism.trackProfile_of_le (by linarith), mul_zero,
      (turn_zero_one _).1]

end FullTurn

end Knot
