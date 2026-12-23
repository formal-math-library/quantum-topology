/-
A field with rays that one of the discs of the round circle touches.
-/
import Canon.Lemmas.KnotContact.DiscWeight.NormalField
import Canon.Lemmas.KnotContact.DiscWeight.OppositeRays

/-!
# A disc that touches the rays of a field

The opposite directions of the skew lines are bent in their first coordinate.  One of the discs over
a diameter of the round circle still meets the rays of this field, but it is not transverse to them
any more.  A field normal to the bent one pushes the circle off to curves that link it `-1` times.

## Main results

* `Supplements.exists_pos_forall_lk_touchingNormal`
* `Supplements.not_transverse_touchingField`
-/

open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Supplements

open KnotContact

/-- A function with the value `1 / 2` and the slope `-3 / 2` at `1 / 2`. -/
def bend (x : ℝ) : ℝ :=
  x - 5 / 2 * (x - 1 / 2) / (1 + 4 * (x - 1 / 2) ^ 2)

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_id.sub (ContDiff.div (by fun_prop) (by fun_prop) fun x => by positivity)

theorem hasDerivAt_bend : HasDerivAt bend (-3 / 2) (1 / 2) := by
  have h := (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)
  refine ((hasDerivAt_id _).sub ((h.const_mul (5 / 2)).div (((h.pow 2).const_mul 4).const_add 1)
    (by norm_num))).congr_deriv ?_
  norm_num

/-- The bent field. -/
def touchingField (q : Space) : Space :=
  -!₂[bend (lineField q 0), lineField q 1, 1]

theorem contDiff_touchingField : ContDiff ℝ ∞ touchingField := by
  have h := contDiff_euclidean.1 contDiff_lineField
  refine ContDiff.neg (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [contDiff_bend.comp (h 0), h 1, contDiff_const]

/-- A field normal to the bent one. -/
def touchingNormal (q : Space) : Space :=
  !₂[1, 0, -bend (lineField q 0)]

theorem contDiff_touchingNormal : ContDiff ℝ ∞ touchingNormal := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const, contDiff_const,
    (contDiff_bend.comp (contDiff_euclidean.1 contDiff_lineField 0)).neg]

/-- It pushes the round circle off to curves that link it `-1` times. -/
theorem exists_pos_forall_lk_touchingNormal : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
    Knot.lk (Knot.unknot 0)
      (fun s => Knot.unknot 0 s + ε • touchingNormal (Knot.unknot 0 s)) = -1 := by
  have hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => Knot.unknot 0 p.2 :=
    (Knot.unknot.contDiff 0).comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  set V : ℝ → ℝ → Space := fun u s =>
    (1 - Real.smoothTransition u) • touchingNormal (Knot.unknot 0 s) +
      Real.smoothTransition u • lineNormal (Knot.unknot 0 s) with hV
  have hi (u s : ℝ) : LinearIndependent ℝ ![deriv (Knot.unknot 0) s, V u s] := by
    refine (LinearIndependent.pair_iff' (Knot.unknot.deriv_ne_zero 0 s)).2 fun a ha => ?_
    have h0 := congrArg (fun v : Space => v 0) ha
    have h1 := congrArg (fun v : Space => v 1) ha
    have h2 := congrArg (fun v : Space => v 2) ha
    rw [show deriv (Knot.unknot 0) s = !₂[-Real.sin s, Real.cos s, 0] from
      (Knot.hasDerivAt_unknotCurve s).deriv] at h0 h1 h2
    simp [hV, touchingNormal, lineNormal, lineField_circle] at h0 h1 h2
    have hc : Real.cos s = 0 := h1.resolve_left fun h => by simp [h] at h0
    have hu := Real.smoothTransition.nonneg u
    have hu' := Real.smoothTransition.le_one u
    have hb : bend (-1) = -5 / 8 ∧ bend 1 = 3 / 8 := by norm_num [bend]
    rcases sq_eq_one_iff.1 ((Real.sin_sq_add_cos_sq s).symm.trans (by rw [hc]; ring)).symm with
      h | h <;> rw [h] at h2 <;> norm_num [hb] at h2 <;> linarith
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_lk_eq_of_family (K := Knot.unknot) (V := V)
    (((contDiff_const.sub hσ).smul (contDiff_touchingNormal.comp hK)).add
      (hσ.smul (contDiff_lineNormal.comp hK)))
    (fun u s => by simp only [hV, Knot.unknot.periodic 0 s]) hi
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε => ?_⟩
  have := h ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  simp only [hV, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, zero_add] at this
  rw [this, lk_lineNormal hε.1 (hε.2.trans_le (min_le_right _ _))]

/-- One of the discs touches the rays of the bent field. -/
theorem not_transverse_touchingField :
    ¬ Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (discInterior (-1) (-1))
      fun b : ℝ × Space => ((b.2, Real.exp b.1 • touchingField b.2) : Phase) := by
  -- the half turn carries the rays to these ones
  set w : Space → Space := fun q => !₂[-bend (-lineField q 0), lineField q 1, 1]
  have hw : phaseTurn.toDiffeomorph ∘
      (fun b : ℝ × Space => ((b.2, Real.exp b.1 • touchingField b.2) : Phase)) =
        (fun b => (b.2, Real.exp b.1 • w b.2)) ∘ rayTurn.toDiffeomorph := by
    funext b
    refine Prod.ext rfl ?_
    show axisTurn (Real.exp b.1 • touchingField b.2) = Real.exp b.1 • w (axisTurn b.2)
    rw [map_smul]
    congr 1
    simp only [w, lineField_axisTurn]
    rw [axisTurn_apply, axisTurn_apply]
    ext i
    fin_cases i <;> simp [touchingField]
  intro h
  replace h := (Manifold.transverse_iff_of_diffeomorph (phaseTurn_comp_discInterior (-1) (-1))
    hw).1 h
  rw [neg_neg] at h
  have h0 : w meetPoint.2 = meetVector :=
    eq_vec (by norm_num [w, meetPoint_apply, meetVector, bend])
      (by simp [w, meetPoint_apply, meetVector]) rfl
  have hL (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp meetPoint.2
    (contDiff_lineField.differentiable (by simp) meetPoint.2).hasFDerivAt
  have hL0 := (hasDerivAt_bend.comp_hasFDerivAt_of_eq _ (hL 0).neg
    (by norm_num [meetPoint_apply, meetVector])).neg
  obtain ⟨w', hw'⟩ : DifferentiableAt ℝ w meetPoint.2 := differentiableAt_euclidean.2 fun i => by
    fin_cases i
    exacts [hL0.differentiableAt, (hL 1).differentiableAt, differentiableAt_const _]
  have hi (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp meetPoint.2 hw'
  have key := intersectionSign_discInterior_of_hasFDerivAt rfl (t := -3 / 2) hw' h0 fun p =>
    eq_vec ((DFunLike.congr_fun ((hi 0).unique hL0) p).trans (by simp))
      (DFunLike.congr_fun ((hi 1).unique (hL 1)) p)
      (DFunLike.congr_fun ((hi 2).unique (hasFDerivAt_const (1 : ℝ) _)) p)
  rw [show (2 * (-3 / 2) + 3 : ℝ) = 0 by norm_num, sign_zero, SignType.coe_zero] at key
  rcases h.intersectionSign_eq_one_or _ _ _ (by simp) (discInterior_zero.trans (by
    rw [lineRay, meetPoint_apply.2, h0])) with h | h <;> rw [key] at h <;> norm_num at h

end Supplements
