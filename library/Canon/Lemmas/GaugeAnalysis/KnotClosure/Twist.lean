/-
Twists of the closure of the exterior of a knot by an annulus.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Inclusions
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# Twists of the closure of the exterior of a knot by an annulus

A twist of the annulus by whole turns, times the interval, extends by the identity of the exterior
to a diffeomorphism of the closed manifold.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.twistClosed`: the diffeomorphism.
* `GaugeAnalysis.KnotClosure.twistClosed_inclM`, `GaugeAnalysis.KnotClosure.twistClosed_inclT`: its values
  on the exterior and on the thickened annulus.
* `GaugeAnalysis.KnotClosure.surfaceDual_twistClosed`, `GaugeAnalysis.KnotClosure.preserves_twistClosed`: it
  keeps the surface and the orientation.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior (Shell)
open Surface.AnnulusTwist (twist twist_apply profile profile_of_ge profile_of_le contDiff_profile)

attribute [local instance] finrank_real_complex_fact'

/-- The angle by which a twist of the annulus by `k` turns moves the points over `a`. -/
private def turn (k : ℤ) (a : Circle) : Circle :=
  Circle.exp (2 * π * k * profile (Complex.arg (-a : ℂ) / π + 1 / 2))

/-- The twist fixes the half where the exterior is. -/
private theorem turn_eq_one (k : ℤ) {a : Circle} (ha : 0 ≤ (a : ℂ).re) : turn k a = 1 := by
  have h1 : π / 2 ≤ |Complex.arg (-a : ℂ)| := not_lt.1 fun h => by
    rcases Complex.abs_arg_lt_pi_div_two_iff.1 h with h | h
    · rw [Complex.neg_re] at h
      linarith
    · exact a.coe_ne_zero (neg_eq_zero.1 h)
  unfold turn
  rcases le_abs.1 h1 with h | h
  · have h2 : 1 / 2 ≤ Complex.arg (-a : ℂ) / π := by rw [le_div_iff₀ pi_pos]; linarith
    rw [profile_of_ge (by linarith), mul_one, mul_comm, Circle.exp_int_mul_two_pi]
  · have h2 : Complex.arg (-a : ℂ) / π ≤ -(1 / 2) := by rw [div_le_iff₀ pi_pos]; linarith
    rw [profile_of_le (by linarith), mul_zero, Circle.exp_zero]

/-- The twist on the half where the annulus is. -/
private theorem turn_exp (k : ℤ) (s : unitInterval) :
    turn k (Circle.exp (π / 2 * (1 + 2 * (s : ℝ)))) = Circle.exp (2 * π * k * profile s) := by
  have h1 : (-(Circle.exp (π / 2 * (1 + 2 * (s : ℝ))) : ℂ)) = Circle.exp (π * s - π / 2) := by
    rw [show π / 2 * (1 + 2 * (s : ℝ)) = π * s - π / 2 + π by ring, Circle.exp_add, Circle.coe_mul,
      Circle.coe_exp π, Complex.exp_pi_mul_I]
    ring
  have h2 := mul_nonneg pi_pos.le s.2.1
  have h3 := mul_le_of_le_one_right pi_pos.le s.2.2
  rw [turn, h1, Circle.arg_exp (by linarith [pi_pos]) (by linarith [pi_pos])]
  congr 3
  field_simp
  ring

/-- The angle depends smoothly on the point. -/
private theorem contMDiff_turn (k : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ (turn k) := by
  intro a
  by_cases ha : 0 < (a : ℂ).re
  · refine (contMDiffAt_const (c := (1 : Circle))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_subtype_val)).mem_nhds ha] with b hb
    exact turn_eq_one k (le_of_lt hb)
  · have hs : (-a : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      refine a.coe_ne_zero (Complex.ext ?_ (neg_eq_zero.1 (not_not.1 h2)))
      rw [Complex.zero_re]
      linarith
    have h1 : ContDiffAt ℝ ∞ Complex.arg (-a : ℂ) := by
      rw [show Complex.arg = fun z => (Complex.log z).im from
        funext fun z => (Complex.log_im z).symm]
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
    have h2 : ContDiffAt ℝ ∞
        (fun z : ℂ => 2 * π * k * profile (Complex.arg (-z) / π + 1 / 2)) a :=
      contDiffAt_const.mul (contDiff_profile.contDiffAt.comp (a : ℂ)
        (((h1.comp (a : ℂ) contDiff_neg.contDiffAt).div_const π).add contDiffAt_const))
    exact contMDiff_circleExp.contMDiffAt.comp a
      (h2.contMDiffAt.comp a contMDiff_coe_sphere.contMDiffAt)

private theorem turn_mul_turn (k : ℤ) (a : Circle) : turn k a * turn (-k) a = 1 := by
  rw [turn, turn, ← Circle.exp_add, ← Circle.exp_zero]
  congr 1
  push_cast
  ring

/-- The twist of the torus piece. -/
private def twistPiece (k : ℤ) (y : piece) : piece :=
  ⟨torusPoint (torusCoord 0 y.1 * turn k (torusCoord 1 y.1)) (torusCoord 1 y.1) (torusCoord 2 y.1),
    by
    rintro ⟨⟨p, z⟩, ⟨-, hz⟩, e⟩
    refine y.2 ⟨(torusCoord 0 y.1, z), ⟨trivial, hz⟩, ?_⟩
    have h1 := congrArg (torusCoord 1) e
    have h2 := congrArg (torusCoord 2) e
    simp only [squareInTorus, torusCoord_one, torusCoord_two] at h1 h2 ⊢
    rw [h1, h2, torusPoint_torusCoord]⟩

private theorem twistPiece_of_nonneg (k : ℤ) {y : piece} (hy : 0 ≤ (torusCoord 1 y.1 : ℂ).re) :
    twistPiece k y = y := by
  refine Subtype.ext ?_
  show torusPoint (torusCoord 0 y.1 * turn k (torusCoord 1 y.1)) _ _ = _
  rw [turn_eq_one k hy, mul_one, torusPoint_torusCoord]

private theorem twistPiece_twistPiece (k : ℤ) (y : piece) :
    twistPiece (-k) (twistPiece k y) = y := by
  refine Subtype.ext ?_
  simp only [twistPiece, torusCoord_zero, torusCoord_one, torusCoord_two]
  rw [mul_assoc, turn_mul_turn, mul_one, torusPoint_torusCoord]

private theorem contMDiff_twistPiece (k : ℤ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (twistPiece k) := by
  refine Manifold.contMDiff_opens_iff.2 fun y => ?_
  have h (i : Fin 3) : ContMDiffAt (𝓡 3) (𝓡 1) ∞ (fun z : piece => torusCoord i z.1) y :=
    (contMDiff_torusCoord i).contMDiffAt.comp y (contMDiff_subtype_val y)
  exact contMDiffAt_torusPoint ((h 0).mul ((contMDiff_turn k).contMDiffAt.comp y (h 1))) (h 1) (h 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

private theorem inl_eq_inr_twistPiece (k : ℤ) :
    ∀ x ∈ (gluing T).U, (gluing T).inl x = (gluing T).inr (twistPiece k ((gluing T).σ x)) :=
  fun _ hx => ((gluing T).inr_σ hx).symm.trans
    (congrArg (gluing T).inr (twistPiece_of_nonneg k (le_of_lt (toPiece_mem T hx).1)).symm)

/-- The twist of the closed manifold, as a map. -/
private def twistFun (k : ℤ) : Closed T → Closed T :=
  (gluing T).desc (gluing T).inl fun y => (gluing T).inr (twistPiece k y)

private theorem twistFun_inr (k : ℤ) (y : piece) :
    twistFun T k ((gluing T).inr y) = (gluing T).inr (twistPiece k y) :=
  (gluing T).desc_inr (inl_eq_inr_twistPiece T k) y

private theorem contMDiff_twistFun (k : ℤ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (twistFun T k) :=
  Manifold.OpenGluing.contMDiff_desc (isSmooth_gluing T) (inl_eq_inr_twistPiece T k)
    ((gluing T).contMDiff_inl (isSmooth_gluing T))
    (((gluing T).contMDiff_inr (isSmooth_gluing T)).comp (contMDiff_twistPiece k))

private theorem twistFun_twistFun (k : ℤ) (p : Closed T) :
    twistFun T (-k) (twistFun T k p) = p := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · rfl
  · show twistFun T (-k) (twistFun T k ((gluing T).inr y)) = (gluing T).inr y
    rw [twistFun_inr, twistFun_inr, twistPiece_twistPiece]

/-- **The twist of the closed manifold** by `k` turns: it twists the annulus and fixes the
exterior. -/
def twistClosed (k : ℤ) : Closed T ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Closed T where
  toFun := twistFun T k
  invFun := twistFun T (-k)
  left_inv := twistFun_twistFun T k
  right_inv p := by simpa using twistFun_twistFun T (-k) p
  contMDiff_toFun := contMDiff_twistFun T k
  contMDiff_invFun := contMDiff_twistFun T (-k)

variable {T}

/-- The twist fixes the exterior. -/
theorem twistClosed_inclM (k : ℤ) (x : Shell T) : twistClosed T k (inclM x) = inclM x := by
  rcases mem_exteriorInterior_or x with hx | ⟨t, w, hw, hx⟩
  · rw [inclM, dif_pos hx]
    rfl
  · rw [inclM_of_norm_eq hw hx]
    refine (twistFun_inr T k _).trans (congrArg _ (twistPiece_of_nonneg k ?_))
    rw [hx, coe_toPiece_boundary hw, squareInTorus, torusCoord_one, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    have h1 := (squarePoint_mem one_pos le_rfl (circle_re_sq_add (Circle.exp t))).1
    obtain ⟨h2, h3⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

/-- On the thickened annulus the twist is that of the annulus. -/
theorem twistClosed_inclT (k : ℤ) (q : Icc (-1 : ℝ) 1 × Circle × unitInterval) :
    twistClosed T k (inclT q) = inclT (q.1, twist k q.2) := by
  refine (twistFun_inr T k _).trans (congrArg _ (Subtype.ext ?_))
  simp only [twistPiece, annulusPoint, torusCoord_zero, torusCoord_one, torusCoord_two, turn_exp,
    twist_apply]

/-- The twist keeps the surface of the closure. -/
theorem surfaceDual_twistClosed (k : ℤ) (p : Closed T) :
    surfaceDual T (twistClosed T k p) = surfaceDual T p := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · rfl
  · have h (y : piece) : surfaceDual T ((gluing T).inr y) = innerDual y.1 :=
      glueFun_inr T (fun x hx => innerDual_toPiece T hx) y
    have h1 : torusCoord 1 (twistPiece k y).1 = torusCoord 1 y.1 := torusCoord_one _ _ _
    have h2 : torusCoord 2 (twistPiece k y).1 = torusCoord 2 y.1 := torusCoord_two _ _ _
    refine (congrArg (surfaceDual T) (twistFun_inr T k y)).trans
      ((h _).trans (Eq.trans ?_ (h y).symm))
    classical
    refine if_congr ?_ ?_ (by rw [h2])
    · simp only [openSquare, mem_ofPred_eq, h1, h2]
    · rw [squareCoord, squareCoord, h1, h2]

/-- The twist keeps the orientation. -/
theorem preserves_twistClosed [PreconnectedSpace (Closed T)] (k : ℤ)
    (o : Manifold.Orientation (𝓡 3) (Closed T)) : o.Preserves o (twistClosed T k) := by
  have h : twistClosed T k =ᶠ[𝓝 ((gluing T).inl (basePoint T))] id := by
    filter_upwards [(gluing T).isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self _)]
    rintro _ ⟨x, rfl⟩
    rfl
  exact fun q => ((o.preservesAt_id _).congr_of_eventuallyEq h.symm
    ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun y _ => (twistClosed T k).isLocalDiffeomorph y) trivial trivial

end GaugeAnalysis.KnotClosure

end
