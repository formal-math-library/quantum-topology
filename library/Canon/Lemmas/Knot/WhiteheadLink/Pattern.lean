/-
The Whitehead pattern and a meridian of the solid torus form a Whitehead link.
-/
import Canon.Knot.WhiteheadDouble
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.WhiteheadLink.Drawing

/-!
# The Whitehead clasp and a meridian of its solid torus

An unknotted solid torus of the 3-sphere is given by a zero-framed tube of an unknot that preserves
orientation.  The Whitehead clasp in this solid torus, together with a meridian of the solid torus,
is a Whitehead link: the meridian is tilted, the solid torus is laid along the round circle of the
plane, and the projection is drawn.

## Main results

* `Knot.WhiteheadLink.exists_isDiagramOfSphere_meridian`: the standard diagram of the link.
-/

open scoped Manifold ContDiff
open Real Diagram
open Metric (sphere)

noncomputable section

namespace Knot.WhiteheadLink

/-- The two curves in the coordinates of the solid torus. -/
def pattern (b : Bool) (i : Fin 2) (s : ℝ) : ℝ × ℂ :=
  (3 * π / 2 * abscissa i s, ⟨1 / 2 + ordinate i s / 4, rise b i s⟩)

/-- The second curve is the clasp. -/
theorem pattern_one (b : Bool) : pattern b 1 = whiteheadClasp b := by
  funext s
  simp [pattern, whiteheadClasp, abscissa, ordinate, rise]

/-- The first curve is a circle around the point `1 / 2` of the disc, tilted along the solid
torus. -/
theorem pattern_zero (b : Bool) (s : ℝ) : pattern b 0 s =
    (3 * π / 2 * (45 / 164 * sin s), 1 / 2 + 50 / 123 * Complex.exp (s * Complex.I)) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp only [pattern, ordinate, Matrix.cons_val_zero, Complex.add_re, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num
    ring
  · simp only [pattern, rise, Matrix.cons_val_zero, Complex.add_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num

/-- The two curves are smooth. -/
theorem contDiff_pattern (b : Bool) (i : Fin 2) : ContDiff ℝ ∞ (pattern b i) := by
  refine (contDiff_const.mul (contDiff_const.mul contDiff_sin)).prodMk (Clasp.contDiff_mk
    (contDiff_const.add ((contDiff_const.mul contDiff_cos).div_const _)) ?_)
  fin_cases i
  · exact contDiff_const.mul contDiff_sin
  · exact (contDiff_const.mul (contDiff_const.mul contDiff_id).sin).div_const _

/-- The points of the clasp are close to the point `1 / 2` of the disc. -/
theorem norm_whiteheadClasp_sub_le (b : Bool) (s : ℝ) :
    ‖(whiteheadClasp b s).2 - 1 / 2‖ ≤ 5 / 16 := by
  have h : sin s ^ 2 * cos s ^ 2 = (1 - cos s ^ 2) * cos s ^ 2 := by rw [sin_sq]
  refine (abs_le_of_sq_le_sq' (a := ‖(whiteheadClasp b s).2 - 1 / 2‖) ?_ (by norm_num)).2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [whiteheadClasp, Complex.sub_re, Complex.sub_im, sin_two_mul]
  cases b <;> norm_num <;> nlinarith [sq_nonneg (2 * cos s ^ 2 - 5 / 4)]

/-! ### Moving the first component -/

/-- The first component of a link moves in a tube and keeps off the second one. -/
theorem exists_isotopicB_of_tube {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {θ : ℝ × ℝ → ℝ}
    {w : ℝ × ℝ → ℂ} (hθ : ContDiff ℝ ∞ θ) (hw : ContDiff ℝ ∞ w)
    (hper : ∀ u s, T 0 (θ (u, s + 2 * π), w (u, s + 2 * π)) = T 0 (θ (u, s), w (u, s)))
    (hder : ∀ u ≤ 1, ∀ s, deriv (fun x => θ (u, x)) s ≠ 0 ∨ deriv (fun x => w (u, x)) s ≠ 0)
    (hinj : ∀ u ≤ 1, ∀ s t, T 0 (θ (u, s), w (u, s)) = T 0 (θ (u, t), w (u, t)) →
      ∃ n : ℤ, s - t = n * (2 * π))
    (hoff : ∀ u, 0 ≤ u → u ≤ 1 → ∀ s t, T 0 (θ (u, s), w (u, s)) ≠ L 1 t)
    (h0 : ∀ s, L 0 s = T 0 (θ (0, s), w (0, s))) :
    ∃ S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ s, S 0 s = T 0 (θ (1, s), w (1, s))) ∧ (∀ s, S 1 s = L 1 s) ∧ L.IsotopicB S := by
  have hσ1 := fun u : ℝ => smoothTransition.le_one u
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (smoothTransition p.1, p.2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hu : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E},
      ContDiff ℝ ∞ f → ∀ u, ContDiff ℝ ∞ fun s => f (u, s) :=
    fun hf u => hf.comp (contDiff_const.prodMk contDiff_id)
  let F : ℝ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 := fun u =>
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun i s => if i = 0 then
        T 0 (θ (smoothTransition u, s), w (smoothTransition u, s)) else L 1 s
      contMDiff' := fun i => by
        split_ifs
        · exact Tube.contMDiff_comp_curve (T.contMDiff 0) (hu hθ _) (hu hw _)
        · exact L.contMDiff 1
      periodic' := fun i s => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact hper _ s
        · exact L.periodic 1 s
      mfderiv_ne_zero' := fun i s => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact Tube.mfderiv_comp_ne_zero (T.contMDiff 0)
            ((hu hθ _).differentiable (by simp) s).hasDerivAt
            ((hu hw _).differentiable (by simp) s).hasDerivAt (hder _ (hσ1 u) s)
            (T.mfderiv_injective 0 _)
        · exact L.mfderiv_ne_zero 1 s
      injective' := fun i j s t h => by
        split_ifs at h with hi hj hj
        · exact ⟨hi.trans hj.symm, hinj _ (hσ1 u) s t h⟩
        · exact absurd h (hoff _ (smoothTransition.nonneg u) (hσ1 u) s t)
        · exact absurd h.symm (hoff _ (smoothTransition.nonneg u) (hσ1 u) t s)
        · exact ⟨by omega, (L.injective h).2⟩ }
  have hF : Link.IsSmoothFamily F := fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (T.contMDiff 0).comp ((Link.contMDiff_prod_iff_contDiff.2 (hθ.comp hσ)).prodMk
        (Link.contMDiff_prod_iff_contDiff.2 (hw.comp hσ)))
    · exact (L.contMDiff 1).comp contMDiff_snd
  refine ⟨F 1, fun s => ?_, fun s => rfl, (Link.IsotopicB.of_eq (Link.ext fun i s => ?_)).trans
    (Link.isotopic_of_isSmoothFamily hF 0 1)⟩
  · show T 0 (θ (smoothTransition 1, s), w (smoothTransition 1, s)) = _
    rw [smoothTransition.one]
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · show _ = T 0 (θ (smoothTransition 0, s), w (smoothTransition 0, s))
      rw [smoothTransition.zero, h0]
    · rfl

/-- The disc coordinate of the meridian on its way to the first curve. -/
def wayDisc (u s : ℝ) : ℂ := (u / 2 : ℝ) + (1 - 73 / 123 * u : ℝ) * Complex.exp (s * Complex.I)

/-- On its way the meridian keeps off the clasp. -/
theorem lt_norm_wayDisc_sub {u : ℝ} (h1 : u ≤ 1) (s : ℝ) :
    5 / 16 < ‖wayDisc u s - 1 / 2‖ := by
  have h2 : ‖((1 - 73 / 123 * u : ℝ) : ℂ) * Complex.exp (s * Complex.I)‖ = 1 - 73 / 123 * u := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have h3 : ‖((1 / 2 - u / 2 : ℝ) : ℂ)‖ = 1 / 2 - u / 2 := by
    rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (by linarith)]
  have h4 := norm_sub_norm_le (((1 - 73 / 123 * u : ℝ) : ℂ) * Complex.exp (s * Complex.I))
    ((1 / 2 - u / 2 : ℝ) : ℂ)
  rw [h2, h3] at h4
  have e : wayDisc u s - 1 / 2 = ((1 - 73 / 123 * u : ℝ) : ℂ) * Complex.exp (s * Complex.I) -
      ((1 / 2 - u / 2 : ℝ) : ℂ) := by
    simp only [wayDisc]
    push_cast
    ring
  rw [e]
  linarith

/-- The meridian moves to the first curve while the clasp stays. -/
theorem exists_isotopicB_pattern {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) (b : Bool) {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ s, L 0 s = T.meridian 0 0 s) (h1 : ∀ s, L 1 s = T 0 (whiteheadClasp b s)) :
    ∃ S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ i s, S i s = T 0 (pattern b i s)) ∧ L.IsotopicB S := by
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (s * Complex.I) :=
    (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hne : ∀ u ≤ (1 : ℝ), ((1 - 73 / 123 * u : ℝ) : ℂ) ≠ 0 := fun u hu =>
    Complex.ofReal_ne_zero.2 (by linarith)
  have hder : ∀ u (s : ℝ), HasDerivAt (wayDisc u)
      ((1 - 73 / 123 * u : ℝ) * (Complex.exp (s * Complex.I) * Complex.I)) s :=
    fun u s => ((Tube.hasDerivAt_cexp_mul_I s).const_mul _).const_add _
  obtain ⟨S, hS0, hS1, hS⟩ := exists_isotopicB_of_tube T (L := L)
    (θ := fun p => p.1 * (3 * π / 2 * (45 / 164 * sin p.2))) (w := fun p => wayDisc p.1 p.2)
    (contDiff_fst.mul (contDiff_const.mul (contDiff_const.mul contDiff_snd.sin)))
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const _)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_fst))).mul
        (hexp.comp contDiff_snd)))
    (fun u s => by simp [wayDisc, add_mul, Complex.exp_add])
    (fun u hu s => Or.inr ((hder u s).deriv.trans_ne
      (mul_ne_zero (hne u hu) (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero))))
    (fun u hu s t h => by
      have h2 := mul_left_cancel₀ (hne u hu) (add_left_cancel (T.disc_eq_of_apply_eq h))
      exact exists_int_sub_eq_of_cos_eq_of_sin_eq (by simpa using congrArg Complex.re h2)
        (by simpa using congrArg Complex.im h2))
    (fun u _ hu s t h => by
      have h2 := lt_norm_wayDisc_sub hu s
      rw [h1] at h
      rw [T.disc_eq_of_apply_eq (w' := (whiteheadClasp b t).2) h] at h2
      exact absurd h2 (norm_whiteheadClasp_sub_le b t).not_gt)
    (fun s => (h0 s).trans (by simp [Tube.meridian, wayDisc]))
  refine ⟨S, fun i s => ?_, hS⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [hS0, pattern_zero]
    refine congrArg (T 0) (Prod.ext (one_mul _) ?_)
    simp only [wayDisc]
    push_cast
    norm_num
  · rw [hS1, pattern_one]
    exact h1 s

/-- The curves lie in the solid torus. -/
theorem norm_pattern_lt_one (b : Bool) (i : Fin 2) (s : ℝ) : ‖(pattern b i s).2‖ < 1 := by
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [pattern_zero]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, h2]
    norm_num
  · rw [pattern_one]
    have h := norm_add_le ((whiteheadClasp b s).2 - 1 / 2) (1 / 2)
    rw [sub_add_cancel, h2] at h
    linarith [norm_whiteheadClasp_sub_le b s]

/-- **The Whitehead pattern and a meridian form a Whitehead link.**  Let `T` be a zero-framed tube
of an unknot of the 3-sphere that preserves orientation.  The link whose components are the meridian
of the solid torus and the Whitehead clasp in it has the standard diagram of the Whitehead link if
the clasp is negative, and its mirror image if the clasp is positive. -/
theorem exists_isDiagramOfSphere_meridian
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB unknot.toSphere) (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (b : Bool)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ s, L 0 s = T.meridian 0 0 s) (h1 : ∀ s, L 1 s = T 0 (whiteheadClasp b s)) :
    ∃ o, (standard b).IsDiagramOfSphere o L := by
  obtain ⟨S, hS, hLS⟩ := exists_isotopicB_pattern T b h0 h1
  obtain ⟨ε, hε, htube⟩ := IsSatelliteLink.exists_blackboard_tube roundCircle_isProjectionOf_unknot
  obtain ⟨C, hC, hSC⟩ := htube (min ε 1) (lt_min hε one_pos) (min_le_left _ _)
    (isSatelliteLink_knot_iff.2
      ⟨contDiff_pattern b, norm_pattern_lt_one b, T, hT, ho, S, hS, .refl S⟩) hK
  obtain ⟨o, ho⟩ := exists_isDiagramOf_linkCode (isDiagramOf_code (b := b) (lt_min hε one_pos)
    (min_le_right _ _) C fun i s => by
      rw [hC, roundCircle.writhe_eq_zero_of_crossings_eq_empty crossings_roundCircle, deriv_unknot]
      ext j
      fin_cases j <;> simp [Tube.twistMap, pattern, leftNormal, unknot, unknotCurve] <;> ring)
  exact ⟨o, C, hLS.trans hSC, ho⟩

end Knot.WhiteheadLink
