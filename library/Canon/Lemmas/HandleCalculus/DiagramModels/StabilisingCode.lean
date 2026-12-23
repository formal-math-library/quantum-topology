/-
The stabilising datum is that of a stabilising diagram.
-/
import Canon.Lemmas.HandleCalculus.DiagramExamples
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingMove
import Canon.Trisection.Code

/-!
# The datum of the stabilising diagram

On the standard surface of genus three with the opposite orientation, and with the curves of the
first colour run from the angle `π / 2`, the stabilising diagram has the datum
`Trisection.Code.stabilising`.  So this datum is that of a standard stabilising diagram.

* `HandleCalculus.DiagramModels.stabilisingReversed`: this diagram.
* `HandleCalculus.DiagramModels.isCode_stabilisingReversed`: its datum.
-/

open Set Surface Real
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The stabilising diagram on the surface with the opposite orientation, the curves of the first
colour run from the angle `π / 2`. -/
def stabilisingReversed : Trisection.Diagram :=
  .ofCurves { carrier := standard 3, orientation := -standardOrientation 3 }
    (DiagramMoves.areDiagramCurves_shifted stabilisingDiagram ![π / 2, 0, 0])

/-- Its curves have the images of those of the stabilising diagram. -/
theorem range_curve_stabilisingReversed (c b : Fin 3) :
    range (stabilisingReversed.curve c b) = range (stabilisingCurve c b) :=
  (Homeomorph.mulRight (Circle.exp (![π / 2, 0, 0] c))).surjective.range_comp _

/-- It is a standard stabilising diagram. -/
theorem isStandardStabilising_stabilisingReversed :
    Trisection.IsStandardStabilising stabilisingReversed := by
  obtain ⟨-, e, hd, hA⟩ := isStandardStabilising_stabilisingDiagram
  refine ⟨rfl, e, fun b b' c c' h => ?_, fun b => ?_⟩
  · exact (hd b b' c c' h).mono (range_curve_stabilisingReversed c _).subset
      (range_curve_stabilisingReversed c' _).subset
  · obtain ⟨A, hA1, hA2, h0, h1, h2, h3⟩ := hA b
    exact ⟨A, hA1, hA2, h0.trans (range_curve_stabilisingReversed _ _).symm,
      h1.trans (range_curve_stabilisingReversed _ _).symm,
      (congrArg (_ ∩ ·) (range_curve_stabilisingReversed _ _)).trans h2,
      fun b' c h => (h3 b' c h).mono_right (range_curve_stabilisingReversed c _).subset⟩

/-- A chord double starts at the point of the boundary circle of its hole over the angle `π / 4`
or `3 π / 4`. -/
theorem holeLoop_exp_eq_chordLoop_one (b : Fin 3) :
    holeLoop 3 b (Circle.exp (π / 4)) = chordLoop b 1 1 ∧
      holeLoop 3 b (Circle.exp (3 * π / 4)) = chordLoop b (-1) 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have c34 : Real.cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have s34 : Real.sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  constructor <;> refine Subtype.ext (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [holeLoop, holeParam, chordLoop, chordParam, chordX, chordY, chordLow, hre, him, c34,
      s34, -Circle.coe_exp] <;>
    norm_num <;> field_simp <;> first
    | linear_combination holeRadius 3 * h2
    | linear_combination -(holeRadius 3) * h2

/-- A shift of two angles does not matter. -/
theorem exp_cancel {s t d : ℝ} (h : Circle.exp (s + d) = Circle.exp (t + d)) :
    Circle.exp s = Circle.exp t := by
  rw [Circle.exp_add, Circle.exp_add] at h
  exact mul_right_cancel h

/-- The boundary circle of a hole meets the two chord doubles only at their starting points. -/
theorem exp_eq_of_holeLoop_eq_chordLoop {b : Fin 3} {t θ : ℝ} {u z : Circle}
    (hθ : holeLoop 3 b (Circle.exp θ) = chordLoop b t 1)
    (h : holeLoop 3 b z = chordLoop b t u) : z = Circle.exp θ ∧ u = 1 := by
  have hu := eq_one_of_chordLoop_eq_holeLoop h.symm
  subst hu
  exact ⟨holeLoop_injective 3 b (h.trans hθ.symm), rfl⟩

/-- The velocity of the chord double at its start is vertical, upwards. -/
theorem exists_hasDerivAt_chordLoop_zero (b : Fin 3) (t : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      HasDerivAt (fun θ : ℝ => (chordLoop b t (Circle.exp θ) : EuclideanSpace ℝ (Fin 3)))
        !₂[0, 0, ρ] 0 := by
  obtain ⟨v, hv, -, hv0, hv'⟩ := exists_hasDerivAt_chordLoop b t 0
  obtain ⟨hv1, hv2⟩ := hv' Real.sin_zero
  have e : v = !₂[0, 0, v 2] := PiLp.ext fun i => by fin_cases i <;> simp [hv0, hv1]
  refine ⟨v 2, lt_of_le_of_ne ?_ (Ne.symm hv2), e ▸ hv⟩
  have h2 : HasDerivAt (fun θ : ℝ => (chordLoop b t (Circle.exp θ) : EuclideanSpace ℝ (Fin 3)) 2)
      (v 2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hv
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h2).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => hx.ne'))) ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
  have hK : 0 ≤ (chordHigh b t - chordLow t) / 2 := by
    linarith [(chordLow_lt_chordHigh b t).1]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le
  have := hx.1
  simp only [slope_def_field, chordLoop, ContinuousMap.coe_mk, chordParam]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.exp_zero, Circle.coe_one,
    Complex.one_im, Matrix.cons_val]
  simp only [zero_mul, sub_zero]
  positivity

/-- The determinant of the normal and two tangent vectors, as a matrix. -/
theorem det_euclideanBasisThree (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    euclideanBasisThree.det (fun i => v (finCongr (by rw [finrank_euclideanSpace_fin]) i)) =
      (Matrix.of fun i j => v j i).det := by
  rw [euclideanBasisThree, Module.Basis.det_reindex, Module.Basis.det_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [Module.Basis.toMatrix, OrthonormalBasis.coe_toBasis_repr_apply]

/-- Where the boundary circle of the hole `b` runs counterclockwise and another curve upwards,
they cross with the sign `1` on the surface with the reversed orientation, the circle first, and
with the sign `-1` in the other order. -/
theorem isCrossing_rim {b : Fin 3} {a a' : Circle → standard 3}
    (ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a) (ha' : ContMDiff (𝓡 1) (𝓡 2) ∞ a') {s t θ ρ : ℝ}
    (he : a (Circle.exp s) = a' (Circle.exp t))
    (hq : a (Circle.exp s) = holeLoop 3 b (Circle.exp θ))
    (hup : 0 ≤ Real.sin θ) (hρ : 0 < ρ)
    (hv : HasDerivAt (fun x : ℝ => (a (Circle.exp x) : EuclideanSpace ℝ (Fin 3)))
      !₂[-(holeRadius 3 * Real.sin θ), holeRadius 3 * Real.cos θ, 0] s)
    (hw : HasDerivAt (fun x : ℝ => (a' (Circle.exp x) : EuclideanSpace ℝ (Fin 3))) !₂[0, 0, ρ]
      t) :
    Trisection.IsCrossing (-standardOrientation 3) a a' s t 1 ∧
      Trisection.IsCrossing (-standardOrientation 3) a' a t s (-1) := by
  set q := a (Circle.exp s) with hqdef
  set x := (q : EuclideanSpace ℝ (Fin 3)) 0 with hx
  set y := (q : EuclideanSpace ℝ (Fin 3)) 1 with hy
  have hc : x = Surface.holeCentre 3 b + holeRadius 3 * Real.cos θ ∧
      y = holeRadius 3 * Real.sin θ := by
    constructor <;> simp [hx, hy, hq, holeLoop, holeParam, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hz : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp [hq, holeLoop, holeParam]
  have hhole : StandardModel.hole 3 b x y = 0 := by
    simp only [StandardModel.hole, hc.1, hc.2, Surface.holeCentre, holeRadius]
    linear_combination (1 / (3 * ((3 : ℕ) : ℝ))) ^ 2 * Real.sin_sq_add_cos_sq θ
  -- the normal has a negative component away from the centre of the hole
  set d : EuclideanSpace ℝ (Fin 3) := !₂[x - Surface.holeCentre 3 b, y, 0] with hd
  have hD : fderiv ℝ (StandardModel.defect 3) q d < 0 := by
    have h1 : HasDerivAt (fun r : ℝ => (q : EuclideanSpace ℝ (Fin 3)) + r • d) d 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (q : EuclideanSpace ℝ (Fin 3))
    have h2 := ((StandardModel.contDiff_defect 3).differentiable (by simp)
      (q : EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h3 := (StandardModel.hasDerivAt_profile_of_hole hhole).const_sub
      ((q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2)
    rw [h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_))]
    · rw [neg_lt_zero]
      have hr : 0 < holeRadius 3 := holeRadius_pos b
      have hb : Surface.holeCentre 3 b ^ 2 ≤ 4 / 9 := by
        fin_cases b <;> norm_num [Surface.holeCentre]
      have hyp : 0 ≤ y := hc.2 ▸ mul_nonneg hr.le hup
      have h9 : holeRadius 3 = 1 / 9 := by norm_num [holeRadius]
      have hh : (x - Surface.holeCentre 3 b) ^ 2 + y ^ 2 = 1 / 81 := by
        rw [hc.1, hc.2, h9]
        linear_combination (1 / 81 : ℝ) * Real.sin_sq_add_cos_sq θ
      refine mul_pos two_pos (mul_pos (by norm_num) (mul_pos ?_ (Finset.prod_pos fun j hj => ?_)))
      · nlinarith [sq_nonneg (x - 4 * (x - Surface.holeCentre 3 b))]
      · have hj' : 4 / 9 ≤ (Surface.holeCentre 3 b - Surface.holeCentre 3 j) ^ 2 := by
          have := Finset.ne_of_mem_erase hj
          fin_cases b <;> fin_cases j <;>
            first | exact absurd rfl this | norm_num [Surface.holeCentre]
        show 0 < (x - Surface.holeCentre 3 j) ^ 2 + y ^ 2 - holeRadius 3 ^ 2
        rw [h9]
        nlinarith [sq_nonneg (x - Surface.holeCentre 3 b + (x - Surface.holeCentre 3 j)),
          sq_nonneg (x - Surface.holeCentre 3 j), sq_nonneg y]
    · simp [StandardModel.defect, hd, hx, hy, hz, Surface.holeCentre]
  -- the values of the form of the orientation
  set N := standardNormal 3 q
  have hN : N 0 * (x - Surface.holeCentre 3 b) + N 1 * y < 0 := by
    rw [fderiv_defect_apply, PiLp.inner_apply, Fin.sum_univ_three] at hD
    simpa [hd, mul_comm] using hD
  have ev : inclusionDeriv q (Trisection.velocity a s) = _ := (hasDerivAt_val_comp ha s).unique hv
  have ew : inclusionDeriv q (Trisection.velocity a' t) = !₂[0, 0, ρ] := by
    have := (hasDerivAt_val_comp ha' t).unique hw
    rwa [← he] at this
  let θ₀ := Manifold.transverseForm (I := 𝓡 2) euclideanBasisThree
    (Subtype.val : standard 3 → EuclideanSpace ℝ (Fin 3)) (standardNormal 3) q
  let pair : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun v w i => ![v, w] (finCongr finrank_euclideanSpace_fin i)
  have hval : θ₀ (pair (Trisection.velocity a s) (Trisection.velocity a' t)) < 0 ∧
      0 < θ₀ (pair (Trisection.velocity a' t) (Trisection.velocity a s)) := by
    have key : ∀ v w, θ₀ (pair v w) =
        (Matrix.of fun i j =>
          (![N, inclusionDeriv q v, inclusionDeriv q w] j : EuclideanSpace ℝ (Fin 3)) i).det := by
      intro v w
      rw [← det_euclideanBasisThree]
      refine congrArg euclideanBasisThree.det (funext fun i => ?_)
      refine Fin.cases rfl (fun i => ?_) i
      obtain ⟨i, rfl⟩ :=
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm.surjective i
      fin_cases i <;> rfl
    rw [key, key, ev, ew, Matrix.det_fin_three, Matrix.det_fin_three]
    rw [hc.1, hc.2] at hN
    constructor <;> simp <;> nlinarith
  have main : ∀ (ε : ℤˣ) (v w : EuclideanSpace ℝ (Fin 2)),
      ((ε : ℤ) : ℝ) * θ₀ (pair v w) < 0 → ∀ e : Module.Basis
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      e.orientation = (-standardOrientation 3).toFun q →
        0 < ((ε : ℤ) : ℝ) * e.det (pair v w) := by
    intro ε v w hlt e hor
    have h : rayOfNeZero ℝ e.det e.det_ne_zero =
        rayOfNeZero ℝ (-θ₀) (neg_ne_zero.2 (Manifold.transverseForm_ne_zero _
          (injective_mfderiv_standard_val 3 q) (standardNormal_notMem_range 3 q))) :=
      hor.trans (neg_rayOfNeZero ℝ θ₀ _)
    obtain ⟨r, hr, he'⟩ := ((ray_eq_iff _ _).1 h).exists_pos_left e.det_ne_zero
      (neg_ne_zero.2 (Manifold.transverseForm_ne_zero _
        (injective_mfderiv_standard_val 3 q) (standardNormal_notMem_range 3 q)))
    have h' : r * e.det (pair v w) = -θ₀ (pair v w) :=
      congrArg (fun f => f (pair v w)) he'
    refine (mul_pos_iff_of_pos_left hr).1 ?_
    rw [mul_left_comm, h']
    linarith
  refine ⟨⟨he, main 1 _ _ (by simpa using hval.1)⟩, he.symm, fun e hor => ?_⟩
  rw [← he] at hor
  exact main (-1) _ _ (by simpa using hval.2) e hor

/-- The velocity in space of a curve of the diagram at the angle `s`. -/
theorem hasDerivAt_curve {c b : Fin 3} {h : C(Circle, standard 3)} (hh : stabilisingCurve c b = h)
    {v : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hv : HasDerivAt (fun x : ℝ => (h (Circle.exp x) : EuclideanSpace ℝ (Fin 3))) v
      (s + ![π / 2, 0, 0] c)) :
    HasDerivAt (fun x : ℝ => (stabilisingCurve c b
      (Circle.exp x * Circle.exp (![π / 2, 0, 0] c)) : EuclideanSpace ℝ (Fin 3))) v s := by
  have e : (fun x : ℝ => (stabilisingCurve c b
      (Circle.exp x * Circle.exp (![π / 2, 0, 0] c)) : EuclideanSpace ℝ (Fin 3))) =
      fun x => (h (Circle.exp (x + ![π / 2, 0, 0] c)) : EuclideanSpace ℝ (Fin 3)) := by
    funext x
    rw [Circle.exp_add, ← hh]
  rw [e]
  exact hv.comp_add_const

/-- The curve of the colour `b` crosses that of the colour `c` of the block `b` once, with the
sign `1` first. -/
theorem isCrossing_block {c b : Fin 3} {t θ : ℝ} (hc : stabilisingCurve c b = chordLoop b t)
    (hθ : holeLoop 3 b (Circle.exp θ) = chordLoop b t 1) (hup : 0 ≤ Real.sin θ) {s s' : ℝ}
    (hs : Circle.exp (s + ![π / 2, 0, 0] b) = Circle.exp θ)
    (hs' : Circle.exp (s' + ![π / 2, 0, 0] c) = 1) :
    Trisection.IsCrossing stabilisingReversed.surface.orientation (stabilisingReversed.curve b b)
        (stabilisingReversed.curve c b) s s' 1 ∧
      Trisection.IsCrossing stabilisingReversed.surface.orientation
        (stabilisingReversed.curve c b) (stabilisingReversed.curve b b) s' s (-1) := by
  have hb : stabilisingCurve b b = holeLoop 3 b := if_pos rfl
  obtain ⟨ρ, hρ, hd⟩ := exists_hasDerivAt_chordLoop_zero b t
  have q1 : stabilisingReversed.curve b b (Circle.exp s) = holeLoop 3 b (Circle.exp θ) := by
    show stabilisingCurve b b _ = _
    rw [← Circle.exp_add, hs, hb]
  have q2 : stabilisingReversed.curve c b (Circle.exp s') = chordLoop b t 1 := by
    show stabilisingCurve c b _ = _
    rw [← Circle.exp_add, hs', hc]
  obtain ⟨sh, hsh⟩ := Circle.exp_eq_exp.1 hs
  obtain ⟨sc, hsc⟩ := Circle.exp_eq_one.1 hs'
  refine isCrossing_rim (b := b) (θ := θ)
    (stabilisingReversed.isSmoothEmbedding b b).contMDiff
    (stabilisingReversed.isSmoothEmbedding c b).contMDiff
    (q1.trans (hθ.trans q2.symm)) q1 hup hρ (hasDerivAt_curve hb ?_) (hasDerivAt_curve hc ?_)
  · have := hasDerivAt_holeLoop b (θ + sh * (2 * π))
    rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi] at this
    rwa [hsh]
  · rw [hsc]
    have e : (fun x : ℝ => (chordLoop b t (Circle.exp x) : EuclideanSpace ℝ (Fin 3))) =
        fun x : ℝ =>
          (chordLoop b t (Circle.exp (x - sc * (2 * π))) : EuclideanSpace ℝ (Fin 3)) := by
      funext x
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
    rw [e]
    refine HasDerivAt.comp_sub_const (f := fun x : ℝ =>
      (chordLoop b t (Circle.exp x) : EuclideanSpace ℝ (Fin 3))) _ _ ?_
    simpa using hd

/-- Where the curves of two colours meet. -/
theorem angles_of_meet {c c' : Fin 3} (hne : c ≠ c') {i j : Fin 3} {s t : ℝ}
    (h : stabilisingReversed.curve c i (Circle.exp s) =
      stabilisingReversed.curve c' j (Circle.exp t)) :
    i = j ∧ ((c = i ∧ Circle.exp (s + ![π / 2, 0, 0] c) =
        Circle.exp (if c' = i + 1 then 3 * π / 4 else π / 4) ∧
        Circle.exp (t + ![π / 2, 0, 0] c') = 1) ∨
      (c' = i ∧ Circle.exp (t + ![π / 2, 0, 0] c') =
        Circle.exp (if c = i + 1 then 3 * π / 4 else π / 4) ∧
        Circle.exp (s + ![π / 2, 0, 0] c) = 1)) := by
  change stabilisingCurve c i (Circle.exp s * Circle.exp _) =
    stabilisingCurve c' j (Circle.exp t * Circle.exp _) at h
  rw [← Circle.exp_add, ← Circle.exp_add] at h
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (disjoint_blocks_stabilisingCurve i j c c' hij) (mem_range_self _)
      ⟨_, h.symm⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨h4, h34⟩ := holeLoop_exp_eq_chordLoop_one i
  have hd : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  rcases stabilisingCurve_cases c i with ⟨h0, e⟩ | ⟨h0, e⟩ | ⟨h0, e⟩ <;>
    rcases stabilisingCurve_cases c' i with ⟨h1, e'⟩ | ⟨h1, e'⟩ | ⟨h1, e'⟩ <;>
    rw [e, e'] at h
  · exact absurd (h0.trans h1.symm) hne
  · exact .inl ⟨h0, by simpa [h1] using exp_eq_of_holeLoop_eq_chordLoop h34 h⟩
  · exact .inl ⟨h0, by simpa [h1, hd] using exp_eq_of_holeLoop_eq_chordLoop h4 h⟩
  · exact .inr ⟨h1, by simpa [h0] using exp_eq_of_holeLoop_eq_chordLoop h34 h.symm⟩
  · exact absurd (h0.trans h1.symm) hne
  · exact absurd ((chordLoop_eq_iff i).1 h).1 (by norm_num)
  · exact .inr ⟨h1, by simpa [h0, hd] using exp_eq_of_holeLoop_eq_chordLoop h4 h.symm⟩
  · exact absurd ((chordLoop_eq_iff i).1 h).1 (by norm_num)
  · exact absurd (h0.trans h1.symm) hne

/-- The crossings of the colours `c` and `c'`: one in the block `c` and one in the block `c'`. -/
theorem isPairCode_two {c c' : Fin 3} (hne : c ≠ c') {La Lb : Fin 3 → List (Fin 2 ⊕ Fin 2)}
    {ιa ιb : Fin 2 → Fin 2 ⊕ Fin 2} {pa pb : Fin 2 ⊕ Fin 2 → ℝ} {ε : Fin 2 → ℤˣ} (x₀ x₁ : Fin 2)
    (hLa : ∀ i x, ιa x ∈ La i ↔ (i = c ∧ x = x₀ ∨ i = c' ∧ x = x₁))
    (hLb : ∀ i x, ιb x ∈ Lb i ↔ (i = c ∧ x = x₀ ∨ i = c' ∧ x = x₁))
    (hε : ε x₀ = 1 ∧ ε x₁ = -1)
    (hpa : ∀ y, pa y ∈ Ico 0 (2 * π)) (hpb : ∀ y, pb y ∈ Ico 0 (2 * π))
    (h0 : Circle.exp (pa (ιa x₀) + ![π / 2, 0, 0] c) =
        Circle.exp (if c' = c + 1 then 3 * π / 4 else π / 4) ∧
      Circle.exp (pb (ιb x₀) + ![π / 2, 0, 0] c') = 1)
    (h1 : Circle.exp (pb (ιb x₁) + ![π / 2, 0, 0] c') =
        Circle.exp (if c = c' + 1 then 3 * π / 4 else π / 4) ∧
      Circle.exp (pa (ιa x₁) + ![π / 2, 0, 0] c) = 1) :
    Trisection.IsPairCode (g := 3) stabilisingReversed.surface.orientation
      (fun i => stabilisingReversed.curve c i) (fun i => stabilisingReversed.curve c' i)
      La Lb ιa ιb pa pb ε := by
  have hp := Real.pi_pos
  have key : ∀ d b : Fin 3, d ≠ b → ∀ s s' : ℝ,
      Circle.exp (s + ![π / 2, 0, 0] b) = Circle.exp (if d = b + 1 then 3 * π / 4 else π / 4) →
      Circle.exp (s' + ![π / 2, 0, 0] d) = 1 →
      Trisection.IsCrossing stabilisingReversed.surface.orientation (stabilisingReversed.curve b b)
          (stabilisingReversed.curve d b) s s' 1 ∧
        Trisection.IsCrossing stabilisingReversed.surface.orientation
          (stabilisingReversed.curve d b) (stabilisingReversed.curve b b) s' s (-1) := by
    intro d b hdb s s' hs hs'
    obtain ⟨h4, h34⟩ := holeLoop_exp_eq_chordLoop_one b
    by_cases h : d = b + 1
    · rw [if_pos h] at hs
      exact isCrossing_block (t := -1) (by simp [stabilisingCurve, h]) h34
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) hs hs'
    · rw [if_neg h] at hs
      exact isCrossing_block (t := 1) (by simp [stabilisingCurve, hdb, h]) h4
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) hs hs'
  refine ⟨fun i j x hi hj => ?_, fun i j s hs t ht h => ?_⟩
  · rw [hLa] at hi
    rw [hLb] at hj
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · rw [hε.1]
      exact (key c' _ hne.symm _ _ h0.1 h0.2).1
    · subst hx
      exact absurd (hε.1.symm.trans hε.2) (by decide)
    · subst hx
      exact absurd (hε.1.symm.trans hε.2) (by decide)
    · rw [hε.2]
      exact (key c _ hne _ _ h1.1 h1.2).2
  · obtain ⟨rfl, ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩⟩ := angles_of_meet hne h
    · exact ⟨x₀, (hLa _ _).2 (.inl ⟨rfl, rfl⟩), (hLb _ _).2 (.inl ⟨rfl, rfl⟩),
        Circle.exp_injOn_Ico (by simp) (hpa _) hs (exp_cancel (h0.1.trans a.symm)),
        Circle.exp_injOn_Ico (by simp) (hpb _) ht (exp_cancel (h0.2.trans b.symm))⟩
    · exact ⟨x₁, (hLa _ _).2 (.inr ⟨rfl, rfl⟩), (hLb _ _).2 (.inr ⟨rfl, rfl⟩),
        Circle.exp_injOn_Ico (by simp) (hpa _) hs (exp_cancel (h1.2.trans b.symm)),
        Circle.exp_injOn_Ico (by simp) (hpb _) ht (exp_cancel (h1.1.trans a.symm))⟩

/-- The stabilising datum is the datum of this diagram. -/
theorem isCode_stabilisingReversed :
    Trisection.IsCode stabilisingReversed Trisection.Code.stabilising := by
  have hp := Real.pi_pos
  have e2 : Circle.exp (7 * π / 4 + π / 2) = Circle.exp (π / 4) := by
    rw [show 7 * π / 4 + π / 2 = π / 4 + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
      mul_one]
  have e1 : Circle.exp (3 * π / 2 + π / 2) = 1 := by
    rw [show 3 * π / 2 + π / 2 = 2 * π by ring, Circle.exp_two_pi]
  have ico : ∀ a b c d : ℝ, a ∈ Ico 0 (2 * π) → b ∈ Ico 0 (2 * π) → c ∈ Ico 0 (2 * π) →
      d ∈ Ico 0 (2 * π) → ∀ x : Fin 2 ⊕ Fin 2, Sum.elim ![a, b] ![c, d] x ∈ Ico 0 (2 * π) :=
    fun a b c d ha hb hc hd => Sum.forall.2
      ⟨Fin.forall_fin_two.2 ⟨ha, hb⟩, Fin.forall_fin_two.2 ⟨hc, hd⟩⟩
  have hA := ico (π / 4) (3 * π / 2) (7 * π / 4) (3 * π / 2) ⟨by positivity, by linarith⟩
    ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
  have hB := ico 0 (π / 4) (3 * π / 4) 0 ⟨le_rfl, by linarith⟩
    ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ ⟨le_rfl, by linarith⟩
  have hC := ico 0 (π / 4) 0 (3 * π / 4) ⟨le_rfl, by linarith⟩
    ⟨by positivity, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨by positivity, by linarith⟩
  have hAB := isPairCode_two (c := 0) (c' := 1)
    (La := ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1]])
    (Lb := ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]])
    (ιa := Sum.inl) (ιb := Sum.inl) (ε := ![1, -1]) (by decide) 0 1
    (fun i x => by fin_cases i <;> fin_cases x <;> simp)
    (fun i x => by fin_cases i <;> fin_cases x <;> simp) (by decide) hA hB
    (by simp [show π / 4 + π / 2 = 3 * π / 4 by ring]) (by simp [e1])
  have hBC := isPairCode_two (c := 1) (c' := 2)
    (La := ![[Sum.inl 0], [Sum.inl 1, Sum.inr 0], [Sum.inr 1]])
    (Lb := ![[Sum.inr 0], [Sum.inl 0], [Sum.inl 1, Sum.inr 1]])
    (ιa := Sum.inr) (ιb := Sum.inl) (ε := ![1, -1]) (by decide) 0 1
    (fun i x => by fin_cases i <;> fin_cases x <;> simp)
    (fun i x => by fin_cases i <;> fin_cases x <;> simp) (by decide) hB hC (by simp) (by simp)
  have hCA := isPairCode_two (c := 2) (c' := 0)
    (La := ![[Sum.inr 0], [Sum.inl 0], [Sum.inl 1, Sum.inr 1]])
    (Lb := ![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1]])
    (ιa := Sum.inr) (ιb := Sum.inr) (ε := ![-1, 1]) (by decide) 1 0
    (fun i x => by fin_cases i <;> fin_cases x <;> simp)
    (fun i x => by fin_cases i <;> fin_cases x <;> simp) (by decide) hC hA (by simp [e1])
    (by simp [e2])
  refine ⟨_, _, _, hA, hB, hC, ?_, ?_, ?_, hAB, hBC, hCA⟩
  · intro i
    fin_cases i
    exacts [List.pairwise_pair.2 (show π / 4 < 7 * π / 4 by linarith),
      List.pairwise_singleton _ _, List.pairwise_singleton _ _]
  · intro i
    fin_cases i
    exacts [List.pairwise_singleton _ _,
      List.pairwise_pair.2 (show π / 4 < 3 * π / 4 by linarith), List.pairwise_singleton _ _]
  · intro i
    fin_cases i
    exacts [List.pairwise_singleton _ _, List.pairwise_singleton _ _,
      List.pairwise_pair.2 (show π / 4 < 3 * π / 4 by linarith)]

end HandleCalculus.DiagramModels

end
