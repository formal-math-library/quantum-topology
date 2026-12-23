/-
Framed motions of tangles in a slab and framed isotopies of tangles in a box.
-/
import Canon.Lemmas.Links.Proofs.Tangle.SlabTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedMotion
import Canon.Published.Tangle.FramedIsotopy

/-!
# Framed motions of tangles in a slab and framed isotopies of tangles in a box

A motion of a tangle in the slab `ℝ² × [0, 1]` is a smooth family of tangles whose arcs stand still
near their ends, for the times in `[0, 1]`. A smooth family of fields frames it when each field is
nowhere tangent and points towards the eye near the ends: this is `Canon.Tangle.Motion.IsFramed`. A
framed isotopy `Published.Tangle.IsFramedIsotopy` is a smooth family of framed tangles in boxes, for
all real times, whose ends may move. A framed motion is a framed isotopy once the slab is squeezed
into a box and the motion is run at a smooth speed, and a framed isotopy is a framed motion when its
tangles are tangles in the slab with still ends.

## Main definitions

* `Published.Links.FramedMotion.framedBox`: a framed tangle in the slab, squeezed into a box.
* `Published.Links.FramedMotion.ofBoxMotion`: a family of tangles in boxes as a motion in the slab.

## Main results

* `Published.Links.FramedMotion.isFramed_iff`: the framed motions among all motions with fields.
* `Published.Links.FramedMotion.isFramed_ofBoxMotion_iff`: the framed isotopies among the families
  of framed tangles in boxes that are tangles in the slab with still ends.
* `Published.Links.FramedMotion.exists_isFramedIsotopy_topX_ne`: a framed isotopy whose ends move.
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Published.Links.FramedMotion

open SqueezedTangle

/-- The vector `v` at the point `p` of the slab, carried into the box by the derivative of
`squeeze`. -/
def squeezeVector (p v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / (1 + p 0 ^ 2) * v 0, 1 / (1 + p 1 ^ 2) * v 1 / (π / 2), v 2]

/-- Squeezing respects multiples of vectors. -/
theorem squeezeVector_smul (p v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    squeezeVector p (c • v) = c • squeezeVector p v := by
  ext i
  fin_cases i <;> simp [squeezeVector] <;> ring

/-- Squeezing is injective on the vectors at a point. -/
theorem squeezeVector_injective (p : EuclideanSpace ℝ (Fin 3)) :
    Injective (squeezeVector p) := fun v w h => by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  have hd : ∀ x : ℝ, 1 / (1 + x ^ 2) ≠ 0 := fun x => by positivity
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (hd _) h0
  · exact mul_left_cancel₀ (hd _) ((div_left_inj' (by positivity)).1 h1)
  · exact h2

/-- The velocity of a squeezed curve is the squeezed velocity. -/
theorem deriv_squeeze {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun s => squeeze (γ s)) t = squeezeVector (γ t) (deriv γ t) :=
  (hasDerivAt_squeeze ((hγ.differentiable (by simp)) t).hasDerivAt).deriv

/-- A smooth field along a smooth family of points is squeezed to a smooth one. -/
theorem contDiff_squeezeVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => squeezeVector (f x) (g x) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  have hd : ∀ i, ContDiff ℝ ∞ fun x => 1 / (1 + f x i ^ 2) := fun i =>
    contDiff_const.div (contDiff_const.add ((hf' i).pow 2)) fun x => by positivity
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hd 0).mul (hg' 0)
  · exact ((hd 1).mul (hg' 1)).div_const _
  · exact hg' 2

variable {n m : ℕ} {T : Canon.Tangle n m} {γ W : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ}

/-- The framed tangle `L` in the box is the tangle in the slab with the curves `γ` and the fields
`W`, squeezed into the box. The fields are turned around, since they point towards the eye at the
ends of a tangle in the slab and away from it at those of a tangle in the box. -/
structure IsSqueezed (L : FramedTangle (skeleton T)) (h : T.Admits γ)
    (W : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The tangles correspond. -/
  toTangle : L.toTangle = toBox (T.withCurves γ h)
  /-- The fields along the circles correspond. -/
  circFrame : ∀ i t, L.circFrame i (Circle.exp (2 * π * t)) =
    -(π / 2) • squeezeVector (γ (.inr i) t) (W (.inr i) t)
  /-- The fields along the arcs correspond. -/
  arcFrame : ∀ j t, L.arcFrame j t = -(π / 2) • squeezeVector (γ (.inl j) t) (W (.inl j) t)

/-- A circle at the parameter of the point with a given angle. -/
theorem apply_circleParam {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Periodic f 1) (t : ℝ) :
    f (circleParam (Circle.exp t)) = f (t / (2 * π)) := by
  have h : ∀ u : ℝ, f (Int.fract u) = f u := fun u => by
    have := (hf.int_mul ⌊u⌋).sub_eq u
    rwa [mul_one] at this
  rw [circleParam, h, TangleB.periodic_apply_arg_exp hf]

/-- The field along a circle at the parameter of the point with a given angle. -/
theorem frame_circleParam (h : T.Admits γ) (hW : T.IsEndFramed γ η W) (i : Fin T.numCircles)
    (t : ℝ) : squeezeVector (γ (.inr i) (circleParam (Circle.exp t)))
      (W (.inr i) (circleParam (Circle.exp t))) =
        squeezeVector (γ (.inr i) (t / (2 * π))) (W (.inr i) (t / (2 * π))) := by
  rw [apply_circleParam (h.periodic i), apply_circleParam (hW.periodic i)]

/-- Half the circumference, with the sign of the fields, is not zero. -/
theorem neg_pi_div_two_ne_zero : -(π / 2) ≠ 0 := by
  simp [pi_ne_zero]

/-- A squeezed field is tangent where the field is. -/
theorem eq_smul_of_squeezeVector {p v w : EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (h : -(π / 2) • squeezeVector p v = c • squeezeVector p w) : v = ((-(π / 2))⁻¹ * c) • w := by
  apply squeezeVector_injective p
  rw [squeezeVector_smul, mul_smul, ← h, inv_smul_smul₀ neg_pi_div_two_ne_zero]

/-- The velocity of a squeezed circle. -/
theorem deriv_circ_toBox (h : T.Admits γ) (i : Fin T.numCircles) (t : ℝ) :
    deriv (fun t => (toBox (T.withCurves γ h)).circ i (Circle.exp t)) t =
      (2 * π)⁻¹ • squeezeVector (γ (.inr i) (t / (2 * π)))
        (deriv (γ (.inr i)) (t / (2 * π))) := by
  have hf : (fun t => (toBox (T.withCurves γ h)).circ i (Circle.exp t)) =
      fun t => squeeze (γ (.inr i) ((2 * π)⁻¹ * t)) := funext fun t => by
    rw [← div_eq_inv_mul]
    exact congrArg squeeze (apply_circleParam (h.periodic i) t)
  rw [hf, deriv_comp_mul_left (2 * π)⁻¹ fun s => squeeze (γ (.inr i) s),
    deriv_squeeze (h.contDiff (.inr i)), ← div_eq_inv_mul]

/-- A framed tangle in the slab, squeezed into the box `(0, π) × (-1, 1) × (0, 1)`. -/
def framedBox (h : T.Admits γ) (hη : 0 < η) (hW : T.IsEndFramed γ η W) :
    FramedTangle (skeleton T) where
  toTangle := toBox (T.withCurves γ h)
  circFrame i z :=
    -(π / 2) • squeezeVector (γ (.inr i) (circleParam z)) (W (.inr i) (circleParam z))
  arcFrame j t := -(π / 2) • squeezeVector (γ (.inl j) t) (W (.inl j) t)
  circFrame_contDiff i := by
    rw [funext fun t => congrArg (-(π / 2) • ·) (frame_circleParam h hW i t)]
    exact (contDiff_squeezeVector ((h.contDiff (.inr i)).comp (contDiff_id.div_const _))
      ((hW.contDiff (.inr i)).comp (contDiff_id.div_const _))).const_smul _
  arcFrame_contDiff j :=
    (contDiff_squeezeVector (h.contDiff (.inl j)) (hW.contDiff (.inl j))).const_smul _
  circFrame_ne i t c e := by
    have e' := (congrArg (-(π / 2) • ·) (frame_circleParam h hW i t)).symm.trans e
    rw [deriv_circ_toBox h i t, smul_smul] at e'
    have hp : Periodic (deriv (γ (.inr i))) 1 := fun s => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext (h.periodic i))
    have e'' := eq_smul_of_squeezeVector e'
    rw [← apply_circleParam (hW.periodic i), ← apply_circleParam hp] at e''
    exact hW.ne_smul (.inr i) _ (Ico_subset_Icc_self (circleParam_mem _)) _ e''
  arcFrame_ne j s hs c e := by
    have hd : deriv ((toBox (T.withCurves γ h)).arc j) s =
        squeezeVector (γ (.inl j) s) (deriv (γ (.inl j)) s) := deriv_squeeze (h.contDiff (.inl j)) s
    rw [hd] at e
    exact hW.ne_smul (.inl j) s hs _ (eq_smul_of_squeezeVector e)
  arcFrame_end j b := by
    have hb : (((finTwoEquiv.symm b : Fin 2) : ℕ) : ℝ) = if b then 1 else 0 := by
      cases b <;> simp [finTwoEquiv]
    have h1 := h.arc_endpoint j (finTwoEquiv.symm b)
    have h2 := hW.end_eq j (finTwoEquiv.symm b) _ (by rw [sub_self, abs_zero]; exact hη)
    rw [hb] at h1 h2
    rw [h1, h2]
    have h3 : Canon.tangleBoundaryPoint (T.endpoint (j, finTwoEquiv.symm b)) 1 = 0 := by
      rcases T.endpoint (j, finTwoEquiv.symm b) with k | k <;> rfl
    ext i
    fin_cases i
    · simp [squeezeVector, Canon.sightVector]
    · simp [squeezeVector, Canon.sightVector, h3]
      field_simp
    · simp [squeezeVector, Canon.sightVector]

/-- The squeezed tangle corresponds to the one in the slab. -/
theorem isSqueezed_framedBox (h : T.Admits γ) (hη : 0 < η) (hW : T.IsEndFramed γ η W) :
    IsSqueezed (framedBox h hη hW) h W where
  toTangle := rfl
  circFrame i t := by
    have := congrArg (-(π / 2) • ·) (frame_circleParam h hW i (2 * π * t))
    simp only [mul_div_cancel_left₀ _ two_pi_pos.ne'] at this
    exact this
  arcFrame _ _ := rfl

/-- The fields of a squeezed tangle frame the one in the slab. -/
theorem IsSqueezed.isEndFramed {L : FramedTangle (skeleton T)} {h : T.Admits γ}
    (hL : IsSqueezed L h W) (hW : ∀ c, ContDiff ℝ ∞ (W c))
    (hend : ∀ i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η → W (.inl i) t = Canon.sightVector) :
    T.IsEndFramed γ η W where
  contDiff := hW
  periodic i t := by
    have e : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
      rw [mul_add, mul_one]
      exact Circle.periodic_exp _
    have e1 := hL.circFrame i (t + 1)
    rw [e, hL.circFrame i t, h.periodic i t] at e1
    exact (squeezeVector_injective _ (smul_right_injective _ neg_pi_div_two_ne_zero e1)).symm
  ne_smul c t ht a e := by
    rcases c with j | i
    · have hd : deriv (L.arc j) t = squeezeVector (γ (.inl j) t) (deriv (γ (.inl j)) t) := by
        rw [hL.toTangle]
        exact deriv_squeeze (h.contDiff (.inl j)) t
      refine L.arcFrame_ne j t ht (-(π / 2) * a) (((hL.arcFrame j t).trans ?_).trans
        (congrArg ((-(π / 2) * a) • ·) hd).symm)
      rw [e, squeezeVector_smul, smul_smul]
    · have hd : deriv (fun t => L.circ i (Circle.exp t)) (2 * π * t) =
          (2 * π)⁻¹ • squeezeVector (γ (.inr i) t) (deriv (γ (.inr i)) t) := by
        rw [hL.toTangle]
        refine (deriv_circ_toBox h i _).trans ?_
        rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
      refine L.circFrame_ne i (2 * π * t) (-(π / 2) * a * (2 * π)) (((hL.circFrame i t).trans
        ?_).trans (congrArg ((-(π / 2) * a * (2 * π)) • ·) hd).symm)
      rw [e, squeezeVector_smul, smul_smul, smul_smul, mul_inv_cancel_right₀ two_pi_pos.ne']
  end_eq := hend

/-- **The two notions of a framed isotopy agree.** Fields `W` along a motion `G` of a tangle in the
slab frame it, in the sense of `Canon.Tangle.Motion.IsFramed`, exactly when they are smooth, point
towards the eye near the ends, and `G` with `W`, squeezed into a box and run at any smooth speed
`θ`, is a framed isotopy `Published.Tangle.IsFramedIsotopy`. -/
theorem isFramed_iff (G : T.Motion) (hη : 0 < η)
    (W : T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    G.IsFramed η W ↔ (∀ c, ContDiff ℝ ∞ (W c)) ∧
      (∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t - ((b : ℕ) : ℝ)| < η →
        W (.inl i) (u, t) = Canon.sightVector) ∧
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ hθ : ∀ u, θ u ∈ Icc (0 : ℝ) 1,
        ∃ H : ℝ → FramedTangle (skeleton T), Published.Tangle.IsFramedIsotopy H ∧
          ∀ u, IsSqueezed (H u) (G.admits (θ u) (hθ u)) fun c t => W c (θ u, t) := by
  constructor
  · intro h
    refine ⟨h.contDiff, fun i b u hu => (h.member u hu).end_eq i b, fun θ hs hθ =>
      ⟨fun u => framedBox (G.admits (θ u) (hθ u)) hη (h.member (θ u) (hθ u)),
        ⟨⟨fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩,
        fun u => isSqueezed_framedBox _ hη _⟩⟩
    · have e : (fun p : ℝ × ℝ => squeeze (G.curve (.inr i) (θ p.1, circleParam (Circle.exp p.2)))) =
          fun p => squeeze (G.curve (.inr i) (θ p.1, p.2 / (2 * π))) := funext fun p =>
        congrArg squeeze (apply_circleParam ((G.admits _ (hθ p.1)).periodic i) p.2)
      exact e ▸ contDiff_squeeze.comp ((G.contDiff (.inr i)).comp
        ((hs.comp contDiff_fst).prodMk (contDiff_snd.div_const _)))
    · exact contDiff_squeeze.comp ((G.contDiff (.inl j)).comp
        ((hs.comp contDiff_fst).prodMk contDiff_snd))
    · have e : (fun p : ℝ × ℝ => -(π / 2) • squeezeVector
            (G.curve (.inr i) (θ p.1, circleParam (Circle.exp p.2)))
            (W (.inr i) (θ p.1, circleParam (Circle.exp p.2)))) =
          fun p => -(π / 2) • squeezeVector (G.curve (.inr i) (θ p.1, p.2 / (2 * π)))
            (W (.inr i) (θ p.1, p.2 / (2 * π))) := funext fun p =>
        congrArg (-(π / 2) • ·)
          (frame_circleParam (G.admits _ (hθ p.1)) (h.member _ (hθ p.1)) i p.2)
      have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (θ p.1, p.2 / (2 * π)) :=
        (hs.comp contDiff_fst).prodMk (contDiff_snd.div_const _)
      exact e ▸ (contDiff_squeezeVector ((G.contDiff (.inr i)).comp hp)
        ((h.contDiff (.inr i)).comp hp)).const_smul _
    · have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (θ p.1, p.2) :=
        (hs.comp contDiff_fst).prodMk contDiff_snd
      exact (contDiff_squeezeVector ((G.contDiff (.inl j)).comp hp)
        ((h.contDiff (.inl j)).comp hp)).const_smul _
  · rintro ⟨hW, hend, h⟩
    refine ⟨hW, fun u hu => ?_⟩
    obtain ⟨H, -, hH⟩ := h (fun _ => u) contDiff_const fun _ => hu
    exact (hH 0).isEndFramed (fun c => (hW c).comp (contDiff_const.prodMk contDiff_id))
      fun i b => hend i b u hu

section OfBox

variable {X : TangleSkeleton} {H : ℝ → FramedTangle X}

/-- A family of framed tangles in boxes that consists of tangles in the slab: for the times in
`[0, 1]` each of them has the ends of the tangles in the slab and is vertical near them, and near
the ends neither the arcs nor the fields along them move. -/
structure IsStandardFamily (H : ℝ → FramedTangle X) (η : ℝ) : Prop where
  /-- The tangles are tangles in the slab. -/
  isStandard : ∀ u ∈ Icc (0 : ℝ) 1, IsStandard (H u).toTangle
  /-- The arcs stand still near their ends. -/
  still : ∃ δ > (0 : ℝ), ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
    (H u).arc j t = (H 0).arc j t
  /-- The fields are constant near the ends of the arcs. -/
  arcFrame : ∀ j (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t - ((b : ℕ) : ℝ)| < η →
    (H u).arcFrame j t = !₂[0, 1, 0]

/-- The motion in the slab with the same curves. -/
def ofBoxMotion (h : IsStandardFamily H η)
    (hc : (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
      ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) :
    (ofBox (h.isStandard 0 ⟨le_rfl, zero_le_one⟩)).Motion where
  curve := Sum.elim (fun j p => (H p.1).arc j p.2)
    fun i p => (H p.1).circ i (Circle.exp (2 * π * p.2))
  contDiff c := by
    rcases c with j | i
    · exact hc.2 j
    · exact (hc.1 i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  admits u hu := by
    have h1 := (ofBox (h.isStandard u hu)).admits_curve
    have e : (ofBox (h.isStandard u hu)).curve = fun c t => Sum.elim
        (fun j (p : ℝ × ℝ) => (H p.1).arc j p.2)
        (fun i p => (H p.1).circ i (Circle.exp (2 * π * p.2))) c (u, t) := by
      funext c
      rcases c with j | i <;> rfl
    rw [e] at h1
    exact ⟨h1.contDiff, h1.periodic, h1.deriv_ne_zero, h1.eq_imp, h1.arc_mem_slab,
      h1.circle_mem_slab, h1.arc_endpoint, h1.vertical⟩
  fixed := h.still

/-- **Framed isotopies of tangles in a box.** A smooth isotopy of tangles in boxes, each framed by a
field, which consists of tangles in the slab with still ends, is a framed isotopy
`Published.Tangle.IsFramedIsotopy` exactly when the fields, turned around, frame the motion in the
slab with the same curves in the sense of `Canon.Tangle.Motion.IsFramed`. -/
theorem isFramed_ofBoxMotion_iff (h : IsStandardFamily H η)
    (hc : (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
      ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) :
    (ofBoxMotion h hc).IsFramed η (Sum.elim (fun j p => -(H p.1).arcFrame j p.2)
      fun i p => -(H p.1).circFrame i (Circle.exp (2 * π * p.2))) ↔
        Published.Tangle.IsFramedIsotopy H := by
  constructor
  · intro h1
    refine ⟨hc, fun i => ?_, fun j => ?_⟩
    · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(H p.1).circFrame i (Circle.exp (2 * π * p.2)) :=
        h1.contDiff (.inr i)
      simpa only [comp_def, neg_neg, mul_div_cancel₀ _ two_pi_pos.ne'] using
        (h2.comp (contDiff_fst.prodMk (contDiff_snd.div_const (2 * π)))).neg
    · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(H p.1).arcFrame j p.2 := h1.contDiff (.inl j)
      simpa only [neg_neg] using h2.neg
  · intro h1
    have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * π * p.2) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    refine ⟨fun c => ?_, fun u hu => ⟨fun c => ?_, fun i t => ?_, fun c t ht a e => ?_,
      fun j b t ht => ?_⟩⟩
    · rcases c with j | i
      · exact (h1.2.2 j).neg
      · exact ((h1.2.1 i).comp hp).neg
    · rcases c with j | i
      · exact ((H u).arcFrame_contDiff j).neg
      · exact (((H u).circFrame_contDiff i).comp (contDiff_const.mul contDiff_id)).neg
    · simp only [Sum.elim_inr, mul_add, mul_one]
      rw [Circle.periodic_exp]
    · rcases c with j | i
      · refine (H u).arcFrame_ne j t ht (-a) ?_
        rw [neg_smul, eq_comm, neg_eq_iff_eq_neg, eq_comm]
        exact e
      · have hd : deriv (fun t => (H u).circ i (Circle.exp (2 * π * t))) t =
            (2 * π) • deriv (fun t => (H u).circ i (Circle.exp t)) (2 * π * t) :=
          deriv_comp_mul_left (2 * π) (fun s => (H u).circ i (Circle.exp s)) t
        refine (H u).circFrame_ne i (2 * π * t) (-(a * (2 * π))) ?_
        rw [neg_smul, eq_comm, neg_eq_iff_eq_neg, eq_comm, mul_smul, ← hd]
        exact e
    · show -(H u).arcFrame j t = _
      rw [h.arcFrame j b u hu t ht]
      ext k
      fin_cases k <;> simp [Canon.sightVector]

end OfBox

/-- The velocity of a straight strand. -/
theorem hasDerivAt_strand (a s : ℝ) :
    HasDerivAt (fun s : ℝ => (!₂[2 + a * s, 0, s] : EuclideanSpace ℝ (Fin 3))) !₂[a, 0, 1] s := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s
    (f := fun s => ![2 + a * s, 0, s]) (f' := ![a, 0, 1]) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (hasDerivAt_const_mul a).const_add 2
  · exact hasDerivAt_const s 0
  · exact hasDerivAt_id s

/-- A straight strand in a box of width four whose upper end is moved to the side by `sin u`. -/
def slide (u : ℝ) : FramedTangle (TangleSkeleton.twist 1) where
  width := 4
  height := 1
  width_pos := four_pos
  height_pos := one_pos
  circ i := i.elim0
  arc _ s := !₂[2 + sin u * s, 0, s]
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ h := by
    rw [(hasDerivAt_strand (sin u) s).deriv] at h
    exact one_ne_zero (congrArg (· 2) h)
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · have h2 : (s : ℝ) = s' := congrArg (· 2) h
      rw [Subsingleton.elim (α := Fin 1) j j', Subtype.ext h2]
  topX _ := 2 + sin u
  bottomX _ := 2
  topX_strictMono := Subsingleton.strictMono (α := Fin 1) _
  bottomX_strictMono := Subsingleton.strictMono (α := Fin 1) _
  topX_mem _ := ⟨by linarith [neg_one_le_sin u], by linarith [sin_le_one u]⟩
  bottomX_mem _ := ⟨by norm_num, by norm_num⟩
  arc_end j b := by
    cases b
    · show !₂[2 + sin u * 0, 0, 0] = !₂[2, 0, 0]
      rw [mul_zero, add_zero]
    · show !₂[2 + sin u * 1, 0, 1] = !₂[2 + sin u, 0, 1]
      rw [mul_one]
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    have h1 : |sin u * s| ≤ 1 := by
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_one₀ (abs_sin_le_one u) hs.1.le hs.2.le
    have h2 : 0 < 2 + sin u * s ∧ 2 + sin u * s < 4 := by
      constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    exact ⟨h2, ⟨neg_one_lt_zero, one_pos⟩, hs⟩
  circFrame i := i.elim0
  arcFrame _ _ := !₂[0, 1, 0]
  circFrame_contDiff i := i.elim0
  arcFrame_contDiff _ := contDiff_const
  circFrame_ne i := i.elim0
  arcFrame_ne _ s _ c h := by
    rw [(hasDerivAt_strand (sin u) s).deriv] at h
    exact one_ne_zero ((congrArg (· 1) h).trans (mul_zero c))
  arcFrame_end _ _ := rfl

/-- In a framed isotopy of tangles in a box the ends may move, which they never do in a motion of
tangles in the slab. -/
theorem exists_isFramedIsotopy_topX_ne : ∃ H : ℝ → FramedTangle (TangleSkeleton.twist 1),
    Published.Tangle.IsFramedIsotopy H ∧ (H 0).topX ≠ (H 1).topX := by
  refine ⟨slide, ⟨⟨fun i => i.elim0, fun j => ?_⟩, fun i => i.elim0, fun j => contDiff_const⟩,
    fun h => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[2 + sin p.1 * p.2, 0, p.2] : EuclideanSpace ℝ (Fin 3))
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp <;> fun_prop
  · have h1 : 2 + sin 0 = 2 + sin 1 := congrFun h (0 : Fin 1)
    linarith [sin_zero, sin_pos_of_pos_of_le_one one_pos le_rfl]

end Published.Links.FramedMotion
