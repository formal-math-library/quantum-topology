/-
The sign of a crossing of the frame of slabs of a frame of push-offs.
-/
import Canon.Lemmas.Kontsevich.Invariance.PushoffSlabs
import Canon.Lemmas.Kontsevich.Invariance.EdgeSmooth
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# The sign of a crossing of the frame of slabs

In the frame of slabs of a frame of horizontal push-offs of a singular curve `κ`, the base
position of an edge is the complex coordinate of the point of the curve on the edge, as a function
of the height. Its derivative at the height of a parameter of the open arc of the edge is the
velocity of the complex coordinate of the curve divided by the velocity of its height. At a
double point, the triple product of the velocities of the two branches and the horizontal unit
direction of the push is the product of the two velocities of the height and of the speed at
which the first edge crosses the second one across the direction of the push. Hence this speed
has the sign given by the sign of the double point and the directions of the two edges.

## Main statements

* `Kontsevich.Invariance.deriv_base_pushoffSlabFrame`: the derivative of the base position of an
  edge with respect to the height.
* `Kontsevich.Invariance.pushoffSlabFrame_sign`: the side to which the pushed edge crosses the
  second edge of a crossing.
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The complex coordinate of a differentiable curve in `ℝ³` is differentiable, and its
derivative is the complex coordinate of the velocity of the curve. -/
theorem hasDerivAt_complex_coordinate {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun x => (⟨γ x 0, γ x 1⟩ : ℂ)) ⟨γ' 0, γ' 1⟩ t := by
  have h0 : HasDerivAt (fun x => γ x 0) (γ' 0) t :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t h
  have h1 : HasDerivAt (fun x => γ x 1) (γ' 1) t :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t h
  have h := h0.ofReal_comp.add (h1.ofReal_comp.mul_const Complex.I)
  have hfun : (fun x => (⟨γ x 0, γ x 1⟩ : ℂ)) =
      fun x => ((γ x 0 : ℝ) : ℂ) + ((γ x 1 : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.mk_eq_add_mul_I _ _
  rw [hfun, Complex.mk_eq_add_mul_I]
  exact h

/-- The velocity of a differentiable curve of period `2π` has the period `2π`. -/
theorem deriv_add_int_mul_of_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ (t : ℝ) (m : ℤ), γ (t + m * (2 * Real.pi)) = γ t) (x : ℝ) (m : ℤ) :
    deriv γ (x + m * (2 * Real.pi)) = deriv γ x := by
  rw [← deriv_comp_add_const]
  congr 1
  exact funext fun y => hγ y m

/-- For a horizontal unit vector `e` and two vectors `u`, `v` of `ℝ³` that are not horizontal,
the triple product of `u`, `v`, `e` is the product of the heights of `u` and `v` and of the
component across `e` of the difference of the slopes of `u` and `v`. -/
theorem tripleProduct_eq_mul_im {u v e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (he2 : e 2 = 0) (hu : u 2 ≠ 0) (hv : v 2 ≠ 0) :
    Knot.tripleProduct u v e = u 2 * v 2 *
      (((⟨u 0, u 1⟩ : ℂ) / ((u 2 : ℝ) : ℂ) - (⟨v 0, v 1⟩ : ℂ) / ((v 2 : ℝ) : ℂ)) /
        (⟨e 0, e 1⟩ : ℂ)).im := by
  have hn : e 0 * e 0 + e 1 * e 1 = 1 := by
    have h := he
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three, he2] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [h]
  have hns : Complex.normSq (⟨e 0, e 1⟩ : ℂ) = 1 := by
    rw [Complex.normSq_mk]
    exact hn
  rw [Knot.tripleProduct, Matrix.det_fin_three, Complex.div_im, hns]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const, he2, Complex.sub_re, Complex.sub_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, div_one]
  field_simp
  ring

variable {k : ℕ}

variable {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)}
  {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ} {L : (Fin k → Bool) → Knot3} {M : Picture}
  {s : Fin (M.c + 1) → ℝ} {A B : Fin k → Fin M.c} {ord : Fin k → Fin k}

/-- The derivative of the height of a corner of a frame of push-offs, at a parameter moved by
the period, is the height of the velocity of the singular curve. -/
theorem deriv_height_pushoff_add (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (ε : Fin k → Bool) (x : ℝ) (m : ℤ) :
    deriv ((L ε).height 0) (x + m * (2 * Real.pi)) = deriv κ x 2 := by
  have hh : (L ε).height 0 = fun t => κ t 2 := congrFun (height_pushoff hF hL ε) 0
  rw [hh, ← deriv_euclidean_apply (hF.sing.1.differentiable (by simp) _) 2,
    deriv_add_int_mul_of_periodic hF.apply_add_int_mul]

/-- The derivative of the base position of an edge at the height of a parameter
that lies, up to the period, in the open arc of the edge: the velocity of the complex coordinate
of the curve divided by the velocity of its height. -/
theorem deriv_base_pushoffSlabFrame (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) {g : Fin M.c} {x : ℝ} {m : ℤ}
    (hx : x + m * (2 * Real.pi) ∈ Ioo (s g.castSucc) (s g.succ)) :
    deriv ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base g) (κ x 2) =
      (⟨deriv κ x 0, deriv κ x 1⟩ : ℂ) / ((deriv κ x 2 : ℝ) : ℂ) := by
  have hh : (L fun _ => true).height 0 = fun t => κ t 2 :=
    congrFun (height_pushoff hF hL fun _ => true) 0
  have hper : κ (x + m * (2 * Real.pi)) = κ x := hF.apply_add_int_mul x m
  have halive : M.Alive g (κ x 2) := by
    have h := hP.alive_height hx
    rw [hh] at h
    simpa only [hper] using h
  have hparam : edgeParam (L fun _ => true) s g (κ x 2) = x + m * (2 * Real.pi) :=
    edgeParam_height_add hF hL hP hx
  have hθ : HasDerivAt (edgeParam (L fun _ => true) s g) (deriv κ x 2)⁻¹ (κ x 2) := by
    have h := hP.hasDerivAt_edgeParam halive
    rwa [hparam, deriv_height_pushoff_add hF hL] at h
  have hκ : HasDerivAt κ (deriv κ x) (edgeParam (L fun _ => true) s g (κ x 2)) := by
    have h := (hF.sing.1.differentiable (by simp) (x + m * (2 * Real.pi))).hasDerivAt
    rwa [deriv_add_int_mul_of_periodic hF.apply_add_int_mul, ← hparam] at h
  have hbase := hasDerivAt_complex_coordinate (hκ.scomp (κ x 2) hθ)
  have hfun : (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base g =
      fun t => (⟨(κ ∘ edgeParam (L fun _ => true) s g) t 0,
        (κ ∘ edgeParam (L fun _ => true) s g) t 1⟩ : ℂ) := rfl
  rw [hfun, hbase.deriv]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  · rw [Complex.div_ofReal_im]
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- If the real numbers `s₁ * (x * y * w)`, `s₂ * x` and `s₃ * y` are positive, then so is
`s₁ * s₂ * s₃ * w`. -/
theorem mul_mul_mul_pos_of_pos {s₁ s₂ s₃ x y w : ℝ} (h1 : 0 < s₁ * (x * y * w))
    (h2 : 0 < s₂ * x) (h3 : 0 < s₃ * y) : 0 < s₁ * s₂ * s₃ * w := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h2
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h3
  have hxy : 0 < x * x * (y * y) := mul_pos (mul_self_pos.2 hx) (mul_self_pos.2 hy)
  have h := mul_pos h1 (mul_pos h2 h3)
  have e : s₁ * (x * y * w) * (s₂ * x * (s₃ * y)) = s₁ * s₂ * s₃ * w * (x * x * (y * y)) := by
    ring
  rw [e] at h
  exact (mul_pos_iff_of_pos_right hxy).1 h

/-- The sign `1` or `-1` of a truth value, times a real number that is positive when the truth
value is true and negative when it is false, is positive. -/
theorem sign_mul_pos_of_iff {c : Bool} {x : ℝ} (h1 : c = true → 0 < x) (h2 : c = false → x < 0) :
    0 < (if c then (1 : ℝ) else -1) * x := by
  cases c
  · simpa using h2 rfl
  · simpa using h1 rfl

/-- The side to which the pushed edge crosses the second edge of a crossing. -/
theorem pushoffSlabFrame_sign (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s)
    (hA : ∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ))
    (hB : ∀ l, ∃ m : ℤ, b l + m * (2 * Real.pi) ∈ Ioo (s (B l).castSucc) (s (B l).succ))
    (l : Fin k) :
    0 < (if up l then (1 : ℝ) else -1) * (if M.up (A l) then 1 else -1) *
      (if M.up (B l) then 1 else -1) *
      ((deriv ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base (A l))
          (κ (a l) 2) -
        deriv ((pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).base (B l))
          (κ (a l) 2)) /
        (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).dir).im := by
  obtain ⟨m, hm⟩ := hA l
  obtain ⟨m', hm'⟩ := hB l
  have hxa : a l + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ) :=
    hm (a l) ⟨by linarith [hF.width_pos], by linarith [hF.width_pos]⟩
  have h1 := deriv_base_pushoffSlabFrame (A := A) (B := B) (ord := ord) hF hL hP hxa
  have h2 := deriv_base_pushoffSlabFrame (A := A) (B := B) (ord := ord) hF hL hP hm'
  rw [← hF.apply_eq l] at h2
  rw [h1, h2]
  -- the velocities of the height at the two parameters of the double point
  have hu := deriv_height_pushoff_add hF hL (fun _ => true) (a l) m
  have hv := deriv_height_pushoff_add hF hL (fun _ => true) (b l) m'
  have hu0 : deriv κ (a l) 2 ≠ 0 := hu ▸ hP.deriv_height_ne_zero hxa
  have hv0 : deriv κ (b l) 2 ≠ 0 := hv ▸ hP.deriv_height_ne_zero hm'
  have hT := tripleProduct_eq_mul_im hF.norm_dir hF.dir_two hu0 hv0
  have hdir : (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).dir =
      (⟨e 0, e 1⟩ : ℂ) := rfl
  rw [hdir]
  -- the three signs
  have p1 : 0 < (if up l then (1 : ℝ) else -1) *
      Knot.tripleProduct (deriv κ (a l)) (deriv κ (b l)) e :=
    sign_mul_pos_of_iff (fun h => (hF.up_iff l).1 h) fun h =>
      lt_of_le_of_ne (not_lt.1 fun hpos => Bool.false_ne_true (h ▸ (hF.up_iff l).2 hpos))
        (hF.tripleProduct_ne l)
  have p2 : 0 < (if M.up (A l) then (1 : ℝ) else -1) * deriv κ (a l) 2 :=
    sign_mul_pos_of_iff (fun h => hu ▸ hP.deriv_height_pos h hxa)
      fun h => hu ▸ hP.deriv_height_neg h hxa
  have p3 : 0 < (if M.up (B l) then (1 : ℝ) else -1) * deriv κ (b l) 2 :=
    sign_mul_pos_of_iff (fun h => hv ▸ hP.deriv_height_pos h hm')
      fun h => hv ▸ hP.deriv_height_neg h hm'
  rw [hT] at p1
  exact mul_mul_mul_pos_of_pos p1 p2 p3

end Invariance

end Kontsevich

end
