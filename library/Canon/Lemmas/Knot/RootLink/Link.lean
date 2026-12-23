/-
The link cut out on the sphere, as the strands of a loop of configurations.
-/
import Canon.Lemmas.Knot.RootLink.Curve
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic

/-!
# The link cut out on the sphere

For a small scale the zero set of the polynomial on the sphere is the image, under the inverse
stereographic projection, of the link of the strands `Strands.pos`, and this is a transverse
ℂ-link.

## Main results

* `Knot.RootLink.Strands.isTransverseCLinkOf_link`.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Metric MvPolynomial Knot.TransverseCLink Braid.ClosedBraid

noncomputable section

namespace Knot.RootLink

variable {n : ℕ} {A : Fin n → Polynomial ℂ} {π : Equiv.Perm (Fin n)}

/-- A small scale together with the zeros `S` of the height across the strip. -/
structure Strands (D : Strip A π) where
  /-- The scale. -/
  ε : ℝ
  small : D.IsSmall ε
  /-- The place across the strip at which a strand meets the sphere. -/
  S : Fin n → ℝ → ℝ
  contDiff_S : ∀ b, ContDiff ℝ ∞ (S b)
  spec : ∀ b θ, S b θ ∈ Icc (-1 : ℝ) 1 ∧ D.height ε b θ (S b θ) = 0
  unique : ∀ b θ, ∀ s ∈ Icc (-1 : ℝ) 1, D.height ε b θ s = 0 → s = S b θ
  S_shift : ∀ b θ, S b (θ + 2 * Real.pi) = S (π b) θ

namespace Strands

variable {D : Strip A π} (T : Strands D)

/-- The root on the strand `b` at the angle `θ`. -/
def root (b : Fin n) (θ : ℝ) : ℂ := D.root b (T.S b θ, θ)

/-- The modulus of the first coordinate on the strand `b` at the angle `θ`. -/
def modulus (b : Fin n) (θ : ℝ) : ℝ := Real.exp (D.η * Real.sin (T.S b θ))

/-- The radius and height in `ℝ³` of the strand `b` at the angle `θ`. -/
def pos (b : Fin n) (θ : ℝ) : ℝ × ℝ :=
  (T.modulus b θ / (1 - T.ε * (T.root b θ).im),
    T.ε * (T.root b θ).re / (1 - T.ε * (T.root b θ).im))

/-- The point of the sphere of `ℝ⁴` on the strand `b` at the angle `θ`. -/
def point (b : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[T.modulus b θ * Real.cos θ, T.modulus b θ * Real.sin θ, T.ε * (T.root b θ).re,
    T.ε * (T.root b θ).im]

/-- The roots on the strands are bounded. -/
theorem norm_root_le (b : Fin n) (θ : ℝ) : ‖T.root b θ‖ ≤ D.bound := D.norm_root_le b _

/-- A full turn relabels the roots on the strands. -/
theorem root_shift (b : Fin n) (θ : ℝ) : T.root b (θ + 2 * Real.pi) = T.root (π b) θ := by
  rw [root, root, T.S_shift, D.root_shift]

/-- A full turn relabels the moduli. -/
theorem modulus_shift (b : Fin n) (θ : ℝ) :
    T.modulus b (θ + 2 * Real.pi) = T.modulus (π b) θ := by
  rw [modulus, modulus, T.S_shift]

/-- A full turn relabels the positions. -/
theorem pos_shift (b : Fin n) (θ : ℝ) : T.pos b (θ + 2 * Real.pi) = T.pos (π b) θ := by
  simp only [pos, root_shift, modulus_shift]

/-- The real parts of the roots are bounded. -/
theorem abs_re_le (b : Fin n) (θ : ℝ) : |(T.root b θ).re| ≤ D.bound :=
  (Complex.abs_re_le_norm _).trans (T.norm_root_le b θ)

/-- The imaginary parts of the roots are bounded. -/
theorem abs_im_le (b : Fin n) (θ : ℝ) : |(T.root b θ).im| ≤ D.bound :=
  (Complex.abs_im_le_norm _).trans (T.norm_root_le b θ)

/-- The denominators of the projection stay away from zero. -/
theorem half_le (b : Fin n) (θ : ℝ) : 1 / 2 ≤ 1 - T.ε * (T.root b θ).im := by
  nlinarith [(abs_le.1 (T.abs_im_le b θ)).2, T.small.pos, T.small.mul_bound]

/-- The roots on the strands are smooth. -/
theorem contDiff_root (b : Fin n) : ContDiff ℝ ∞ (T.root b) :=
  (D.contDiff_root b).comp ((T.contDiff_S b).prodMk contDiff_id)

/-- The positions of the strands are smooth. -/
theorem contDiff_pos (b : Fin n) : ContDiff ℝ ∞ (T.pos b) := by
  have h1 : ContDiff ℝ ∞ (T.modulus b) :=
    (contDiff_const.mul (Real.contDiff_sin.comp (T.contDiff_S b))).exp
  have h2 : ContDiff ℝ ∞ fun θ => (T.root b θ).re :=
    Complex.reCLM.contDiff.comp (T.contDiff_root b)
  have h3 : ContDiff ℝ ∞ fun θ => 1 - T.ε * (T.root b θ).im :=
    contDiff_const.sub (contDiff_const.mul (Complex.imCLM.contDiff.comp (T.contDiff_root b)))
  have h4 : ∀ θ, 1 - T.ε * (T.root b θ).im ≠ 0 := fun θ =>
    (one_half_pos.trans_le (T.half_le b θ)).ne'
  exact (h1.div h3 h4).prodMk ((contDiff_const.mul h2).div h3 h4)

/-- The strands stay off the axis. -/
theorem pos_fst_pos (b : Fin n) (θ : ℝ) : 0 < (T.pos b θ).1 :=
  div_pos (Real.exp_pos _) (one_half_pos.trans_le (T.half_le b θ))

/-- The strands lie on the sphere. -/
theorem modulus_sq (b : Fin n) (θ : ℝ) :
    T.modulus b θ ^ 2 + T.ε ^ 2 * ‖T.root b θ‖ ^ 2 = 1 := by
  have h := (T.spec b θ).2
  rw [Strip.height] at h
  rw [modulus, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (D.η * Real.sin (T.S b θ)) =
    2 * D.η * Real.sin (T.S b θ) by push_cast; ring, root]
  linarith

/-- The position of a strand is the projection of its point on the sphere. -/
theorem stereoInv_cyl_pos (b : Fin n) (θ : ℝ) :
    (stereoInv (cyl (T.pos b θ) θ) : EuclideanSpace ℝ (Fin 4)) = T.point b θ := by
  have h1 := T.modulus_sq b θ
  have h2 : ‖T.root b θ‖ ^ 2 = (T.root b θ).re ^ 2 + (T.root b θ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hn : ‖T.point b θ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_four, one_pow]
    simp only [point, Matrix.cons_val]
    rw [h2] at h1
    linear_combination h1 + T.modulus b θ ^ 2 * Real.sin_sq_add_cos_sq θ
  have h3 : T.point b θ 3 ≠ 1 := by
    have := T.half_le b θ
    simp only [point, Matrix.cons_val]
    linarith
  have h4 : stereoProj (T.point b θ) = cyl (T.pos b θ) θ := by
    ext i
    fin_cases i <;> simp [stereoProj, point, pos, cyl] <;> ring
  rw [← h4, stereoInv_stereoProj hn h3]

/-- The point on the sphere, in complex coordinates. -/
theorem toC2_point (b : Fin n) (θ : ℝ) :
    toC2 (T.point b θ) = D.curvePoint T.ε b (T.S b θ) θ := by
  funext j
  fin_cases j
  · apply Complex.ext <;>
      simp [toC2, point, Strip.curvePoint, stripPoint, modulus, Complex.exp_re, Complex.exp_im,
        -Complex.ofReal_sin]
  · apply Complex.ext <;> simp [toC2, point, Strip.curvePoint, root]

/-- The velocity of the lifted strand, in terms of the tangent vector across the strip. -/
theorem exists_velocity (b : Fin n) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ μ : ℂ, 0 < μ.im ∧
      deriv (fun x => D.curvePoint T.ε b (T.S b (d * x)) (d * x)) t =
        μ • D.tangent T.ε b (T.S b (d * t)) (d * t) ∧
      radial (D.curvePoint T.ε b (T.S b (d * t)) (d * t))
        (μ • D.tangent T.ε b (T.S b (d * t)) (d * t)) = 0 := by
  set G : ℝ → Fin 2 → ℂ := fun x => D.curvePoint T.ε b (T.S b (d * x)) (d * x) with hG
  set θ := d * t with hθ
  set s := T.S b θ with hs
  have hS : HasDerivAt (fun x => T.S b (d * x)) (d * deriv (T.S b) θ) t := by
    have h := (((T.contDiff_S b).differentiable (by simp) θ).hasDerivAt).comp t
      ((hasDerivAt_id t).const_mul d)
    simpa [Function.comp_def, mul_comm] using! h
  have hlin : HasDerivAt (fun x => d * x) d t := by simpa using (hasDerivAt_id t).const_mul d
  have hG0 : HasDerivAt (fun x => G x 0) (stripPoint D.η (s, θ) *
      (((D.η * (Real.cos s * (d * deriv (T.S b) θ)) : ℝ) : ℂ) + (d : ℂ) * Complex.I)) t := by
    have h := (((hS.sin).const_mul D.η).ofReal_comp.add
      ((hlin.ofReal_comp).mul_const Complex.I)).cexp
    simpa [hG, Strip.curvePoint, stripPoint, hs, hθ] using! h
  have hG1 : DifferentiableAt ℝ (fun x => G x 1) t := by
    have h := (((T.contDiff_root b).comp ((contDiff_const (c := d)).mul contDiff_id)).differentiable
      (by simp) t).const_mul (T.ε : ℂ)
    simpa [hG, Strip.curvePoint, root, Function.comp_def] using! h
  have hGd : DifferentiableAt ℝ G t := by
    refine differentiableAt_pi.2 fun j => ?_
    fin_cases j
    · exact hG0.differentiableAt
    · exact hG1
  set τ := deriv G t with hτ
  have hτd : HasDerivAt G τ t := hGd.hasDerivAt
  have hs1 : s ∈ Icc (-1 : ℝ) 1 := (T.spec b θ).1
  have hcos : 0 < Real.cos s := by
    have hpi := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
  have hker : differential (poly (T.ε : ℂ) A) (G t) τ = 0 := by
    have h := hasDerivAt_eval (poly (T.ε : ℂ) A) hτd
    simp only [hG, Strip.eval_curvePoint] at h
    exact h.unique (hasDerivAt_const t 0)
  set μ : ℂ := ((d * deriv (T.S b) θ : ℝ) : ℂ) + (d / (D.η * Real.cos s) : ℝ) * Complex.I with hμ
  have hη := D.η_pos
  have hτ0 : τ 0 = μ * D.tangent T.ε b s θ 0 := by
    rw [(hasDerivAt_pi.1 hτd 0).unique hG0, hμ]
    have hc : ((D.η * Real.cos s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hη hcos).ne'
    simp only [Strip.tangent, Matrix.cons_val_zero, Complex.ofReal_div]
    field_simp
    push_cast
    ring
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [hμ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
    positivity
  · exact D.eq_smul_tangent T.small b hs1 θ hker hτ0
  · rw [← D.eq_smul_tangent T.small b hs1 θ hker hτ0]
    have h := Strip.hasDerivAt_norm_sq hτd
    simp only [hG, Strip.norm_sq_curvePoint, (T.spec b _).2] at h
    have h1 := h.unique (hasDerivAt_const t ((0 : ℝ) + 1))
    linarith

variable {m : ℕ} (f : Fin m → Fin n) (hf : ∀ k, ∃! c, π.SameCycle (f c) k)
  (hinj : ∀ θ, Function.Injective fun b => T.pos b θ)

/-- The link of the strands. -/
def link : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m :=
  strandLink π T.pos f hf T.contDiff_pos T.pos_shift hinj T.pos_fst_pos

/-- The link of the strands is the zero set on the sphere. -/
theorem carrier_link :
    (T.link f hf hinj).toSphere.carrier =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        eval (toC2 x) (poly (T.ε : ℂ) A) = 0} := by
  rw [Link.carrier_toSphere, carrier_eq_of_strands π T.pos T.pos_shift hf (T.link f hf hinj)
    fun c t => strandLink_apply π T.pos f hf T.contDiff_pos T.pos_shift hinj T.pos_fst_pos c t]
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨b, θ, rfl⟩, rfl⟩
    rw [T.stereoInv_cyl_pos, T.toC2_point, Strip.eval_curvePoint]
  · intro h
    set y := (x : EuclideanSpace ℝ (Fin 4))
    have hy : ‖y‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
    rw [norm_sq_eq_sum_four] at hy
    have hnorm : ‖(⟨y 0, y 1⟩ : ℂ)‖ ^ 2 + ‖(⟨y 2, y 3⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk,
        Complex.normSq_mk]
      linarith
    obtain ⟨b, θ, s, hs, h0, hz, hw⟩ := D.exists_eq_of_eval_eq_zero T.small hnorm h
    obtain rfl := T.unique b θ s hs h0
    refine ⟨_, ⟨b, θ, rfl⟩, Subtype.ext ?_⟩
    rw [T.stereoInv_cyl_pos]
    have hC : toC2 y = toC2 (T.point b θ) := by
      rw [T.toC2_point, Strip.curvePoint, ← hz, ← hw]
      rfl
    have h0' := congrFun hC 0
    have h1' := congrFun hC 1
    simp only [toC2, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mk.injEq] at h0' h1'
    ext j
    fin_cases j
    exacts [h0'.1.symm, h0'.2.symm, h1'.1.symm, h1'.2.symm]

/-- The components of the link in complex coordinates. -/
theorem toC2_link (c : Fin m) (t : ℝ) :
    toC2 ((T.link f hf hinj).toSphere c t) =
      D.curvePoint T.ε (f c) (T.S (f c) (Function.minimalPeriod π (f c) * t))
        (Function.minimalPeriod π (f c) * t) := by
  rw [← toC2_point, ← stereoInv_cyl_pos]
  rfl

/-- The zero set of the polynomial on the sphere is the transverse ℂ-link of the strands. -/
theorem isTransverseCLinkOf_link (hn : 0 < n) :
    IsTransverseCLinkOf (poly (T.ε : ℂ) A) (T.link f hf hinj).toSphere := by
  refine ⟨poly_ne_C (Complex.ofReal_ne_zero.2 T.small.pos.ne') hn A, ?_, T.carrier_link f hf hinj,
    fun c t v hv hout => ?_⟩
  · intro x hx
    obtain ⟨c, t, rfl⟩ : ∃ c t, (T.link f hf hinj).toSphere c t = x := by
      have h : x ∈ (T.link f hf hinj).toSphere.carrier := by
        rw [T.carrier_link f hf hinj]
        exact hx
      simpa [Link.carrier] using h
    rw [T.toC2_link f hf hinj]
    set b := f c
    set θ := (Function.minimalPeriod π b : ℝ) * t
    have hspec := D.tangent_spec T.small b (T.spec b θ).1 θ
    refine ⟨⟨![0, 1], ?_⟩, D.tangent T.ε b (T.S b θ) θ, hspec.1, hspec.2.ne'⟩
    simpa [differential, Fin.sum_univ_two] using
      D.pderiv_one_ne_zero T.small.pos.ne' b (T.S b θ) θ
  · simp only [toC2_link] at hv hout ⊢
    set b := f c
    set d := (Function.minimalPeriod π b : ℝ)
    have hd : 0 < d := Nat.cast_pos.2 (minimalPeriod_pos π b)
    set s := T.S b (d * t)
    have hs : s ∈ Icc (-1 : ℝ) 1 := (T.spec b _).1
    have hv' : v = (v 0 / D.tangent T.ε b s (d * t) 0) • D.tangent T.ε b s (d * t) :=
      D.eq_smul_tangent T.small b hs _ hv
        (div_mul_cancel₀ _ (D.tangent_zero_ne_zero hs T.ε b _)).symm
    obtain ⟨μ, hμ, hder, hrad⟩ := T.exists_velocity b hd t
    rw [hder]
    exact exists_pos_smul (D.tangent_spec T.small b hs _).2 hv' hout hrad hμ

end Strands

end Knot.RootLink
