/-
The thickened annulus is a retract, up to isotopy, of the thickened torus.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Skein.LensSpace.Shell

/-!
# The shell undoes the decoration of the longitude

The thickened torus sits in the open solid torus as the complement of its core, by
`Skein.Lens.shell`.  The thickened annulus around the first axis of the torus is thereby carried
onto the half `0 < x` of the solid torus, the plane having coordinates `(x, y)`, by the map
`(r, t) ↦ (eᵗ c, -eᵗ c r)` with `c = (1 + r²)^(-1/2)`.  This map is joined to the identity by
the injective maps `rot ∘ stretch ∘ lift`: the lift moves the height by `log c`, the stretch is
`(r, t) ↦ (r eᵗ, eᵗ)`, the turn is by a right angle, and each of the three is moved to the
identity.

Hence the shell induces a left inverse of the decoration of the longitude: a relation between
decorated closed braids in the thickened torus is a relation in the annulus.

## Main results

* `Homfly.TorusAlgebra.map_shell_decorate_one`: the shell undoes `decorate 1`.
* `Homfly.TorusAlgebra.decorate_one_injective`: `decorate 1` is injective.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open scoped Manifold ContDiff
open Skein Set Function TorusPlacement

/-- The lift of the heights by `(u - 1) / 2 · log (1 + r²)`. -/
def lift (u : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  (q.1, q.2 + (u - 1) / 2 * Real.log (1 + q.1.2 ^ 2))

/-- The widening of the first plane coordinate by the factor `(1 - u) eᵗ + u`. -/
def widen (u : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1, q.1.2 * ((1 - u) * Real.exp q.2 + u)), q.2)

/-- The change of height `t ↦ (1 - u) eᵗ + u t`. -/
def climb (u t : ℝ) : ℝ :=
  (1 - u) * Real.exp t + u * t

/-- The turn of the plane by the angle `θ`, clockwise. -/
def turn (θ : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1, Real.cos θ * q.1.2 + Real.sin θ * q.2), -Real.sin θ * q.1.2 + Real.cos θ * q.2)

/-- The isotopy from the shell on the longitudinal annulus to the identity. -/
def retract (u : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  turn ((1 - u) * (Real.pi / 2))
    (FramedSkeinAlgebra.planeChange id (climb u) (widen u (lift u q)))

/-- At the end the isotopy is the identity. -/
theorem retract_one (q : (Circle × ℝ) × ℝ) : retract 1 q = q := by
  simp [retract, turn, FramedSkeinAlgebra.planeChange, climb, widen, lift]

/-- At the start the isotopy is the shell on the longitudinal annulus. -/
theorem retract_zero (q : (Circle × ℝ) × ℝ) :
    retract 0 q = Lens.shell (slopeEmbedding 1 q) := by
  obtain ⟨⟨l, r⟩, t⟩ := q
  have hp : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have he : Real.exp ((0 - 1) / 2 * Real.log (1 + r ^ 2)) = 1 / Real.sqrt (1 + r ^ 2) := by
    rw [one_div, ← Real.exp_log (Real.sqrt_pos.2 hp), ← Real.exp_neg, Real.log_sqrt hp.le]
    ring_nf
  have hs : slopeEmbedding 1 ((l, r), t) = ((l, Circle.exp (Real.arctan r)), t) := by
    simp [slopeEmbedding, thickMatrix, axisAnnulus]
  rw [hs]
  simp only [retract, turn, FramedSkeinAlgebra.planeChange, climb, widen, lift, Lens.shell, id,
    Real.exp_add, he, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_arctan, Real.sin_arctan, sub_zero, one_mul, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> simp only <;> ring

/-- The lifts are smooth, jointly in the parameter and the point. -/
theorem contMDiff_lift : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
    ℝ))) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
    fun x : ℝ × ((Circle × ℝ) × ℝ) => lift x.1 x.2 := by
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => x.2.1.2 :=
    contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - 1) / 2 * Real.log (1 + p.2 ^ 2) :=
    ContDiff.mul (by fun_prop) (ContDiff.log (by fun_prop) fun p => by positivity)
  exact (contMDiff_fst.comp contMDiff_snd).prodMk
    ((contMDiff_snd.comp contMDiff_snd).add
      (hg.contMDiff.comp (contMDiff_fst.prodMk_space hr)))

/-- The widenings are smooth, jointly in the parameter and the point. -/
theorem contMDiff_widen : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
    ℝ))) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
    fun x : ℝ × ((Circle × ℝ) × ℝ) => widen x.1 x.2 := by
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => x.2.1.2 :=
    contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * Real.exp p.2 + p.1 := by fun_prop
  exact ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
    (hr.mul (hg.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_snd.comp contMDiff_snd))))).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The turns are smooth, jointly in the angle and the point. -/
theorem contMDiff_turn : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
    ℝ))) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
    fun x : ℝ × ((Circle × ℝ) × ℝ) => turn x.1 x.2 := by
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => x.2.1.2 :=
    contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => Real.cos x.1 :=
    Real.contDiff_cos.contMDiff.comp contMDiff_fst
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => Real.sin x.1 :=
    Real.contDiff_sin.contMDiff.comp contMDiff_fst
  exact ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
    ((hc.mul hr).add (hs.mul (contMDiff_snd.comp contMDiff_snd)))).prodMk
    ((hs.neg.mul hr).add (hc.mul (contMDiff_snd.comp contMDiff_snd)))

/-- A family of bands followed by a map with a smooth left inverse is a family of bands. -/
theorem isBandFamily_of_leftInverse {F G : (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ}
    (hF : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
        ℝ)) ∞ F) (hG : ∀ x, MDifferentiableAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ,
        ℝ)).prod 𝓘(ℝ, ℝ)) G (F x))
    (hGF : LeftInverse G F) {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) : IsBandFamily (((𝓡 1).prod 𝓘(ℝ,
        ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => F (b i p) := by
  refine hb.comp_of_injOn hF hGF.injective.injOn (fun x _ => ?_)
    fun x _ => BoundarylessManifold.isInteriorPoint
  have h := mfderiv_comp x (hG x) (hF.mdifferentiableAt (x := x) (by simp))
  rw [show G ∘ F = id from funext hGF, mfderiv_id] at h
  intro v w hvw
  exact (DFunLike.congr_fun h v).trans
    ((congrArg (mfderiv (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
        ℝ)) G (F x)) hvw).trans (DFunLike.congr_fun h w).symm)

/-- The isotopy carries a family of bands to a family of bands. -/
theorem isBandFamily_retract {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ} (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
        ℝ)) b) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => retract u (b i p) := by
  have hl : ∀ c, ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
      ℝ)) ∞ (lift c) := fun c =>
    contMDiff_lift.comp (contMDiff_const.prodMk contMDiff_id)
  have hw : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
      ℝ)) ∞ (widen u) :=
    contMDiff_widen.comp (contMDiff_const.prodMk contMDiff_id)
  have ht : ∀ θ, ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
      ℝ)) ∞ (turn θ) := fun θ =>
    contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
  have hpos : ∀ t, 0 < (1 - u) * Real.exp t + u := fun t => by
    rcases hu.2.eq_or_lt with rfl | h
    · simp
    · nlinarith [mul_pos (sub_pos.2 h) (Real.exp_pos t), hu.1]
  have h1 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => lift u (b i p) :=
    isBandFamily_of_leftInverse (hl u) (fun x => (hl (2 - u)).mdifferentiableAt (by simp))
      (fun q => Prod.ext rfl (by simp only [lift]; ring)) hb
  have hv : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
      ℝ)) ∞ fun q : (Circle × ℝ) × ℝ =>
      ((q.1.1, q.1.2 * ((1 - u) * Real.exp q.2 + u)⁻¹), q.2) := by
    have hg : ContDiff ℝ ∞ fun t : ℝ => ((1 - u) * Real.exp t + u)⁻¹ :=
      ContDiff.inv (by fun_prop) fun t => (hpos t).ne'
    exact ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul (hg.contMDiff.comp contMDiff_snd))).prodMk
      contMDiff_snd
  have h2 := isBandFamily_of_leftInverse hw (fun x => hv.mdifferentiableAt (by simp))
    (fun q => by simp [widen, (hpos q.2).ne']) h1
  have hd : ∀ t, HasDerivAt (climb u) ((1 - u) * Real.exp t + u) t := fun t => by
    have h := ((Real.hasDerivAt_exp t).const_mul (1 - u)).add ((hasDerivAt_id' t).const_mul u)
    simp only [mul_one] at h
    exact h
  have h3 := FramedSkeinAlgebra.isBandFamily_planeChange h2 contDiff_id
    (fun t => by simp) (g := climb u) (by unfold climb; fun_prop)
    (fun t => by rw [(hd t).deriv]; exact hpos t)
  refine isBandFamily_of_leftInverse (ht ((1 - u) * (Real.pi / 2)))
    (fun x => (ht (-((1 - u) * (Real.pi / 2)))).mdifferentiableAt (by simp)) (fun q => ?_) h3
  have hcs := Real.sin_sq_add_cos_sq ((1 - u) * (Real.pi / 2))
  simp only [turn, Real.cos_neg, Real.sin_neg]
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> simp only
  · linear_combination q.1.2 * hcs
  · linear_combination q.2 * hcs

/-- A moved band depends smoothly on the parameter and the point of the band. -/
theorem contMDiff_retract {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ =>
        retract p.1 (b i p.2) := by
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
    contDiff_fst.contMDiff
  have h1 := contMDiff_lift.comp (hu.prodMk ((hb.1 i).comp contDiff_snd.contMDiff))
  have h2 := contMDiff_widen.comp (hu.prodMk h1)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => climb p.1 p.2 := by unfold climb; fun_prop
  have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ =>
      FramedSkeinAlgebra.planeChange id (climb p.1) (widen p.1 (lift p.1 (b i p.2))) :=
    (contMDiff_fst.comp h2).prodMk
      (hc.contMDiff.comp (hu.prodMk_space (contMDiff_snd.comp h2)))
  have hθ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × ℝ × ℝ => (1 - p.1) * (Real.pi / 2) :=
    (contDiff_const.sub contDiff_fst).mul contDiff_const |>.contMDiff
  exact contMDiff_turn.comp (hθ.prodMk h3)

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The shell undoes the decoration of the longitude. -/
theorem map_shell_decorate_one
    (x : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
      (o' := thickenedOrientation annulusOrientation) (j := Lens.shell) a z δ
      Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
      (decorate a z δ 1 x) = x := by
  let T : FramedSkein (thickenedOrientation annulusOrientation) a z δ →ₗ[R]
      FramedSkein (thickenedOrientation annulusOrientation) a z δ :=
    (FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
      (o' := thickenedOrientation annulusOrientation) (j := Lens.shell) a z δ
      Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell).comp (decorate a z δ 1)
  have h : T = LinearMap.id := FramedSkein.hom_ext fun n b hb => by
    simp only [T, LinearMap.comp_apply, LinearMap.id_apply, decorate]
    erw [FramedSkein.map_mk, FramedSkein.map_mk]
    refine FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u i p => retract u (b i p), Equiv.refl _, fun _ => 1, contMDiff_retract hb,
        fun u hu => isBandFamily_retract hu hb, fun _ => abs_one, ?_, fun i s t => ?_⟩))
    · funext i p
      exact retract_zero _
    · simpa using retract_one (b i (s, t))
  exact LinearMap.congr_fun h x

/-- The decoration of the longitude is injective. -/
theorem decorate_one_injective : Injective (decorate a z δ 1) :=
  LeftInverse.injective (map_shell_decorate_one a z δ)

end Homfly.TorusAlgebra
