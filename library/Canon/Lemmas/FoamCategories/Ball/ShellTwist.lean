/-
A twist of the shell and surfaces carried by embeddings.
-/
import Canon.Lemmas.FoamCategories.Ball.BareShell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A twist of the shell

The isotopy of the unit ball that turns the plane of the first and last coordinates by an angle
`t π ρ(‖x‖²)`, where `ρ` vanishes near the spheres of radius `1/2` and `1` and is one where
`11/16 ≤ ‖x‖ ≤ 13/16`, and the image of an oriented surface under an injective immersion.

## Main definitions

* `FoamCat.OrientedSurface.mapImmersion`: the image of a surface.
* `FoamCat.BareShell.twist`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold

noncomputable section

namespace FoamCat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W']

/-- The image of a surface under an injective immersion. -/
def OrientedSurface.mapImmersion (S : OrientedSurface I W) (g : W → W') (hg : ContMDiff I I' ∞ g)
    (hi : Function.Injective g) (hd : ∀ x, Function.Injective (mfderiv I I' g x)) :
    OrientedSurface I' W' where
  carrier := g '' S.carrier
  boundary := g '' S.boundary
  frames := Prod.map (tangentMap I I' g) (tangentMap I I' g) '' S.frames
  exists_parametrization' := by
    obtain ⟨T, iT, h2, hc, cT, mT, oT, ι, hι, hinj, hdι, e1, e2, e3⟩ := S.exists_parametrization'
    have hcomp : ∀ s, mfderiv (𝓡∂ 2) I' (g ∘ ι) s =
        (mfderiv I I' g (ι s)).comp (mfderiv (𝓡∂ 2) I ι s) := fun s =>
      mfderiv_comp s ((hg (ι s)).mdifferentiableAt (by simp))
        ((hι s).mdifferentiableAt (by simp))
    refine ⟨T, iT, h2, hc, cT, mT, oT, g ∘ ι, hg.comp hι, hi.comp hinj,
      fun s => ?_, by rw [e1, range_comp], by rw [e2, image_comp], ?_⟩
    · rw [hcomp]
      exact (hd (ι s)).comp (hdι s)
    · rw [e3]
      ext p
      constructor
      · rintro ⟨-, ⟨s, b, hb, rfl⟩, rfl⟩
        refine ⟨s, b, hb, ?_⟩
        rw [hcomp]
        rfl
      · rintro ⟨s, b, hb, rfl⟩
        refine ⟨_, ⟨s, b, hb, rfl⟩, ?_⟩
        rw [hcomp]
        rfl

namespace BareShell

open FoamCat.UnitBall

/-- The twisting profile in the square of the radius. -/
def profile (u : ℝ) : ℝ :=
  Real.smoothTransition (20 * (u - 0.40)) * Real.smoothTransition (20 * (0.75 - u))

/-- It is one on the middle of the shell. -/
theorem profile_eq_one {u : ℝ} (h1 : 0.45 ≤ u) (h2 : u ≤ 0.70) : profile u = 1 := by
  rw [profile, Real.smoothTransition.one_of_one_le (by norm_num at h1 ⊢; linarith),
    Real.smoothTransition.one_of_one_le (by norm_num at h2 ⊢; linarith), one_mul]

/-- It vanishes outside the shell. -/
theorem profile_eq_zero {u : ℝ} (h : u ≤ 0.40 ∨ 0.75 ≤ u) : profile u = 0 := by
  rcases h with h | h
  · rw [profile, Real.smoothTransition.zero_of_nonpos (by norm_num at h ⊢; linarith), zero_mul]
  · rw [profile, Real.smoothTransition.zero_of_nonpos (x := 20 * (0.75 - u))
      (by norm_num at h ⊢; linarith), mul_zero]

/-- The turn of the plane of the first and last coordinates by the angle `θ`. -/
def turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 3, x 1, x 2, Real.sin θ * x 0 + Real.cos θ * x 3]

/-- A turn keeps the norm. -/
theorem norm_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖turn θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  congr 1
  simp [turn]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Opposite turns cancel. -/
theorem turn_turn_neg (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : turn θ (turn (-θ) x) = x := by
  have := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp [turn]
    linear_combination (x 0) * this
  · simp [turn]
  · simp [turn]
  · simp [turn]
    linear_combination (x 3) * this

/-- The twist in the space. -/
def twistSpace (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  turn (t * Real.pi * profile (‖x‖ ^ 2)) x

/-- It is smooth in both variables. -/
theorem contDiff_twistSpace : ContDiff ℝ ∞ (Function.uncurry twistSpace) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => q.2 i := fun i =>
    (contDiff_piLp_apply 2 (i := i)).comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
      q.1 * Real.pi * profile (‖q.2‖ ^ 2) :=
    (contDiff_fst.mul contDiff_const).mul
      (((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
        (Real.smoothTransition.contDiff.comp
          (contDiff_const.mul (contDiff_const.sub contDiff_id)))).comp
        ((contDiff_norm_sq ℝ).comp contDiff_snd))
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((Real.contDiff_cos.comp ha).mul (hp 0)).sub ((Real.contDiff_sin.comp ha).mul (hp 3))
  · exact hp 1
  · exact hp 2
  · exact ((Real.contDiff_sin.comp ha).mul (hp 0)).add ((Real.contDiff_cos.comp ha).mul (hp 3))

/-- Opposite twists cancel. -/
theorem twistSpace_twistSpace_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    twistSpace t (twistSpace (-t) x) = x := by
  rw [twistSpace, twistSpace, norm_turn, show -t * Real.pi * profile (‖x‖ ^ 2) =
    -(t * Real.pi * profile (‖x‖ ^ 2)) by ring, turn_turn_neg]

/-- The twist of the ball. -/
def twistFun (t : ℝ) (x : Pt) : Pt :=
  retract (twistSpace t x)

/-- Its value. -/
theorem coe_twistFun (t : ℝ) (x : Pt) :
    (twistFun t x : EuclideanSpace ℝ (Fin 4)) = twistSpace t x :=
  coe_retract (by rw [twistSpace, norm_turn]; exact norm_val_le x)

/-- A map of the space that keeps the ball, smooth with a parameter, is smooth on the ball. -/
theorem contMDiff_retract_param {F : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ F) (h : ∀ q : ℝ × Pt, ‖F (q.1, val q.2)‖ ≤ 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × Pt => retract (F (q.1, val q.2)) := by
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞
      fun q : ℝ × Pt => ((q.1, val q.2) : ℝ × EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_fst.prodMk_space (contMDiff_val.comp contMDiff_snd)
  exact contMDiffOn_retract.comp_contMDiff (hF.contMDiff.comp hpair) fun q =>
    mem_closedBall_zero_iff.2 (h q)

/-- A map smooth with a parameter is smooth at each parameter. -/
theorem contMDiff_at_param {G : ℝ × Pt → Pt}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ G) (t : ℝ) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun x => G (t, x) :=
  hG.comp (contMDiff_const.prodMk contMDiff_id)

/-- It is smooth in both variables. -/
theorem contMDiff_twistFun :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × Pt => twistFun q.1 q.2 := by
  have e : (fun q : ℝ × Pt => twistFun q.1 q.2) =
      fun q : ℝ × Pt => retract (Function.uncurry twistSpace (q.1, val q.2)) := funext fun q => by
    rw [twistFun, Function.uncurry_apply_pair]
  rw [e]
  exact contMDiff_retract_param (F := Function.uncurry twistSpace) contDiff_twistSpace fun q => by
    rw [Function.uncurry_apply_pair, twistSpace, norm_turn]
    exact norm_val_le q.2

/-- The twist at one time is smooth. -/
theorem contMDiff_twistFun_apply (t : ℝ) : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (twistFun t) :=
  contMDiff_at_param contMDiff_twistFun t

/-- Opposite twists of the ball cancel. -/
theorem twistFun_twistFun_neg (t : ℝ) (x : Pt) : twistFun t (twistFun (-t) x) = x :=
  val_injective (by rw [coe_twistFun, coe_twistFun, twistSpace_twistSpace_neg])

/-- The twist isotopy. -/
def twist (t : ℝ) : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt where
  toFun := twistFun t
  invFun := twistFun (-t)
  left_inv x := by simpa using twistFun_twistFun_neg (-t) x
  right_inv := twistFun_twistFun_neg t
  contMDiff_toFun := contMDiff_twistFun_apply t
  contMDiff_invFun := contMDiff_twistFun_apply (-t)

/-- The twist starts at the identity. -/
theorem twist_zero (x : Pt) : twist 0 x = x :=
  val_injective (by
    show (twistFun 0 x : EuclideanSpace ℝ (Fin 4)) = _
    rw [coe_twistFun]
    ext i
    fin_cases i <;> simp [twistSpace, turn])

/-- It fixes what lies outside the shell. -/
theorem twist_eq_self (t : ℝ) {x : Pt}
    (h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 0.40 ∨
      0.75 ≤ ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2) : twist t x = x :=
  val_injective (by
    show (twistFun t x : EuclideanSpace ℝ (Fin 4)) = _
    rw [coe_twistFun]
    ext i
    fin_cases i <;> simp [twistSpace, turn, profile_eq_zero h])

/-- It keeps the norm. -/
theorem norm_twist (t : ℝ) (x : Pt) :
    ‖(twist t x : EuclideanSpace ℝ (Fin 4))‖ = ‖(x : EuclideanSpace ℝ (Fin 4))‖ := by
  show ‖(twistFun t x : EuclideanSpace ℝ (Fin 4))‖ = _
  rw [coe_twistFun, twistSpace, norm_turn]

/-- The half turn moves the small sphere off itself. -/
theorem twist_sphereEmb_notMem
    (p : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    twist 1 (sphereEmb p) ∉ sphereSurface.carrier := by
  rintro ⟨q, hq⟩
  have hc := congrArg (fun z : Pt => (z : EuclideanSpace ℝ (Fin 4)) 3) hq
  have hn := norm_sphereEmb p
  have hone : profile (‖(sphereEmb p : EuclideanSpace ℝ (Fin 4))‖ ^ 2) = 1 :=
    profile_eq_one (by norm_num; nlinarith [hn.1]) (by norm_num; nlinarith [hn.2, hn.1])
  change (sphereEmb q : EuclideanSpace ℝ (Fin 4)) 3 =
    (twistFun 1 (sphereEmb p) : EuclideanSpace ℝ (Fin 4)) 3 at hc
  rw [coe_twistFun, twistSpace, hone] at hc
  simp [turn] at hc
  have h3 : ∀ r : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      1 / 2 ≤ (sphereEmb r : EuclideanSpace ℝ (Fin 4)) 3 := fun r => by
    rw [sphereEmb, coe_retract ((norm_le _).2.trans (by norm_num))]
    set s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (ModelChange.equiv _ _ _).symm r
    have h := PiLp.norm_apply_le (include3 (s : EuclideanSpace ℝ (Fin 3))) 3
    rw [norm_include3, mem_sphere_zero_iff_norm.1 s.2, Real.norm_eq_abs, abs_le] at h
    simp
    linarith [h.1]
  linarith [h3 p, h3 q]

end BareShell

end FoamCat

end
