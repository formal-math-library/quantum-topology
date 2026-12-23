/-
Tubes in the solid torus, around its core and around a curve that runs twice around it.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tubes in the solid torus

The plane is mapped onto an open disc by `OpenPartialHomeomorph.univBall`.  With this map the open
solid torus `S¹ × ℂ` is embedded into the interior of the solid torus `S¹ × D²`, onto a tube around
the core or onto a tube around the curve `z ↦ (z², z/2)`, the `(2, 1)`-cable of the core.

## Main definitions

* `Published3.coreTube`, `Published3.doubleTube`: the two tubes.
* `Published3.flatTube`: the first tube, squeezed along the core.

## Main results

* `Published3.isLocalDiffeomorph_coreTube`, `Published3.isLocalDiffeomorph_doubleTube`: the two
  tubes are local diffeomorphisms.
* `Published3.mfderiv_flatTube`: the squeezed tube is not.
-/

open Filter OpenPartialHomeomorph Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3

/-- The standard map of a Euclidean space onto a ball is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (univBall c r) := fun x =>
  ⟨{ toPartialEquiv := (univBall c r).toPartialEquiv
     open_source := (univBall c r).open_source
     open_target := (univBall c r).open_target
     contMDiffOn_toFun := contDiff_univBall.contMDiff.contMDiffOn
     contMDiffOn_invFun := by
      have h : ContDiffOn ℝ ∞ (univBall c r).symm (Metric.ball c r) := contDiffOn_univBall_symm
      rw [← univBall_target c hr] at h
      exact h.contMDiffOn }, by simp, fun _ _ => rfl⟩

/-- The values of the standard map of a Euclidean space onto a ball lie in the ball. -/
theorem dist_univBall_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) (x : E) : dist (univBall c r x) c < r := by
  have h := (univBall c r).map_source (x := x) (by simp)
  rwa [univBall_target c hr, Metric.mem_ball] at h

/-- The standard map of a Euclidean space onto a ball is injective. -/
theorem injective_univBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (r : ℝ) : Function.Injective (univBall c r) := fun x y h =>
  (univBall c r).injOn (by simp) (by simp) h

/-- The norm of the values of the standard map of the plane onto the unit disc. -/
theorem norm_sq_univBall (w : ℂ) : ‖univBall (0 : ℂ) 1 w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  have h : univBall (0 : ℂ) 1 w = univUnitBall w := by
    simp [univBall, unitBallBall]
  rw [h, univUnitBall_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- The squaring map of the circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circle_sq :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ 2 := fun z => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (Manifold.isLocalDiffeomorph_circleExp t)
    (Manifold.isLocalDiffeomorph_circleExp_mul (c := ((2 : ℕ) : ℝ)) (by simp) t)
    (.of_forall fun s => (Circle.exp_natCast_mul s 2).symm)

/-- The tube `(z, w) ↦ (z, β w)` around the core of the solid torus, where `β` is the standard map
of the plane onto the unit disc. -/
def coreTube (p : Circle × ℂ) : Circle × ℂ := (p.1, univBall 0 1 p.2)

theorem isLocalDiffeomorph_coreTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ coreTube :=
  ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph).prodMap
    (isLocalDiffeomorph_univBall 0 one_pos)

theorem injective_coreTube : Function.Injective coreTube :=
  Function.injective_id.prodMap (injective_univBall 0 1)

/-- The diffeomorphism `(z, w) ↦ (z, z w)` of `S¹ × ℂ`. -/
def solidTorusTurn : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1, p.1 * p.2)
  invFun p := (p.1, (p.1⁻¹ : Circle) * p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((Manifold.contMDiff_circle_coe.comp contMDiff_fst.inv).prodMk_space contMDiff_snd))

/-- The tube `(z, w) ↦ (z², z β w)` around the curve `z ↦ (z², z/2)`, where `β` is the standard map
of the plane onto the disc with centre `1/2` and radius `1/4`. -/
def doubleTube (p : Circle × ℂ) : Circle × ℂ := (p.1 ^ 2, p.1 * univBall (1 / 2 : ℂ) (1 / 4) p.2)

theorem isLocalDiffeomorph_doubleTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ doubleTube := fun p => by
  have h1 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id (univBall (1 / 2 : ℂ) (1 / 4)) : Circle × ℂ → Circle × ℂ) :=
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph).prodMap
      (isLocalDiffeomorph_univBall _ (by norm_num))
  have h2 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map (fun z : Circle => z ^ 2) id : Circle × ℂ → Circle × ℂ) :=
    isLocalDiffeomorph_circle_sq.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
  exact ((h1 p).comp _ _ (solidTorusTurn.isLocalDiffeomorph _)).comp _ _ (h2 _)

theorem injective_doubleTube : Function.Injective doubleTube := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hre : ∀ u, 0 < (univBall (1 / 2 : ℂ) (1 / 4) u).re := fun u => by
    have hd := (Complex.abs_re_le_norm _).trans_lt
      (mem_ball_iff_norm.1 (dist_univBall_lt (1 / 2 : ℂ) (r := 1 / 4) (by norm_num) u))
    rw [Complex.sub_re, abs_lt] at hd
    norm_num at hd
    linarith
  have h3 : (z : ℂ) ^ 2 = (z' : ℂ) ^ 2 := congrArg (fun x : Circle => (x : ℂ)) h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
  · obtain rfl : z = z' := Circle.ext h4
    exact Prod.ext rfl (injective_univBall _ _ (mul_left_cancel₀ z.coe_ne_zero h2))
  · rw [h4, neg_mul, ← mul_neg] at h2
    have h5 := congrArg Complex.re (mul_left_cancel₀ z'.coe_ne_zero h2)
    rw [Complex.neg_re] at h5
    linarith [hre w, hre w']

theorem norm_coreTube_lt (p : Circle × ℂ) : ‖(coreTube p).2‖ < 1 :=
  mem_ball_zero_iff.1 (dist_univBall_lt (0 : ℂ) one_pos p.2)

theorem norm_doubleTube_lt (p : Circle × ℂ) : ‖(doubleTube p).2‖ < 1 := by
  have h := mem_ball_iff_norm.1 (dist_univBall_lt (1 / 2 : ℂ) (r := 1 / 4) (by norm_num) p.2)
  have h' := norm_le_norm_add_norm_sub' (univBall (1 / 2 : ℂ) (1 / 4) p.2) (1 / 2)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [doubleTube, norm_mul, Circle.norm_coe, one_mul]
  linarith

/-- The homeomorphism `x ↦ x ^ 3` of the line. -/
def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  ((show Odd 3 by decide).strictMono_pow.orderIsoOfSurjective (fun x : ℝ => x ^ 3)
    ((continuous_pow 3).surjective (tendsto_pow_atTop (by norm_num)) (by
      have h : Tendsto (fun x : ℝ => -((-x) ^ 3)) atBot atBot := tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop)
      exact h.congr fun x => by ring))).toHomeomorph

/-- The map `x + i y ↦ x ^ 3 + i y ^ 3` of the plane. -/
def cubePlane (w : ℂ) : ℂ := (w.re ^ 3 : ℝ) + (w.im ^ 3 : ℝ) * Complex.I

theorem contDiff_cubePlane : ContDiff ℝ ∞ cubePlane :=
  (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.pow 3)).add
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.pow 3)).mul contDiff_const)

theorem isHomeomorph_cubePlane : IsHomeomorph cubePlane := by
  have h : cubePlane = Complex.equivRealProdCLM.toHomeomorph.trans
      ((cubeHomeomorph.prodCongr cubeHomeomorph).trans
        Complex.equivRealProdCLM.symm.toHomeomorph) := by
    ext w
    exact (Complex.mk_eq_add_mul_I _ _).symm
  rw [h]
  exact Homeomorph.isHomeomorph _

theorem hasFDerivAt_cubePlane : HasFDerivAt cubePlane (0 : ℂ →L[ℝ] ℂ) 0 := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re ^ 3) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have := (Complex.reCLM.hasFDerivAt (x := 0)).pow 3
    simpa using this
  have h2 : HasFDerivAt (fun w : ℂ => w.im ^ 3) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have := (Complex.imCLM.hasFDerivAt (x := 0)).pow 3
    simpa using this
  have h3 : HasFDerivAt cubePlane _ 0 := (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) h1).add
    ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) h2).mul_const Complex.I)
  exact h3.congr_fderiv (by simp)

/-- The tube around the core of the solid torus, squeezed along the core: a smooth homeomorphism
onto a tube whose differentials are not injective along the core. -/
def flatTube (p : Circle × ℂ) : Circle × ℂ := coreTube (p.1, cubePlane p.2)

theorem contMDiff_flatTube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ flatTube :=
  isLocalDiffeomorph_coreTube.contMDiff.comp (contMDiff_id.prodMap contDiff_cubePlane.contMDiff)

theorem isOpenEmbedding_flatTube : Topology.IsOpenEmbedding flatTube :=
  (isLocalDiffeomorph_coreTube.isLocalHomeomorph.isOpenEmbedding_of_injective
    injective_coreTube).comp (.prodMap .id isHomeomorph_cubePlane.isOpenEmbedding)

theorem mfderiv_flatTube :
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) flatTube (1, 0) (0, (1 : ℂ)) = 0 := by
  have hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubePlane 0 :=
    hasFDerivAt_cubePlane.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp ((1 : Circle), (0 : ℂ)) (g := coreTube) (f := Prod.map id cubePlane)
    (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (I' := (𝓡 1).prod 𝓘(ℝ, ℂ)) (I'' := (𝓡 1).prod 𝓘(ℝ, ℂ))
    (isLocalDiffeomorph_coreTube.mdifferentiable (by simp) _) (mdifferentiableAt_id.prodMap hq)
  have h2 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Prod.map id cubePlane : Circle × ℂ → Circle × ℂ) (1, 0) =
        (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) 1).prodMap
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubePlane 0) := mfderiv_prodMap mdifferentiableAt_id hq
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubePlane 0 = 0 := by
    rw [mfderiv_eq_fderiv]
    exact hasFDerivAt_cubePlane.fderiv
  rw [show flatTube = coreTube ∘ Prod.map id cubePlane from rfl, h1, h2, h3]
  set A := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) coreTube
    (Prod.map id cubePlane ((1 : Circle), (0 : ℂ)))
  have h4 : (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) 1).prodMap
      (0 : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (cubePlane 0)) (0, (1 : ℂ)) =
        0 := by
    refine Prod.ext ?_ rfl
    exact (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) 1).map_zero
  exact (congrArg A h4).trans A.map_zero

end Published3
