/-
The zero surgery of the 3-sphere along the great circle, as a zero surgery of a lift.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.Prod
import Canon.Surface.Torus
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The zero surgery of the 3-sphere along the great circle

The great circle has the tube `(u, w) ↦ (u, w)/√(1 + |w|²)`, `|w| < 1`, whose longitude bounds a
disc off the circle, and `S¹ × S²`, charted over `ℝ³`, is obtained by regluing it.

## Main results

* `Knot.UnknotSurgery.Carrier`: the product `S¹ × S²`, charted over `ℝ³`.
* `Knot.UnknotSurgery.tubeChart`, `Knot.UnknotSurgery.fillChart`,
  `Knot.UnknotSurgery.complementChart`: the tube, the new solid torus and the identification of
  the complements, related by `Knot.UnknotSurgery.complementChart_tubeChart`.
* `Knot.UnknotSurgery.exists_longitude_chain`: the longitude bounds off the great circle.
* `Knot.UnknotSurgery.circleCochain_angle_meridian`: the meridian goes once around the circle
  factor.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set
open Surgery.Unknot

noncomputable section

namespace Knot

namespace UnknotSurgery

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'


/-- The identification of `ℝ¹ × ℝ²` with `ℝ³`, circle coordinate first. -/
def prodEuclidean :
    ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) ≃ₜ
      EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 (Fin.cons (p.1 0) p.2.ofLp)
  invFun y := (WithLp.toLp 2 fun _ => y 0, WithLp.toLp 2 (Fin.tail y.ofLp))
  left_inv p := Prod.ext (by ext i; simp [Subsingleton.elim i 0]) (by simp)
  right_inv y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The identification of `ℝ¹ × ℝ²` with `ℝ³` is smooth. -/
theorem contMDiffOn_prodEuclidean (s : Set (ModelProd (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 2)))) :
    ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ prodEuclidean s := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
      WithLp.toLp 2 (Fin.cons (p.1.ofLp 0) p.2.ofLp : Fin 3 → ℝ))
    prodEuclidean.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  · simp only [Fin.cons_succ]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- The identification of `ℝ³` with `ℝ¹ × ℝ²` is smooth. -/
theorem contMDiffOn_prodEuclidean_symm (s : Set (EuclideanSpace ℝ (Fin 3))) :
    ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ prodEuclidean.symm s := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin 3) =>
      ((WithLp.toLp 2 fun _ => y.ofLp 0 : EuclideanSpace ℝ (Fin 1)),
        (WithLp.toLp 2 (Fin.tail y.ofLp) : EuclideanSpace ℝ (Fin 2))))
    prodEuclidean.symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2

/-- Every chart value of `S¹ × S²` lies in the source of the identification with `ℝ³`. -/
theorem chartAt_mem_source_prodEuclidean (x : Circle × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) x x ∈
      prodEuclidean.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- The product `S¹ × S²`, charted over `ℝ³`. -/
abbrev Carrier : Type :=
  Manifold.ModelChange prodEuclidean.toOpenPartialHomeomorph (Circle × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    chartAt_mem_source_prodEuclidean

/-- `S¹ × S²`, charted over `ℝ³`, is a smooth manifold. -/
instance instIsManifold : IsManifold (𝓡 3) ∞ Carrier :=
  Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 2)) (𝓡 3)
    (ψ := prodEuclidean.toOpenPartialHomeomorph) (contMDiffOn_prodEuclidean _)
    (contMDiffOn_prodEuclidean_symm _) _ _

/-- The identity of `S¹ × S²`, as a diffeomorphism onto its copy charted over `ℝ³`. -/
def toCarrier : (Circle × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Carrier :=
  Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 2)) (𝓡 3)
    (ψ := prodEuclidean.toOpenPartialHomeomorph) (contMDiffOn_prodEuclidean _)
    (contMDiffOn_prodEuclidean_symm _) _ _

/-- A map smooth on an open subset is smooth at each of its points. -/
theorem contMDiffOn_of_comp_val {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {A B : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B]
    {U : TopologicalSpace.Opens A} {f : A → B}
    (h : ContMDiff I I' ∞ fun x : U => f x) : ContMDiffOn I I' ∞ f U := fun x hx =>
  (contMDiffAt_subtype_iff.1 (h ⟨x, hx⟩)).contMDiffWithinAt

/-- The point `c / |c|` of the circle, and `1` for `c = 0`. -/
def unitOf (c : ℂ) : Circle :=
  if h : c = 0 then 1
  else ⟨c / (‖c‖ : ℂ), by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 h]⟩

/-- For `c ≠ 0` the point `unitOf c` is `c / |c|`. -/
theorem coe_unitOf {c : ℂ} (h : c ≠ 0) : (unitOf c : ℂ) = c / (‖c‖ : ℂ) :=
  congrArg Subtype.val (dif_neg h)

/-- The normalisation `c ↦ c / |c|` is smooth off zero. -/
theorem contMDiffOn_unitOf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ unitOf {c | c ≠ 0} := by
  let U : TopologicalSpace.Opens ℂ := ⟨{c | c ≠ 0}, isOpen_ne⟩
  refine contMDiffOn_of_comp_val (U := U) ?_
  have h : ContDiffOn ℝ ∞ (fun c : ℂ => c / (‖c‖ : ℂ)) {c | c ≠ 0} := fun c hc =>
    ((((contDiffAt_norm ℝ hc).inv (norm_ne_zero_iff.2 hc)).smul contDiffAt_id).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun d => by
        simp [Complex.real_smul, div_eq_inv_mul])).contDiffWithinAt
  have h' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x : U => (x : ℂ) / (‖(x : ℂ)‖ : ℂ) :=
    h.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun x => x.2
  have h'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x : U => ((unitOf x : Circle) : ℂ) :=
    h'.congr fun x => coe_unitOf x.2
  exact h''.codRestrict_sphere fun x => (unitOf x).2

/-- The first complex coordinate of a point of `ℝ⁴`. -/
def firstCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨y 0, y 1⟩

/-- The second complex coordinate of a point of `ℝ⁴`. -/
def secondCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨y 2, y 3⟩

/-- The first complex coordinate is smooth. -/
theorem contDiff_firstCoord : ContDiff ℝ ∞ firstCoord := by
  rw [show firstCoord = fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I from
    funext fun y => Complex.mk_eq_add_mul_I _ _]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const)

/-- The second complex coordinate is smooth. -/
theorem contDiff_secondCoord : ContDiff ℝ ∞ secondCoord := by
  rw [show secondCoord = fun y => ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I from
    funext fun y => Complex.mk_eq_add_mul_I _ _]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const)

/-- The squared norms of the two coordinates of a point of the sphere add to one. -/
theorem norm_sq_coords (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ‖firstCoord x.1‖ ^ 2 + ‖secondCoord x.1‖ ^ 2 = 1 := by
  rw [norm_sq_complex, norm_sq_complex]
  simp only [firstCoord, secondCoord]
  linarith [sphere4_sq x]

/-- The tube map around the great circle is smooth. -/
theorem contMDiff_tubeFun :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (fun q : Circle × ℂ => Surgery.Unknot.tubeFun q.1 q.2) := by
  have hh : ContDiff ℝ ∞ fun a : ℂ × ℂ => hyp a.2 :=
    ((contDiff_const.add (((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2))).sqrt fun a => ne_of_gt (by
        have := nsq_nonneg a.2
        change 0 < 1 + nsq a.2
        linarith))
  have hne : ∀ a : ℂ × ℂ, hyp a.2 ≠ 0 := fun a => (hyp_pos _).ne'
  have hF : ContDiff ℝ ∞ fun a : ℂ × ℂ => (!₂[a.1.re / hyp a.2, a.1.im / hyp a.2,
      a.2.re / hyp a.2, a.2.im / hyp a.2] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (Complex.reCLM.contDiff.comp contDiff_fst).div hh hne
    · exact (Complex.imCLM.contDiff.comp contDiff_fst).div hh hne
    · exact (Complex.reCLM.contDiff.comp contDiff_snd).div hh hne
    · exact (Complex.imCLM.contDiff.comp contDiff_snd).div hh hne
  have hu : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle => (u : ℂ)) := contMDiff_coe_sphere
  have hc : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ fun q : Circle × ℂ =>
      ((q.1 : ℂ), q.2) :=
    (hu.comp contMDiff_fst).prodMk_space contMDiff_snd
  exact (hF.contMDiff.comp hc).codRestrict_sphere fun q => (Surgery.Unknot.tubeFun q.1 q.2).2

/-- The complex coordinates of the tube point over `(u, w)` are `u` and `w` over `√(1 + |w|²)`. -/
theorem coords_tubeFun (u : Circle) (w : ℂ) :
    firstCoord (Surgery.Unknot.tubeFun u w).1 = ((hyp w)⁻¹ : ℝ) * u ∧
      secondCoord (Surgery.Unknot.tubeFun u w).1 = ((hyp w)⁻¹ : ℝ) * w := by
  constructor <;> apply Complex.ext <;>
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
    simp [firstCoord, secondCoord, Surgery.Unknot.tubeFun, div_eq_inv_mul]

/-- A tube point has nonzero first complex coordinate. -/
theorem firstCoord_tubeFun_ne_zero (u : Circle) (w : ℂ) :
    firstCoord (Surgery.Unknot.tubeFun u w).1 ≠ 0 := by
  rw [(coords_tubeFun u w).1]
  exact real_mul_circle_ne_zero (inv_pos.2 (hyp_pos w)) u

/-- The open tube `|w| < 1` of the great circle. -/
def tubeChart : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ where
  toFun q := Surgery.Unknot.tubeFun q.1 q.2
  invFun x := (unitOf (firstCoord x.1), secondCoord x.1 / (‖firstCoord x.1‖ : ℂ))
  source := univ ×ˢ ball (0 : ℂ) 1
  target := {x | ‖secondCoord x.1‖ < ‖firstCoord x.1‖}
  map_source' := fun q hq => by
    have h : ‖q.2‖ < 1 := by simpa using hq.2
    have hh := inv_pos.2 (hyp_pos q.2)
    simp only [mem_ofPred_eq, (coords_tubeFun q.1 q.2).1, (coords_tubeFun q.1 q.2).2, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, Circle.norm_coe]
    nlinarith
  map_target' := fun x hx => by
    have h : 0 < ‖firstCoord x.1‖ := lt_of_le_of_lt (norm_nonneg _) hx
    refine ⟨mem_univ _, ?_⟩
    simp only [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    rw [div_lt_one h]
    exact hx
  left_inv' := fun q _ => by
    have hh := inv_pos.2 (hyp_pos q.2)
    have hn : ‖firstCoord (Surgery.Unknot.tubeFun q.1 q.2).1‖ = (hyp q.2)⁻¹ := by
      rw [(coords_tubeFun q.1 q.2).1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh, Circle.norm_coe, mul_one]
    have hne : (((hyp q.2)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
    refine Prod.ext (Circle.ext ?_) ?_
    · simp only
      rw [coe_unitOf (firstCoord_tubeFun_ne_zero q.1 q.2), hn, (coords_tubeFun q.1 q.2).1,
        mul_div_cancel_left₀ _ hne]
    · simp only
      rw [hn, (coords_tubeFun q.1 q.2).2, mul_div_cancel_left₀ _ hne]
  right_inv' := fun x hx => by
    have h : 0 < ‖firstCoord x.1‖ := lt_of_le_of_lt (norm_nonneg _) hx
    set r := ‖firstCoord x.1‖ with hr
    have hh : hyp (secondCoord x.1 / (r : ℂ)) = r⁻¹ := by
      rw [hyp, nsq_eq_norm_sq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
        Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      exact norm_sq_coords x
    apply Subtype.ext
    ext i
    have hu : (unitOf (firstCoord x.1) : ℂ) = firstCoord x.1 / (r : ℂ) :=
      coe_unitOf (norm_ne_zero_iff.1 h.ne')
    simp only [Surgery.Unknot.tubeFun]
    rw [hh, hu]
    fin_cases i <;>
      simp [firstCoord, secondCoord, h.ne',
        div_eq_inv_mul, inv_inv]
  open_source := isOpen_univ.prod isOpen_ball
  open_target := isOpen_lt
    ((contDiff_secondCoord.continuous.comp continuous_subtype_val).norm)
    ((contDiff_firstCoord.continuous.comp continuous_subtype_val).norm)
  contMDiffOn_toFun := contMDiff_tubeFun.contMDiffOn
  contMDiffOn_invFun := by
    have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => firstCoord x.1 :=
      contDiff_firstCoord.contMDiff.comp contMDiff_coe_sphere
    have hne : ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ‖secondCoord x.1‖ < ‖firstCoord x.1‖ → firstCoord x.1 ≠ 0 := fun x hx =>
      norm_ne_zero_iff.1 (ne_of_gt (lt_of_le_of_lt (norm_nonneg _) hx))
    refine ContMDiffOn.prodMk (contMDiffOn_unitOf.comp hz.contMDiffOn hne) ?_
    have h : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) =>
        secondCoord y / (‖firstCoord y‖ : ℂ)) {y | firstCoord y ≠ 0} := fun y hy =>
      ((((contDiff_firstCoord.contDiffAt.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul
        contDiff_secondCoord.contDiffAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun d => by
            simp [Complex.real_smul, div_eq_inv_mul])).contDiffWithinAt
    exact h.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn hne

/-- A point is off the great circle exactly when its last two coordinates are not both zero. -/
theorem mem_compl_carrier (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    x ∈ (id ⁻¹' SphereTube.greatCircle.carrier)ᶜ ↔ 0 < x.1 2 ^ 2 + x.1 3 ^ 2 := by
  refine ⟨fun h => radSq_pos_of_mem_complement (show x ∈ SphereTube.greatCircle.complement from h),
    fun h hx => ?_⟩
  simp only [preimage_id, Link.carrier, mem_iUnion, mem_range] at hx
  obtain ⟨i, t, rfl⟩ := hx
  simp [SphereTube.coe_greatCircle] at h

/-- The parametrisation of the new solid torus is smooth. -/
theorem contMDiff_fillEmb : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 2)) ∞ fillEmb := by
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  have hd : ContDiff ℝ ∞ fun c : ℂ => 1 + nsq c :=
    contDiff_const.add ((hre.pow 2).add (him.pow 2))
  have hne : ∀ c : ℂ, 1 + nsq c ≠ 0 := fun c => by
    have := nsq_nonneg c
    linarith
  have hF : ContDiff ℝ ∞ fun c : ℂ => (!₂[2 * c.re / (1 + nsq c), 2 * c.im / (1 + nsq c),
      (1 - nsq c) / (1 + nsq c)] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_const.mul hre).div hd hne
    · exact (contDiff_const.mul him).div hd hne
    · exact (contDiff_const.sub ((hre.pow 2).add (him.pow 2))).div hd hne
  exact contMDiff_snd.prodMk
    ((hF.contMDiff.comp contMDiff_fst).codRestrict_sphere fun q => (fillEmb q).2.2)

/-- The new solid torus. -/
def fillChart : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) Carrier ∞ where
  toFun q := toCarrier (fillEmb q)
  invFun y := ((⟨(toCarrier.symm y).2.1 0 / (1 + (toCarrier.symm y).2.1 2),
    (toCarrier.symm y).2.1 1 / (1 + (toCarrier.symm y).2.1 2)⟩ : ℂ), (toCarrier.symm y).1)
  source := ball (0 : ℂ) 1 ×ˢ univ
  target := {y | 0 < (toCarrier.symm y).2.1 2}
  map_source' := fun q hq => by
    have h : ‖q.1‖ < 1 := by simpa using hq.1
    simp only [mem_ofPred_eq, Diffeomorph.symm_apply_apply, fillEmb_height, nsq_eq_norm_sq]
    exact div_pos (by nlinarith [norm_nonneg q.1]) (by positivity)
  map_target' := fun y hy => by
    have hy' : -1 < (toCarrier.symm y).2.1 2 := by linarith [show 0 < (toCarrier.symm y).2.1 2 from hy]
    refine ⟨?_, mem_univ _⟩
    have h : nsq (fillInv ⟨toCarrier.symm y, hy'⟩).1 < 1 := by
      rw [nsq_fillInv, div_lt_one (by linarith)]
      linarith [show 0 < (toCarrier.symm y).2.1 2 from hy]
    rw [mem_ball_zero_iff]
    rw [nsq_eq_norm_sq] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (lt_of_lt_of_eq h (one_pow 2).symm)
  left_inv' := fun q _ => by
    simp only [Diffeomorph.symm_apply_apply]
    exact fillInv_fillFun q
  right_inv' := fun y hy => by
    have hy' : -1 < (toCarrier.symm y).2.1 2 := by linarith [show 0 < (toCarrier.symm y).2.1 2 from hy]
    change toCarrier (fillFun (fillInv ⟨toCarrier.symm y, hy'⟩)).1 = y
    rw [fillFun_fillInv]
    exact toCarrier.apply_symm_apply y
  open_source := isOpen_ball.prod isOpen_univ
  open_target := isOpen_lt continuous_const (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
    continuous_subtype_val).comp (continuous_snd.comp toCarrier.symm.continuous))
  contMDiffOn_toFun := (toCarrier.contMDiff.comp contMDiff_fillEmb).contMDiffOn
  contMDiffOn_invFun := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
    have h : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) =>
        (⟨p 0 / (1 + p 2), p 1 / (1 + p 2)⟩ : ℂ)) {p | 1 + p 2 ≠ 0} := by
      simp only [Complex.mk_eq_add_mul_I]
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hc 0).contDiffOn.div
        (contDiffOn_const.add (hc 2).contDiffOn) fun p hp => hp)).add
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((hc 1).contDiffOn.div
            (contDiffOn_const.add (hc 2).contDiffOn) fun p hp => hp)).mul contDiffOn_const)
    refine ContMDiffOn.prodMk ?_ (contMDiff_fst.comp toCarrier.symm.contMDiff).contMDiffOn
    exact h.contMDiffOn.comp ((contMDiff_coe_sphere.comp
      (contMDiff_snd.comp toCarrier.symm.contMDiff)).contMDiffOn) fun y hy =>
        (by linarith [show 0 < (toCarrier.symm y).2.1 2 from hy] : (0 : ℝ) < 1 + (toCarrier.symm y).2.1 2).ne'

/-- The point `(1, (1, 0, 0))` of `S¹ × S²`. -/
def basePoint : Circle × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := (1, ⟨EuclideanSpace.single 0 1, by simp⟩)

/-- The identification of the complement of the great circle with that of the new core. -/
def complementChart : PartialDiffeomorph (𝓡 3) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Carrier ∞ where
  toFun x := if h : 0 < x.1 2 ^ 2 + x.1 3 ^ 2 then toCarrier (complEmb ⟨x, h⟩)
    else toCarrier basePoint
  invFun y := if h : (toCarrier.symm y).2.1 2 < 1 then (complInv ⟨toCarrier.symm y, h⟩).1
    else ⟨EuclideanSpace.single 0 1, by simp⟩
  source := (id ⁻¹' SphereTube.greatCircle.carrier)ᶜ
  target := {y | (toCarrier.symm y).2.1 2 < 1}
  map_source' := fun x hx => by
    rw [dif_pos ((mem_compl_carrier x).1 hx), mem_ofPred_eq, Diffeomorph.symm_apply_apply]
    exact (complFun _).2
  map_target' := fun y hy => by
    rw [dif_pos (show (toCarrier.symm y).2.1 2 < 1 from hy)]
    exact (mem_compl_carrier _).2 (complInv ⟨toCarrier.symm y, hy⟩).2
  left_inv' := fun x hx => by
    rw [dif_pos ((mem_compl_carrier x).1 hx)]
    simp only [Diffeomorph.symm_apply_apply]
    rw [dif_pos (show (complEmb ⟨x, (mem_compl_carrier x).1 hx⟩).2.1 2 < 1 from
      (complFun ⟨x, (mem_compl_carrier x).1 hx⟩).2)]
    exact congrArg Subtype.val (complInv_complFun ⟨x, (mem_compl_carrier x).1 hx⟩)
  right_inv' := fun y hy => by
    simp only [dif_pos (show (toCarrier.symm y).2.1 2 < 1 from hy)]
    rw [dif_pos (complInv ⟨toCarrier.symm y, hy⟩).2]
    change toCarrier (complFun (complInv ⟨toCarrier.symm y, hy⟩)).1 = y
    rw [complFun_complInv]
    exact toCarrier.apply_symm_apply y
  open_source := SphereTube.greatCircle.complement.isOpen
  open_target := isOpen_targetN.preimage toCarrier.symm.continuous
  contMDiffOn_toFun := by
    refine contMDiffOn_of_comp_val (U := SphereTube.greatCircle.complement) ?_
    exact (toCarrier.contMDiff.comp contMDiff_complChart).congr fun x =>
      dif_pos (radSq_pos_of_mem_complement x.2)
  contMDiffOn_invFun := by
    let U : TopologicalSpace.Opens Carrier :=
      ⟨{y | (toCarrier.symm y).2.1 2 < 1}, isOpen_targetN.preimage toCarrier.symm.continuous⟩
    refine contMDiffOn_of_comp_val (U := U) ?_
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        fun y : U => complInvFun (toCarrier.symm y) := fun y =>
      ContMDiffAt.comp (g := complInvFun) (f := fun y : U => toCarrier.symm y) y
        (contMDiffAt_complInvFun y.2)
        ((toCarrier.symm.contMDiff.comp contMDiff_subtype_val) y)
    have h' := h.codRestrict_sphere (n := 3) fun y => (complInv ⟨toCarrier.symm y.1, y.2⟩).1.2
    exact h'.congr fun y => dif_pos y.2

/-- The identification of the complements is continuous off the great circle. -/
theorem continuousOn_complementChart :
    ContinuousOn complementChart (id ⁻¹' SphereTube.greatCircle.carrier)ᶜ :=
  complementChart.contMDiffOn_toFun.continuousOn

/-- The inclusion of the complement of the great circle in `S¹ × S²`. -/
def inclusion : C(↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ), Carrier) :=
  ⟨fun x => complementChart x, continuousOn_iff_continuous_domRestrict.1 continuousOn_complementChart⟩

/-- The point `(2z, 1, 0)/√(1 + 4|z|²)`: the planes `z ↦ (z, 1/2)` seen in the sphere, a disc
off the great circle bounded by the longitude of the tube. -/
def longitudeDisc : C(ℂ, ↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ)) where
  toFun z := ⟨⟨!₂[2 * z.re / hyp (2 * z), 2 * z.im / hyp (2 * z), 1 / hyp (2 * z), 0], by
    have h := hyp_pos (2 * z)
    have h2 := hyp_sq (2 * z)
    rw [mem_sphere4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp [nsq] at h2
    field_simp
    linarith⟩, (mem_compl_carrier _).2 (by
      have h := hyp_pos (2 * z)
      simp only [Matrix.cons_val]
      positivity)⟩
  continuous_toFun := by
    have hh : Continuous fun z : ℂ => hyp (2 * z) := by
      unfold hyp nsq
      fun_prop
    have hne : ∀ z : ℂ, hyp (2 * z) ≠ 0 := fun z => (hyp_pos _).ne'
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop (disch := assumption)

/-- On the unit circle the longitude disc is the longitude at distance `1/2` of the tube. -/
theorem longitudeDisc_circle (u : Circle) :
    (longitudeDisc u : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = tubeChart (u, (2 : ℂ)⁻¹) := by
  have h : hyp (2 * (u : ℂ)) = 2 * hyp (2 : ℂ)⁻¹ := by
    have hu := circle_sq u
    rw [hyp, hyp, show (2 : ℝ) = Real.sqrt 4 by norm_num [Real.sqrt_eq_iff_eq_sq],
      ← Real.sqrt_mul (by norm_num)]
    congr 1
    norm_num [nsq]
    linarith
  have hp := hyp_pos (2 : ℂ)⁻¹
  apply Subtype.ext
  ext i
  change (!₂[2 * (u : ℂ).re / hyp (2 * (u : ℂ)), 2 * (u : ℂ).im / hyp (2 * (u : ℂ)),
      1 / hyp (2 * (u : ℂ)), 0] : EuclideanSpace ℝ (Fin 4)) i =
    (Surgery.Unknot.tubeFun u (2 : ℂ)⁻¹).1 i
  rw [h]
  fin_cases i <;> simp [Surgery.Unknot.tubeFun] <;> field_simp

/-- The longitude at distance `1/2` from the great circle. -/
def longitude : C(Circle, ↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ)) :=
  longitudeDisc.comp ⟨fun u => (u : ℂ), continuous_subtype_val⟩

/-- The loop `t ↦ exp (2πit)` as a map to the plane. -/
def turn (t : ℝ) : ℂ := Circle.exp (2 * Real.pi * t)

/-- The loop `t ↦ exp (2πit)` is differentiable. -/
theorem differentiable_turn : Differentiable ℝ turn := by
  rw [show turn = fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) from
    funext fun t => Circle.coe_exp _]
  exact (((Complex.ofRealCLM.differentiable.comp
    (differentiable_id.const_mul (2 * Real.pi))).mul_const Complex.I)).cexp

/-- The loop `t ↦ exp (2πit)` is at `1` at time one. -/
theorem turn_one : turn 1 = 1 := by
  simp [turn]

/-- The loop `t ↦ exp (2πit)` is at `1` at time zero. -/
theorem turn_zero : turn 0 = 1 := by
  simp [turn]

/-- A triangle of the plane with one side on the unit circle and the two others equal. -/
def triangleMap : C(ℝ × ℝ, ℂ) where
  toFun q := ((q.1 + q.2 : ℝ) : ℂ) - (q.1 : ℂ) * dslope turn 1 q.2
  continuous_toFun := by
    have h : Continuous (dslope turn 1) := continuousOn_univ.1
      ((continuousOn_dslope (by simp)).2 ⟨differentiable_turn.continuous.continuousOn,
        differentiable_turn 1⟩)
    fun_prop

/-- The longitude bounds a chain off the great circle. -/
theorem exists_longitude_chain
    (σ : (TopCat.toSSet.obj (TopCat.of ↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ))) _⦋1⦌)
    (hσ : ∀ s, SingularSimplex.toMap σ s = longitude (Circle.exp (2 * Real.pi * s 1))) :
    ∃ c : singularChain ↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ) 2,
      singularChainBoundary _ 2 c = Finsupp.single σ 1 := by
  let g := longitudeDisc.comp triangleMap
  have key : ∀ b : ℝ, (b - 1) • dslope turn 1 b = turn b - 1 := fun b => by
    rw [sub_smul_dslope, turn_one]
  have h01 : SingularSimplex.seg g ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
      σ := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, hσ]
    change longitudeDisc (triangleMap (SingularSimplex.affine ![((1 : ℝ), (0 : ℝ)), (0, 1)] s)) =
      longitudeDisc (turn (s 1))
    congr 1
    rw [SingularSimplex.affine_pair]
    simp only [triangleMap, ContinuousMap.coe_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, sub_add_cancel]
    have h := key (s 1)
    rw [Complex.real_smul] at h
    push_cast at h ⊢
    linear_combination h
  have h02 : SingularSimplex.seg g ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
      SingularSimplex.seg g ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    refine SingularSimplex.ext_toMap fun s => ?_
    simp only [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    change longitudeDisc (triangleMap (SingularSimplex.affine ![((0 : ℝ), (0 : ℝ)), (0, 1)] s)) =
      longitudeDisc (triangleMap (SingularSimplex.affine ![((0 : ℝ), (0 : ℝ)), (1, 0)] s))
    congr 1
    rw [SingularSimplex.affine_pair, SingularSimplex.affine_pair]
    have h := key 0
    rw [turn_zero, sub_self, zero_sub, neg_smul, one_smul, neg_eq_zero] at h
    simp [triangleMap, h]
  refine ⟨Finsupp.single (SingularSimplex.tri g ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))
    ((0 : ℝ), (1 : ℝ))) 1, ?_⟩
  simp only [singularChainBoundary, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  erw [Fin.sum_univ_three]
  rw [SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri, h01, h02]
  simp

/-- The tube in the coordinates of `ℝ³`. -/
def tubeCoord (y : EuclideanSpace ℝ (Fin 3)) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  tubeChart (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I)

/-- The tube in coordinates is the standard tube map of the great circle. -/
theorem tubeCoord_eq : tubeCoord = fun y => SphereTube.tubeMap 0
    (y 0, (y 1 : ℂ) + y 2 * Complex.I) := by
  funext y
  refine Subtype.ext ?_
  change (Surgery.Unknot.tubeFun _ _).1 = SphereTube.tubeFun 0 _
  ext i
  fin_cases i <;>
    simp [Surgery.Unknot.tubeFun, SphereTube.tubeFun, SphereTube.rho, SphereTube.twist, hyp,
      nsq_eq_norm_sq, div_eq_inv_mul, Complex.exp_re, Complex.exp_im]

/-- The tube in coordinates is smooth. -/
theorem contMDiff_tubeCoord : ContMDiff (𝓡 3) (𝓡 3) ∞ tubeCoord := by
  rw [tubeCoord_eq]
  refine (SphereTube.contMDiff_tubeMap 0).comp (ContMDiff.prodMk ?_ ?_)
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 3))).contMDiff
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const)).contMDiff

/-- The tube in coordinates has bijective differential everywhere. -/
theorem mfderiv_tubeCoord_bijective (y : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) tubeCoord y) := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 1) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 2)
  have hG : tubeCoord = SphereTube.tubeMap 0 ∘ fun z => (A z, B z) := by
    rw [tubeCoord_eq]
    funext z
    simp [A, B, mul_comm]
  have hA : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) A y A := A.hasFDerivAt.hasMFDerivAt
  have hB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) B y B := B.hasFDerivAt.hasMFDerivAt
  have hd := ((SphereTube.contMDiff_tubeMap 0).mdifferentiable (by simp)
    (A y, B y)).hasMFDerivAt.comp y (hA.prodMk hB)
  have hi : Function.Injective (mfderiv (𝓡 3) (𝓡 3) tubeCoord y) := by
    rw [hG, hd.mfderiv]
    refine (SphereTube.mfderiv_tubeMap_injective 0 _).comp fun v w hvw => ?_
    have h1 : A v = A w := congrArg Prod.fst hvw
    have h2 : B v = B w := congrArg Prod.snd hvw
    have h2re := congrArg Complex.re h2
    have h2im := congrArg Complex.im h2
    have hBv : ∀ u : EuclideanSpace ℝ (Fin 3),
        B u = (u 1 : ℂ) + Complex.I * (u 2 : ℂ) := fun u => rfl
    replace h2re := (congrArg Complex.re (hBv v)).symm.trans
      (h2re.trans (congrArg Complex.re (hBv w)))
    replace h2im := (congrArg Complex.im (hBv v)).symm.trans
      (h2im.trans (congrArg Complex.im (hBv w)))
    simp [A] at h1 h2re h2im
    refine (EuclideanSpace.equiv (Fin 3) ℝ).injective (funext fun i => ?_)
    fin_cases i <;> assumption
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) tubeCoord y
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) rfl).1 hi⟩

/-- Some orientation of the sphere makes the tube in coordinates orientation preserving. -/
theorem exists_orientation_preserves_tubeCoord : ∃ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (Manifold.Orientation.euclidean 3).Preserves o tubeCoord := by
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3)
    (Manifold.sphereOrientation 3) (mfderiv_tubeCoord_bijective 0) with h | h
  all_goals
    exact ⟨_, fun y => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ (contMDiff_tubeCoord.of_le (by simp)).contMDiffOn
      (fun z _ => mfderiv_tubeCoord_bijective z) (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) h
      (mem_univ y)⟩

/-- Some orientation of `S¹ × S²` makes the identification of the complements orientation
preserving. -/
theorem exists_orientation_preserves_complementChart (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ oN : Manifold.Orientation (𝓡 3) Carrier,
      ∀ x ∈ complementChart.source, o.PreservesAt oN complementChart x := by
  let o₁ := Surface.circleOrientation.prod (Manifold.sphereOrientation 2)
  obtain ⟨o', ho'⟩ : ∃ o', (o.restrictOpens SphereTube.greatCircle.complement).Preserves o'
      Surgery.Unknot.complChart :=
    (complChart_preserves_or_neg o o₁).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨oN, hoN, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) o' toCarrier
  refine ⟨oN, fun x hx => ?_⟩
  let x' : SphereTube.greatCircle.complement := ⟨x, hx⟩
  have h1 := (hoN (Surgery.Unknot.complChart x')).comp (ho' x')
    (toCarrier.contMDiff.mdifferentiable (by simp) _)
    (contMDiff_complChart.mdifferentiable (by simp) x')
  have he : toCarrier ∘ Surgery.Unknot.complChart =
      complementChart ∘ (Subtype.val : SphereTube.greatCircle.complement → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    funext fun q => Eq.symm (by
      change complementChart q.1 = toCarrier (complEmb ⟨q.1, radSq_pos_of_mem_complement q.2⟩)
      exact dif_pos (radSq_pos_of_mem_complement q.2))
  rw [he] at h1
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (o.restrictOpens_preserves SphereTube.greatCircle.complement x') h1
    ((complementChart.contMDiffOn_toFun.contMDiffAt
      (complementChart.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x')

/-- A tube point off the core lies off the great circle. -/
theorem tubeChart_mem_compl (u : Circle) {w : ℂ} (hw : w ≠ 0) :
    tubeChart (u, w) ∈ (id ⁻¹' SphereTube.greatCircle.carrier)ᶜ :=
  (mem_compl_carrier _).2 (tubeFun_mem_compl hw)

/-- On the punctured tube the identification carries `(u, s v)` to `(s u, v)` in the new torus. -/
theorem complementChart_tubeChart (u v : Circle) {s : ℝ} (hs : 0 < s) :
    complementChart (tubeChart (u, (s : ℂ) * v)) = toCarrier (fillEmb ((s : ℂ) * u, v)) := by
  rw [fillEmb_eq_complEmb_tubeFun u v hs]
  exact dif_pos (tubeFun_mem_compl (real_mul_circle_ne_zero hs v))

/-- The identification of the complements reaches exactly the points off the new core. -/
theorem target_complementChart :
    complementChart.target = (fillChart '' ({0} ×ˢ univ))ᶜ := by
  ext y
  change (toCarrier.symm y).2.1 2 < 1 ↔ _
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rintro ⟨⟨c, v⟩, ⟨hc, -⟩, rfl⟩
    obtain rfl : c = 0 := hc
    simp [fillChart, fillEmb_height, nsq] at hy
  · by_contra hle
    refine hy ⟨(0, (toCarrier.symm y).1), ⟨rfl, mem_univ _⟩, ?_⟩
    have hsq := sphere3_sq (toCarrier.symm y).2
    have h2 : (toCarrier.symm y).2.1 2 = 1 := by
      refine le_antisymm ?_ (not_lt.1 hle)
      nlinarith [sq_nonneg ((toCarrier.symm y).2.1 0), sq_nonneg ((toCarrier.symm y).2.1 1)]
    have h0 : (toCarrier.symm y).2.1 0 = 0 := by
      nlinarith [sq_nonneg ((toCarrier.symm y).2.1 1)]
    have h1 : (toCarrier.symm y).2.1 1 = 0 := by
      nlinarith [sq_nonneg ((toCarrier.symm y).2.1 0)]
    have key : fillEmb (0, (toCarrier.symm y).1) = toCarrier.symm y := by
      refine Prod.ext rfl (Subtype.ext ?_)
      ext i
      fin_cases i <;> simp [fillEmb, fillFun, nsq, h0, h1, h2]
    change toCarrier (fillEmb _) = y
    rw [key, Diffeomorph.apply_symm_apply]

/-- The meridian at distance `1/2` from the great circle. -/
def meridian : C(Circle, ↥((id ⁻¹' SphereTube.greatCircle.carrier)ᶜ)) where
  toFun v := ⟨tubeChart (1, (2 : ℂ)⁻¹ * v),
    tubeChart_mem_compl 1 (mul_ne_zero (by norm_num) (Circle.coe_ne_zero v))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact contMDiff_tubeFun.continuous.comp (f := fun v : Circle => ((1 : Circle),
      (2 : ℂ)⁻¹ * (v : ℂ))) (by fun_prop)

/-- The image of the meridian goes once around the circle factor. -/
theorem fst_inclusion_meridian (v : Circle) :
    (toCarrier.symm (inclusion (meridian v))).1 = v := by
  have h : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by simp
  change (toCarrier.symm (complementChart (tubeChart (1, (2 : ℂ)⁻¹ * v)))).1 = v
  rw [h, complementChart_tubeChart 1 v (by norm_num), Diffeomorph.symm_apply_apply]
  rfl

/-- The core of the tube is the great circle. -/
theorem tubeChart_core (s : ℝ) : tubeChart (Circle.exp s, 0) = SphereTube.greatCircle 0 s := by
  refine Subtype.ext ?_
  change (Surgery.Unknot.tubeFun (Circle.exp s) 0).1 = _
  rw [SphereTube.coe_greatCircle]
  ext i
  fin_cases i <;> simp [Surgery.Unknot.tubeFun, hyp, nsq, Complex.exp_re, Complex.exp_im]

/-- The circle factor. -/
def angle : C(Carrier, Circle) := ⟨fun y => (toCarrier.symm y).1, toCarrier.symm.continuous.fst⟩

/-- The winding cocycle of the circle factor. -/
def angleCocycle : singularCocyclesB ℤ Carrier ℤ 1 :=
  singularCocycleMap ℤ ℤ 1 angle ⟨circleCochain ℤ 1, by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles ℤ 1⟩

/-- A simplex that runs once along a loop is a cycle. -/
theorem singularChainBoundary_single_of_loop {Y : Type} [TopologicalSpace Y] (δ : C(Circle, Y))
    (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌)
    (hσ : ∀ s, SingularSimplex.toMap σ s = δ (Circle.exp (2 * Real.pi * s 1))) :
    singularChainBoundary Y 1 (Finsupp.single σ 1) = 0 := by
  let γ : Path (δ 1) (δ 1) :=
    { toFun := fun t => δ (Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : σ = SingularSimplex.ofPath γ := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.toMap_ofPath, hσ]
    rfl
  have h01 : (TopCat.toSSet.obj (TopCat.of Y)).δ 0 σ =
      (TopCat.toSSet.obj (TopCat.of Y)).δ 1 σ := by
    rw [h, SingularSimplex.ofPath, SingularSimplex.δ_zero_seg, SingularSimplex.δ_one_seg]
    refine SingularSimplex.ext_toMap fun z => ?_
    simp only [SingularSimplex.point, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    change γ.extend (SingularSimplex.affine ![(1 : ℝ)] z) =
      γ.extend (SingularSimplex.affine ![(0 : ℝ)] z)
    simp [SingularSimplex.affine_apply]
  simp [singularChainBoundary, Fin.sum_univ_two, h01]

/-- A loop over the identity of the circle factor goes once around it. -/
theorem circleCochain_angle_of_path (σ : (TopCat.toSSet.obj (TopCat.of Carrier)) _⦋1⦌)
    (hσ : ∀ s, angle (SingularSimplex.toMap σ s) = Circle.exp (2 * Real.pi * s 1)) :
    (angleCocycle : singularCochain Carrier ℤ 1) σ = 1 := by
  let δ : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : singularSimplexMap 1 angle σ = SingularSimplex.ofPath δ := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.toMap_ofPath, toMap_singularSimplexMap, ContinuousMap.comp_apply, hσ]
    rfl
  change circleCochain ℤ 1 (singularSimplexMap 1 angle σ) = 1
  rw [h, circleCochain_ofPath,
    (Circle.fundamentalGroupEquiv_apply_eq_iff δ ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun t => rfl) 1).2 (by simp)]
  simp

/-- The meridian goes once around the circle factor. -/
theorem circleCochain_angle_meridian (σ : (TopCat.toSSet.obj (TopCat.of Carrier)) _⦋1⦌)
    (hσ : ∀ s, SingularSimplex.toMap σ s = inclusion (meridian (Circle.exp (2 * Real.pi * s 1)))) :
    (angleCocycle : singularCochain Carrier ℤ 1) σ = 1 :=
  circleCochain_angle_of_path σ fun s => by
    rw [hσ]
    exact fst_inclusion_meridian _

end UnknotSurgery

end Knot
