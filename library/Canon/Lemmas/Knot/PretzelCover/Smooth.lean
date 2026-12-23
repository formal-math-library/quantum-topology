/-
The smooth structure of the glued space.
-/
import Canon.Lemmas.Knot.PretzelCover.Space
import Canon.Lemmas.Manifold.OpenCoverAtlas
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The glued space is a smooth manifold

The product of the 2-sphere and the circle is a submersive level set; its open subsets off the
three centres and over the upper hemisphere parametrise the outer piece and each solid torus, and
the changes of parameters are given by smooth formulas in the ambient coordinates.

## Main definitions

* `Knot.PretzelCover.param`: the parametrisations of the glued space.

## Main results

* `Knot.PretzelCover.isOpenCoverAtlas_param`: they are an atlas, so that
  `Knot.PretzelCover.chartedSpace` and `Knot.PretzelCover.isManifold` hold.
-/

open Real Metric Set Filter Topology Module
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

/-- The equations of the product of the 2-sphere and the circle. -/
def productEq (x : (ℂ × ℝ) × ℂ) : ℝ × ℝ := (‖x.1.1‖ ^ 2 + x.1.2 ^ 2 - 1, ‖x.2‖ ^ 2 - 1)

/-- The product of the 2-sphere and the circle as a level set. -/
def productSet : Set ((ℂ × ℝ) × ℂ) := {x | productEq x = 0}

theorem mem_productSet {x : (ℂ × ℝ) × ℂ} :
    x ∈ productSet ↔ ‖x.1.1‖ ^ 2 + x.1.2 ^ 2 = 1 ∧ ‖x.2‖ = 1 := by
  simp only [productSet, productEq, mem_ofPred_eq, Prod.mk_eq_zero, sub_eq_zero]
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg x.2) two_ne_zero]

theorem isSubmersiveLevelSet_productSet :
    Manifold.IsSubmersiveLevelSet productSet productEq where
  mem_iff _ := Iff.rfl
  contDiff := ((((contDiff_fst.comp contDiff_fst).norm_sq ℝ).add
    ((contDiff_snd.comp contDiff_fst).pow 2)).sub contDiff_const).prodMk
      ((contDiff_snd.norm_sq ℝ).sub contDiff_const)
  surjective_fderiv := by
    rintro ⟨⟨ζ, s⟩, u⟩ hq ⟨a, b⟩
    obtain ⟨h1, h2⟩ := mem_productSet.1 hq
    simp only at h1 h2
    refine ⟨(((a / 2) • ζ, a / 2 * s), (b / 2) • u), ?_⟩
    have hA : HasFDerivAt (fun x : (ℂ × ℝ) × ℂ => ‖x.1.1‖ ^ 2)
        ((2 • innerSL ℝ ζ).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℂ))) ((ζ, s), u) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (ζ, s))).comp ((ζ, s), u)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((ζ, s), u)))).norm_sq
    have hB : HasFDerivAt (fun x : (ℂ × ℝ) × ℂ => x.1.2 ^ 2)
        ((2 * s) • ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℂ × ℝ) ℂ))) ((ζ, s), u) := by
      refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := (ζ, s))).comp ((ζ, s), u)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((ζ, s), u)))).pow 2).congr_fderiv ?_
      simp
    have hC : HasFDerivAt (fun x : (ℂ × ℝ) × ℂ => ‖x.2‖ ^ 2)
        ((2 • innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ (ℂ × ℝ) ℂ)) ((ζ, s), u) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((ζ, s), u))).norm_sq
    have hP : HasFDerivAt productEq _ ((ζ, s), u) :=
      ((hA.add hB).sub_const 1).prodMk (hC.sub_const 1)
    rw [hP.fderiv]
    have h2' : ‖u‖ ^ 2 = 1 := by rw [h2, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2'
    refine Prod.ext ?_ ?_
    · simp
      linear_combination a * h1
    · simp
      linear_combination b * h2'

theorem finrank_productSet : finrank ℝ ((ℂ × ℝ) × ℂ) = 3 + finrank ℝ (ℝ × ℝ) := by
  simp [Complex.finrank_real_complex]

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) productSet :=
  isSubmersiveLevelSet_productSet.chartedSpace finrank_productSet

instance : IsManifold (𝓡 3) ∞ productSet :=
  isSubmersiveLevelSet_productSet.isManifold finrank_productSet

instance : Nonempty productSet := ⟨⟨((1, 0), 1), mem_productSet.2 ⟨by simp, by simp⟩⟩⟩

theorem contMDiff_productVal :
    ContMDiff (𝓡 3) 𝓘(ℝ, (ℂ × ℝ) × ℂ) ∞ (Subtype.val : productSet → (ℂ × ℝ) × ℂ) :=
  isSubmersiveLevelSet_productSet.contMDiff_val finrank_productSet

/-- The level set as the product. -/
def productHomeo : productSet ≃ₜ sphereTwo × Circle where
  toFun x := (⟨x.1.1, (mem_productSet.1 x.2).1⟩,
    ⟨x.1.2, mem_sphere_zero_iff_norm.2 (mem_productSet.1 x.2).2⟩)
  invFun x := ⟨(x.1.1, (x.2 : ℂ)), mem_productSet.2 ⟨x.1.2, Circle.norm_coe x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first coordinate and the circle coordinate, read as a point of a solid torus. -/
def tubePoint (x : productSet) : ℂ × Circle := (x.1.1.1, (productHomeo x).2)

/-- The point of the upper hemisphere over a point of the plane and a point of the circle. -/
def liftPoint (y : ℂ × ℂ) : (ℂ × ℝ) × ℂ := ((y.1, √(1 - ‖y.1‖ ^ 2)), y.2)

theorem liftPoint_mem {y : ℂ × Circle} (hy : y ∈ tubeSet) :
    liftPoint (y.1, (y.2 : ℂ)) ∈ productSet ∧ 0 < (liftPoint (y.1, (y.2 : ℂ))).1.2 := by
  have h : 0 < 1 - ‖y.1‖ ^ 2 := by nlinarith [norm_nonneg y.1, show ‖y.1‖ < 1 from hy]
  refine ⟨mem_productSet.2 ⟨?_, Circle.norm_coe _⟩, sqrt_pos.2 h⟩
  show ‖y.1‖ ^ 2 + √(1 - ‖y.1‖ ^ 2) ^ 2 = 1
  rw [sq_sqrt h.le]
  ring

variable (σ : ℝ) (p : Fin 3 → ℤ)

/-- The parameters of the pieces: off the centres, and over the upper hemisphere. -/
def paramDomain : Option (Fin 3) → Set productSet
  | none => productHomeo ⁻¹' outerSet σ
  | some _ => {x | 0 < x.1.1.2}

theorem tubePoint_mem {x : productSet} (hx : 0 < x.1.1.2) : tubePoint x ∈ tubeSet := by
  have h := (mem_productSet.1 x.2).1
  show ‖x.1.1.1‖ < 1
  nlinarith [norm_nonneg x.1.1.1]

/-- A point of the glued space. -/
def basePoint : space σ p := tubeChart σ p 0 ⟨(0, 1), by simp [tubeSet]⟩

open Classical in
/-- The parametrisations of the pieces. -/
def param : Option (Fin 3) → productSet → space σ p
  | none, x => if h : productHomeo x ∈ outerSet σ then outerChart σ p ⟨_, h⟩ else basePoint σ p
  | some i, x => if h : tubePoint x ∈ tubeSet then tubeChart σ p i ⟨_, h⟩ else basePoint σ p

variable {σ p}

theorem param_none {x : productSet} (hx : x ∈ paramDomain σ none) :
    param σ p none x = outerChart σ p ⟨productHomeo x, hx⟩ := dif_pos hx

theorem param_some {i : Fin 3} {x : productSet} (hx : x ∈ paramDomain σ (some i)) :
    param σ p (some i) x = tubeChart σ p i ⟨tubePoint x, tubePoint_mem hx⟩ :=
  dif_pos (tubePoint_mem hx)

theorem tubePoint_injOn : InjOn tubePoint {x : productSet | 0 < x.1.1.2} := by
  intro x hx y hy h
  have h1 : x.1.1.1 = y.1.1.1 := congrArg (fun z : ℂ × Circle => z.1) h
  have h2 : x.1.2 = y.1.2 := congrArg (fun z : ℂ × Circle => (z.2 : ℂ)) h
  have hx' := (mem_productSet.1 x.2).1
  have hy' := (mem_productSet.1 y.2).1
  rw [h1] at hx'
  have h3 : x.1.1.2 = y.1.1.2 :=
    (pow_left_inj₀ hx.le hy.le two_ne_zero).1 (by linarith)
  exact Subtype.ext (Prod.ext (Prod.ext h1 h3) h2)

/-- The upper hemisphere times the circle as the solid torus. -/
def upperHomeo : {x : productSet | 0 < x.1.1.2} ≃ₜ tubeSet where
  toFun x := ⟨tubePoint x, tubePoint_mem x.2⟩
  invFun y := ⟨⟨_, (liftPoint_mem y.2).1⟩, (liftPoint_mem y.2).2⟩
  left_inv x := Subtype.ext (tubePoint_injOn
    (liftPoint_mem (tubePoint_mem x.2)).2 x.2 rfl)
  right_inv _ := rfl
  continuous_toFun := by
    unfold tubePoint
    fun_prop
  continuous_invFun := by
    unfold liftPoint
    fun_prop

theorem isOpen_outerSet (hσ : 0 < σ) (hσ1 : σ < 1) : IsOpen (outerSet σ) := by
  simp only [outerSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne.preimage ((continuous_discRadius hσ hσ1 i).comp continuous_fst)

/-! ### The changes of parameters -/

/-- A point of a solid torus in the outer coordinates. -/
def toOuterFormula (σ : ℝ) (p : Fin 3 → ℤ) (i : Fin 3) (x : (ℂ × ℝ) × ℂ) : (ℂ × ℝ) × ℂ :=
  (disc σ i ((‖x.1.1‖ : ℂ) * (x.2 * (x.1.1 / ‖x.1.1‖) ^ p i)), x.1.1 / ‖x.1.1‖)

/-- A point of the outer piece in the coordinates of a solid torus. -/
def toTubeFormula (σ : ℝ) (p : Fin 3 → ℤ) (i : Fin 3) (x : (ℂ × ℝ) × ℂ) : (ℂ × ℝ) × ℂ :=
  liftPoint ((‖discCoord σ i x.1‖ : ℂ) * x.2,
    discCoord σ i x.1 / (‖discCoord σ i x.1‖ : ℂ) * (x.2 ^ p i)⁻¹)

theorem contDiffAt_zpow_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℂ}
    {x : E} (hg : ContDiffAt ℝ ∞ g x) (h : g x ≠ 0) (k : ℤ) :
    ContDiffAt ℝ ∞ (fun y => g y ^ k) x := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [zpow_natCast]
    exact hg.pow m
  · simp only [zpow_neg, zpow_natCast]
    exact (hg.pow m).inv (pow_ne_zero m h)

theorem contDiffAt_toOuterFormula (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {x : (ℂ × ℝ) × ℂ}
    (hx : x ∈ productSet) (h0 : x.1.1 ≠ 0) (h1 : ‖x.1.1‖ < 1) :
    ContDiffAt ℝ ∞ (toOuterFormula σ p i) x := by
  have hn : (‖x.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  have hv : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => y.1.1) x := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => (‖y.1.1‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hv.norm ℝ h0)
  have hd : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => y.1.1 / (‖y.1.1‖ : ℂ)) x := by
    simp only [div_eq_mul_inv]
    exact hv.mul (hr.inv hn)
  have hw : ContDiffAt ℝ ∞
      (fun y : (ℂ × ℝ) × ℂ => (‖y.1.1‖ : ℂ) * (y.2 * (y.1.1 / ‖y.1.1‖) ^ p i)) x :=
    hr.mul (contDiffAt_snd.mul (contDiffAt_zpow_complex hd (div_ne_zero h0 hn) _))
  set w := (‖x.1.1‖ : ℂ) * (x.2 * (x.1.1 / ‖x.1.1‖) ^ p i)
  have hnw : ‖w‖ = ‖x.1.1‖ := by
    simp [w, norm_zpow, (mem_productSet.1 hx).2, h0]
  have hlt : 0 < 1 - (σ * w.im) ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_mul_im_lt_one hσ hσ1 (hnw ▸ h1.le)))
  have hD : ContDiffAt ℝ ∞ (fun z : ℂ => disc σ i z) w := by
    have him : ContDiffAt ℝ ∞ (fun z : ℂ => σ * z.im) w :=
      contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun z : ℂ => (√(1 - (σ * z.im) ^ 2) : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w ((contDiffAt_const.sub (him.pow 2)).sqrt hlt.ne')
    have he : ContDiffAt ℝ ∞ (fun z : ℂ => (Circle.exp (bandAngle i + z.re) : ℂ)) w := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
        (contDiffAt_const.add Complex.reCLM.contDiff.contDiffAt)).mul contDiffAt_const).cexp
    exact (hs.mul he).prodMk him
  exact (hD.comp x hw).prodMk hd

theorem contDiffAt_toTubeFormula (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {x : (ℂ × ℝ) × ℂ}
    (hx : x ∈ productSet) (h0 : discRadius σ i x.1 ≠ 0) (h1 : discRadius σ i x.1 < 1) :
    ContDiffAt ℝ ∞ (toTubeFormula σ p i) x := by
  obtain ⟨hq, hu⟩ := mem_productSet.1 hx
  have hne := ne_zero_of_discRadius_lt_one hσ hσ1 hq h1
  have hnc := norm_discCoord hσ hσ1 hq h1
  have hc0 : discCoord σ i x.1 ≠ 0 := norm_ne_zero_iff.1 (hnc ▸ h0)
  have hslit : x.1.1 * conj (bandDirection i : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun hpi => ?_, mul_ne_zero hne (by simp)⟩
    have h : |(discCoord σ i x.1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt (hnc ▸ h1)
    rw [show (discCoord σ i x.1).re = Complex.arg (x.1.1 * conj (bandDirection i : ℂ)) from rfl,
      hpi, abs_of_pos pi_pos] at h
    linarith [pi_gt_three]
  have harg : ContDiffAt ℝ ∞
      (fun y : (ℂ × ℝ) × ℂ => Complex.arg (y.1.1 * conj (bandDirection i : ℂ))) x := by
    simp only [← Complex.log_im]
    exact Complex.imCLM.contDiff.contDiffAt.comp x
      (((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp x
        ((show ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => y.1.1) x by fun_prop).mul contDiffAt_const))
  have hc : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => discCoord σ i y.1) x :=
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
      (harg.prodMk ((show ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => y.1.2) x by fun_prop).div_const
        σ))).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  have hr : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => (‖discCoord σ i y.1‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hc.norm ℝ hc0)
  have hu0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have hb : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ =>
      discCoord σ i y.1 / (‖discCoord σ i y.1‖ : ℂ) * (y.2 ^ p i)⁻¹) x := by
    simp only [div_eq_mul_inv]
    exact (hc.mul (hr.inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)))).mul
      ((contDiffAt_zpow_complex contDiffAt_snd hu0 _).inv (zpow_ne_zero _ hu0))
  have hv : ContDiffAt ℝ ∞ (fun y : (ℂ × ℝ) × ℂ => (‖discCoord σ i y.1‖ : ℂ) * y.2) x :=
    hr.mul contDiffAt_snd
  have hlt : 0 < 1 - ‖(‖discCoord σ i x.1‖ : ℂ) * x.2‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, norm_norm, hu, mul_one, hnc]
    nlinarith [discRadius_nonneg σ i x.1]
  exact (hv.prodMk ((contDiffAt_const.sub (hv.norm_sq ℝ)).sqrt hlt.ne')).prodMk hb

/-! ### The atlas -/

theorem exists_change {i j : Option (Fin 3)} {a b : productSet} {F : (ℂ × ℝ) × ℂ → (ℂ × ℝ) × ℂ}
    {V : Set productSet} (hV : IsOpen V) (haV : a ∈ V) (hF : ContDiffAt ℝ ∞ F a)
    (hFb : F a = b) (hmem : ∀ z ∈ V, ∃ w : productSet, (w : (ℂ × ℝ) × ℂ) = F z ∧
      w ∈ paramDomain σ j ∧ param σ p j w = param σ p i z) :
    ∃ φ : productSet → productSet, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ a ∧ φ a = b ∧
      ∀ᶠ z in 𝓝 a, φ z ∈ paramDomain σ j ∧ param σ p j (φ z) = param σ p i z := by
  classical
  set φ : productSet → productSet := fun z => if h : F z ∈ productSet then ⟨F z, h⟩ else b
  have hev : ∀ z ∈ V, (φ z : (ℂ × ℝ) × ℂ) = F z ∧ φ z ∈ paramDomain σ j ∧
      param σ p j (φ z) = param σ p i z := fun z hz => by
    obtain ⟨w, hw, hd, hp⟩ := hmem z hz
    have h : F z ∈ productSet := hw ▸ w.2
    have he : φ z = w := (dif_pos h).trans (Subtype.ext hw.symm)
    rw [he]
    exact ⟨hw, hd, hp⟩
  have hF' : ContMDiffAt (𝓡 3) 𝓘(ℝ, (ℂ × ℝ) × ℂ) ∞ (fun z : productSet => F z) a :=
    hF.contMDiffAt.comp a contMDiff_productVal.contMDiffAt
  have hval : (fun z => (φ z : (ℂ × ℝ) × ℂ)) =ᶠ[𝓝 a] fun z : productSet => F z :=
    eventually_of_mem (hV.mem_nhds haV) fun z hz => (hev z hz).1
  refine ⟨φ, isSubmersiveLevelSet_productSet.contMDiffAt_of_val finrank_productSet ?_
    (hF'.congr_of_eventuallyEq hval), ?_,
    eventually_of_mem (hV.mem_nhds haV) fun z hz => (hev z hz).2⟩
  · exact (IsInducing.subtypeVal.continuousAt_iff).2
      (hF'.continuousAt.congr hval.symm)
  · exact Subtype.ext ((hev a haV).1.trans hFb)

theorem isOpen_paramDomain (hσ : 0 < σ) (hσ1 : σ < 1) : ∀ i, IsOpen (paramDomain σ i) := by
  rintro (- | i)
  · exact (isOpen_outerSet hσ hσ1).preimage productHomeo.continuous
  · exact isOpen_lt continuous_const (by fun_prop)

theorem isOpenEmbedding_param (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∀ i, IsOpenEmbedding ((paramDomain σ i).domRestrict (param σ p i)) := by
  rintro (- | i)
  · have h : (paramDomain σ none).domRestrict (param σ p none) = outerChart σ p ∘
        (productHomeo.sets (show paramDomain σ none = productHomeo ⁻¹' outerSet σ from rfl)) :=
      funext fun x => param_none x.2
    rw [h]
    exact (isOpenEmbedding_outerChart hσ hσ1).comp (Homeomorph.isOpenEmbedding _)
  · have h : (paramDomain σ (some i)).domRestrict (param σ p (some i)) =
        tubeChart σ p i ∘ upperHomeo := funext fun x => param_some x.2
    rw [h]
    exact (isOpenEmbedding_tubeChart hσ hσ1 i).comp (Homeomorph.isOpenEmbedding upperHomeo)

/-- The coordinates in a solid torus of a point of the outer piece near its centre. -/
theorem tubeRead_outerEmb {j : Fin 3} {x : sphereTwo × Circle} (h : discRadius σ j x.1 < 1) :
    tubeRead j (outerEmb σ p x) = ((discRadius σ j x.1 : ℂ) * x.2,
      discCoord σ j x.1 / (discRadius σ j x.1 : ℂ) * ((x.2 : ℂ) ^ p j)⁻¹) := by
  have hμ : (tubeScale σ j x.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (cutoff_pos (sub_pos.2 h)).ne'
  simp [tubeRead, outerEmb, tubeBlock, mul_div_cancel_left₀ _ hμ]

theorem continuous_discRadius_fst (hσ : 0 < σ) (hσ1 : σ < 1) (j : Fin 3) :
    Continuous fun z : productSet => discRadius σ j z.1.1 := by
  have h : Continuous fun z : productSet =>
      (⟨z.1.1, (mem_productSet.1 z.2).1⟩ : sphereTwo) := by fun_prop
  exact (continuous_discRadius hσ hσ1 j).comp
    (f := fun z : productSet => (⟨z.1.1, (mem_productSet.1 z.2).1⟩ : sphereTwo)) h

/-- A change from the outer piece to a solid torus. -/
theorem exists_change_outer_tube (hσ : 0 < σ) (hσ1 : σ < 1) {j : Fin 3} {a b : productSet}
    (ha : a ∈ paramDomain σ none) (hb : b ∈ paramDomain σ (some j))
    (hab : param σ p none a = param σ p (some j) b) :
    ∃ φ : productSet → productSet, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ a ∧ φ a = b ∧
      ∀ᶠ z in 𝓝 a, φ z ∈ paramDomain σ (some j) ∧
        param σ p (some j) (φ z) = param σ p none z := by
  rw [param_none ha, param_some hb] at hab
  have hab' : outerEmb σ p (productHomeo a) = tubeEmb σ p j (tubePoint b) :=
    congrArg Subtype.val hab
  have hlt : discRadius σ j a.1.1 < 1 := by
    refine lt_of_le_of_ne (discRadius_le_one _ _ _) fun h => ?_
    have h2 := congrArg (fun e : Ambient => (e.2 j).2.2) hab'
    simp only [outerEmb, tubeBlock, tubeScale, tubeEmb, Pi.single_eq_same] at h2
    rw [show discRadius σ j ((productHomeo a).1 : ℂ × ℝ) = 1 from h, sub_self,
      cutoff_zero] at h2
    exact (cutoff_pos (sub_pos.2 (tubePoint_mem hb))).ne h2
  have key : ∀ z ∈ paramDomain σ none ∩ {z : productSet | discRadius σ j z.1.1 < 1},
      ∃ w : productSet, (w : (ℂ × ℝ) × ℂ) = toTubeFormula σ p j z ∧
        w ∈ paramDomain σ (some j) ∧ param σ p (some j) w = param σ p none z := by
    rintro z ⟨hz, hzlt⟩
    obtain ⟨y, hy, hyn, -, hye⟩ := exists_tubeEmb_eq (p := p) hσ hσ1 hz hzlt
    have hr := congrArg (tubeRead j) hye
    rw [tubeRead_tubeEmb hy, tubeRead_outerEmb (x := productHomeo z) hzlt] at hr
    obtain ⟨hr1, hr2⟩ := Prod.mk.inj hr
    have hnc : ‖discCoord σ j z.1.1‖ = discRadius σ j z.1.1 :=
      norm_discCoord hσ hσ1 (mem_productSet.1 z.2).1 hzlt
    have hy1 : y.1 = (‖discCoord σ j z.1.1‖ : ℂ) * z.1.2 := by
      rw [hnc]
      exact hr1
    have hy2 : (y.2 : ℂ) =
        discCoord σ j z.1.1 / (‖discCoord σ j z.1.1‖ : ℂ) * (z.1.2 ^ p j)⁻¹ := by
      rw [hnc]
      exact hr2
    refine ⟨upperHomeo.symm ⟨y, hy⟩, ?_, (upperHomeo.symm ⟨y, hy⟩).2, ?_⟩
    · show liftPoint (y.1, (y.2 : ℂ)) = _
      rw [hy1, hy2]
      rfl
    · rw [param_some (upperHomeo.symm ⟨y, hy⟩).2, param_none hz]
      refine Subtype.ext ?_
      show tubeEmb σ p j (tubePoint (upperHomeo.symm ⟨y, hy⟩)) = _
      exact (congrArg (fun y : tubeSet => tubeEmb σ p j y)
        (upperHomeo.apply_symm_apply ⟨y, hy⟩)).trans hye
  have hV : IsOpen (paramDomain σ none ∩ {z : productSet | discRadius σ j z.1.1 < 1}) :=
    (isOpen_paramDomain hσ hσ1 none).inter (isOpen_lt (continuous_discRadius_fst hσ hσ1 j)
      continuous_const)
  obtain ⟨w, hw, hwd, hwp⟩ := key a ⟨ha, hlt⟩
  have hwb : w = b := injOn_iff_injective.2 (isOpenEmbedding_param hσ hσ1 (some j)).injective hwd hb
    (hwp.trans ((param_none ha).trans (hab.trans (param_some hb).symm)))
  exact exists_change hV ⟨ha, hlt⟩
    (contDiffAt_toTubeFormula hσ hσ1 j a.2 (ha j) hlt) (hw.symm.trans (by rw [hwb])) key

/-- A change from a solid torus to the outer piece. -/
theorem exists_change_tube_outer (hσ : 0 < σ) (hσ1 : σ < 1) {i : Fin 3} {a b : productSet}
    (ha : a ∈ paramDomain σ (some i)) (hb : b ∈ paramDomain σ none)
    (hab : param σ p (some i) a = param σ p none b) :
    ∃ φ : productSet → productSet, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ a ∧ φ a = b ∧
      ∀ᶠ z in 𝓝 a, φ z ∈ paramDomain σ none ∧
        param σ p none (φ z) = param σ p (some i) z := by
  rw [param_some ha, param_none hb] at hab
  have hab' : tubeEmb σ p i (tubePoint a) = outerEmb σ p (productHomeo b) :=
    congrArg Subtype.val hab
  have h0 : a.1.1.1 ≠ 0 := fun h0 => by
    have h2 := congrArg (fun e : Ambient => e.1.2.2.2) hab'
    simp only [tubeEmb, outerBlock, tubePoint, h0, norm_zero, cutoff_zero] at h2
    exact (outerScale_pos (show productHomeo b ∈ outerSet σ from hb)).ne h2
  have key : ∀ z ∈ paramDomain σ (some i) ∩ {z : productSet | z.1.1.1 ≠ 0},
      ∃ w : productSet, (w : (ℂ × ℝ) × ℂ) = toOuterFormula σ p i z ∧
        w ∈ paramDomain σ none ∧ param σ p none w = param σ p (some i) z := by
    rintro z ⟨hz, (hz0 : (tubePoint z).1 ≠ 0)⟩
    set x := gluePoint hσ hσ1 p i (tubePoint z) (tubePoint_mem hz) hz0
    have hx : productHomeo.symm x ∈ paramDomain σ none := by
      show productHomeo (productHomeo.symm x) ∈ outerSet σ
      rw [Homeomorph.apply_symm_apply]
      exact gluePoint_mem hσ hσ1 _ hz0
    refine ⟨productHomeo.symm x, rfl, hx, ?_⟩
    rw [param_none hx, param_some hz]
    refine Subtype.ext ?_
    show outerEmb σ p (productHomeo (productHomeo.symm x)) = _
    rw [Homeomorph.apply_symm_apply]
    exact outerEmb_gluePoint hσ hσ1 (tubePoint_mem hz) hz0
  have hV : IsOpen (paramDomain σ (some i) ∩ {z : productSet | z.1.1.1 ≠ 0}) :=
    (isOpen_paramDomain hσ hσ1 (some i)).inter (isOpen_ne.preimage (f := fun z : productSet => z.1.1.1)
      (by fun_prop))
  obtain ⟨w, hw, hwd, hwp⟩ := key a ⟨ha, h0⟩
  have hwb : w = b := injOn_iff_injective.2 (isOpenEmbedding_param hσ hσ1 none).injective hwd hb
    (hwp.trans ((param_some ha).trans (hab.trans (param_none hb).symm)))
  exact exists_change hV ⟨ha, h0⟩
    (contDiffAt_toOuterFormula hσ hσ1 i a.2 h0 (tubePoint_mem ha))
    (hw.symm.trans (by rw [hwb])) key

theorem isOpenCoverAtlas_param (hσ : 0 < σ) (hσ1 : σ < 1) :
    Manifold.IsOpenCoverAtlas (𝓡 3) ∞ (paramDomain σ) (param σ p) := by
  have hopen := isOpen_paramDomain hσ hσ1
  have hemb := isOpenEmbedding_param (p := p) hσ hσ1
  refine
    { isOpen := hopen
      injOn := fun i => injOn_iff_injective.2 (hemb i).injective
      continuousOn := fun i => continuousOn_iff_continuous_domRestrict.2 (hemb i).continuous
      isOpenMap := fun i => (hemb i).isOpenMap
      cover := ?_
      compatible := ?_ }
  · rintro ⟨e, he | he⟩
    · obtain ⟨x, hx, rfl⟩ := he
      have hx' : productHomeo.symm x ∈ paramDomain σ none := by
        show productHomeo (productHomeo.symm x) ∈ outerSet σ
        rwa [Homeomorph.apply_symm_apply]
      refine ⟨none, productHomeo.symm x, hx', (param_none hx').trans (Subtype.ext ?_)⟩
      exact congrArg (outerEmb σ p) (productHomeo.apply_symm_apply x)
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 he
      exact ⟨some i, upperHomeo.symm ⟨y, hy⟩, (upperHomeo.symm ⟨y, hy⟩).2,
        (param_some (upperHomeo.symm ⟨y, hy⟩).2).trans
          (congrArg (tubeChart σ p i) (upperHomeo.apply_symm_apply ⟨y, hy⟩))⟩
  · intro i j a ha b hb hab
    rcases i with _ | i <;> rcases j with _ | j
    · have : a = b := injOn_iff_injective.2 (hemb none).injective ha hb hab
      subst this
      exact ⟨id, contMDiffAt_id, rfl, eventually_of_mem ((hopen none).mem_nhds ha)
        fun z hz => ⟨hz, rfl⟩⟩
    · exact exists_change_outer_tube hσ hσ1 ha hb hab
    · exact exists_change_tube_outer hσ hσ1 ha hb hab
    · rw [param_some ha, param_some hb] at hab
      obtain rfl : i = j := by
        by_contra hij
        have h1 := congrArg (fun e : space σ p => ((e : Ambient).2 i).2.2) hab
        simp only [tubeChart, tubeEmb, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
        exact (cutoff_pos (sub_pos.2 (tubePoint_mem ha))).ne' h1
      have : a = b := injOn_iff_injective.2 (hemb (some i)).injective ha hb
        ((param_some ha).trans (hab.trans (param_some hb).symm))
      subst this
      exact ⟨id, contMDiffAt_id, rfl, eventually_of_mem ((hopen (some i)).mem_nhds ha)
        fun z hz => ⟨hz, rfl⟩⟩

/-- The smooth structure of the glued space. -/
@[instance_reducible]
def chartedSpace (hσ : 0 < σ) (hσ1 : σ < 1) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (space σ p) :=
  (isOpenCoverAtlas_param hσ hσ1).chartedSpace

theorem isManifold (hσ : 0 < σ) (hσ1 : σ < 1) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ (space σ p) _ (chartedSpace hσ hσ1) :=
  (isOpenCoverAtlas_param hσ hσ1).isManifold

end Knot.PretzelCover
