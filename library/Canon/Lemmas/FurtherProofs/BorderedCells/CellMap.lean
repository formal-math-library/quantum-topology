/-
The maps of a cell read on the unit disc.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Edges
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Witness
import Canon.Lemmas.FloerAnalysis.NICE.ModelArcs
import Canon.Lemmas.FurtherProofs.BorderedCells.LogEnergy
import Canon.Lemmas.FurtherProofs.BorderedCells.Structures
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# The maps of a cell on the disc

A curve whose domain is a cell has its projection to the strip over the disc of the cell.  In a
parametrisation of the disc it is holomorphic for the structures pulled back to the plane, and two
such maps can be compared.

## Main definitions

* `FurtherProofs.BorderedCells.IsCellMap`: the maps of a cell.
* `FurtherProofs.BorderedCells.discStructure`: the structures pulled back.

## Main results

* `FurtherProofs.BorderedCells.exists_isCellMap`: a curve has one.
* `FurtherProofs.BorderedCells.IsCellMap.isCompared`: two of them on the disc.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients BorderedFloer
  BorderedFloer.Strips FloerTheory.BorderedNice
open BorderedFloer.CurveBootstrap (area)
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}

/-- A parametrisation of the disc of a cell is immersed inside. -/
theorem mfderiv_param_ne_zero {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ) : ℂ) ≠ 0 := by
  set W := C.param '' ball 0 1
  set Ψ := Function.invFunOn Φ (ball 0 1)
  have hinv : InvOn Ψ Φ (ball 0 1) W := hΦ.bijOn_ball.invOn_invFunOn
  have hΨm : MapsTo Ψ W (ball 0 1) := hΦ.bijOn_ball.surjOn.mapsTo_invFunOn
  have hΨc : ContinuousOn Ψ W := fun a ha => by
    refine (tendsto_nhds.2 fun N hN hm => ?_ : Tendsto Ψ (𝓝[W] a) (𝓝 (Ψ a)))
    have h1 := hΦ.eventually_mem (ball_subset_closedBall (hΨm ha)) (hN.mem_nhds hm)
    rw [hinv.2 ha] at h1
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with b hb hbW
    exact hb _ (ball_subset_closedBall (hΨm hbW)) (hinv.2 hbW)
  have hΨ := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn C.isOpen_image
    (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_ball C.isOpen_image
      hΦ.holomorphic hΦ.bijOn_ball hinv hΨc)
  have hΦ' := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball
    hΦ.holomorphic
  have hΨd := (hΨ.contMDiffAt (C.isOpen_image.mem_nhds (hΦ.bijOn_ball.mapsTo hz))
    ).mdifferentiableAt (by simp)
  have hΦd := (hΦ'.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hid : Ψ ∘ Φ =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hinv.1 hw
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℝ] ℂ, M = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℂ →L[ℝ] ℂ, N = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Φ z) := ⟨_, rfl⟩
  have hNd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Φ z) N := hN ▸ hΨd.hasMFDerivAt
  have hcomp := (hNd.comp z (hM ▸ hΦd.hasMFDerivAt :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z M)).congr_of_eventuallyEq hid.symm
  have hone : N (M 1) = (1 : ℂ) :=
    DFunLike.congr_fun (hcomp.mfderiv.symm.trans mfderiv_id : _ = ContinuousLinearMap.id ℝ ℂ)
      (1 : ℂ)
  intro h0
  have h0' : M 1 = 0 := by rw [hM]; exact h0
  rw [h0', map_zero] at hone
  exact zero_ne_one hone

variable (C) in
/-- A map of the open disc of a cell to the strip that solves the equation of the structures and
has real part one on the lower and zero on the upper edges. -/
structure IsCellMap (J : H.StructureFamily) (f : H.Surface → ℂ) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (C.param '' ball 0 1)
  /-- It maps into the open strip. -/
  re_mem : ∀ a ∈ C.param '' ball 0 1, (f a).re ∈ Ioo (0 : ℝ) 1
  /-- It solves the equation. -/
  equation : ∀ a ∈ C.param '' ball 0 1,
    let d : ℂ → ℂ := fun η => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a η
    ∀ ξ : ℂ, d (J (f a).re a ξ) = Complex.I * d ξ
  /-- The limit at the lower edges. -/
  tendsto_alpha : ∀ a ∈ C.alphaEdges, a ∉ C.betaEdges →
    Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 1)
  /-- The limit at the upper edges. -/
  tendsto_beta : ∀ a ∈ C.betaEdges, a ∉ C.alphaEdges →
    Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 0)

variable (C) in
/-- A curve whose domain is the cell has a map of the cell. -/
theorem exists_isCellMap {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [CompactSpace X] [BorderedRiemannSurface X] {J : H.StructureFamily} {V : Set H.Surface}
    {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hn : H.IsDomain u n)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ f, IsCellMap C J f ∧ ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q := by
  obtain ⟨f, hf, hsm, hd⟩ := C.exists_map h hn hJ
  exact ⟨f, ⟨hsm, fun a ha => (hd a ha).1, fun a ha => (hd a ha).2,
    fun a => (C.tendsto_re_map h hn hJ hf (a := a)).1,
    fun a => (C.tendsto_re_map h hn hJ hf (a := a)).2⟩, hf⟩

/-- The structures pulled back by a parametrisation to the plane. -/
def discStructure (Φ : ℂ → H.Surface) (J : H.StructureFamily) (r : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  let K : ℂ →L[ℝ] ℂ := J r (Φ z)
  (ContinuousLinearMap.mul ℝ ℂ d⁻¹).comp (K.comp (ContinuousLinearMap.mul ℝ ℂ d))

section Param

variable {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ) {J K : H.StructureFamily} {V : Set H.Surface}
include hΦ

/-- The real derivative of a parametrisation is a multiplication. -/
theorem mfderiv_param_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z
    L v = L 1 * v := by
  intro L
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℂ] ℂ, M = mfderiv 𝓘(ℂ) 𝓘(ℂ) Φ z := ⟨_, rfl⟩
  have hd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) Φ z M :=
    hM ▸ (hΦ.holomorphic.mdifferentiableAt (isOpen_ball.mem_nhds hz)).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (M.restrictScalars ℝ) :=
    ⟨hd.1, hd.2.restrictScalars ℝ⟩
  rw [show L = M.restrictScalars ℝ from hR.mfderiv]
  show M v = M 1 * v
  rw [mul_comm]
  simpa using M.map_smul v (1 : ℂ)

/-- A bound of the structures on the surface bounds the ones pulled back. -/
theorem norm_discStructure_sub_le {r s ε : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hε : 0 ≤ ε)
    (h : ∀ v : ℂ, ‖(show ℂ from J r (Φ z) v) - (show ℂ from K s (Φ z) v)‖ ≤ ε * ‖v‖) :
    ‖discStructure Φ J r z - discStructure Φ K s z‖ ≤ ε := by
  have hd := mfderiv_param_ne_zero hΦ hz
  set d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun v => ?_
  have e : (discStructure Φ J r z - discStructure Φ K s z) v =
      d⁻¹ * ((show ℂ from J r (Φ z) (d * v)) - (show ℂ from K s (Φ z) (d * v))) := by
    rw [mul_sub]
    rfl
  rw [e, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hd)]
  refine (h _).trans_eq ?_
  rw [norm_mul]
  ring

/-- A bound of the structures on the surface bounds the ones pulled back. -/
theorem norm_discStructure_le {r M : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hM : 0 ≤ M)
    (h : ∀ v : ℂ, ‖(show ℂ from J r (Φ z) v)‖ ≤ M * ‖v‖) : ‖discStructure Φ J r z‖ ≤ M := by
  have hd := mfderiv_param_ne_zero hΦ hz
  set d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  have e : discStructure Φ J r z v = d⁻¹ * (show ℂ from J r (Φ z) (d * v)) := rfl
  rw [e, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hd)]
  refine (h _).trans_eq ?_
  rw [norm_mul]
  ring

/-- The structures pulled back are complex structures that keep the orientation. -/
theorem discStructure_sq (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    discStructure Φ J r z (discStructure Φ J r z v) = -v ∧
      0 ≤ area v (discStructure Φ J r z v) := by
  have hd := mfderiv_param_ne_zero hΦ hz
  set d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  set L : ℂ →L[ℝ] ℂ := J r (Φ z)
  have e : ∀ v, discStructure Φ J r z v = d⁻¹ * L (d * v) := fun v => rfl
  have hsq : ∀ w, L (L w) = -w := hJ.1.1 r hr (Φ z)
  constructor
  · rw [e, e, mul_inv_cancel_left₀ hd, hsq, mul_neg, inv_mul_cancel_left₀ hd]
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [e, area]
    have hpos : 0 < ((starRingEnd ℂ) (d * v) * L (d * v)).im :=
      (hJ.2 r hr).1 (Φ z) (d * v) (mul_ne_zero hd hv)
    have h1 : area v (d⁻¹ * L (d * v)) = ((starRingEnd ℂ) v * (d⁻¹ * L (d * v))).im := by
      simp only [area, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h2 : (starRingEnd ℂ) v * (d⁻¹ * L (d * v)) =
        ((Complex.normSq d)⁻¹ : ℝ) * ((starRingEnd ℂ) (d * v) * L (d * v)) := by
      rw [Complex.inv_def, (starRingEnd ℂ).map_mul]
      push_cast
      ring
    rw [e, h1, h2, Complex.im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _)) hpos.le

/-- A map of the cell read on the disc is smooth. -/
theorem IsCellMap.contDiffOn {f : H.Surface → ℂ} (hf : IsCellMap C J f) :
    ContDiffOn ℝ ∞ (fun z => f (Φ z)) (ball 0 1) :=
  contMDiffOn_iff_contDiffOn.1 (hf.smooth.comp
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball hΦ.holomorphic)
      fun _ hz => hΦ.bijOn_ball.mapsTo hz)

/-- It is holomorphic for the structures at its real part. -/
theorem IsCellMap.fderiv_apply {f : H.Surface → ℂ} (hf : IsCellMap C J f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    fderiv ℝ (fun z => f (Φ z)) z (discStructure Φ J (f (Φ z)).re z v) =
      Complex.I * fderiv ℝ (fun z => f (Φ z)) z v := by
  have hd := mfderiv_param_ne_zero hΦ hz
  have hm := hΦ.bijOn_ball.mapsTo hz
  set d : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z (1 : ℂ)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Φ z)
  set K : ℂ →L[ℝ] ℂ := J (f (Φ z)).re (Φ z)
  have hL : ∀ v, L v = d * v := fun v => mfderiv_param_apply hΦ hz v
  have hc : fderiv ℝ (fun z => f (Φ z)) z = D.comp L := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z ((hf.smooth.contMDiffAt
      (C.isOpen_image.mem_nhds hm)).mdifferentiableAt (by simp))
        (((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball
          hΦ.holomorphic).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [hc]
  show D (L (d⁻¹ * K (d * v))) = Complex.I * D (L v)
  rw [hL, hL, mul_inv_cancel_left₀ hd]
  exact hf.equation _ hm _

/-- The differential of the imaginary part is that of the real part composed with the
structures. -/
theorem IsCellMap.fderiv_im {f : H.Surface → ℂ} (hf : IsCellMap C J f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : fderiv ℝ (fun z => (f (Φ z)).im) z =
      -(fderiv ℝ (fun z => (f (Φ z)).re) z).comp (discStructure Φ J (f (Φ z)).re z) := by
  have hd := ((hf.contDiffOn hΦ).differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hz)
  have h1 : fderiv ℝ (fun z => (f (Φ z)).im) z =
      Complex.imCLM.comp (fderiv ℝ (fun z => f (Φ z)) z) :=
    (Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun z => (f (Φ z)).re) z =
      Complex.reCLM.comp (fderiv ℝ (fun z => f (Φ z)) z) :=
    (Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  ext v
  have h := congrArg Complex.re (hf.fderiv_apply hΦ hz v)
  simp only [h1, h2, neg_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
    Complex.reCLM_apply, h]
  simp

/-- **Two maps of a cell** for structures near each other can be compared on the disc. -/
theorem IsCellMap.isCompared {f₀ f₁ : H.Surface → ℂ} (h₀ : IsCellMap C J f₀)
    (h₁ : IsCellMap C K f₁)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {M L ε : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
      ‖(show ℂ from J r a v)‖ ≤ M * ‖v‖ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(show ℂ from J r a v) - (show ℂ from J s a v)‖ ≤ L * |r - s| * ‖v‖)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hJK : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
      ‖(show ℂ from K r a v) - (show ℂ from J r a v)‖ ≤ ε * ‖v‖) :
    IsCompared (ball 0 1) (discStructure Φ J) (fun z => discStructure Φ K (f₁ (Φ z)).re z)
      (fun z => (f₀ (Φ z)).re) (fun z => (f₀ (Φ z)).im) (fun z => (f₁ (Φ z)).re)
      (fun z => (f₁ (Φ z)).im) (M + 1) L ε := by
  have hre : ∀ {J : H.StructureFamily} {f : H.Surface → ℂ}, IsCellMap C J f →
      ∀ z ∈ ball (0 : ℂ) 1, (f (Φ z)).re ∈ Ioo (0 : ℝ) 1 := fun hf z hz =>
    hf.re_mem _ (hΦ.bijOn_ball.mapsTo hz)
  have hsm : ∀ {J : H.StructureFamily} {f : H.Surface → ℂ}, IsCellMap C J f →
      ContDiffOn ℝ 2 (fun z => (f (Φ z)).re) (ball 0 1) ∧
        ContDiffOn ℝ 2 (fun z => (f (Φ z)).im) (ball 0 1) := fun hf =>
    have h := (hf.contDiffOn hΦ).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
    ⟨Complex.reCLM.contDiff.comp_contDiffOn h, Complex.imCLM.contDiff.comp_contDiffOn h⟩
  have hcl : ∀ z ∈ ball (0 : ℂ) 1, ‖discStructure Φ K (f₁ (Φ z)).re z -
      discStructure Φ J (f₁ (Φ z)).re z‖ ≤ ε := fun z hz =>
    norm_discStructure_sub_le hΦ hz hε fun v => hJK _ (Ioo_subset_Icc_self (hre h₁ z hz)) _ v
  have hJM : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, ‖discStructure Φ J r z‖ ≤ M :=
    fun r hr z hz => norm_discStructure_le hΦ hz hM fun v => (hb r hr _ v).1
  exact {
    isOpen := isOpen_ball
    contDiffOn₀ := hsm h₀
    contDiffOn₁ := hsm h₁
    mem_Ioo := fun z hz => ⟨hre h₀ z hz, hre h₁ z hz⟩
    sq_apply := fun r hr z hz v => (discStructure_sq hΦ hJ (Ioo_subset_Icc_self hr) hz v).1
    norm_le := fun r hr z hz => (hJM r (Ioo_subset_Icc_self hr) z hz).trans (by linarith)
    lipschitz := fun r hr s hs z hz => norm_discStructure_sub_le hΦ hz
      (mul_nonneg hL (abs_nonneg _)) fun v =>
        (hb r (Ioo_subset_Icc_self hr) _ v).2 s (Ioo_subset_Icc_self hs)
    sq_apply₁ := fun z hz v => discStructure_sq hΦ hK (Ioo_subset_Icc_self (hre h₁ z hz)) hz v
    norm_le₁ := fun z hz => by
      have h := norm_le_norm_sub_add (discStructure Φ K (f₁ (Φ z)).re z)
        (discStructure Φ J (f₁ (Φ z)).re z)
      linarith [hcl z hz, hJM _ (Ioo_subset_Icc_self (hre h₁ z hz)) z hz]
    close := hcl
    fderiv_im₀ := fun z hz => h₀.fderiv_im hΦ hz
    fderiv_im₁ := fun z hz => h₁.fderiv_im hΦ hz }

/-- **The limits at the circle**: off the corners the real parts of two maps have the same. -/
theorem IsCellMap.tendsto_sub {f₀ f₁ : H.Surface → ℂ} (h₀ : IsCellMap C J f₀)
    (h₁ : IsCellMap C K f₁) {c : ℂ} (hc : ‖c‖ = 1) (hcS : c ∉ C.cornerSet Φ) :
    Tendsto (fun z => (f₁ (Φ z)).re - (f₀ (Φ z)).re) (𝓝[ball 0 1] c) (𝓝 0) := by
  have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hc
  have hmap : Tendsto Φ (𝓝[ball 0 1] c) (𝓝[C.param '' ball 0 1] Φ c) :=
    ((hΦ.continuousOn c (sphere_subset_closedBall hcs)).mono
      ball_subset_closedBall).tendsto_nhdsWithin fun z hz => hΦ.bijOn_ball.mapsTo hz
  have hno : ¬(Φ c ∈ C.alphaEdges ∧ Φ c ∈ C.betaEdges) := fun h =>
    hcS ⟨hcs, C.mem_corner_of_mem_both h.1 h.2⟩
  rcases (hΦ.mem_edges hcs).1 with h | h
  · have hb : Φ c ∉ C.betaEdges := fun hb => hno ⟨h, hb⟩
    simpa using ((h₁.tendsto_alpha _ h hb).comp hmap).sub ((h₀.tendsto_alpha _ h hb).comp hmap)
  · have ha : Φ c ∉ C.alphaEdges := fun ha => hno ⟨ha, h⟩
    simpa using ((h₁.tendsto_beta _ h ha).comp hmap).sub ((h₀.tendsto_beta _ h ha).comp hmap)

end Param

end FurtherProofs.BorderedCells
