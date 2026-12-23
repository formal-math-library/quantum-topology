/-
Elements of the cokernel as families of endomorphisms on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordDbar
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordLine
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordSection
import Canon.Lemmas.FurtherProofs.PropertyP.Number.FamilyGauge

/-!
# The endomorphisms of an element of the cokernel

On the product of the plane and the covering of the curve of genus two let a form solve the adjoint
equation for an anti-self-dual connection.  If the sum of the squares of its quotients by a twisted
holomorphic form is one, then they are the components of endomorphisms with the square `-1`.  Near
an ordinary point of the covering these depend holomorphically on the coordinate.

## Main results

* `FurtherProofs.PropertyP.IsCoverField.isLineField`: the endomorphisms on a line.
* `FurtherProofs.PropertyP.IsCoverField.isFieldFamily`: their dependence on the line.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The equations of Cauchy and Riemann are linear over the holomorphic functions. -/
theorem fderiv_smul_sub_smul_add {f : ℂ → ℂ} {x y : ℂ → ℍ[ℝ]} {c e : ℍ[ℝ]} {ξ : ℂ}
    (hf : DifferentiableAt ℂ f ξ) (hx : DifferentiableAt ℝ x ξ) (hy : DifferentiableAt ℝ y ξ)
    (h1 : fderiv ℝ x ξ 1 + ⁅c, x ξ⁆ = fderiv ℝ y ξ I + ⁅e, y ξ⁆)
    (h2 : fderiv ℝ y ξ 1 + ⁅c, y ξ⁆ = -(fderiv ℝ x ξ I + ⁅e, x ξ⁆)) :
    let x' := fun ξ => (f ξ).re • x ξ - (f ξ).im • y ξ
    let y' := fun ξ => (f ξ).im • x ξ + (f ξ).re • y ξ
    fderiv ℝ x' ξ 1 + ⁅c, x' ξ⁆ = fderiv ℝ y' ξ I + ⁅e, y' ξ⁆ ∧
      fderiv ℝ y' ξ 1 + ⁅c, y' ξ⁆ = -(fderiv ℝ x' ξ I + ⁅e, x' ξ⁆) := by
  have h3 := hf.hasFDerivAt.restrictScalars ℝ
  set T : ℂ →L[ℂ] ℂ := fderiv ℂ f ξ
  have hr : HasFDerivAt (fun ξ => (f ξ).re) (Complex.reCLM.comp (T.restrictScalars ℝ)) ξ :=
    Complex.reCLM.hasFDerivAt.comp ξ h3
  have hi : HasFDerivAt (fun ξ => (f ξ).im) (Complex.imCLM.comp (T.restrictScalars ℝ)) ξ :=
    Complex.imCLM.hasFDerivAt.comp ξ h3
  have hT : T I = I * T 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h4 := (hr.fun_smul hx.hasFDerivAt).fun_sub (hi.fun_smul hy.hasFDerivAt)
  have h5 := (hi.fun_smul hx.hasFDerivAt).fun_add (hr.fun_smul hy.hasFDerivAt)
  have hl : ∀ (c a b : ℍ[ℝ]) (r s : ℝ), ⁅c, r • a + s • b⁆ = r • ⁅c, a⁆ + s • ⁅c, b⁆ ∧
      ⁅c, r • a - s • b⁆ = r • ⁅c, a⁆ - s • ⁅c, b⁆ := fun c a b r s => by
    constructor <;> simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, smul_sub] <;> abel
  dsimp only
  rw [h4.fderiv, h5.fderiv]
  simp [hl, hT]
  constructor
  · linear_combination (norm := module) (f ξ).re • h1 - (f ξ).im • h2
  · linear_combination (norm := module) (f ξ).im • h1 + (f ξ).re • h2

/-- The components of a combination of the three unit quaternions. -/
theorem sum_smul_partUnit (a : Fin 3 → ℝ) : (∑ j, a j • partUnit j).re = 0 ∧
    (∑ j, a j • partUnit j).imI = a 0 ∧ (∑ j, a j • partUnit j).imJ = a 1 ∧
      (∑ j, a j • partUnit j).imK = a 2 := by
  have h1 : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h2 : unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp [partUnit, Fin.sum_univ_three, h1, h2]

/-- Complex vectors of length one are endomorphisms with the square `-1`. -/
theorem sum_smul_partUnit_mul {F : Fin 3 → ℂ} (hF : ∑ j, F j ^ 2 = 1) :
    let x := ∑ j, (F j).re • partUnit j
    let y := ∑ j, (F j).im • partUnit j
    x * x - y * y = -1 ∧ x * y + y * x = 0 := by
  have h1 := congrArg Complex.re hF
  have h2 := congrArg Complex.im hF
  have h3 := sum_smul_partUnit fun j => (F j).re
  have h4 := sum_smul_partUnit fun j => (F j).im
  simp [Fin.sum_univ_three, sq] at h1 h2
  constructor <;> ext <;> simp [h3, h4] <;>
    first | ring1 | linear_combination -h1 | linear_combination -h2

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {a : Fin 2 → ℤˣ}
  {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]} {w : ℂ × curveRoots.Cover → FormSpace}
  {κ : ℂ} {l : Fin 3} {p : curveRoots.Cover}

/-- The connection and the form are periodic on the lines. -/
theorem IsCoverField.add_two_mul_I (h : IsCoverField hn a A w) (z : ℂ) (p : curveRoots.Cover) :
    (∀ k, A k (z + 2 * I, p) = A k (z, p)) ∧ w (z + 2 * I, p) = w (z, p) := by
  have h2 : a * a = 1 := funext fun i => Int.units_mul_self (a i)
  refine ⟨fun k => ?_, ?_⟩
  · have h3 := h.connection_add_I k (z + I) (a • p)
    rwa [smul_smul, h2, one_smul, h.connection_add_I, add_assoc, ← two_mul] at h3
  · have h3 := h.form_add_I (z + I) (a • p)
    rwa [smul_smul, h2, one_smul, h.form_add_I, add_assoc, ← two_mul] at h3

/-- The endomorphism on a line. -/
theorem IsCoverField.isLineField (h : IsCoverField hn a A w)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hp : curveRoots.proj p ∈ ordinary 2) (hsq : ∀ z, ∑ j, (κ * sheetForm l p *
      coordCoeff u (fun k => w (z, p) k.succ) p j) ^ 2 = 1) :
    IsLineField (fun z => A 0 (z, p)) (fun z => lineConnection n A (z, p))
      (fun z => formRe u κ l w (z, p)) fun z => formIm u κ l w (z, p) := by
  have hAc : ∀ k, ContDiff ℝ ∞ fun z => A k (z, p) := fun k =>
    ((h.contMDiff_connection k).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hwc : ∀ k : Fin 4, ContDiff ℝ ∞ fun z => w (z, p) k := fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.comp
      (h.contMDiff_form.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hre : ∀ (B : Fin 3 → ℍ[ℝ]), (coordRe u B p).re = 0 ∧ (coordIm u B p).re = 0 := fun B =>
    ⟨(sum_smul_partUnit _).1, (sum_smul_partUnit _).1⟩
  have hc : ∀ l, ContDiff ℝ ∞ fun z => coordCoeff u (fun k => w (z, p) k.succ) p l := fun l =>
    ContDiff.const_smul _ (ContDiff.sum fun m _ =>
      ((quaternionPart l).contDiff.comp (hwc m.succ)).smul contDiff_const)
  have hx : ContDiff ℝ ∞ fun z => coordRe u (fun k => w (z, p) k.succ) p :=
    ContDiff.sum fun l _ => (Complex.reCLM.contDiff.comp (hc l)).smul contDiff_const
  have hy : ContDiff ℝ ∞ fun z => coordIm u (fun k => w (z, p) k.succ) p :=
    ContDiff.sum fun l _ => (Complex.imCLM.contDiff.comp (hc l)).smul contDiff_const
  have h3 := fun z => fderiv_smul_sub_smul_add (f := fun _ => κ * sheetForm l p) (ξ := z)
    (differentiableAt_const _) (hx.differentiable (by simp) z) (hy.differentiable (by simp) z)
    (h.fderiv_coordRe_add hu z hp).1 (h.fderiv_coordRe_add hu z hp).2
  have h4 := fun z => sum_smul_partUnit_mul (hsq z)
  simp only [← formRe_eq_sum u κ l w (_, p), ← formIm_eq_sum u κ l w (_, p)] at h4
  refine ⟨⟨hAc 0, ContDiff.sum fun k _ => (hAc k.succ).const_smul (n k (curveRoots.proj p)),
    (hx.const_smul (κ * sheetForm l p).re).sub (hy.const_smul (κ * sheetForm l p).im),
    (hx.const_smul (κ * sheetForm l p).im).add (hy.const_smul (κ * sheetForm l p).re)⟩,
    fun z => ?_, fun z => ?_, fun z => (h4 z).1, fun z => (h4 z).2, fun z => (h3 z).1,
    fun z => (h3 z).2⟩
  · simp only [lineConnection, formRe, formIm, h.add_two_mul_I z p, and_self]
  · simp [lineConnection, formRe, formIm, h.re_eq, hre, Fin.sum_univ_three]

/-- The endomorphisms near an ordinary point. -/
theorem IsCoverField.isFieldFamily (h : IsCoverField hn a A w)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) {D : Set ℂ} {ψ : ℂ → curveRoots.Cover}
    (hD : IsOpen D) (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ D)
    (hψ' : ∀ ξ ∈ D, curveRoots.proj (ψ ξ) ∈ ordinary 2 ∧ coverCoord (ψ ξ) = ξ)
    (hsq : ∀ z, ∀ ξ ∈ D, ∑ j, (κ * sheetForm l (ψ ξ) *
      coordCoeff u (fun k => w (z, ψ ξ) k.succ) (ψ ξ) j) ^ 2 = 1) :
    IsFieldFamily D (fun q => A 0 (q.1, ψ q.2)) (fun q => lineConnection n A (q.1, ψ q.2))
      (fun q => coordRe u (fun k => A k.succ (q.1, ψ q.2)) (ψ q.2))
      (fun q => -coordIm u (fun k => A k.succ (q.1, ψ q.2)) (ψ q.2))
      (fun q => formRe u κ l w (q.1, ψ q.2)) fun q => formIm u κ l w (q.1, ψ q.2) := by
  have hO : IsOpen ((univ : Set ℂ) ×ˢ D) := isOpen_univ.prod hD
  have hAc := fun k => contMDiffOn_iff_contDiffOn.1
    ((h.contMDiff_connection k).comp_contMDiffOn (contMDiffOn_prodMap_section hψ))
  have hnc := fun k => contMDiffOn_iff_contDiffOn.1 ((((hn.liftFrame curveRoots).contMDiff_normal
    k).comp contMDiff_snd).comp_contMDiffOn (contMDiffOn_prodMap_section hψ))
  have hc := contDiffOn_coordRe hn hu hD hψ hψ' h.contMDiff_connection h.re_eq
  have hx := contDiffOn_coordRe hn hu hD hψ hψ' (A := fun k q => w q k) (fun k =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp h.contMDiff_form)
    fun k q => h.mem q k
  have hf : DifferentiableOn ℂ (fun ξ => κ * sheetForm l (ψ ξ)) D :=
    (differentiableOn_sheetForm hD hψ.continuousOn hψ' l).const_mul κ
  have hf' : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => κ * sheetForm l (ψ q.2)) (univ ×ˢ D) :=
    ((hf.contDiffOn hD).restrict_scalars ℝ).comp contDiffOn_snd fun q hq => hq.2
  have hr := Complex.reCLM.contDiff.comp_contDiffOn hf'
  have hi := Complex.imCLM.contDiff.comp_contDiffOn hf'
  have hd : ∀ {g : ℂ × ℂ → ℍ[ℝ]}, ContDiffOn ℝ ∞ g (univ ×ˢ D) → ∀ (z : ℂ) {ξ}, ξ ∈ D →
      DifferentiableAt ℝ (fun ξ => g (z, ξ)) ξ := fun {_} hg z {ξ} hξ =>
    differentiableAt_slice_right
      ((hg.contDiffAt (hO.mem_nhds ⟨mem_univ z, hξ⟩)).differentiableAt (by simp))
  have h3 := fun (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) => PropertyP.fderiv_coordRe_add hn hu h.re_eq
    hD hψ hψ' h.contMDiff_form h.mem h.isNormalFree h.deformationAdjointAt_eq z hξ
  have h4 := fun (z : ℂ) {ξ : ℂ} (hξ : ξ ∈ D) => fderiv_smul_sub_smul_add
    (hf.differentiableAt (hD.mem_nhds hξ)) (hd hx.1 z hξ) (hd hx.2 z hξ)
    (h3 z hξ).1 (h3 z hξ).2
  refine ⟨hD, ?_, fun {ξ} hξ => h.isLineField hu (hψ' ξ hξ).1 fun z => hsq z ξ hξ,
    fun z ξ hξ => ?_, fun z ξ hξ => (h4 z hξ).1, fun z ξ hξ => (h4 z hξ).2,
    fun {_} hs z {_} hξ => lineDbar_comm hn hu h.contMDiff_connection h.re_eq hD hψ hψ'
      h.selfDualCurvature_eq hs z hξ⟩
  · rintro f (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hAc 0
    · exact ContDiffOn.sum fun k _ => (hnc k).smul (hAc k.succ)
    · exact hc.1
    · exact hc.2.neg
    · exact (hr.smul hx.1).sub (hi.smul hx.2)
    · exact (hi.smul hx.1).add (hr.smul hx.2)
  · simp only [(h.add_two_mul_I z _).1, and_self]

end FurtherProofs.PropertyP
