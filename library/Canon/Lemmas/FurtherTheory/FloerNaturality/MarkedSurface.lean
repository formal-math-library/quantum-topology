/-
The complex structures of a surface and their contraction to one of them.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamily
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedDiagram

/-!
# Marked surfaces

A complex structure on the oriented surface `S` is given by a Riemann surface with an orientation
preserving diffeomorphism from `S`.  Scaling of the Beltrami coefficient joins every such structure
to that of `S`, and does so smoothly in families.

## Main definitions

* `FurtherTheory.FloerNaturality.MarkedSurface S`: Riemann surfaces marked by `S`.
* `FurtherTheory.FloerNaturality.MarkedSurface.cone`: the path from `S` to a marked surface.

## Main results

* `FurtherTheory.FloerNaturality.IsSurfaceFamily.of_coefficient`: families with smooth Beltrami
  coefficients are smooth.
* `FurtherTheory.FloerNaturality.MarkedSurface.isSurfaceFamily_cone`: the contraction of a smooth
  family is smooth.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter FloerAnalysis FloerAnalysis.Beltrami

noncomputable section

namespace FurtherTheory.FloerNaturality

section Coefficient

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : P → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]
  {B : Set P} {h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

theorem one_sub_mul_conj_ne_zero {μ : ℂ} (hμ : ‖μ‖ < 1) : 1 - μ * conj μ ≠ 0 := fun h0 => by
  have h1 : ‖μ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, ← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, mul_comm,
      ← sub_eq_zero.1 h0, Complex.ofReal_one]
  nlinarith [norm_nonneg μ]

/-- A real-linear map with the coefficient `μ` carries this vector to `i` times the image of
`1`. -/
theorem map_eq_I_mul_of_dbarMap {L : ℂ →L[ℝ] ℂ} {μ : ℂ} (hμ : ‖μ‖ < 1)
    (hL : dbarMap L = μ * dzMap L) :
    L (Complex.I * (1 + 2 * μ + μ * conj μ) / (1 - μ * conj μ)) = Complex.I * L 1 := by
  have hne := one_sub_mul_conj_ne_zero hμ
  have hne' : (1 - conj μ * μ) ≠ 0 := by rwa [mul_comm]
  rw [map_eq_dz_add_dbar L, map_eq_dz_add_dbar L 1, hL]
  simp only [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I, Complex.conj_conj,
    map_ofNat]
  field_simp
  ring

/-- Complex structures whose Beltrami coefficients are smooth in the parameter and the point form
a smooth family. -/
theorem IsSurfaceFamily.of_coefficient
    (hdet : ∀ b ∈ B, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p : ℂ →L[ℝ] ℂ).det)
    (hμ : ∀ p₀ : S, ∃ μ : P × ℂ → ℂ, ContDiffOn ℝ ∞ μ (B ×ˢ (chartAt ℂ p₀).target) ∧
      ∀ b ∈ B, ∀ z ∈ (chartAt ℂ p₀).target, ‖μ (b, z)‖ < 1 ∧
        dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z) =
          μ (b, z) * dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z)) :
    IsSurfaceFamily B h where
  det_pos := hdet
  exists_structure p₀ := by
    obtain ⟨μ, hμs, hμ⟩ := hμ p₀
    have hc : ContDiffOn ℝ ∞ (fun x => conj (μ x)) (B ×ˢ (chartAt ℂ p₀).target) :=
      Complex.conjCLE.contDiff.comp_contDiffOn hμs
    refine ⟨fun x => Complex.I * (1 + 2 * μ x + μ x * conj (μ x)) / (1 - μ x * conj (μ x)), ?_,
      fun b hb z hz => map_eq_I_mul_of_dbarMap (hμ b hb z hz).1 (hμ b hb z hz).2⟩
    simp only [div_eq_mul_inv]
    exact (contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_const.mul hμs)).add
      (hμs.mul hc))).mul ((contDiffOn_const.sub (hμs.mul hc)).inv fun x hx =>
        one_sub_mul_conj_ne_zero (hμ x.1 hx.1 x.2 hx.2).1)

end Coefficient

/-- A Riemann surface *marked* by the surface `S`: an orientation preserving diffeomorphism from
`S` onto it, which gives `S` another complex structure. -/
structure MarkedSurface (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  /-- The Riemann surface. -/
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [chartedSpace : ChartedSpace ℂ Carrier]
  [riemannSurface : RiemannSurface Carrier]
  /-- The diffeomorphism. -/
  map : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Carrier
  /-- The diffeomorphism preserves orientation. -/
  isOrientationPreservingOn : IsOrientationPreservingOn map univ

namespace MarkedSurface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

instance (X : MarkedSurface S) : TopologicalSpace X.Carrier := X.topology

instance (X : MarkedSurface S) : ChartedSpace ℂ X.Carrier := X.chartedSpace

instance (X : MarkedSurface S) : RiemannSurface X.Carrier := X.riemannSurface

instance [Nonempty S] (X : MarkedSurface S) : Nonempty X.Carrier :=
  X.map.toEquiv.nonempty_congr.1 inferInstance

variable [RiemannSurface S]

variable (S) in
/-- The surface itself. -/
def refl : MarkedSurface S where
  Carrier := S
  map := Diffeomorph.refl _ _ _
  isOrientationPreservingOn p _ := by
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S → S) p : ℂ →L[ℝ] ℂ).det
    rw [mfderiv_id]
    show 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id]
    exact one_pos

variable (X : MarkedSurface S)

/-- The deformation of the surface into the marked one. -/
abbrev deformation : Deformation S X.Carrier :=
  Deformation.ofDiffeomorph X.map X.isOrientationPreservingOn

open Classical in
/-- The path from the surface at the time `0` to the marked surface at the time `1`. -/
def cone (σ : ℝ) : MarkedSurface S :=
  if σ ≤ 0 then refl S else if 1 ≤ σ then X else
    { Carrier := X.deformation.At σ
      map := (X.deformation.toBase σ).symm
      isOrientationPreservingOn := X.deformation.isOrientationPreservingOn_fromBase σ }

theorem cone_zero : X.cone 0 = refl S :=
  if_pos le_rfl

theorem cone_one : X.cone 1 = X :=
  (if_neg (not_le.2 one_pos)).trans (if_pos le_rfl)

/-- The inverse of a chart has a derivative that is multiplication by a non-zero number. -/
theorem exists_mfderiv_chart_symm (p₀ : S) {z : ℂ} (hz : z ∈ (chartAt ℂ p₀).target) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀).symm z ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀).symm z v) = c * v := by
  set φ := chartAt ℂ p₀
  obtain ⟨hmd, c, hc0, hc⟩ := mfderiv_chartAt_apply (p₀ := p₀) (φ.map_target hz)
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p₀)).contMDiffAt
      (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨hsymm, c⁻¹, inv_ne_zero hc0, fun v => ?_⟩
  have hev : (φ ∘ φ.symm : ℂ → ℂ) =ᶠ[𝓝 z] id := by
    filter_upwards [φ.open_target.mem_nhds hz] with w hw using φ.right_inv hw
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ φ.symm) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z) :=
    mfderiv_comp z hmd hsymm
  rw [hev.mfderiv_eq, mfderiv_id] at h1
  rw [eq_inv_mul_iff_mul_eq₀ hc0]
  exact ((ContinuousLinearMap.ext_iff.1 h1 v).trans (hc _)).symm

/-- At every point the Beltrami coefficient is scaled along the path. -/
theorem dbarMap_mfderiv_cone_map (σ : ℝ) (p : S) :
    dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.cone σ).map p) =
      Real.smoothTransition σ * (dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map p) /
        dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map p)) *
          dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.cone σ).map p) := by
  rcases le_or_gt σ 0 with h0 | h0
  · rw [show X.cone σ = refl S from if_pos h0, Real.smoothTransition.zero_of_nonpos h0,
      Complex.ofReal_zero, zero_mul, zero_mul]
    refine (dz_dbar_of_eq (a := 1) fun v => ?_).2
    show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S → S) p v) = 1 * v + 0 * conj v
    rw [mfderiv_id, one_mul, zero_mul, add_zero]
    rfl
  rcases le_or_gt 1 σ with h1 | h1
  · rw [show X.cone σ = X from (if_neg h0.not_ge).trans (if_pos h1),
      Real.smoothTransition.one_of_one_le h1, Complex.ofReal_one, one_mul]
    exact (div_mul_cancel₀ _ (X.deformation.dzMap_ne_zero p)).symm
  · rw [show X.cone σ = _ from (if_neg h0.not_ge).trans (if_neg h1.not_ge)]
    set D := X.deformation
    set q : D.At σ := (D.toBase σ).symm p
    obtain ⟨L, hd, hb, c, hc0, hc⟩ := D.exists_sliceDeriv_comp_toBase q
    have hinv : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase σ).symm p v) =
        c⁻¹ * L v := fun v => by
      rw [eq_inv_mul_iff_mul_eq₀ hc0]
      refine (hc _).symm.trans (congrArg L ?_)
      exact HeegaardFloer.ModuliTransport.mfderiv_mfderiv_symm (D.toBase σ) p v
    obtain ⟨h2, h3⟩ := dz_dbar_of_comp_left hinv
    refine h3.trans ?_
    rw [hb]
    refine Eq.trans ?_ (congrArg (_ * ·) h2.symm)
    show c⁻¹ * (D.coefficient σ p * dzMap L) = D.coefficient σ p * (c⁻¹ * dzMap L)
    exact mul_left_comm _ _ _

/-- Along the path the Beltrami coefficient in a chart is scaled. -/
theorem dbarMap_mfderiv_cone (σ : ℝ) (p₀ : S) {z : ℂ} (hz : z ∈ (chartAt ℂ p₀).target) :
    dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X.cone σ).map ∘ (chartAt ℂ p₀).symm) z) =
      Real.smoothTransition σ *
        (dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ (chartAt ℂ p₀).symm) z) /
          dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ (chartAt ℂ p₀).symm) z)) *
        dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X.cone σ).map ∘ (chartAt ℂ p₀).symm) z) := by
  obtain ⟨hsymm, c, hc0, hc⟩ := exists_mfderiv_chart_symm p₀ hz
  have hcomp : ∀ Y : MarkedSurface S,
      dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Y.map ∘ (chartAt ℂ p₀).symm) z) =
        dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map ((chartAt ℂ p₀).symm z)) * c ∧
      dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Y.map ∘ (chartAt ℂ p₀).symm) z) =
        dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map ((chartAt ℂ p₀).symm z)) * conj c := fun Y =>
    dz_dbar_of_comp_right fun v => by
      rw [← hc]
      exact ContinuousLinearMap.ext_iff.1
        (mfderiv_comp z ((Y.map.contMDiff _).mdifferentiableAt (by simp)) hsymm) v
  have key : ∀ {a b a' b' A B A' B' w : ℂ}, A = a * c ∧ B = b * conj c →
      A' = a' * c ∧ B' = b' * conj c → a' ≠ 0 → b = w * (b' / a') * a → B = w * (B' / A') * A := by
    rintro a b a' b' _ _ _ _ w ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ha' rfl
    field_simp
  exact key (hcomp (X.cone σ)) (hcomp X) (X.deformation.dzMap_ne_zero _)
    (X.dbarMap_mfderiv_cone_map σ _)

/-- **The contraction of a smooth family of marked surfaces is smooth.** -/
theorem isSurfaceFamily_cone {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : P → MarkedSurface S} {B : Set P} (hX : IsSurfaceFamily B fun b => (X b).map) :
    IsSurfaceFamily (B ×ˢ univ) fun b : P × ℝ => ((X b.1).cone b.2).map := by
  refine .of_coefficient (fun b _ p => ((X b.1).cone b.2).isOrientationPreservingOn p (mem_univ p))
    fun p₀ => ?_
  obtain ⟨μ, hμ, hbel⟩ := hX.exists_coefficient p₀
  refine ⟨fun x => Real.smoothTransition x.1.2 * μ (x.1.1, x.2), ?_, fun b hb z hz => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_snd.comp contDiff_fst))).contDiffOn.mul (hμ.comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun x hx => ⟨hx.1.1, hx.2⟩)
  · obtain ⟨-, h1, h2, h3⟩ := hbel b.1 hb.1 z hz
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt h1
    · rw [dbarMap_mfderiv_cone _ _ _ hz, h3, mul_div_cancel_right₀ _ h2]

end MarkedSurface

end FurtherTheory.FloerNaturality
