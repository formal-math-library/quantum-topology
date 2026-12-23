/-
The knot model with a central label on the half space.
-/
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Gauge.PrincipalTriple
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleExamples
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Ansatz
import Canon.Lemmas.Gauge.SpecialUnitary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The knot with a central label

For a central element `H` the Nahm pole of a triple plus the abelian monopole of the potential
`log (R + y) H`, `R` the distance to the axis, is the model of the label `H`.  In `U(2)` with
`H = i` this label is not its own dual, so it sees the direction of the knot.

## Main results

* `KapustinWitten.CentralKnot.isModelKnotSolution`: the model of a central label.
* `KapustinWitten.CentralKnot.isKnotLabel_centralLabel`: `i` is a label of `U(2)`.
-/

open Set Filter Module
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff Manifold Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.CentralKnot

open KnotModelOne (sqDist sqDist_pos halfFields components_halfFields)
open HalfSpace (chart bundle)
open SU2Knot (diagonalTriple)

variable {n : Type*} {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ}

/-- The distance to the axis. -/
def radius (z : Coord) : ℝ := Real.sqrt (sqDist z)

theorem radius_pos {z : Coord} (hz : 0 < z 3) : 0 < radius z := Real.sqrt_pos.2 (sqDist_pos hz)

/-- The factor `1 / (R (R + y))`. -/
def weight (z : Coord) : ℝ := (radius z * (radius z + z 3))⁻¹

/-- The scalar of the potential along the label. -/
def potentialScalar (z : Coord) : ℝ := Real.log (radius z + z 3)

/-- The differential of the distance to the axis. -/
def radiusDeriv (z : Coord) : Coord →L[ℝ] ℝ :=
  (radius z)⁻¹ • (z 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
    z 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2 +
    z 3 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)

theorem hasFDerivAt_radius {z : Coord} (hz : 0 < z 3) :
    HasFDerivAt radius (radiusDeriv z) z := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 z).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 z).pow 2)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).pow 2)).sqrt
      (sqDist_pos hz).ne'
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hr := (radius_pos hz).ne'
  simp [radiusDeriv, radius, sqDist] at hr ⊢
  field_simp

/-- The partial derivatives of the potential. -/
theorem fderiv_potentialScalar {z : Coord} (hz : 0 < z 3) :
    fderiv ℝ potentialScalar z (Pi.single 1 1) = z 1 * weight z ∧
      fderiv ℝ potentialScalar z (Pi.single 2 1) = z 2 * weight z ∧
      fderiv ℝ potentialScalar z (Pi.single 3 1) = (radius z)⁻¹ := by
  have hR := radius_pos hz
  have h := ((hasFDerivAt_radius hz).add
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z)).log (add_pos hR hz).ne'
  rw [show potentialScalar = fun v => Real.log ((radius + fun v : Coord => v 3) v) from rfl,
    h.fderiv]
  refine ⟨?_, ?_, ?_⟩ <;> simp [radiusDeriv, weight] <;> field_simp
  ring

theorem contDiffOn_radius : ContDiffOn ℝ ∞ radius {z | 0 < z 3} := by
  have hp : ∀ μ : Fin 4, ContDiffOn ℝ ∞ (fun z : Coord => z μ) {z | 0 < z 3} := fun μ =>
    (contDiff_apply ℝ ℝ μ).contDiffOn
  exact ((((hp 1).pow 2).add ((hp 2).pow 2)).add ((hp 3).pow 2)).sqrt fun z hz =>
    (sqDist_pos hz).ne'

theorem contDiffOn_weight : ContDiffOn ℝ ∞ weight {z | 0 < z 3} :=
  (contDiffOn_radius.mul (contDiffOn_radius.add (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn)).inv
    fun _ hz => (mul_pos (radius_pos hz) (add_pos (radius_pos hz) hz)).ne'

theorem contDiffOn_potentialScalar : ContDiffOn ℝ ∞ potentialScalar {z | 0 < z 3} :=
  (contDiffOn_radius.add (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).log
    fun _ hz => (add_pos (radius_pos hz) hz).ne'

/-- The partial derivatives of the factor. -/
theorem fderiv_weight {z : Coord} (hz : 0 < z 3) (μ : Fin 4) :
    fderiv ℝ weight z (Pi.single μ 1) =
      if μ = 0 then 0 else if μ = 3 then -((radius z) ^ 3)⁻¹
        else -(weight z ^ 2) * (z μ / radius z) * (2 * radius z + z 3) := by
  have hR := radius_pos hz
  have hne : radius z * (radius z + z 3) ≠ 0 := (mul_pos hR (add_pos hR hz)).ne'
  have h := ((hasDerivAt_inv hne).comp_hasFDerivAt z ((hasFDerivAt_radius hz).mul
    ((hasFDerivAt_radius hz).add (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z))))
  rw [show weight = (fun x : ℝ => x⁻¹) ∘ (radius * (radius + fun v : Coord => v 3)) from rfl,
    h.fderiv]
  fin_cases μ <;> simp [radiusDeriv] <;> field_simp <;> ring

/-- The squares of the horizontal coordinates. -/
theorem sq_add_sq {z : Coord} (hz : 0 < z 3) :
    z 1 ^ 2 + z 2 ^ 2 = (radius z) ^ 2 - z 3 ^ 2 := by
  rw [radius, Real.sq_sqrt (sqDist_pos hz).le, sqDist]; ring

/-- The connection of the model. -/
def connection (H : Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![0, (z 2 * weight z) • H, -(z 1 * weight z) • H, 0]

/-- The one-form of the model. -/
def higgs (t : Fin 3 → Matrix n n ℂ) (H : Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![(z 3)⁻¹ • t 0 + (radius z)⁻¹ • H, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0]

variable [Fintype n]

theorem contDiffOn_connection : ContDiffOn ℝ ∞ (connection H) {z | 0 < z 3} := by
  refine contDiffOn_pi.2 fun μ => ?_
  fin_cases μ <;> simp [connection]
  exacts [contDiffOn_const,
    (((contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffOn).mul contDiffOn_weight).smul contDiffOn_const,
    ((((contDiff_apply ℝ ℝ (1 : Fin 4)).contDiffOn).mul contDiffOn_weight).smul
      contDiffOn_const).neg,
    contDiffOn_const]

theorem contDiffOn_higgs : ContDiffOn ℝ ∞ (higgs t H) {z | 0 < z 3} := by
  have hi : ContDiffOn ℝ ∞ (fun z : Coord => (z 3)⁻¹) {z | 0 < z 3} :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun _ hz => ne_of_gt hz
  refine contDiffOn_pi.2 fun μ => ?_
  fin_cases μ <;> simp [higgs]
  exacts [(hi.smul contDiffOn_const).add ((contDiffOn_radius.inv fun _ hz =>
      (radius_pos hz).ne').smul contDiffOn_const), hi.smul contDiffOn_const,
    hi.smul contDiffOn_const, contDiffOn_const]

omit [Fintype n] in
/-- Scaling. -/
theorem higgs_smul {c : ℝ} (hc : 0 < c) (z : Coord) : higgs t H (c • z) = c⁻¹ • higgs t H z := by
  have e : radius (c • z) = c * radius z := by
    rw [radius, radius, show sqDist (c • z) = c ^ 2 * sqDist z by simp [sqDist]; ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  funext μ
  fin_cases μ <;> simp [higgs, e, smul_add, smul_smul, mul_comm]

/-- Away from the plane `x¹ = x² = 0` the model differs boundedly from the pole. -/
theorem norm_sub_pole_le {δ : ℝ} (hδ : 0 < δ) {z : Coord} (hz : 0 < z 3)
    (h : δ < z 1 ^ 2 + z 2 ^ 2) (μ : Fin 4) :
    ‖connection H z μ‖ ≤ ‖H‖ / Real.sqrt δ ∧
      ‖higgs t H z μ - (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) μ‖ ≤
        ‖H‖ / Real.sqrt δ := by
  have hR := radius_pos hz
  have hsR : Real.sqrt δ ≤ radius z := Real.sqrt_le_sqrt (by unfold sqDist; nlinarith)
  have hb : ∀ c : ℝ, |c| ≤ (radius z)⁻¹ → ‖c • H‖ ≤ ‖H‖ / Real.sqrt δ := fun c hc => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (hc.trans ((inv_le_inv₀ hR (Real.sqrt_pos.2 hδ)).2 hsR)) (norm_nonneg _)
  have h0 : 0 ≤ ‖H‖ / Real.sqrt δ := by positivity
  have hw : ∀ a : Fin 4, a = 1 ∨ a = 2 → |z a * weight z| ≤ (radius z)⁻¹ := fun a ha => by
    have h' : |z a| ≤ radius z + z 3 := le_trans
      (Real.abs_le_sqrt (by rcases ha with rfl | rfl <;> unfold sqDist <;> nlinarith))
      (le_add_of_nonneg_right hz.le)
    have hRy := add_pos hR hz
    rw [weight, abs_mul, abs_inv, abs_of_pos (mul_pos hR hRy), ← div_eq_mul_inv,
      div_le_iff₀ (mul_pos hR hRy), inv_mul_cancel_left₀ hR.ne']
    exact h'
  have hir := hb _ (abs_of_pos (inv_pos.2 hR)).le
  fin_cases μ <;> simp [connection, higgs, Fin.snoc, Fin.castLT, h0]
  exacts [hir, hb _ (hw 2 (Or.inr rfl)), hb _ (hw 1 (Or.inl rfl))]

variable [DecidableEq n]

/-- The jet of the connection. -/
theorem jet_connection {z : Coord} (hz : 0 < z 3) :
    jet (connection H) z =
      (connection H z, fun μ =>
        ![0, (z 2 * fderiv ℝ weight z (Pi.single μ 1) + if μ = 2 then weight z else 0) • H,
          -((z 1 * fderiv ℝ weight z (Pi.single μ 1) + if μ = 1 then weight z else 0) • H),
          0]) := by
  have hdw : DifferentiableAt ℝ weight z :=
    (contDiffOn_weight.differentiableOn (by simp)).differentiableAt
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz)
  have ha : ∀ (a μ : Fin 4), fderiv ℝ (fun v : Coord => (v a * weight v) • H) z (Pi.single μ 1) =
      (z a * fderiv ℝ weight z (Pi.single μ 1) + if μ = a then weight z else 0) • H :=
    fun a μ => by
      refine (DFunLike.congr_fun (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) a z).mul
        hdw.hasFDerivAt).smul_const H).fderiv (Pi.single μ 1)).trans ?_
      rcases eq_or_ne μ a with rfl | hμ <;> simp [*, mul_comm, Pi.single_eq_of_ne, Ne.symm]
  refine Prod.ext rfl (funext fun μ => funext fun ν => ?_)
  change fderiv ℝ (fun v => connection H v ν) z (Pi.single μ 1) = _
  fin_cases ν <;> simp [connection]
  · simpa using ha 2 μ
  · rw [show fderiv ℝ (fun v : Coord => -((v 1 * weight v) • H)) z =
      -fderiv ℝ (fun v : Coord => (v 1 * weight v) • H) z from fderiv_fun_neg]
    simpa using ha 1 μ

/-- The jet of the one-form. -/
theorem jet_higgs {z : Coord} (hz : 0 < z 3) :
    jet (higgs t H) z =
      (higgs t H z, fun μ =>
        ![(if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t 0 +
            (if μ = 0 then 0 else -(z μ / radius z ^ 3)) • H,
          (if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t 1,
          (if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t 2, 0]) := by
  have hR := radius_pos hz
  have hi : HasFDerivAt (fun v : Coord => (v 3)⁻¹)
      ((-(z 3 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
    (hasDerivAt_inv hz.ne').comp_hasFDerivAt z (hasFDerivAt_apply 3 z)
  have hr : HasFDerivAt (fun v : Coord => (radius v)⁻¹)
      ((-(radius z ^ 2)⁻¹) • radiusDeriv z) z :=
    (hasDerivAt_inv hR.ne').comp_hasFDerivAt z (hasFDerivAt_radius hz)
  have ha : ∀ (a : Fin 3) (μ : Fin 4), fderiv ℝ (fun v : Coord => (v 3)⁻¹ • t a) z
      (Pi.single μ 1) = (if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t a := fun a μ => by
    refine (DFunLike.congr_fun (hi.smul_const (t a)).fderiv (Pi.single μ 1)).trans ?_
    fin_cases μ <;> simp
  refine Prod.ext rfl (funext fun μ => funext fun ν => ?_)
  change fderiv ℝ (fun v => higgs t H v ν) z (Pi.single μ 1) = _
  fin_cases ν <;> simp [higgs]
  · rw [show fderiv ℝ (fun v : Coord => (v 3)⁻¹ • t 0 + (radius v)⁻¹ • H) z (Pi.single μ 1) =
        ((-(z 3 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
          (Pi.single μ 1) • t 0 + ((-(radius z ^ 2)⁻¹) • radiusDeriv z) (Pi.single μ 1) • H from
      DFunLike.congr_fun ((hi.smul_const (t 0)).fun_add (hr.smul_const H)).fderiv (Pi.single μ 1)]
    fin_cases μ <;> simp [radiusDeriv] <;> match_scalars <;> field_simp
  · simpa using ha 1 μ
  · simpa using ha 2 μ

/-- The Nahm pole plus the abelian monopole solves the equations. -/
theorem equations (hH : ∀ a, H * t a = t a * H) (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1) {z : Coord}
    (hz : 0 < z 3) :
    jetEquations 1 0 (jet (connection H) z) (jet (higgs t H) z) = 0 := by
  have hR := radius_pos hz
  have hw := fderiv_weight hz
  have hrr := sq_add_sq hz
  have k : 2 * weight z - weight z ^ 2 / radius z * (2 * radius z + z 3) * (z 1 ^ 2 + z 2 ^ 2) -
      z 3 / radius z ^ 3 = 0 := by
    have := (add_pos hR hz).ne'
    rw [hrr, weight]
    field_simp
    ring
  set q : Fin 4 → Matrix n n ℂ := ![0, (z 1 * weight z) • H, (z 2 * weight z) • H,
    (z 3)⁻¹ • t 0 + (radius z)⁻¹ • H]
  set qq : Fin 4 → Fin 4 → Matrix n n ℂ := fun μ =>
    ![0, (z 1 * fderiv ℝ weight z (Pi.single μ 1) + if μ = 1 then weight z else 0) • H,
      (z 2 * fderiv ℝ weight z (Pi.single μ 1) + if μ = 2 then weight z else 0) • H,
      (if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t 0 +
        (if μ = 0 then 0 else -(z μ / radius z ^ 3)) • H]
  have key := (jetEquations_knotAnsatz (q := q) (qq := qq) (a := (z 3)⁻¹ • t 1)
    (b := (z 3)⁻¹ • t 2) (da := fun μ => (if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t 1)
    (db := fun μ => (if μ = 3 then -(z 3 ^ 2)⁻¹ else 0) • t 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 ?_
  · rw [jet_connection hz, jet_higgs hz]
    convert key using 3 <;> first
      | rfl
      | (funext μ; fin_cases μ <;> simp [connection, q])
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [q, mul_add, add_mul, hH 0, smul_smul] <;> module
  · intro μ; fin_cases μ <;> simp [qq, hw]
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [qq, hw] <;> match_scalars <;> field_simp
  · simp
  · simp
  · simp [q, add_mul, mul_add, hH 2, smul_smul, ← h2]
    module
  · simp [q, add_mul, mul_add, hH 1, smul_smul, ← h0]
    module
  · simp [q, hH 1, hH 2, smul_smul, mul_comm]
  · simp [q, hH 1, hH 2, smul_smul, mul_comm]
  · simp [qq, hw, smul_smul]
    rw [← h1]
    linear_combination (norm := module) k • H

/-- **The model solution of a central label.** -/
theorem isModelKnotSolution {G : Submonoid (Matrix n n ℂ)} {a : ℝ}
    (hp : Gauge.IsPrincipalTriple G t)
    (hL : IsKnotLabel G t ((a * Complex.I : ℂ) • (1 : Matrix n n ℂ))) :
    IsModelKnotSolution G t ((a * Complex.I : ℂ) • 1)
      (connection ((a * Complex.I : ℂ) • 1))
      (higgs t ((a * Complex.I : ℂ) • 1)) := by
  obtain ⟨h0, h1, h2⟩ := hp.2.1
  have ht : ∀ b, t b ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
    fun b => Submodule.subset_span (hp.1 b)
  have hH' := hL.1
  set H : Matrix n n ℂ := (a * Complex.I : ℂ) • 1 with hH
  have hc : ∀ X : Matrix n n ℂ, H * X = X * H := fun X => by simp [hH]
  refine ⟨⟨hp, hL⟩, contDiffOn_connection, contDiffOn_higgs, fun z hz => ⟨fun μ => ?_,
      equations (fun b => hc _) h0 h1 h2 hz⟩,
    fun z => Real.log (z 3) • t 0 + potentialScalar z • H, ?_, fun z hz => ?_, fun z h3 hr => ?_,
    fun z hz => ?_⟩
  · fin_cases μ <;> simp [connection, higgs] <;>
      first
        | exact Submodule.smul_mem _ _ hH'
        | exact Submodule.smul_mem _ _ (ht _)
        | exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ht _)) (Submodule.smul_mem _ _ hH')
        | refine ⟨?_, ?_⟩ <;> first
          | exact Submodule.smul_mem _ _ hH'
          | exact Submodule.smul_mem _ _ (ht _)
  · exact (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.log fun _ hz => ne_of_gt hz).smul
      contDiffOn_const).add (contDiffOn_potentialScalar.smul contDiffOn_const)
  · refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (ht 0)) (Submodule.smul_mem _ _ hH'),
      by simp [add_mul, mul_add, hc], fun w hw hr => ?_, fun c hc0 => ?_⟩
    · simp [potentialScalar, radius, sqDist, hw, hr]
    · have e : radius (c • z) = c * radius z := by
        rw [radius, radius, show sqDist (c • z) = c ^ 2 * sqDist z by simp [sqDist]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0.le]
      simp only [potentialScalar, e, Pi.smul_apply, smul_eq_mul, ← mul_add]
      rw [Real.log_mul hc0.ne' hz.ne', Real.log_mul hc0.ne' (add_pos (radius_pos hz) hz).ne']
      module
  · have hr' : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) hr.symm
    set g : Coord → ℝ := fun w =>
      potentialScalar w - Real.log (Real.sqrt (w 1 ^ 2 + w 2 ^ 2)) with hg
    have hgz : g z = 0 := by simp [hg, potentialScalar, radius, sqDist, h3]
    have hgc : ContinuousAt g z := by
      refine ContinuousAt.sub (ContinuousAt.log ?_ ?_) (ContinuousAt.log (by fun_prop)
        (Real.sqrt_pos.2 hr').ne')
      · unfold radius sqDist; fun_prop
      · have : 0 < radius z := Real.sqrt_pos.2 (by unfold sqDist; nlinarith)
        rw [h3]; positivity
    have := (hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := {w : Coord | 0 < w 3}))).smul_const H
    rw [hgz, zero_smul] at this
    refine this.congr fun w => ?_
    simp only [hg]
    module
  · obtain ⟨d1, d2, d3⟩ := fderiv_potentialScalar hz
    have hd : HasFDerivAt (fun v : Coord => Real.log (v 3) • t 0 + potentialScalar v • H)
        (((z 3)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight (t 0) +
          (fderiv ℝ potentialScalar z).smulRight H) z :=
      (((hasFDerivAt_apply 3 z).log hz.ne').smul_const (t 0)).add
        (((contDiffOn_potentialScalar.differentiableOn (by simp)).differentiableAt
          ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz)).hasFDerivAt.smul_const H)
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_⟩, fun _ => ?_⟩
    · rw [hd.fderiv]; simp [connection, d2]
    · rw [hd.fderiv]; simp [connection, d1]
    · rw [hd.fderiv]; simp [higgs, d3]
    · set X := t 1 - Complex.I • t 2 with hX
      have hV : ∀ c : ℂ, NormedSpace.exp (c • H) * X * NormedSpace.exp (-(c • H)) = X := fun c => by
        rw [exp_mul_mul_exp_neg (c := 0) (by simp [hc]), Complex.exp_zero, one_smul]
      have hU := exp_mul_mul_exp_neg
        (A := Complex.I • (Real.log (z 3) • t 0 + potentialScalar z • H))
        (e := X) (c := ((-Real.log (z 3) : ℝ) : ℂ)) (by
          simp only [smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc]
          rw [add_sub_add_right_eq_sub, ← smul_sub, ← smul_sub,
            KnotModelOne.commutator_degree_one h0 h2, ← Complex.coe_smul, smul_smul, smul_smul]
          congr 1
          push_cast
          linear_combination (Real.log (z 3) : ℂ) * Complex.I_mul_I)
      rw [mul_assoc, mul_assoc, ← mul_assoc X, ← mul_assoc (NormedSpace.exp ((-Complex.I *
        Complex.log ⟨z 1, z 2⟩) • H)), ← mul_assoc (NormedSpace.exp ((-Complex.I *
        Complex.log ⟨z 1, z 2⟩) • H)), show (Complex.I * Complex.log ⟨z 1, z 2⟩) • H =
          -((-Complex.I * Complex.log ⟨z 1, z 2⟩) • H) by module, hV, ← mul_assoc, hU,
        show Complex.exp ((-Real.log (z 3) : ℝ) : ℂ) = (((z 3)⁻¹ : ℝ) : ℂ) by
          rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hz], Complex.coe_smul]
      simp [higgs, hX, smul_sub, smul_comm (z 3)⁻¹ Complex.I]

/-! ### The label `i` of `U(2)` -/

/-- The label `i` of `U(2)`; its dual is `-i`. -/
abbrev centralLabel : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1

/-- The triple is principal in `U(2)`. -/
theorem isPrincipalTriple_unitary :
    Gauge.IsPrincipalTriple (Matrix.unitaryGroup (Fin 2) ℂ) diagonalTriple := by
  have hmem : ∀ a, diagonalTriple a ∈ Gauge.lieAlgebra (Matrix.unitaryGroup (Fin 2) ℂ) := fun a =>
    (Gauge.mem_lieAlgebra_unitaryGroup_iff _).2
      ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1
        (KnotModelOne.span_lieAlgebra_specialUnitaryGroup_subset (SU2Knot.diagonalTriple_mem a))).1
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Submodule.span ℂ (Gauge.lieAlgebra (Matrix.unitaryGroup (Fin 2) ℂ)) := by
    have h : centralLabel ∈ Gauge.lieAlgebra (Matrix.unitaryGroup (Fin 2) ℂ) :=
      (Gauge.mem_lieAlgebra_unitaryGroup_iff _).2
        (by simp [centralLabel, Matrix.conjTranspose_smul])
    simpa [centralLabel, smul_smul] using
      Submodule.smul_mem _ (-Complex.I) (Submodule.subset_span h)
  refine ⟨hmem, SU2Knot.diagonalTriple_rel, fun x hx => ?_⟩
  refine le_trans (le_trans (Submodule.finrank_mono (t := Submodule.span ℂ
    (Set.range ![(1 : Matrix (Fin 2) (Fin 2) ℂ), !![1, 1; -1, -1]])) fun X hX => ?_)
    (finrank_range_le_card _)) ?_
  · obtain ⟨-, hc⟩ := hX
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hc
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    simp [diagonalTriple, SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![(X 0 0 + X 1 1) / 2, (X 0 0 - X 1 1) / 2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;>
      grind [Complex.I_sq, Complex.I_ne_zero]
  · obtain ⟨y, hy, hind⟩ : ∃ y, y ∈ Gauge.complexCentralizer
        (Matrix.unitaryGroup (Fin 2) ℂ) x ∧
        LinearIndependent ℂ ![(1 : Matrix (Fin 2) (Fin 2) ℂ), y] := by
      by_cases hs : ∃ c : ℂ, c • (1 : Matrix (Fin 2) (Fin 2) ℂ) = x
      · obtain ⟨c, rfl⟩ := hs
        refine ⟨diagonalTriple 1, ⟨Submodule.subset_span (hmem 1), by simp⟩,
          (LinearIndependent.pair_iff' one_ne_zero).2 fun a ha => ?_⟩
        simpa [diagonalTriple, SU2Rep.su2Mat] using congrFun (congrFun ha 0) 1
      · exact ⟨x, ⟨hx, by simp⟩, (LinearIndependent.pair_iff' one_ne_zero).2 fun a ha => hs ⟨a, ha⟩⟩
    refine (finrank_span_eq_card hind).ge.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨h1, by simp⟩
    · exact hy

/-- The central element is a label. -/
theorem isKnotLabel_centralLabel :
    IsKnotLabel (Matrix.unitaryGroup (Fin 2) ℂ) diagonalTriple centralLabel := by
  refine ⟨Submodule.subset_span ((Gauge.mem_lieAlgebra_unitaryGroup_iff _).2
      (by simp [centralLabel, Matrix.conjTranspose_smul])), by simp [centralLabel],
    ?_, fun X _ hX0 _ m hm => ?_⟩
  · have e : (2 * Real.pi) • centralLabel = Matrix.diagonal fun _ => 2 * Real.pi * Complex.I := by
      rw [centralLabel, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext i; simp [Complex.real_smul]
    rw [e, Matrix.exp_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
  · have : ((m : ℂ) * Complex.I) • X = 0 := by simpa [centralLabel] using hm.symm
    simp [hX0] at this
    exact this.ge

/-- The fields of that model for `U(2)`. -/
def centralFields : Fields (bundle (Matrix.unitaryGroup (Fin 2) ℂ)) :=
  halfFields (connection centralLabel) (higgs diagonalTriple centralLabel)
    contDiffOn_connection contDiffOn_higgs
    (fun X hX => by
      refine (Gauge.mem_lieAlgebra_unitaryGroup_iff X).2 ?_
      induction hX using Submodule.span_induction with
      | mem Y hY => exact (Gauge.mem_lieAlgebra_unitaryGroup_iff Y).1 hY
      | zero => simp
      | add Y Z _ _ hY hZ => simp [Matrix.conjTranspose_add, hY, hZ, add_comm]
      | smul r Y _ hY => simp [Matrix.conjTranspose_smul, hY])
    (fun z μ => by
      fin_cases μ <;> simp [connection] <;>
        exact Submodule.smul_mem _ _ isKnotLabel_centralLabel.1)
    fun z μ => by
      have ht := fun a => Submodule.subset_span (R := ℝ) (isPrincipalTriple_unitary.1 a)
      fin_cases μ <;> simp [higgs] <;>
        first
          | exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ht 0))
              (Submodule.smul_mem _ _ isKnotLabel_centralLabel.1)
          | exact Submodule.smul_mem _ _ (ht _)

theorem components_centralFields {z : Coord} (hz : 0 < z 3)
    (i : (bundle (Matrix.unitaryGroup (Fin 2) ℂ)).ι) :
    centralFields.connectionIn chart i z = connection centralLabel z ∧
      centralFields.higgsIn chart i z = higgs diagonalTriple centralLabel z :=
  components_halfFields hz i

end KapustinWitten.CentralKnot

end
