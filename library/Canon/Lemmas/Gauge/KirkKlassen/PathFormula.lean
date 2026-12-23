/-
A function of normalised representations with differential `-2 b da`, along a path of
representations.
-/
import Canon.Lemmas.Gauge.KirkKlassen.Diagonalisers
import Canon.Lemmas.Gauge.KirkKlassen.PathConstant
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The integral formula along a path of representations

A normalised representation of a group with two marked elements `μ`, `ν` is a representation `σ`
in `SU(2)`, an element `g` and two numbers `x`, `y` such that `g` conjugates `σ μ` and `σ ν` to
the diagonal matrices with upper entries `e^{2πix}` and `e^{2πiy}`.  Let `Φ` be a function of
these in `ℝ / ℤ` that is locally the class of a smooth function of `(x, y)` and the conjugated
values of finitely many elements, with differential `-2 y dx`.  Along a continuous path of
representations with piecewise `C¹` angles the endpoints' values then differ by `-2 ∫ β α'`.

## Main results

* `Gauge.sub_eq_neg_two_integral_of_path`.
-/

open Set Topology
open Matrix (specialUnitaryGroup diagonal)
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- The upper and lower diagonal entries of an element with a continuous angle are continuous. -/
private theorem continuousOn_entries {a b : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Icc a b)) :
    ContinuousOn (fun t => Complex.exp (2 * Real.pi * Complex.I * α t)) (Icc a b) ∧
      ContinuousOn (fun t => Complex.exp (-(2 * Real.pi * Complex.I * α t))) (Icc a b) := by
  have h : ContinuousOn (fun t => 2 * (Real.pi : ℂ) * Complex.I * α t) (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hα)
  exact ⟨Complex.continuous_exp.comp_continuousOn h, Complex.continuous_exp.comp_continuousOn h.neg⟩

/-- **The integral formula along a path of representations.** -/
theorem sub_eq_neg_two_integral_of_path {G : Type*} [Group G] {N : ℕ} (c : Fin N → G) (μ ν : G)
    {Φ : (G →* specialUnitaryGroup (Fin 2) ℂ) → specialUnitaryGroup (Fin 2) ℂ → ℝ → ℝ →
      AddCircle (1 : ℝ)}
    (hΦ : ∀ (σ : G →* specialUnitaryGroup (Fin 2) ℂ) (g : specialUnitaryGroup (Fin 2) ℂ) (x y : ℝ),
      ((g * σ μ * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * x),
            Complex.exp (-(2 * Real.pi * Complex.I * x))] ∧
        ((g * σ ν * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * y),
            Complex.exp (-(2 * Real.pi * Complex.I * y))] →
      ∃ (U : Set (ℝ × ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ)))
        (F : ℝ × ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ) → ℝ),
        IsOpen U ∧ (x, y, fun i =>
          ((g * σ (c i) * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ)) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        ∀ (σ' : G →* specialUnitaryGroup (Fin 2) ℂ) (g' : specialUnitaryGroup (Fin 2) ℂ)
          (x' y' : ℝ),
          ((g' * σ' μ * g'⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
              diagonal ![Complex.exp (2 * Real.pi * Complex.I * x'),
                Complex.exp (-(2 * Real.pi * Complex.I * x'))] ∧
            ((g' * σ' ν * g'⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
              diagonal ![Complex.exp (2 * Real.pi * Complex.I * y'),
                Complex.exp (-(2 * Real.pi * Complex.I * y'))] →
          (x', y', fun i => ((g' * σ' (c i) * g'⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ)) ∈ U →
          Φ σ' g' x' y' = F (x', y', fun i => ((g' * σ' (c i) * g'⁻¹ :
            specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) ∧
          fderiv ℝ F (x', y', fun i => ((g' * σ' (c i) * g'⁻¹ :
            specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =
              (-2 * y') • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ)))
    {a b : ℝ} (hab : a ≤ b) (ρ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ) {α β : ℝ → ℝ}
    (hρ : ∀ γ, ContinuousOn (fun t => ρ t γ) (Icc a b))
    (hα : IsPiecewiseContDiffOn α a b) (hβ : IsPiecewiseContDiffOn β a b)
    (hex : ∀ t ∈ Icc a b, ∃ g : specialUnitaryGroup (Fin 2) ℂ,
      ((g * ρ t μ * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g * ρ t ν * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))]) :
    ∃ ga gb : specialUnitaryGroup (Fin 2) ℂ,
      (((ga * ρ a μ * ga⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * α a),
            Complex.exp (-(2 * Real.pi * Complex.I * α a))] ∧
        ((ga * ρ a ν * ga⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * β a),
            Complex.exp (-(2 * Real.pi * Complex.I * β a))]) ∧
      (((gb * ρ b μ * gb⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * α b),
            Complex.exp (-(2 * Real.pi * Complex.I * α b))] ∧
        ((gb * ρ b ν * gb⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![Complex.exp (2 * Real.pi * Complex.I * β b),
            Complex.exp (-(2 * Real.pi * Complex.I * β b))]) ∧
      Φ (ρ b) gb (α b) (β b) - Φ (ρ a) ga (α a) (β a) =
        ((-2 * ∫ t in a..b, β t * deriv α t : ℝ) : AddCircle (1 : ℝ)) := by
  have hαc := hα.continuousOn
  have hβc := hβ.continuousOn
  let u : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * α t)
  let u' : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I * α t))
  let v : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * β t)
  let v' : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I * β t))
  have hu : ContinuousOn u (Icc a b) ∧ ContinuousOn u' (Icc a b) := continuousOn_entries hαc
  have hv : ContinuousOn v (Icc a b) ∧ ContinuousOn v' (Icc a b) := continuousOn_entries hβc
  have hconn := isConnected_diagonalisers (A := fun t => ρ t μ) (B := fun t => ρ t ν)
    (u := u) (u' := u') (v := v) (v' := v') hab (hρ μ) (hρ ν) hu.1 hu.2 hv.1 hv.2 hex
  have hcomp := isCompact_diagonalisers (A := fun t => ρ t μ) (B := fun t => ρ t ν)
    (u := u) (u' := u') (v := v) (v' := v') (hρ μ) (hρ ν) hu.1 hu.2 hv.1 hv.2
  set D := {p : ℝ × specialUnitaryGroup (Fin 2) ℂ | p.1 ∈ Icc a b ∧
    ((p.2 * ρ p.1 μ * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![u p.1, u' p.1] ∧
      ((p.2 * ρ p.1 ν * p.2⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![v p.1, v' p.1]}
  have := isCompact_iff_compactSpace.1 hcomp
  have : PreconnectedSpace D := Subtype.preconnectedSpace hconn.isPreconnected
  let τ : D → ℝ := fun p => p.1.1
  have hτ : Continuous τ := continuous_fst.comp continuous_subtype_val
  have hτI : ∀ p : D, τ p ∈ Icc a b := fun p => p.2.1
  have hg : Continuous fun p : D => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hinv : Continuous fun g : specialUnitaryGroup (Fin 2) ℂ => g⁻¹ :=
    continuous_induced_rng.2 (continuous_subtype_val.star.congr fun g => rfl)
  let x : D → ℝ × ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ) := fun p =>
    (α (τ p), β (τ p), fun i => ((p.1.2 * ρ (τ p) (c i) * p.1.2⁻¹ :
      specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
  have hx : Continuous x := (hαc.comp_continuous hτ hτI).prodMk
    ((hβc.comp_continuous hτ hτI).prodMk (continuous_pi fun i => continuous_subtype_val.comp
      ((hg.mul ((hρ (c i)).comp_continuous hτ hτI)).mul (hinv.comp hg))))
  obtain ⟨ga, hga⟩ := hex a (left_mem_Icc.2 hab)
  obtain ⟨gb, hgb⟩ := hex b (right_mem_Icc.2 hab)
  refine ⟨ga, gb, hga, hgb, ?_⟩
  let V := ℝ × ℝ × (Fin N → Matrix (Fin 2) (Fin 2) ℂ)
  let ca : V →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let cb : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have ha : ∀ p, ca (x p) = α (τ p) := fun _ => rfl
  have hb : ∀ p, cb (x p) = β (τ p) := fun _ => rfl
  let Ψ : D → AddCircle (1 : ℝ) := fun p => Φ (ρ (τ p)) p.1.2 (α (τ p)) (β (τ p))
  have hloc : ∀ p₀ : D, ∃ (U : Set V) (F : V → ℝ), IsOpen U ∧ x p₀ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ p, x p ∈ U → Ψ p = F (x p) ∧ fderiv ℝ F (x p) = (-2 * cb (x p)) • ca := fun p₀ => by
    obtain ⟨U, F, hU, hmem, hF, hUF⟩ := hΦ _ _ _ _ p₀.2.2
    exact ⟨U, F, hU, hmem, hF, fun p hp => hUF _ _ _ _ p.2.2 hp⟩
  have h := sub_eq_neg_two_integral_of_locally_primitive (E := V) (Φ := Ψ) hab hα hβ hτ hτI hx
    ca cb ha hb hloc ⟨(a, ga), left_mem_Icc.2 hab, hga⟩ ⟨(b, gb), right_mem_Icc.2 hab, hgb⟩
  simpa [Ψ, τ] using h

end Gauge
