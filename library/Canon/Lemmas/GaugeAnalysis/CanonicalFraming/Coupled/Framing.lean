/-
The empty border is carried to a complex framing along the deformations of two model ends.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Coupled.Equation
import Canon.Lemmas.FloerApplications.Taubes.Independence.Notions
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.NegativeHyperbolic

/-!
# Framings of the model ends `π z + κ exp (2π i m t) z̄`

Along the deformation that shrinks `κ` to zero every switched operator is bijective, so the empty
border frames it and is carried with the sign one to the complex framing of the scalar `π`.  For
`m = 1` this is the model of a negative hyperbolic end, which so has a canonical framing; for
`m = 0` it is an elliptic end that is not complex linear.

## Main results

* `GaugeAnalysis.Coupled.isCarriedToComplex_twisted`.
* `GaugeAnalysis.Coupled.isCanonicalFraming_negativeHyperbolic`.
* `GaugeAnalysis.Coupled.isCarriedToComplex_stretched`.
-/

open Set SingularInstanton
open scoped Topology

noncomputable section

open FarFloer.Taubes

namespace GaugeAnalysis.Coupled

variable {m : ℤ} {κ : ℝ}

/-- The empty border frames the switched operators. -/
theorem isFraming_emptyBorder_switched (hm : |m| ≤ 1) (hκ : κ ∈ Icc (-1 : ℝ) 1) :
    emptyBorder.IsFraming (cylinderOperator (switched m κ)) cylinderFields cylinderFields
      cylinderForms := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun u _ v _ => funext fun i => i.elim0,
    fun r u _ => funext fun i => i.elim0, fun f hf y => ?_⟩
  obtain ⟨u, hu, -⟩ := exists_solutionFamily hm hf
  obtain ⟨hmem, hop, huniq⟩ := hu κ hκ
  refine ⟨(u κ, Fin.elim0), ⟨hmem, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun x hx =>
    Prod.ext ?_ (funext fun i => i.elim0)⟩
  · simp only [Border.extend, hop]
    exact add_eq_left.2 (Finset.sum_eq_zero fun j _ => j.elim0)
  · refine huniq x.1 hx.1 ?_
    have h := congrArg Prod.fst hx.2
    simp only [Border.extend] at h
    rwa [Finset.sum_eq_zero fun j _ => j.elim0, add_zero] at h

/-- Along the switched operators the empty border is carried to itself with the sign one. -/
theorem transportSign_switched (hm : |m| ≤ 1) (hκ : κ ∈ Icc (-1 : ℝ) 1) :
    TransportSign (fun r => cylinderOperator (switched m ((1 - r) * κ))) cylinderFields
      cylinderFields cylinderForms emptyBorder emptyBorder 1 := by
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * κ ∈ Icc (-1 : ℝ) 1 := fun r hr => abs_le.1 (by
    rw [abs_mul, abs_of_nonneg (by linarith [hr.2] : 0 ≤ 1 - r)]
    exact (mul_le_of_le_one_left (abs_nonneg κ) (by linarith [hr.1])).trans (abs_le.2 hκ))
  have hzero : ∀ c : ℝ, cylinderOperator (switched m c) 0 = 0 := fun c => by
    funext s t
    simp [cylinderOperator, deriv_const]
  refine ⟨fun t _ => isLinearOn_cylinderOperator _, 0, ![0, 1], fun _ => emptyBorder, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun i t ht => ?_, fun i f hf y => ?_, ?_⟩
  · fin_cases i
    exact isFraming_emptyBorder_switched hm (hmem t ht)
  · fin_cases i
    obtain ⟨u, hu, hcont⟩ := exists_solutionFamily hm hf
    have hsolve : ∀ r ∈ Icc (0 : ℝ) 1,
        (Border.solve (cylinderOperator (switched m ((1 - r) * κ))) cylinderFields emptyBorder.ψ
          emptyBorder.Q emptyBorder.M (f, y)).1 = u ((1 - r) * κ) := fun r hr => by
      obtain ⟨x, hx, -⟩ := (isFraming_emptyBorder_switched hm (hmem r hr)).2.2.2.2 f hf y
      obtain ⟨h1, h2⟩ := Classical.epsilon_spec
        (p := fun x : CylinderField × (Fin emptyBorder.m → ℝ) => x.1 ∈ cylinderFields ∧
          Border.extend (cylinderOperator (switched m ((1 - r) * κ))) emptyBorder.ψ emptyBorder.Q
            emptyBorder.M x = (f, y)) ⟨x, hx⟩
      refine (hu _ (hmem r hr)).2.2 _ h1 ?_
      have h := congrArg Prod.fst h2
      simp only [Border.extend] at h
      rwa [Finset.sum_eq_zero fun j _ => j.elim0, add_zero] at h
    refine ⟨continuousOn_pi.2 fun j => j.elim0, fun q hq => ?_⟩
    obtain ⟨s, t, w, rfl⟩ := hq
    have h : ContinuousOn (fun r => w (u ((1 - r) * κ) s t)) (Icc (0 : ℝ) 1) :=
      w.continuous.comp_continuousOn ((hcont s t).comp (by fun_prop) hmem)
    exact h.congr fun r hr => congrArg (fun g : CylinderField => w (g s t)) (hsolve r hr)
  · have hs : ∀ c ∈ Icc (-1 : ℝ) 1, relSign (cylinderOperator (switched m c))
        cylinderFields cylinderFields cylinderForms emptyBorder emptyBorder = 1 := fun c hc =>
      relSign_self (isFraming_emptyBorder_switched hm hc) cylinderSubmodule.zero_mem
        cylinderSubmodule.zero_mem (hzero _)
    simp [hs κ hκ, hs 0 ⟨by norm_num, zero_le_one⟩]

/-- **The carried border**: shrinking `κ` to zero carries the empty border to a complex
framing. -/
theorem isCarriedToComplex_twisted (hm : |m| ≤ 1) (hκ : κ ∈ Icc (-1 : ℝ) 1) :
    IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential (twisted m ((1 - r) * κ))
        fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ))
      (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
      cylinderFields cylinderForms emptyBorder := by
  refine ⟨emptyBorder, ?_, transportSign_switched hm hκ⟩
  simp only [sub_self, zero_mul, twisted_zero]
  have e : switchedPotential (fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      (fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ) =
      fun _ _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
    funext s t
    simp only [switchedPotential]
    module
  rw [e]
  exact isComplexFraming_emptyBorder Real.pi

/-- **The negative hyperbolic model**: the empty border is a canonical framing. -/
theorem isCanonicalFraming_negativeHyperbolic {a : ℝ} (ha : |a| ≤ 1) :
    IsCanonicalFraming (GaugeAnalysis.negativeHyperbolicPotential a) emptyBorder := by
  refine GaugeAnalysis.isCanonicalFraming_negativeHyperbolic a ?_
  have e : GaugeAnalysis.negativeHyperbolicPotential = twisted 1 := by
    funext b t
    simp [GaugeAnalysis.negativeHyperbolicPotential, twisted, character]
  rw [e]
  exact isCarriedToComplex_twisted (by norm_num) (abs_le.1 ha)

/-- **The elliptic model** `π z + a z̄`: shrinking `a` carries the empty border to a complex
framing. -/
theorem isCarriedToComplex_stretched {a : ℝ} (ha : |a| ≤ 1) :
    IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential
        (fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ +
          ((1 - r) * a) • Complex.conjCLE.toContinuousLinearMap)
        fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ))
      (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
      cylinderFields cylinderForms emptyBorder := by
  have e : ∀ b : ℝ, (fun _ : ℝ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ +
      b • Complex.conjCLE.toContinuousLinearMap) = twisted 0 b := fun b => by
    funext t
    ext z
    simp [twisted, character]
  simp only [e]
  exact isCarriedToComplex_twisted (by norm_num) (abs_le.1 ha)

end GaugeAnalysis.Coupled

end
