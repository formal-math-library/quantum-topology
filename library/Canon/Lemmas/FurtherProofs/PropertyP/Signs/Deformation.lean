/-
The deformation operator of the equation of anti-self-duality is almost complex linear.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Potential
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Local
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Local.Approximable

/-!
# Complex structures for the deformation operator

Left multiplication of the form part by a field `s` of imaginary unit quaternions is a complex
structure on the values of forms which commutes with the symbol of the deformation operator and
with the brackets with the connection.  So its commutator with the deformation operator has order
zero and does not depend on the connection.  If it has compact support, the deformation operator of
every connection is complex linear up to a limit of operators of finite rank.

## Main definitions

* `FurtherProofs.PropertyP.leftCommutator he s`: the commutator.
* `FurtherProofs.PropertyP.IsComplexField he G s`: the fields `s`.
* `FurtherProofs.PropertyP.leftJets`, `FurtherProofs.PropertyP.leftLp`: the complex structures
  on twisted forms of class `L²_1` and `L²`.

## Main results

* `FurtherProofs.PropertyP.isAlmostComplex_deformation`: the deformation operator.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

theorem formLeft_neg_one (a : FormSpace) : formLeft (-1) a = -a := by
  ext i : 1
  fin_cases i <;> simp [formLeft]

/-- Left multiplication of the form part preserves imaginary coefficients. -/
theorem formLeft_mem_imaginaryForms (s : ℍ[ℝ]) {a : FormSpace} (ha : a ∈ imaginaryForms) :
    formLeft s a ∈ imaginaryForms := fun i => by
  have h := fun j => mem_imaginaryForms.1 ha j
  fin_cases i <;> simp [formLeft, h]

/-- Left multiplication of the form part commutes with the bracket with a one-form. -/
theorem formBracket_formLeft (s : ℍ[ℝ]) (A a : FormSpace) :
    formBracket A (formLeft s a) = formLeft s (formBracket A a) := by
  have h : ∀ b, formBracket A b = ∑ k, deformationSymbol k (mapForm
      (ContinuousLinearMap.mul ℝ ℍ[ℝ] (A k) - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A k)) b) :=
    fun b => by
      ext i : 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · simp only [formBracket_apply_succ, deformationSymbol_apply_succ, selfDual,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        rfl
  simp only [h, mapForm_formLeft, deformationSymbol_formLeft, map_sum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The commutator of the deformation operator with left multiplication of the form part by the
function `s`, at a point. -/
def leftCommutator (he : IsLocalFrameOn I E ∞ e univ) (s : M → ℍ[ℝ]) (x : M) :
    FormSpace →L[ℝ] FormSpace :=
  ∑ k, (deformationSymbol k).comp (formLeft (frameDeriv e k s x)) +
    ((deformationPotential he 0 x).comp (formLeft (s x)) -
      (formLeft (s x)).comp (deformationPotential he 0 x))

/-- The function `s` with values in the imaginary unit quaternions is a complex structure on the
values of forms which the group preserves, and the deformation operator is complex linear outside a
compact set. -/
structure IsComplexField (he : IsLocalFrameOn I E ∞ e univ) (G : Type*) [Group G] [MulAction G M]
    (s : M → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s
  mul_self (x : M) : s x * s x = -1
  smul (g : G) (x : M) : s (g • x) = s x
  exists_bound : ∃ C, ∀ i x, ‖frameDeriv e i s x‖ ≤ C
  hasCompactSupport : HasCompactSupport (leftCommutator he s)

variable {he : IsLocalFrameOn I E ∞ e univ} {s : M → ℍ[ℝ]}

namespace IsComplexField

variable (hs : IsComplexField he G s)
include hs

theorem norm_eq_one (x : M) : ‖s x‖ = 1 := by
  have h := congrArg norm (hs.mul_self x)
  rw [norm_mul, norm_neg, norm_one] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h1 => by linarith [norm_nonneg (s x)]

theorem formLeft_formLeft (x : M) (a : FormSpace) : formLeft (s x) (formLeft (s x) a) = -a := by
  rw [FurtherProofs.PropertyP.formLeft_formLeft, hs.mul_self, formLeft_neg_one]

theorem frameDeriv_formLeft (i : Fin 4) (x : M) :
    frameDeriv e i (fun y => formLeft (s y)) x = formLeft (frameDeriv e i s x) := by
  exact frameDeriv_clm_apply (W := FormSpace →L[ℝ] FormSpace) e i
    isBoundedLinearMap_formLeft.toContinuousLinearMap
    (hs.contMDiff.mdifferentiableAt (x := x) (by simp))

theorem isBoundedField : IsBoundedField e fun x => formLeft (s x) := by
  obtain ⟨C, hC⟩ := hs.exists_bound
  have h : ContDiff ℝ ∞ formLeft := isBoundedLinearMap_formLeft.contDiff
  refine ⟨(h.comp_contMDiff hs.contMDiff :), max 1 C, fun x =>
    ⟨(norm_formLeft_le _).trans ((hs.norm_eq_one x).le.trans (le_max_left _ _)), fun i => ?_⟩⟩
  rw [hs.frameDeriv_formLeft]
  exact (norm_formLeft_le _).trans ((hC i x).trans (le_max_right _ _))

theorem isTwistedField (q : G → ℍ[ℝ]) : IsTwistedField (fun x => formLeft (s x)) (twistForm q)
    imaginaryForms (twistForm q) imaginaryForms where
  mem x _ := formLeft_mem_imaginaryForms (s x)
  smul g x a := by rw [hs.smul, twistForm, mapForm_formLeft]

end IsComplexField

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The complex structure on twisted forms of class `L²`. -/
def leftLp (q : G → ℍ[ℝ]) (hs : IsComplexField he G s) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField _ _ hs.isBoundedField.memLp_top (hs.isTwistedField q)

theorem leftLp_comp_self (q : G → ℍ[ℝ]) (hs : IsComplexField he G s) :
    leftLp q hs ∘L leftLp q hs =
      -.id ℝ (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :=
  twistedField_comp_self _ _ hs.formLeft_formLeft

variable [BoundarylessManifold I M] [T2Space M]

/-- The complex structure on twisted forms of class `L²_1`. -/
def leftJets (ht : IsTwist e q) (hs : IsComplexField he G s) :
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms he :=
  twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q)

theorem leftJets_comp_self (ht : IsTwist e q) (hs : IsComplexField he G s) :
    leftJets ht hs ∘L leftJets ht hs = -.id ℝ (TwistedJets (twistForm q) imaginaryForms he) :=
  twistedJetMul_comp_self he ht _ _ hs.formLeft_formLeft

variable [SigmaCompactSpace M]

/-- **The deformation operator is almost complex linear.** -/
theorem isAlmostComplex_deformation (ht : IsTwist e q) (hs : IsComplexField he G s)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, Continuous (A i))
    {T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hT : ∀ J, (T J).1 =ᵐ[frameVolume e] fun x =>
      ∑ k, deformationSymbol k ((J.1.1 x).2 k) + deformationPotential he A x (J.1.1 x).1) :
    IsAlmostComplex (leftJets ht hs) (leftLp q hs) T := by
  set σ : (Fin 4 → FormSpace) →L[ℝ] FormSpace := ∑ k, (deformationSymbol k).comp (.proj k)
  have hσ : ∀ v, σ v = ∑ k, deformationSymbol k (v k) := fun v => by simp [σ]
  refine isAlmostComplex_of_local ht (σ := σ) (continuous_deformationPotential he hA)
    (fun J => by simpa only [hσ] using hT J) hs.isBoundedField (hs.isTwistedField q)
    hs.isBoundedField (hs.isTwistedField q) (fun x v => ?_) hs.hasCompactSupport.isCompact
    fun x hx a => ?_
  · simp only [hσ, deformationSymbol_formLeft, map_sum]
  · have h := DFunLike.congr_fun (image_eq_zero_of_notMem_tsupport hx) a
    rw [leftCommutator] at h
    simp only [hσ, hs.frameDeriv_formLeft, deformationPotential_eq he A, add_apply,
      formBracket_formLeft, map_add]
    rw [← add_assoc, add_left_inj, ← sub_eq_zero, add_sub_assoc]
    simpa using h

end FurtherProofs.PropertyP
