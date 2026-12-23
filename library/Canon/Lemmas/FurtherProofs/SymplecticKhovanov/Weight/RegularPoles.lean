/-
For almost every phase and height the discs with one pole are cut out transversally.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RegularLevels
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCutOut

/-!
# Regular conditions on discs with one pole

The discs with one pole, with a real residue there and a place of given height, depend on the height
and on the phase of the function `f`, that is on `f` up to a real factor.  For almost every phase
and height the two conditions are cut out transversally, and so are further ones for almost every
value.  The phase is given by a real number `t`, for the function `(1 + t i) f`.

## Main definitions

* `SeidelSmith.poleValues`: the residues that the conditions depend on, as real numbers.
* `SeidelSmith.phaseForm N t τ`: the conditions as linear functions of these numbers.

## Main results

* `SeidelSmith.poleConditions_const_smul`: the conditions for a multiple of `f`.
* `SeidelSmith.IsPlaceFunction.ae_exists_isRegularAt`: almost every phase and height is regular.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

section Residue

variable {X : Type*} {O : Set X} {f : X → ℂ} {v : ℝ × ℝ → X} {a r c : ℂ}

/-- The residue for a multiple of the function. -/
theorem HasResidue.const_smul (h : HasResidue O f v a r) (hc : c ≠ 0) :
    HasResidue O (c • f) v a (c⁻¹ * r) where
  re_mem := h.re_mem
  eq_zero_iff z hz := by
    rw [← h.eq_zero_iff z hz, show SymplecticKhovanov.planeForm (c • f) v z =
      c * SymplecticKhovanov.planeForm f v z from rfl, mul_eq_zero, or_iff_right hc]
  ne_zero := mul_ne_zero (inv_ne_zero hc) h.ne_zero
  hasDerivAt := by
    rw [mul_inv, inv_inv]
    exact h.hasDerivAt.const_mul c

/-- The residue for the function from that for a multiple. -/
theorem HasResidue.of_const_smul (h : HasResidue O (c • f) v a r) (hc : c ≠ 0) :
    HasResidue O f v a (c * r) := by
  have h1 := h.const_smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, inv_inv] at h1

/-- The residue along a map for a multiple of the function. -/
theorem residueAlong_const_smul (hc : c ≠ 0) (p : X → ℂ) :
    residueAlong O (c • f) p v = c⁻¹ * residueAlong O f p v := by
  by_cases h : ∃ q : ℂ × ℂ, HasResidue O f v q.1 q.2
  · obtain ⟨q, hq⟩ := h
    rw [(hq.const_smul hc).residueAlong_eq, hq.residueAlong_eq, mul_assoc]
  · have h' : ¬∃ q : ℂ × ℂ, HasResidue O (c • f) v q.1 q.2 := fun ⟨q, hq⟩ => h
      ⟨(q.1, c * q.2), hq.of_const_smul hc⟩
    rw [residueAlong, dif_neg h', residueAlong, dif_neg h, mul_zero]

/-- The residue is linear in the numerator. -/
theorem residueAlong_sub_const (g : X → ℂ) (c : ℂ) :
    residueAlong O f (fun x => g x - c) v = residueAlong O f g v - c * residueAlong O f 1 v := by
  by_cases h : ∃ q : ℂ × ℂ, HasResidue O f v q.1 q.2
  · obtain ⟨q, hq⟩ := h
    rw [hq.residueAlong_eq, hq.residueAlong_eq, hq.residueAlong_eq, Pi.one_apply]
    ring
  · simp only [residueAlong, dif_neg h, mul_zero, sub_zero]

/-- **The conditions for a multiple of the function.** -/
theorem poleConditions_const_smul [TopologicalSpace X] (hc : c ≠ 0) (g : X → ℂ) (τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : poleConditions O (c • f) g τ u =
      ![(c⁻¹ * residueAlong O f 1 (stripForm u)).im, (c⁻¹ * (residueAlong O f g (stripForm u) -
        τ * Complex.I * residueAlong O f 1 (stripForm u))).im] := by
  rw [poleConditions, residueAlong_const_smul hc, residueAlong_const_smul hc,
    residueAlong_sub_const]

end Residue

/-- Multiples of a function with simple zeros have simple zeros. -/
theorem IsPoleFunction.const_smul {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ}
    (hf : IsPoleFunction J O f) {c : ℂ} (hc : c ≠ 0) : IsPoleFunction J O (c • f) := by
  have key : ∀ x ∈ O, ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      derivAt (E := Fin d → ℂ) (c • f) x v = c * derivAt f x v := fun x hx v => by
    have h1 := ((ContinuousLinearMap.mul ℝ ℂ c).hasMFDerivAt (x := f x)).comp x
      ((hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hx)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] ℂ => L v) h1.mfderiv
  refine ⟨⟨hf.isOpen, (ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp_contMDiffOn hf.contMDiffOn,
    fun s hs x hx v => ?_⟩, ?_, fun x hx z => ?_⟩
  · rw [key x hx, key x hx, hf.holomorphic s hs x hx]
    ring
  · simpa [hc] using hf.isClosed
  · obtain ⟨v, hv⟩ := hf.surjective x hx (c⁻¹ * z)
    exact ⟨v, by rw [key x hx, hv, mul_inv_cancel_left₀ hc]⟩

/-! ### The phase and the height -/

section Phase

variable {k m : ℕ}

/-- The two complex numbers and the other numbers in a list of real numbers. -/
def splitValues (k : ℕ) : (Fin (2 + 2 + k) → ℝ) →L[ℝ] ℂ × ℂ × (Fin k → ℝ) :=
  ((Complex.basisOneI.equivFunL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ).comp (.pi fun i =>
    .proj (Fin.castAdd k (Fin.castAdd 2 i)))).prod
      (((Complex.basisOneI.equivFunL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ).comp (.pi fun i =>
        .proj (Fin.castAdd k (Fin.natAdd 2 i)))).prod (.pi fun i => .proj (Fin.natAdd (2 + 2) i)))

theorem splitValues_append (a b : ℂ) (c : Fin k → ℝ) :
    splitValues k (Fin.append (Fin.append (Complex.basisOneI.equivFunL a)
      (Complex.basisOneI.equivFunL b)) c) = (a, b, c) :=
  Prod.ext ((ContinuousLinearEquiv.symm_apply_eq _).2 (funext fun i =>
    (Fin.append_left _ _ _).trans (Fin.append_left _ _ i)))
    (Prod.ext ((ContinuousLinearEquiv.symm_apply_eq _).2 (funext fun i =>
      (Fin.append_left _ _ _).trans (Fin.append_right _ _ i)))
        (funext fun i => Fin.append_right _ _ i))

/-- The phase of a number, by its slope, the height, and linear functions of the rest. -/
def phaseValues (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (z : Fin (2 + 2 + k) → ℝ) : Fin (2 + m) → ℝ :=
  Fin.append ![(splitValues k z).1.im / (splitValues k z).1.re,
    ((splitValues k z).2.1 / (splitValues k z).1).im] (N (splitValues k z).2.2)

/-- The linear conditions for a given phase and height. -/
def phaseForm (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (t τ : ℝ) :
    (Fin (2 + 2 + k) → ℝ) →L[ℝ] (Fin (2 + m) → ℝ) :=
  (ContinuousLinearMap.pi (Fin.addCases
    ![Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (1 + t * Complex.I)⁻¹).comp (.fst ℝ _ _)),
      Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (1 + t * Complex.I)⁻¹).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _) -
          (ContinuousLinearMap.mul ℝ ℂ (τ * Complex.I)).comp (.fst ℝ _ _)))]
    fun i => (ContinuousLinearMap.proj i).comp (N.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _))))).comp (splitValues k)

theorem phaseForm_apply (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (t τ : ℝ) (z : Fin (2 + 2 + k) → ℝ) :
    phaseForm N t τ z = Fin.append ![((1 + t * Complex.I)⁻¹ * (splitValues k z).1).im,
      ((1 + t * Complex.I)⁻¹ * ((splitValues k z).2.1 - τ * Complex.I * (splitValues k z).1)).im]
        (N (splitValues k z).2.2) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, phaseForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      Fin.addCases_left]
    fin_cases i <;> rfl
  · rw [Fin.append_right, phaseForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      Fin.addCases_right]
    rfl

variable (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) {z : Fin (2 + 2 + k) → ℝ}

/-- A number of the form `1 + t i` is not zero. -/
theorem one_add_mul_I_ne_zero (t : ℝ) : (1 + t * Complex.I : ℂ) ≠ 0 := fun h0 => by
  simpa using congrArg Complex.re h0

theorem contDiffOn_phaseValues :
    ContDiffOn ℝ ∞ (phaseValues N) {z | (splitValues k z).1.re ≠ 0} := by
  have h1 : ContDiff ℝ ∞ fun z => (splitValues k z).1 := contDiff_fst.comp (splitValues k).contDiff
  have h2 : ContDiff ℝ ∞ fun z => (splitValues k z).2.1 :=
    (contDiff_fst.comp contDiff_snd).comp (splitValues k).contDiff
  have h3 : ContDiff ℝ ∞ fun z => N (splitValues k z).2.2 :=
    N.contDiff.comp ((contDiff_snd.comp contDiff_snd).comp (splitValues k).contDiff)
  refine contDiffOn_pi.2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [phaseValues, Fin.append_left]
    fin_cases i
    · exact (Complex.imCLM.contDiff.comp h1).contDiffOn.div (Complex.reCLM.contDiff.comp
        h1).contDiffOn fun z hz => hz
    · exact Complex.imCLM.contDiff.comp_contDiffOn (h2.contDiffOn.mul (h1.contDiffOn.inv
        fun z (hz : (splitValues k z).1.re ≠ 0) h0 => hz (by rw [h0, Complex.zero_re])))
  · simp only [phaseValues, Fin.append_right]
    exact (contDiff_apply ℝ ℝ i).comp_contDiffOn h3.contDiffOn

theorem isOpen_phaseValues : IsOpen {z | (splitValues k z).1.re ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

/-- The derivative of the phase and the height. -/
theorem fderiv_phaseValues (hz : (splitValues k z).1.re ≠ 0) (v : Fin (2 + 2 + k) → ℝ) :
    fderiv ℝ (phaseValues N) z v = Fin.append
      ![((splitValues k v).1.im * (splitValues k z).1.re -
          (splitValues k z).1.im * (splitValues k v).1.re) / (splitValues k z).1.re ^ 2,
        (((splitValues k v).2.1 * (splitValues k z).1 -
          (splitValues k z).2.1 * (splitValues k v).1) / (splitValues k z).1 ^ 2).im]
        (N (splitValues k v).2.2) := by
  have hd := ((contDiffOn_phaseValues N).contDiffAt
    ((isOpen_phaseValues).mem_nhds hz)).differentiableAt (by simp)
  rw [← hd.lineDeriv_eq_fderiv]
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h1 : HasDerivAt (fun s : ℝ => (splitValues k (z + s • v)).1) (splitValues k v).1 0 :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (splitValues k)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (fun s : ℝ => (splitValues k (z + s • v)).2.1) (splitValues k v).2.1 0 :=
    (((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)).comp
      (splitValues k)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h3 : HasDerivAt (fun s : ℝ => N (splitValues k (z + s • v)).2.2)
      (N (splitValues k v).2.2) 0 :=
    (N.comp (((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)).comp
      (splitValues k))).hasFDerivAt.comp_hasDerivAt 0 hline
  have h0 : (splitValues k (z + (0 : ℝ) • v)).1.re ≠ 0 := by simpa using hz
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [phaseValues, Fin.append_left]
    fin_cases i
    · refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1).div
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1) h0).congr_deriv ?_
      simp
    · refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h2.div h1 fun h => h0 (by
        rw [h, Complex.zero_re]))).congr_deriv ?_
      simp
  · simp only [phaseValues, Fin.append_right]
    exact hasDerivAt_pi.1 h3 i

/-- **The conditions for a given phase and height** are the derivative of the phase and the height,
after an invertible matrix. -/
theorem exists_phaseForm_eq {t τ r s : ℝ} (hr : r ≠ 0)
    (hz : (splitValues k z).1 = r * (1 + t * Complex.I))
    (hz' : (splitValues k z).2.1 = (splitValues k z).1 * (s + τ * Complex.I)) :
    ∃ B : (Fin (2 + m) → ℝ) →L[ℝ] (Fin (2 + m) → ℝ), Function.Surjective B ∧
      phaseForm N t τ = B.comp (fderiv ℝ (phaseValues N) z) := by
  have hre : (splitValues k z).1.re = r := by simp [hz]
  have him : (splitValues k z).1.im = r * t := by simp [hz]
  have ht := one_add_mul_I_ne_zero t
  have ht' : 1 + t ^ 2 ≠ 0 := by positivity
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hinv (a : ℂ) : ((1 + t * Complex.I)⁻¹ * a).im = (a.im - t * a.re) / (1 + t ^ 2) := by
    have h : (1 + t * Complex.I)⁻¹ = ((1 + t ^ 2)⁻¹ : ℝ) * (1 - t * Complex.I) := by
      have h1 : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'
      rw [Complex.ofReal_inv, inv_eq_iff_eq_inv, mul_inv, inv_inv, eq_mul_inv_iff_mul_eq₀ ?_]
      · push_cast
        linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
      · exact fun h0 => by simpa using congrArg Complex.re h0
    rw [h, mul_assoc, Complex.im_ofReal_mul]
    simp
    ring
  set α := r / (1 + t ^ 2)
  have hα : α ≠ 0 := div_ne_zero hr ht'
  let B : (Fin (2 + m) → ℝ) →L[ℝ] (Fin (2 + m) → ℝ) := .pi (Fin.addCases
    ![α • .proj (Fin.castAdd m 0), r • .proj (Fin.castAdd m 1) +
      (s * α) • .proj (Fin.castAdd m 0)] fun i => .proj (Fin.natAdd 2 i))
  have hB : ∀ y, B y = Fin.append ![α * y (Fin.castAdd m 0), r * y (Fin.castAdd m 1) +
      s * α * y (Fin.castAdd m 0)] fun i => y (Fin.natAdd 2 i) := fun y => funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, ContinuousLinearMap.pi_apply, Fin.addCases_left]
      fin_cases i <;> rfl
    · rw [Fin.append_right, ContinuousLinearMap.pi_apply, Fin.addCases_right]
      rfl
  refine ⟨B, fun y => ⟨Fin.append ![y (Fin.castAdd m 0) / α,
    (y (Fin.castAdd m 1) - s * y (Fin.castAdd m 0)) / r] fun i => y (Fin.natAdd 2 i), ?_⟩, ?_⟩
  · rw [hB]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left, Fin.append_left]
      fin_cases i
      · simp [mul_div_cancel₀, hα]
      · simp
        field_simp
        ring
    · rw [Fin.append_right, Fin.append_right]
  · ext1 v
    rw [phaseForm_apply, ContinuousLinearMap.comp_apply, hB, fderiv_phaseValues N (hre ▸ hr)]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      have h0 : ((1 + t * Complex.I)⁻¹ * (splitValues k v).1).im =
          α * (((splitValues k v).1.im * (splitValues k z).1.re -
            (splitValues k z).1.im * (splitValues k v).1.re) / (splitValues k z).1.re ^ 2) := by
        have h1 : α * (1 + t ^ 2) = r := div_mul_cancel₀ r ht'
        rw [hinv, hre, him]
        field_simp
        rw [← h1]
        ring
      fin_cases i
      · exact h0
      · change ((1 + t * Complex.I)⁻¹ * ((splitValues k v).2.1 -
          τ * Complex.I * (splitValues k v).1)).im = r * _ + s * α * _
        rw [mul_assoc s α]
        refine Eq.trans ?_ (congrArg (fun a => _ + s * a) h0)
        have h1 : ((splitValues k v).2.1 * (splitValues k z).1 -
            (splitValues k z).2.1 * (splitValues k v).1) / (splitValues k z).1 ^ 2 = (r⁻¹ : ℝ) *
              ((1 + t * Complex.I)⁻¹ * ((splitValues k v).2.1 -
                τ * Complex.I * (splitValues k v).1) -
                  s * ((1 + t * Complex.I)⁻¹ * (splitValues k v).1)) := by
          rw [hz', hz, Complex.ofReal_inv]
          field_simp
          ring
        change _ = r * (_ / _ : ℂ).im + s * _
        rw [h1, Complex.im_ofReal_mul, Complex.sub_im, Complex.im_ofReal_mul]
        field_simp
        ring
    · simp only [Fin.append_right]

end Phase

variable {d k l m : ℕ} {X : Type*} [TopologicalSpace X] {O U : Set X} {f g : X → ℂ}
  {C : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}

/-- The residues of `1 / f` and `g / f` along a disc, as real numbers, and the values of `C`. -/
def poleValues (O : Set X) (f g : X → ℂ) (C : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : Fin (2 + 2 + k) → ℝ :=
  Fin.append (Fin.append (Complex.basisOneI.equivFunL (residueAlong O f 1 (stripForm u)))
    (Complex.basisOneI.equivFunL (residueAlong O f g (stripForm u)))) (C u)

/-- The conditions for a given phase and height, on the values at a disc. -/
theorem phaseForm_poleValues (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (t τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : phaseForm N t τ (poleValues O f g C u) =
      Fin.append (poleConditions O ((1 + t * Complex.I : ℂ) • f) g τ u) (N (C u)) := by
  rw [phaseForm_apply, poleValues, splitValues_append,
    poleConditions_const_smul (one_add_mul_I_ne_zero t)]

/-- The values at a disc with a pole of a given phase and height. -/
theorem exists_splitValues_eq (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) {t τ : ℝ} {P : Set (ℝ × ℝ)}
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : w ∈ poleDiscs O ((1 + t * Complex.I : ℂ) • f) g τ P) :
    ∃ s r : ℝ, r ≠ 0 ∧ splitValues k (poleValues O f g C w) =
        (r * (1 + t * Complex.I), r * (1 + t * Complex.I) * (s + τ * Complex.I), C w) ∧
      phaseValues N (poleValues O f g C w) = Fin.append ![t, τ] (N (C w)) := by
  obtain ⟨a, s, r, -, hr, hgs⟩ := hw
  have ht := one_add_mul_I_ne_zero t
  have hr0 : r ≠ 0 := fun h0 => hr.ne_zero (by rw [h0, Complex.ofReal_zero])
  have hr' : HasResidue O f (stripForm w) a (r * (1 + t * Complex.I)) :=
    mul_comm (r : ℂ) _ ▸ hr.of_const_smul ht
  have hs : splitValues k (poleValues O f g C w) =
      (r * (1 + t * Complex.I), r * (1 + t * Complex.I) * (s + τ * Complex.I), C w) := by
    rw [poleValues, splitValues_append, hr'.residueAlong_eq, hr'.residueAlong_eq, hgs,
      Pi.one_apply, mul_one]
  refine ⟨s, r, hr0, hs, ?_⟩
  rw [phaseValues, hs, mul_div_cancel_left₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0) ht)]
  congr 2
  · simp [hr0]
  · simp

variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **For almost every phase and height** the conditions on the discs with one pole are cut out
transversally together with further conditions `L` on their centres, if these are regular. -/
theorem IsPlaceFunction.ae_exists_isRegularAt_level [T2Space X] [SecondCountableTopology X]
    (hg : IsPlaceFunction J f U g) (hf : IsPoleFunction J O f) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hx : ¬(x ∈ O ∧ f x = 0)) (hy : ¬(y ∈ O ∧ f y = 0))
    {M : Set C(closedBall (0 : ℂ) 1, X)} (hM : ∀ w ∈ M, IsDiscBetween Tα Tβ J x y w)
    {L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)} {a₀ : Fin l → ℝ}
    (hreg : ∀ w ∈ M, ∀ a r, HasResidue O f (stripForm w) a r →
      stripForm w (Complex.equivRealProdCLM a) ∈ U ∧ (L (C w) = a₀ → ∀ e : MeanCondition d X l,
        e.IsGermAt M (fun u => L (C u)) w → e.IsRegularAt p Tα Tβ J x y w))
    (hC : ∀ w ∈ M, ∃ e : MeanCondition d X k, e.card = 2 ∧ e.support ⊆ {PointCondition.centre} ∧
      e.IsGermOff J {x | x ∈ O ∧ f x = 0} C w) (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ∀ᵐ c : Fin (2 + m) → ℝ, ∀ w ∈ M ∩ poleDiscs O ((1 + c (Fin.castAdd m 0) * Complex.I : ℂ) • f) g
      (c (Fin.castAdd m 1)) univ, L (C w) = a₀ → N (C w) = (fun i => c (Fin.natAdd 2 i)) →
        ∃ h : MeanCondition d X (2 + 2 + k), h.IsGermAt M (poleValues O f g C) w ∧
          ∀ n (B : (Fin (2 + 2 + k) → ℝ) →L[ℝ] (Fin n → ℝ)),
            (∀ b, ∃ a e, ∀ z, L (lastForm (2 + 2) k z) = a →
              phaseForm N (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)) z = e → B z = b) →
                (h.map B).IsRegularAt p Tα Tβ J x y w := by
  set M' := {w ∈ M | ∃ q : ℂ × ℂ, HasResidue O f (stripForm w) q.1 q.2}
  have hnear : ∀ w ∈ M, IsNearOff {x | x ∈ O ∧ f x = 0} w (𝓝 w) := fun w hw =>
    isNearOff_nhds hf.isClosed (((hM w hw).isWhitneyDisk.1 StripPath.bottomPoint rfl).symm ▸ hx)
      (((hM w hw).isWhitneyDisk.2.1 StripPath.topPoint rfl).symm ▸ hy)
  have hnhds : ∀ w ∈ M', M' ∈ 𝓝[M] w := fun w hw => by
    obtain ⟨hwM, q, hq⟩ := hw
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hf.eventually_hasResidue hJ.1
      (hM w hwM).isHolomorphicDisk (hnear w hwM) hq one_pos)] with u hu hu'
    obtain ⟨b, s, h, -⟩ := hu' (hM u hu).isHolomorphicDisk
    exact ⟨hu, (b, s), h⟩
  have hgerm : ∀ {n} {w} (_ : w ∈ M') {h : MeanCondition d X n} {G}, h.IsGermAt M' G w →
      h.IsGermAt M G w := fun hw _ _ hh =>
    ⟨hh.1, hh.2.filter_mono (nhdsWithin_le_of_mem (hnhds _ hw))⟩
  have hlast : ∀ u, lastForm (2 + 2) k (poleValues O f g C u) = C u := fun u => lastForm_append _ _
  have hG : ∀ w ∈ M', L (C w) = a₀ → ∃ h : MeanCondition d X (2 + 2 + k),
      h.IsGermAt M' (poleValues O f g C) w ∧
        (h.map (L.comp (lastForm (2 + 2) k))).IsRegularAt p Tα Tβ J x y w := fun w hw hwL => by
    obtain ⟨hwM, q, hq⟩ := hw
    obtain ⟨e, he, hes, heC⟩ := hC w hwM
    obtain ⟨h, hh⟩ := hg.exists_isGermOff hf hJ.1 (hM w hwM).isHolomorphicDisk hq
      (hreg w hwM _ _ hq).1 0 (Complex.basisOneI.equivFunL : ℂ →L[ℝ] Fin 2 → ℝ)
        (Complex.basisOneI.equivFunL : ℂ →L[ℝ] Fin 2 → ℝ) he hes heC
    simp only [sub_zero] at hh
    have hh' := hh.isGermAt (hnear w hwM) fun u hu => (hM u hu).isHolomorphicDisk
    refine ⟨h, ⟨hh'.1, hh'.2.filter_mono (nhdsWithin_mono w fun u hu => hu.1)⟩,
      (hreg w hwM _ _ hq).2 hwL _ ?_⟩
    have := hh'.map (L.comp (lastForm (2 + 2) k))
    simpa only [ContinuousLinearMap.comp_apply, lastForm_append] using this
  refine (MeanCondition.ae_exists_isRegularAt_level hp hp' hT hJ hfred (fun w hw => hM w hw.1)
    (G := poleValues O f g C) (L := L.comp (lastForm (2 + 2) k)) (a₀ := a₀)
    (fun w hw _ hwL => hG w hw (hlast w ▸ hwL)) isOpen_phaseValues
      (contDiffOn_phaseValues N)).mono fun c hc w hw hwL hN => ?_
  obtain ⟨hwM, hwP⟩ := hw
  obtain ⟨s, r, hr0, hs, hval⟩ := exists_splitValues_eq (C := C) N hwP
  have hre : (splitValues k (poleValues O f g C w)).1.re = r := by simp [hs]
  have hwM' : w ∈ M' := by
    obtain ⟨a, s, r, -, hr, -⟩ := hwP
    exact ⟨hwM, (a, _), hr.of_const_smul (one_add_mul_I_ne_zero _)⟩
  obtain ⟨h, hh, hreg'⟩ := hc w hwM' (hre.trans_ne hr0) ((congrArg L (hlast w)).trans hwL)
    (hval.trans (funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        fin_cases i <;> rfl
      · rw [Fin.append_right, hN]))
  obtain ⟨B', hB', hB''⟩ := exists_phaseForm_eq N hr0 (congrArg Prod.fst hs)
    ((congrArg (fun z => z.2.1) hs).trans (by rw [hs]))
  refine ⟨h, hgerm hwM' hh, fun n B hB => hreg' n B fun b => ?_⟩
  obtain ⟨a, e, hae⟩ := hB b
  obtain ⟨e, rfl⟩ := hB' e
  exact ⟨a, e, fun z h1 h2 => hae z h1 ((DFunLike.congr_fun hB'' z).trans (congrArg B' h2))⟩

/-- **For almost every phase and height** the conditions on the discs with one pole are cut out
transversally, if these discs are regular. -/
theorem IsPlaceFunction.ae_exists_isRegularAt [T2Space X] [SecondCountableTopology X]
    (hg : IsPlaceFunction J f U g) (hf : IsPoleFunction J O f) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hx : ¬(x ∈ O ∧ f x = 0)) (hy : ¬(y ∈ O ∧ f y = 0))
    {M : Set C(closedBall (0 : ℂ) 1, X)} (hM : ∀ w ∈ M, IsDiscBetween Tα Tβ J x y w)
    (hreg : ∀ w ∈ M, ∀ a r, HasResidue O f (stripForm w) a r →
      IsRegularDisc p J Tα Tβ x y w ∧ stripForm w (Complex.equivRealProdCLM a) ∈ U)
    (hC : ∀ w ∈ M, ∃ e : MeanCondition d X k, e.card = 2 ∧ e.support ⊆ {PointCondition.centre} ∧
      e.IsGermOff J {x | x ∈ O ∧ f x = 0} C w) (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ∀ᵐ c : Fin (2 + m) → ℝ, ∀ w ∈ M ∩ poleDiscs O ((1 + c (Fin.castAdd m 0) * Complex.I : ℂ) • f) g
      (c (Fin.castAdd m 1)) univ, N (C w) = (fun i => c (Fin.natAdd 2 i)) →
        ∃ h : MeanCondition d X (2 + 2 + k), h.IsGermAt M (poleValues O f g C) w ∧
          (h.map (phaseForm N (c (Fin.castAdd m 0)) (c (Fin.castAdd m 1)))).IsRegularAt p Tα Tβ J x
            y w := by
  refine (hg.ae_exists_isRegularAt_level hf hp hp' hT hJ hfred hx hy hM
    (L := (0 : (Fin k → ℝ) →L[ℝ] (Fin 0 → ℝ))) (a₀ := 0) (fun w hw a r h =>
      ⟨(hreg w hw a r h).2, fun _ e _ => e.isRegularAt_zero hT hJ hp hp' (hM w hw)
        (hreg w hw a r h).1⟩) hC N).mono fun c hc w hw hN => ?_
  obtain ⟨h, hh, hr⟩ := hc w hw (Subsingleton.elim _ _) hN
  exact ⟨h, hh, hr _ _ fun b => ⟨0, b, fun z _ hz => hz⟩⟩

end SeidelSmith
