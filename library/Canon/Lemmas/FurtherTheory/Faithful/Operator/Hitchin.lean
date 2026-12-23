/-
Hitchin's operators written with a Hamiltonian frame.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.HamiltonianFrame
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SecondOrder

/-!
# Hitchin's operators

Over a manifold with a symplectic form, a complex structure `J` and a variation `J'` of it, the
operators of Hitchin's connection act on the functions on a circle bundle: they have order two, with
the symbol given by `J'`, a first order part given by the differential of a function `φ`, the
logarithm of a density, and a part of order zero given by a function `ψ`.

## Main definitions and results

* `FurtherTheory.Faithful.hitchinTensor`: the coefficients of the second order part.
* `FurtherTheory.Faithful.hitchinOperator`: the operator.
* `FurtherTheory.Faithful.IsHamiltonianFrame.hasSecondOrderSymbol`: its symbol.
-/

open Module Set QuantumRep.SUn Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The bilinear form `(η(J'v, w) + √-1 η(J'v, Jw)) / 2` of which `hitchinTensorValue` is the
quadratic form. -/
def hitchinTensor {E : Type*} (η : E → E → ℝ) (J J' : E → E) (v w : E) : ℂ :=
  ((η (J' v) w : ℂ) + Complex.I * η (J' v) (J w)) / 2

section Tensor

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {η : E →L[ℝ] E →L[ℝ] ℝ}
  {J J' : E → E}

/-- The tensor is a bilinear form. -/
theorem exists_bilinear_hitchinTensor (hJ : IsLinearMap ℝ J) (hJ' : IsLinearMap ℝ J') :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ, ∀ v w, B v w = hitchinTensor (fun v w => η v w) J J' v w :=
  ⟨LinearMap.mk₂ ℝ (hitchinTensor (fun v w => η v w) J J')
    (fun v v' w => by simp [hitchinTensor, hJ'.map_add]; ring)
    (fun a v w => by simp [hitchinTensor, hJ'.map_smul]; ring)
    (fun v w w' => by simp [hitchinTensor, hJ.map_add]; ring)
    fun a v w => by simp [hitchinTensor, hJ.map_smul]; ring, fun _ _ => rfl⟩

end Tensor

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {ι : Type*} [Fintype ι]

section Defs

variable (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  (X Y : ι → M → EuclideanSpace ℝ (Fin m))
  (J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (φ : M → ℝ)

/-- The coefficients of the second order part of Hitchin's operator. -/
def hitchinCoeff (i j : ι) (x : M) : ℂ :=
  hitchinTensor (fun v w => Ω x v w) (J x) (J' x) (Y i x) (Y j x)

/-- The coefficients of the first order part of Hitchin's operator. -/
def hitchinDrift (j : ι) (x : M) : ℂ :=
  ∑ i, hitchinCoeff Ω Y J J' i j x * rawDeriv (𝓡 m) 𝓘(ℝ) φ x (X i x)

/-- Hitchin's operator of level `k`, for the complex structure `J` and its variation `J'`, written
with the fields `X` and `Y` and the lifts `W` of a Hamiltonian frame. -/
def hitchinOperator (π : P → M) (W : ι → Π p : P, TangentSpace (𝓡 n) p) (ψ : M → ℂ) (k l : ℕ)
    (s : P → ℂ) (p : P) : ℂ :=
  -secondOrderOperator W (fun i j p => hitchinCoeff Ω Y J J' i j (π p))
    (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p)) s p / (4 * (k + l))

end Defs

section Symbol

variable [IsManifold (𝓡 n) ∞ P]

/-- The second derivatives at a common zero of the product of two functions. -/
theorem fieldDeriv_fieldDeriv_mul {V W : Π p : P, TangentSpace (𝓡 n) p}
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle (𝓡 n) P))
    {f h : P → ℂ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ h) {p : P}
    (hfp : f p = 0) (hhp : h p = 0) :
    fieldDeriv W (fieldDeriv V fun q => f q * h q) p =
      fieldDeriv W f p * fieldDeriv V h p + fieldDeriv V f p * fieldDeriv W h p := by
  have h1 : fieldDeriv V (fun q => f q * h q) =
      fun q => f q * fieldDeriv V h q + fieldDeriv V f q * h q := funext fun q =>
    fieldDeriv_mul V (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))
  have hVf := contMDiff_fieldDeriv hf hV
  have hVh := contMDiff_fieldDeriv hh hV
  rw [h1, fieldDeriv_add W ((contMDiff_complex_mul hf hVh).mdifferentiableAt (by simp))
    ((contMDiff_complex_mul hVf hh).mdifferentiableAt (by simp)),
    fieldDeriv_mul W (hf.mdifferentiableAt (by simp)) (hVh.mdifferentiableAt (by simp)),
    fieldDeriv_mul W (hVf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)), hfp, hhp]
  ring

variable [IsManifold (𝓡 m) ∞ M] {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}

/-- The derivative along a lift of a function on the base is that along the field. -/
theorem IsHamiltonianFrame.fieldDeriv_comp (hF : IsHamiltonianFrame π θ Ω H X Y W)
    (hπ : ContMDiff (𝓡 n) (𝓡 m) ∞ π) {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) (i : ι) (p : P) :
    fieldDeriv (W i) (fun q => ((f (π q) : ℝ) : ℂ)) p =
      (rawDeriv (𝓡 m) 𝓘(ℝ) f (π p) (X i (π p)) : ℝ) := by
  have h1 := fieldDeriv_clm_comp Complex.ofRealCLM (W i)
    ((hf.comp hπ).mdifferentiableAt (by simp) (x := p))
  refine h1.trans (congrArg (fun a : ℝ => (a : ℂ)) ?_)
  have h2 := mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (W i p)) h2).trans
    (congrArg (rawDeriv (𝓡 m) 𝓘(ℝ) f (π p)) (hF.proj_lift i p))

/-- **The symbol of Hitchin's operator.** -/
theorem IsHamiltonianFrame.hasSecondOrderSymbol (hF : IsHamiltonianFrame π θ Ω H X Y W)
    (hπ : ContMDiff (𝓡 n) (𝓡 m) ∞ π) (hΩ : ∀ x v w, Ω x v w = -Ω x w v)
    {J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hJ : ∀ x, IsLinearMap ℝ (J x)) (hJ' : ∀ x, IsLinearMap ℝ (J' x))
    (hA : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun p => hitchinCoeff Ω Y J J' i j (π p))
    {S : Set (P → ℂ)} (hS : ∀ s ∈ S, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s) (φ : M → ℝ) (ψ : M → ℂ)
    (k l : ℕ) :
    HasSecondOrderSymbol π (ContMDiff (𝓡 m) 𝓘(ℝ) ∞) S
      (fun p f X => ∀ Y, Ω (π p) X Y = rawDeriv (𝓡 m) 𝓘(ℝ) f (π p) Y)
      (fun p X => hitchinSymbolValue (fun v w => Ω (π p) v w) (J (π p)) (J' (π p)) k l X)
      (hitchinOperator Ω X Y J J' φ π W ψ k l) := by
  have hc : ∀ {f : M → ℝ}, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun q => ((f (π q) : ℝ) : ℂ) := fun hf =>
    Complex.ofRealCLM.contDiff.contMDiff.comp (hf.comp hπ)
  have h0 : ∀ {f h : P → ℂ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f → ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ h →
      ∀ p, f p = 0 → h p = 0 → ∀ i, fieldDeriv (W i) (fun q => f q * h q) p = 0 :=
    fun hf hh p hfp hhp i => by
      rw [fieldDeriv_mul (W i) (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)),
        hfp, hhp, zero_mul, mul_zero, add_zero]
  refine ⟨fun s hs a b e ha hb he p h1 h2 h3 => ?_, fun s hs f hf p Z h1 hZ => ?_⟩
  · have hbe := contMDiff_complex_mul (hc hb) (hc he)
    have hbep : ((b (π p) : ℝ) : ℂ) * ((e (π p) : ℝ) : ℂ) = 0 := by simp [h2]
    have e1 := secondOrderOperator_mul_of_zero hF.contMDiff_lift hA
      (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p))
      (contMDiff_complex_mul (hc ha) hbe) (hS s hs) (x := p) (by simp [h1])
      (h0 (hc ha) hbe p (by simp [h1]) hbep)
    have e2 : ∀ i j, fieldDeriv (W i) (fieldDeriv (W j) fun q =>
        ((a (π q) : ℝ) : ℂ) * (((b (π q) : ℝ) : ℂ) * ((e (π q) : ℝ) : ℂ))) p = 0 := fun i j => by
      rw [fieldDeriv_fieldDeriv_mul (hF.contMDiff_lift j) (hc ha) hbe (by simp [h1]) hbep,
        h0 (hc hb) (hc he) p (by simp [h2]) (by simp [h3]),
        h0 (hc hb) (hc he) p (by simp [h2]) (by simp [h3])]
      simp
    simp only [e2, mul_zero, Finset.sum_const_zero, zero_mul] at e1
    have e3 : (fun q => ((a (π q) * b (π q) * e (π q) : ℝ) : ℂ) * s q) = fun q =>
        ((a (π q) : ℝ) : ℂ) * (((b (π q) : ℝ) : ℂ) * ((e (π q) : ℝ) : ℂ)) * s q :=
      funext fun q => by push_cast; ring
    rw [hitchinOperator, e3, e1]
    simp
  · have e1 := secondOrderOperator_mul_of_zero hF.contMDiff_lift hA
      (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p))
      (contMDiff_complex_mul (hc hf) (hc hf)) (hS s hs) (x := p) (by simp [h1])
      (h0 (hc hf) (hc hf) p (by simp [h1]) (by simp [h1]))
    have e2 : ∀ i, rawDeriv (𝓡 m) 𝓘(ℝ) f (π p) (X i (π p)) =
        -rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π p) Z := fun i => by
      rw [← hZ, hΩ, hF.form_hamiltonian]
    have e3 : ∀ i j, fieldDeriv (W i) (fieldDeriv (W j) fun q =>
        ((f (π q) : ℝ) : ℂ) * ((f (π q) : ℝ) : ℂ)) p =
        2 * ((rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π p) Z : ℝ) : ℂ) *
          (rawDeriv (𝓡 m) 𝓘(ℝ) (H j) (π p) Z : ℝ) := fun i j => by
      rw [fieldDeriv_fieldDeriv_mul (hF.contMDiff_lift j) (hc hf) (hc hf) (by simp [h1])
        (by simp [h1]), hF.fieldDeriv_comp hπ hf, hF.fieldDeriv_comp hπ hf, e2, e2]
      push_cast
      ring
    have e4 : (fun q => ((f (π q) ^ 2 : ℝ) : ℂ) * s q) = fun q =>
        ((f (π q) : ℝ) : ℂ) * ((f (π q) : ℝ) : ℂ) * s q := funext fun q => by push_cast; ring
    obtain ⟨B, hB⟩ := exists_bilinear_hitchinTensor (η := Ω (π p)) (hJ (π p)) (hJ' (π p))
    have e5 : ∑ i, ∑ j, hitchinCoeff Ω Y J J' i j (π p) *
        (2 * ((rawDeriv (𝓡 m) 𝓘(ℝ) (H i) (π p) Z : ℝ) : ℂ) *
          (rawDeriv (𝓡 m) 𝓘(ℝ) (H j) (π p) Z : ℝ)) =
        2 * hitchinTensor (fun v w => Ω (π p) v w) (J (π p)) (J' (π p)) Z Z := by
      have e6 := congrArg₂ (fun v w => B v w) (hF.sum_smul_dual (π p) Z)
        (hF.sum_smul_dual (π p) Z)
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hB,
        Complex.real_smul] at e6
      rw [← e6, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hitchinCoeff]
      ring
    have e7 : secondOrderOperator W (fun i j p => hitchinCoeff Ω Y J J' i j (π p))
        (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p))
        (fun q => ((f (π q) : ℝ) : ℂ) * ((f (π q) : ℝ) : ℂ) * s q) p =
        2 * hitchinTensor (fun v w => Ω (π p) v w) (J (π p)) (J' (π p)) Z Z * s p := by
      rw [e1, ← e5]
      simp only [e3]
    have e8 : hitchinTensorValue (fun v w => Ω (π p) v w) (J (π p)) (J' (π p)) Z =
        hitchinTensor (fun v w => Ω (π p) v w) (J (π p)) (J' (π p)) Z Z := rfl
    beta_reduce
    rw [hitchinOperator, e4, e7, hitchinSymbolValue, e8]
    generalize (k : ℂ) + l = c
    ring

end Symbol

end FurtherTheory.Faithful

end
