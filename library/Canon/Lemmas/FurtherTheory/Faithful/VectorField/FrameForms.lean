/-
Families of twisted one-forms in the frame of the connection forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConnectionFrame
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GaugeFamily

/-!
# Forms in a connection frame

Over holomorphic coordinates of the irreducible locus the connection forms give a frame of the
twisted holomorphic one-forms.  Along a holomorphic map to the coordinates, the antiholomorphic
derivative of a family of forms is that of its coefficients, up to an exact form and the commutator
with an antiholomorphic connection.

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.exists_cderiv_eq`.
-/

open Complex Matrix Set Filter Function Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The derivative of a linear combination with variable coefficients. -/
theorem cderiv_sum_smul {X W ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype ι] {ξ : X × X} {x : X} {c : ι → X → ℂ}
    {f : ι → X → W} (hc : ∀ i, DifferentiableAt ℝ (c i) x) (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    cderiv ξ (fun y => ∑ i, c i y • f i y) x =
      ∑ i, cderiv ξ (c i) x • f i x + ∑ i, c i x • cderiv ξ (f i) x := by
  have h : fderiv ℝ (fun y => ∑ i, c i y • f i y) x = _ := (HasFDerivAt.fun_sum
    fun i (_ : i ∈ Finset.univ) => (hc i).hasFDerivAt.fun_smul (hf i).hasFDerivAt).fderiv
  simp only [cderiv, h, _root_.sum_apply, _root_.add_apply, _root_.smul_apply, Finset.smul_sum,
    ContinuousLinearMap.smulRight_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

/-- The derivative `∂/∂z` of a linear combination. -/
theorem dz_sum_smul {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype ι] (c : ι → ℂ)
    {f : ι → ℂ → W} {z : ℂ} (hf : ∀ i, DifferentiableAt ℝ (f i) z) :
    dz (fun w => ∑ i, c i • f i w) z = ∑ i, c i • dz (f i) z := by
  simp only [← (cderiv_eq_dz _ _).1]
  rw [cderiv_sum_smul (fun i => differentiableAt_const (c i)) hf]
  simp [cderiv_const]

/-- Antiholomorphic derivatives of composites with a holomorphic map to coordinates. -/
theorem cderiv_comp_holomorphic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : V → Fin m → ℂ} {a : V} (hs : DifferentiableAt ℂ s a) {f : (Fin m → ℂ) → W}
    (hf : DifferentiableAt ℝ f (s a)) (v : V) :
    cderiv (v, I • v) (fun b => f (s b)) a = ∑ l, (2 * conj (fderiv ℂ s a v l)) •
      cderiv (conjVector (holVector (Pi.single l 1))) f (s a) := by
  rw [cderiv_comp_of_hasFDerivAt hf (hs.hasFDerivAt.restrictScalars ℝ)]
  have h1 : cderiv (fderiv ℂ s a v, I • fderiv ℂ s a v) f (s a) =
      (2 : ℂ) • dBar (fderiv ℂ s a v) f (s a) := by
    simp [cderiv, wirtinger]
  simp only [(cderiv_holVector _ _ _).2, mul_smul, ← Finset.smul_sum, ← dBar_eq_sum, ← h1]
  simp

/-- Sums of affine sections. -/
theorem IsAffineSection.sum {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
    {ι : Type*} {t : Finset ι} {c : ι → Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    {P : ι → ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : ∀ i ∈ t, IsAffineSection h ρ (c i) (P i)) :
    IsAffineSection h ρ (∑ i ∈ t, c i) fun z => ∑ i ∈ t, P i z :=
  ⟨ContDiffOn.sum fun i hi => (hP i hi).contDiffOn, fun x z hz => by
    rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (hP i hi).apply_moebius x z hz⟩

/-- Adjoints of affine sections. -/
theorem IsAffineSection.star {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
    {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {P : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hP : IsAffineSection h ρ c P) : IsAffineSection h ρ (Star.star c) fun z => Star.star (P z) :=
  ⟨(starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.comp_contDiffOn hP.contDiffOn,
    fun x z hz => by
      rw [hP.apply_moebius x z hz, star_add, star_mul, star_mul, star_star, mul_assoc]
      rfl⟩

/-- The logarithmic derivatives of a family of unitary matrices along conjugate vectors. -/
theorem star_logVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → IrreducibleRep g n d} {p : E} (hF : IsSmoothFamilyAt 𝓘(ℝ, E) F p) (ξ : E × E) :
    star (logVariation F ξ p) = -logVariation F (conjVector ξ) p := by
  funext x
  have hd := (hF.contDiffAt_matrix (FreeGroup.of x)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun q => star ((F q).holonomy (FreeGroup.of x))) p :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).differentiableAt.comp p hd
  have h1 := cderiv_mul (ξ := conjVector ξ) hd hd'
  simp only [(F _).holonomy_mul_star] at h1
  rw [cderiv_const, cderiv_star hd, conjVector_conjVector] at h1
  rw [Pi.star_apply, Pi.neg_apply, logVariation, logVariation, star_mul, star_star]
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

namespace IsConnectionFrame

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {F : (Fin m → ℂ) → IrreducibleRep g n d}
  {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hB : IsConnectionFrame h F U B)

include hB

theorem isAffineSection {r : Fin m → ℂ} (hr : r ∈ U) (l : Fin m) :
    IsAffineSection h (F r) (logVariation F (holVector (Pi.single l 1)) r) fun z => B l (r, z) :=
  ⟨(hB.contDiffOn l).comp (f := fun z => (r, z)) (by fun_prop) fun z hz => ⟨hr, hz⟩,
    fun x z hz => by rw [hB.apply_moebius l r hr x z hz, logVariation, (cderiv_holVector _ _ _).1]⟩

theorem isAffineSection_neg_star {r : Fin m → ℂ} (hr : r ∈ U) (l : Fin m) :
    IsAffineSection h (F r) (logVariation F (conjVector (holVector (Pi.single l 1))) r)
      fun z => -star (B l (r, z)) := by
  have h1 := (hB.isAffineSection hr l).star.const_smul (-1)
  rw [star_logVariation (hB.isSmoothFamilyAt r hr)] at h1
  simpa using h1

/-- The negatives of the adjoints of the connection forms are antiholomorphic on the surface. -/
theorem dz_neg_star {r : Fin m → ℂ} (hr : r ∈ U) (l : Fin m) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dz (fun z => -star (B l (r, z))) z = 0 := by
  have h1 := hB.cderiv_star_eq l (p := (r, z)) ⟨hr, hz⟩
  rw [cderiv_conj_barVector ((hB.contDiffAt_star l ⟨hr, hz⟩).differentiableAt (by simp))] at h1
  have h2 := (dz_const_smul (-1) ((hB.isAffineSection hr l).star.differentiableAt hz)).1
  rw [h1, smul_zero] at h2
  simpa using h2

/-- **The antiholomorphic derivative of a family of forms** along a holomorphic map `s` to the
coordinates is that of the coefficients, up to an exact form and a commutator. -/
theorem exists_cderiv_eq {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) {s : V → Fin m → ℂ} {a : V}
    (hs : DifferentiableAt ℂ s a) (ha : s a ∈ U) {τ : V → Fin m → ℂ} (hτ : DifferentiableAt ℝ τ a)
    (v : V) : ∃ K N : ℂ → Matrix (Fin n) (Fin n) ℂ, IsAffineSection h (F (s a)) 0 K ∧
      IsAffineSection h (F (s a)) (logVariation (fun b => F (s b)) (v, I • v) a) N ∧
      (∀ z ∈ upperHalfPlaneSet, dz N z = 0) ∧ ∀ z ∈ upperHalfPlaneSet,
        cderiv (v, I • v) (fun b => ∑ k, τ b k • form B k (s b, z)) a =
          ∑ k, cderiv (v, I • v) (fun b => τ b k) a • form B k (s a, z) + dz K z +
            (N z * ∑ k, τ a k • form B k (s a, z) - (∑ k, τ a k • form B k (s a, z)) * N z) := by
  set c : Fin m → ℂ := fun l => 2 * conj (fderiv ℂ s a v l) with hc
  have hF := hB.isSmoothFamilyAt (s a) ha
  have hK : ∀ l k, IsAffineSection h (F (s a)) 0 fun z => mixedCurvature B l k (s a, z) :=
    fun l k => ⟨fun z hz => ((hB.contDiffAt_mixedCurvature l k
      (⟨ha, hz⟩ : (s a, z) ∈ U ×ˢ upperHalfPlaneSet)).comp z
        (f := fun z => (s a, z)) (by fun_prop)).contDiffWithinAt, fun x z hz => by
      rw [← hι, Pi.zero_apply, zero_add]
      exact hB.mixedCurvature_moebius hι l k ha (FreeGroup.of x) hz⟩
  have hN := fun l => hB.isAffineSection_neg_star ha l
  refine ⟨fun z => ∑ k, τ a k • ∑ l, c l • mixedCurvature B l k (s a, z),
    fun z => ∑ l, c l • -star (B l (s a, z)), ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := IsAffineSection.sum (t := Finset.univ) fun k _ => (IsAffineSection.sum
      (t := Finset.univ) fun l _ => (hK l k).const_smul (c l)).const_smul (τ a k)
    simpa using h1
  · have h1 := IsAffineSection.sum (t := Finset.univ) fun l _ => (hN l).const_smul (c l)
    convert h1 using 1
    funext x
    rw [Finset.sum_apply]
    simp only [logVariation, Pi.smul_apply]
    rw [cderiv_comp_holomorphic hs
      ((hF.contDiffAt_matrix (FreeGroup.of x)).differentiableAt (by simp)), Finset.sum_mul]
    simp only [smul_mul_assoc, hc]
  · rw [dz_sum_smul c fun l => (hN l).differentiableAt hz]
    exact Finset.sum_eq_zero fun l _ => by rw [hB.dz_neg_star ha l hz, smul_zero]
  · have hp : (s a, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨ha, hz⟩
    have hf := fun k => (hB.contDiffAt_form k hp).differentiableAt (by simp)
    have hf' : ∀ k, DifferentiableAt ℝ (fun r => form B k (r, z)) (s a) := fun k =>
      DifferentiableAt.comp (g := form B k) (f := fun r => (r, z)) (s a) (hf k) (by fun_prop)
    have key : ∀ k, cderiv (v, I • v) (fun b => form B k (s b, z)) a = ∑ l, c l •
        (dz (fun z => mixedCurvature B l k (s a, z)) z +
          (form B k (s a, z) * star (B l (s a, z)) - star (B l (s a, z)) * form B k (s a, z))) :=
      fun k => by
        rw [cderiv_comp_holomorphic hs (hf' k)]
        refine Finset.sum_congr rfl fun l _ => congrArg (c l • ·) ?_
        rw [← cderiv_paramVector (hf k), ← cderiv_conj_barVector
          ((hB.contDiffAt_mixedCurvature l k hp).differentiableAt (by simp)),
          hB.cderiv_mixedCurvature l k hp, sub_add_cancel]
    have hfs : ∀ k, DifferentiableAt ℝ (fun b => form B k (s b, z)) a := fun k =>
      (hf' k).comp a (hs.restrictScalars ℝ)
    have hd := fun k l => (hK l k).differentiableAt hz
    have hd' : ∀ k, DifferentiableAt ℝ (fun z => ∑ l, c l • mixedCurvature B l k (s a, z)) z :=
      fun k => DifferentiableAt.fun_sum fun l _ => (hd k l).const_smul (c l)
    rw [cderiv_sum_smul (fun k => differentiableAt_pi.1 hτ k) hfs, dz_sum_smul _ hd', add_assoc]
    simp only [dz_sum_smul c (hd _), key, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_sub,
      Finset.sum_sub_distrib, neg_mul, mul_neg, smul_neg, Finset.sum_neg_distrib,
      smul_comm (c _) (τ a _)]
    rw [Finset.sum_comm (f := fun l k => τ a k • c l • (form B k (s a, z) * star (B l (s a, z))))]
    abel

end IsConnectionFrame

end FurtherTheory.Faithful
