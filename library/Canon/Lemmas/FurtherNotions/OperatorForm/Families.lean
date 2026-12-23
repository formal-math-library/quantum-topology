/-
Smooth families of vector fields on the moduli space over the tangent bundle of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Existence
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.FurtherNotions.HitchinFormula.Exists
import Canon.Lemmas.FurtherNotions.OperatorForm.Products

/-!
# Hitchin's operators and smooth families of vector fields

The operator of Hitchin's formula at a tangent vector of Teichmüller space is a sum of products of
covariant derivatives along vector fields on the moduli space, with terms of order one and zero.
These fields are smooth in the coordinates of the point and of the tangent vector, and the term of
order zero is the derivative of a potential.

## Main definitions

* `FurtherNotions.OperatorForm.variationField`: the fields of the terms of order two.
* `FurtherNotions.OperatorForm.firstOrderField`: the field of the terms of order one.

## Main result

* `FurtherNotions.OperatorForm.exists_apply_eq_sum`: Hitchin's operators in terms of these fields.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open FurtherNotions.ExplicitFormula FurtherNotions.HitchinFormula
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.OperatorForm

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {V Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)

include hF

/-- A family of vector fields is smooth when the differentials of the functions of a frame are
smooth on it. -/
theorem contMDiff_family_of_frame {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Z : P × irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (h : letI := Q.charted; ∀ j, ContMDiff (𝓘(ℝ, P).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : P × irreducibleModuli g n d => Q.dFunction (H j) q.2 (Z q)) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓘(ℝ, P).prod (𝓡 (moduliDim g n))) (𝓡 (moduliDim g n)).tangent ∞
      fun q : P × irreducibleModuli g n d =>
        (⟨q.2, Z q⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  let := Q.isManifold
  have h1 := fun q₀ : P × irreducibleModuli g n d => Manifold.contMDiffAt_sum_along Finset.univ
    (contMDiff_snd q₀) fun j (_ : j ∈ Finset.univ) => Manifold.contMDiffAt_smul_along (h j q₀)
      (((hF.contMDiff_dual j).comp contMDiff_snd) q₀)
  refine ContMDiff.congr h1 fun q => ?_
  exact congrArg (Bundle.TotalSpace.mk q.2) (hF.sum_smul_dual q.2 (Z q)).symm

variable (C) in
/-- The complex structures of the points of Teichmüller space carry smooth families of vector fields
to smooth families. -/
theorem contMDiff_dFunction_complexStructure_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {y : P → EuclideanSpace ℝ (Fin N)} (hy : ContDiff ℝ ∞ y)
    {Z : P × irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (h : letI := Q.charted; ∀ j, ContMDiff (𝓘(ℝ, P).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : P × irreducibleModuli g n d => Q.dFunction (H j) q.2 (Z q)) (j : Fin r) :
    letI := Q.charted
    ContMDiff (𝓘(ℝ, P).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : P × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift (y q.1)) (C.isTeichmullerPoint_lift _) q.2 (Z q)) := by
  let := Q.charted
  let := Q.isManifold
  refine (contMDiff_finsetSum fun l (_ : l ∈ Finset.univ) => (h l).mul
    ((contMDiff_complexStructure_dual (C := C) hF l j).comp
      ((hy.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))).congr fun q => ?_
  obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q)
    (C.isTeichmullerPoint_lift (y q.1)) q.2
  have h2 := congrArg (fun v => rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) q.2 (J v))
    (hF.sum_smul_dual q.2 (Z q))
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  simp only [hJ] at h2
  exact h2.symm

omit hF in
variable (Q C Y) in
/-- The field `J'Y_i` for the variation `J'` of the complex structure at the point `z.1` of the
coordinate space of Teichmüller space along the vector `z.2`. -/
def variationField (i : Fin r) (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (m : irreducibleModuli g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  ∑ a, z.2 a • coordVariation Q C z.1 a m (Y i m)

/-- The functions of a frame have smooth derivatives along the fields `J'Y_i`. -/
theorem contMDiff_dFunction_variationField (i j : Fin r) : letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n)))
      𝓘(ℝ) ∞ fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
        irreducibleModuli g n d => Q.dFunction (H j) q.2 (variationField Q C Y i q.1 q.2) := by
  let := Q.charted
  let := Q.isManifold
  refine (contMDiff_finsetSum fun a (_ : a ∈ Finset.univ) => ContMDiff.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_snd).contMDiff).comp contMDiff_fst)
    ((contMDiff_coordVariation hF (contMDiff_complexStructure_dual (C := C) hF) a i j).comp
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))).congr fun q => ?_
  exact (map_sum (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) q.2) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)

variable (C) in
/-- The coefficients of the parts of type `(1, 0)` of the Hamiltonian fields are smooth families. -/
theorem contMDiff_frameCoeff_family (i j : Fin r) : letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => frameCoeff Q
        (fun m => Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) m) (V i) (Y j)
          q.2 := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ m v, curvatureMap Q m (V i m) v = Q.dFunction (H i) m v :=
    fun m v => hF.form_hamiltonian i m v
  have h2 : ∀ (q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d) v,
      curvatureMap Q q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (V i q.2)) v =
      -Q.dFunction (H i) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 v) := fun q v =>
    ((congrArg (2 * Real.pi * ·) ((form_complexStructure_comm (C.isTeichmullerPoint_lift q.1) q.2 _
      v).trans (form_swap q.2 _ _))).trans (mul_neg _ _)).trans (congrArg Neg.neg (h1 _ _))
  have h3 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d =>
        Q.dFunction (H i) q.2 (Y j q.2) :=
    (contMDiff_mfderiv_apply (hF.contMDiff_function i) (hF.contMDiff_dual j)).comp contMDiff_snd
  have hr : ∀ {f : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d → ℝ},
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞ f →
        ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
          fun q => (f q : ℂ) := fun hf => Complex.ofRealCLM.contMDiff.comp hf
  refine (contMDiff_complex_mul (contMDiff_const (c := (2 : ℂ)⁻¹)) ((hr h3).add
    (contMDiff_complex_mul (contMDiff_const (c := Complex.I))
      (hr (contMDiff_complexStructure_dual (C := C) hF j i))))).congr fun q => ?_
  simp only [frameCoeff, partOneZero, h1, h2, Pi.add_apply]
  push_cast
  ring

variable {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}

omit hF in
variable (Q C V Y φ) in
/-- The coefficients of the terms of order one in Hitchin's formula. -/
def firstOrderCoeff (i : Fin r) (y : EuclideanSpace ℝ (Fin N)) (m : irreducibleModuli g n d) : ℂ :=
  letI := Q.charted
  ∑ j, fieldDeriv (V j) (frameCoeff Q
    (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m) (V i) (Y j)) m +
      Q.dFunction (φ y) m (V i m)

/-- The coefficients of the terms of order one are smooth families. -/
theorem contMDiff_firstOrderCoeff (hφ : letI := Q.charted;
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2) (i : Fin r) :
    letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d =>
        firstOrderCoeff Q C V Y φ i q.1 q.2 := by
  let := Q.charted
  let := Q.isManifold
  exact (contMDiff_finsetSum fun j _ => contMDiff_fieldDeriv_family
    (contMDiff_frameCoeff_family C hF i j) (hF.contMDiff_hamiltonian j)).add
      (Complex.ofRealCLM.contMDiff.comp
        (contMDiff_fieldDeriv_family hφ (hF.contMDiff_hamiltonian i)))

omit hF in
variable (Q C V Y φ) in
/-- The field of the terms of order one in Hitchin's formula. -/
def firstOrderField (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (m : irreducibleModuli g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  ∑ i, ((firstOrderCoeff Q C V Y φ i z.1 m).re • variationField Q C Y i z m +
    (firstOrderCoeff Q C V Y φ i z.1 m).im • Q.complexStructure (C.lift z.1)
      (C.isTeichmullerPoint_lift z.1) m (variationField Q C Y i z m))

/-- The functions of a frame have smooth derivatives along the field of the terms of order one. -/
theorem contMDiff_dFunction_firstOrderField (hφ : letI := Q.charted;
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2) (j : Fin r) :
    letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n)))
      𝓘(ℝ) ∞ fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
        irreducibleModuli g n d => Q.dFunction (H j) q.2 (firstOrderField Q C V Y φ q.1 q.2) := by
  let := Q.charted
  let := Q.isManifold
  have h0 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)).prod
      (𝓡 (moduliDim g n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) ∞
        fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ×
          irreducibleModuli g n d => (q.1.1, q.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h1 := fun i => (contMDiff_firstOrderCoeff (C := C) hF hφ i).comp h0
  have h2 := fun i => contMDiff_dFunction_variationField (C := C) hF i
  refine (contMDiff_finsetSum fun i (_ : i ∈ Finset.univ) =>
    ((Complex.reCLM.contMDiff.comp (h1 i)).mul (h2 i j)).add
      ((Complex.imCLM.contMDiff.comp (h1 i)).mul
        (contMDiff_dFunction_complexStructure_family C hF contDiff_fst (h2 i) j))).congr fun q => ?_
  refine (map_sum (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) q.2) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_add, map_smul, map_smul]
  rfl

/-- **Hitchin's operators are sums of products** of covariant derivatives along vector fields of
type `(1, 0)`, with terms of order one and zero. -/
theorem exists_apply_eq_sum (hφ : letI := Q.charted;
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hFφ : ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m) {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : IsFormulaFamily Q k F u) {a : ℝ}
    (ha : a = -(4 * ((k : ℝ) + ricciConstant n d))⁻¹)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)}
    (hz : z = (C.coord (c t), C.dcoord (c t) (markingVelocity c t))) :
    ∃ f, IsPotentialVariation IsSmoothMarkingCurve
        (fun c hc t => Q.complexStructure (c t) (hc.1 t)) Q.complexStructureVariation
          (fun h m => k * a * φ (C.coord h) m) c hc t f ∧
      ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
        ∑ i, partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k (fun q =>
            partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q)) (Q.covAlong k s q)
              (variationField Q C Y i z (Q.projIrr q))) p) (a • V i (Q.projIrr p)) +
          partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p)
            (a • firstOrderField Q C V Y φ z (Q.projIrr p)) +
          Complex.I * f (Q.projIrr p) * s p := by
  let := Q.charted
  let := Q.isManifold
  have hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m :=
    fun h h' e => complexStructure_congr Q e
  have hD := differentiable_complexStructure hF (contMDiff_complexStructure_dual (C := C) hF)
  have hA : ∀ i m, variationField Q C Y i z m = Q.complexStructureVariation c hc t m (Y i m) :=
    fun i m => by
      rw [complexStructureVariation_eq_sum hC hD hc t, variationField, hz]
  obtain ⟨G, f, c', hc', hG, hct, hrot, hf, hval⟩ := hu c hc t
  refine ⟨fun m => -Complex.I * (4 * k * a * f m), ⟨c', hc', hct, fun m => ⟨hrot m, ?_⟩⟩,
    fun s hs p => ?_⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := hf m
    have h1 : ∀ {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {x : ℝ}, IsSmoothMarkingCurve c →
        HasDerivAt (fun τ => F (c τ) m) x t →
          HasDerivAt (fun τ => k * a * φ (C.coord (c τ)) m) (2 * k * a * x) t := fun hc hx =>
      (hx.const_mul (2 * k * a : ℝ)).congr_of_eventuallyEq (.of_forall fun τ => by
        simp only [← hFφ _ (hc.1 τ) m]
        ring)
    refine ⟨_, _, h1 hc hx, h1 hc' hy, ?_⟩
    beta_reduce
    rw [hxy]
    push_cast
    ring
  · refine (hval s hs p r _ _ W (isHamiltonianDecomposition_frame hc t hF hG p)).trans
      ((hitchinFormulaValue_eq_sum hc t hF _ hs (F (c t)) (f (Q.projIrr p)) p).trans ?_)
    have h1 : ∀ m v, 2 * Q.dFunction (F (c t)) m v = Q.dFunction (φ (C.coord (c t))) m v :=
      fun m v => by
      have h2 : F (c t) = fun m => 2⁻¹ * φ (C.coord (c t)) m := funext fun m => by
        rw [← hFφ _ (hc.1 t) m, inv_mul_cancel_left₀ two_ne_zero]
      have h3 : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (φ (C.coord (c t))) := hφ.comp
        (f := fun m : irreducibleModuli g n d => (C.coord (c t), m))
          (contMDiff_const.prodMk contMDiff_id)
      have h4 : Q.dFunction (F (c t)) m v = 2⁻¹ * Q.dFunction (φ (C.coord (c t))) m v := by
        rw [h2]
        exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L v)
          ((ContinuousLinearMap.mul ℝ ℝ 2⁻¹).hasMFDerivAt.comp m
            (h3.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [h4, mul_inv_cancel_left₀ two_ne_zero]
    have h2 : ∀ i, ∑ j, fieldDeriv (V j)
        (frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j)) (Q.projIrr p) +
          2 * Q.dFunction (F (c t)) (Q.projIrr p) (V i (Q.projIrr p)) =
        firstOrderCoeff Q C V Y φ i z.1 (Q.projIrr p) := fun i => by
      rw [firstOrderCoeff, hz, ← h1,
        funext fun m => complexStructure_eq_lift (C := C) hC (hc.1 t) m]
      push_cast
      rfl
    have h3 : ∀ {s : IrrTotal Q → ℂ}, s ∈ Q.smoothSections k → ∀ v,
        partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p) (a • v) =
          a * partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p) v :=
      fun {s} hs v => by
      obtain ⟨α, hα⟩ := exists_covAlong_eq hs p
      obtain ⟨ℓ, hℓ, -⟩ := exists_linearForm (Q := Q) (hc.1 t) (Q.projIrr p) α.toLinearMap
      rw [hα]
      exact (hℓ _).symm.trans ((map_smul ℓ a v).trans (congrArg (a • ·) (hℓ v)))
    have h4 : partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p)
        (firstOrderField Q C V Y φ z (Q.projIrr p)) =
      ∑ i, firstOrderCoeff Q C V Y φ i z.1 (Q.projIrr p) *
        partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p)
          (Q.complexStructureVariation c hc t (Q.projIrr p) (Y i (Q.projIrr p))) := by
      obtain ⟨α, hα⟩ := exists_covAlong_eq hs p
      obtain ⟨ℓ, hℓ, hℓJ⟩ := exists_linearForm (Q := Q) (hc.1 t) (Q.projIrr p) α.toLinearMap
      rw [hα]
      refine (hℓ _).symm.trans ((map_sum ℓ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
      have h5 : Q.complexStructure (C.lift z.1) (C.isTeichmullerPoint_lift z.1) (Q.projIrr p) =
          Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) := by
        rw [hz]
        exact (complexStructure_eq_lift (C := C) hC (hc.1 t) _).symm
      rw [map_add, map_smul, map_smul, h5, hℓJ, hA]
      refine Eq.trans ?_ (congrArg (_ * ·) (hℓ _))
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, mul_comm _ Complex.I,
        mul_comm Complex.I, Complex.re_add_im]
    have h5 := fun i => h3 (partOneZero_covAlong_variation_mem hc t hF hs i) (V i (Q.projIrr p))
    simp only [h2, hA, h3 hs, h4, h5]
    have h6 : -(4 * ((k : ℂ) + ricciConstant n d))⁻¹ = a := by rw [ha]; push_cast; rfl
    rw [h6, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (4 * k * a * f (Q.projIrr p) * s p) * Complex.I_sq

end FurtherNotions.OperatorForm

end
