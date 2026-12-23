/-
For the Hopf object of a finite-dimensional Hopf algebra, Kuperberg's rule for Hopf objects gives
the scalars of his rule for Hopf algebras.
-/
import Canon.Kuperberg.FramedObject
import Canon.Kuperberg.FramedInvariant
import Canon.Lemmas.Hopf.FGObject
import Canon.Lemmas.Kuperberg.ObjectContraction
import Canon.Lemmas.Kuperberg.ObjectDiagramValue
import Canon.Lemmas.Kuperberg.ObjectFramedValue
import Canon.Lemmas.Kuperberg.TiltInverse
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The rule for the Hopf object of a Hopf algebra and the rule for the Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field `k` and `Q` a system of integrals of
its Hopf object in the category of finite-dimensional vector spaces. The right integral and the
right cointegral of `Q` are the form and the vector of a normalised pair of right integrals of
`A`. Only these two enter Kuperberg's rule: the twisted integrals and cointegrals and the maps
of the crossings of `Q` are those of the pair, so the scalar of a framed diagram for `Q` is its
scalar for `A`.

## Main results

* `Kuperberg.Integrals.exists_integralPair`: the pair of a system of integrals.
* `Kuperberg.Integrals.isCodeValue_fg_iff`: the scalar of a code for `Q` is the framed
  contraction of the code for the pair.
* `Kuperberg.Integrals.IsDiagramValue.isFramedValue_fg`,
  `Kuperberg.Integrals.IsFramedValue.isFramedManifoldValue_fg`: a scalar of a framed diagram,
  and a value of a framed manifold, for `Q` is one for `A`.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MonObj ComonObj HopfObj

universe u

namespace Kuperberg

open Hopf Coalgebra HopfAlgebra WithConv

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- The powers of the vector of an element are the vectors of the powers of the element. -/
theorem elementPow_fgVector_eq (a : A) (n : ℕ) :
    elementPow (fgVector (k := k) a) n = fgVector (a ^ n) := by
  induction n with
  | zero =>
    ext : 1
    refine LinearMap.ext_ring ?_
    change algebraMap k A 1 = (1 : k) • a ^ 0
    simp
  | succ n ih =>
    change (λ_ (𝟙_ _)).inv ≫ (fgVector a ⊗ₘ elementPow (fgVector a) n) ≫ μ = _
    rw [ih]
    ext : 1
    refine LinearMap.ext_ring ?_
    change ((1 : k) • a) * ((1 : k) • a ^ n) = (1 : k) • a ^ (n + 1)
    simp [pow_succ']

/-- The convolution powers of the form of a linear form are the forms of its convolution
powers. -/
theorem formPow_fgForm_eq (f : A →ₗ[k] k) (n : ℕ) :
    formPow (fgForm f) n = fgForm ((toConv f ^ n).ofConv) := by
  induction n with
  | zero =>
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    change Coalgebra.counit x = ((1 : WithConv (A →ₗ[k] k))).ofConv x
    simp [LinearMap.convOne_def]
  | succ n ih =>
    change Δ ≫ (fgForm f ⊗ₘ formPow (fgForm f) n) ≫ (λ_ _).hom = _
    rw [ih, pow_succ']
    ext : 1
    refine LinearMap.ext fun (x : A) => ?_
    refine LinearMap.congr_fun (f := (TensorProduct.lid k k).toLinearMap)
      (g := LinearMap.mul' k k) (TensorProduct.ext' fun a b => ?_) _
    simp

/-- The integer powers of the antipode of the Hopf object of `A` are the endomorphisms of the
integer powers of the antipode of `A`. -/
theorem endZPow_fgObject_antipode (n : ℤ) :
    endZPow (Y := (Hopf.fgObject k A).X) 𝒮[(Hopf.fgObject k A).X] n =
      fgEnd ((antipodeEquiv k A ^ n : A ≃ₗ[k] A).toLinearMap) := by
  cases n with
  | ofNat n =>
    change fgEnd (antipodeEquiv k A).toLinearMap ^ n = _
    rw [fgEnd_pow]
    congr 1
    exact (map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := A))
      (antipodeEquiv k A) n).symm
  | negSucc n =>
    change Ring.inverse (fgEnd (antipodeEquiv k A).toLinearMap) ^ (n + 1) = _
    rw [ringInverse_fgEnd, fgEnd_pow, zpow_negSucc, ← inv_pow]
    congr 1
    exact (map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := A))
      (antipodeEquiv k A)⁻¹ (n + 1)).symm

namespace Integrals

variable (Q : Integrals (Hopf.fgObject k A).X)

/-- The right integral and the right cointegral of a system of integrals of the Hopf object of
`A` are the form and the vector of a normalised pair of right integrals of `A`. -/
theorem exists_integralPair :
    ∃ P : IntegralPair k A,
      Q.rightIntegral = fgForm P.integral ∧ Q.rightCointegral = fgVector P.cointegral := by
  obtain ⟨f, hf⟩ := exists_eq_fgForm Q.rightIntegral
  obtain ⟨e, he⟩ := exists_eq_fgVector Q.rightCointegral
  have h1 := Q.comul_rightIntegral
  have h2 := Q.rightCointegral_mul
  have h3 := Q.rightCointegral_rightIntegral
  rw [hf] at h1
  rw [he] at h2
  rw [hf, he] at h3
  exact ⟨⟨(f, e), (comul_fgForm_whiskerRight_iff f).1 h1, (fgVector_whiskerRight_mul_iff e).1 h2,
    (fgVector_comp_fgForm_eq_id_iff e f).1 h3⟩, hf, he⟩

variable {Q} {P : IntegralPair k A} (hμ : Q.rightIntegral = fgForm P.integral)
  (he : Q.rightCointegral = fgVector P.cointegral)

include hμ he in
/-- The phase element of the system is the vector of the phase element of the pair. -/
theorem phase_fg : Q.phase = fgVector (phaseElement P) := by
  rw [phase, hμ, he]
  ext : 1
  refine LinearMap.ext_ring ?_
  change TensorProduct.rid k A (P.integral.lTensor A (Coalgebra.comul ((1 : k) • P.cointegral))) =
    (1 : k) • phaseElement P
  rw [one_smul, one_smul]
  rfl

include hμ he in
/-- The dual phase element of the system is the form of the dual phase element of the pair. -/
theorem dualPhase_fg : Q.dualPhase = fgForm (Kuperberg.dualPhase P) := by
  rw [dualPhase, hμ, he]
  ext : 1
  refine LinearMap.ext fun (x : A) => ?_
  change P.integral (x * ((1 : k) • P.cointegral)) = Kuperberg.dualPhase P x
  rw [one_smul]
  rfl

include hμ he in
/-- The twisted integrals of the system are the forms of the twisted integrals of the pair. -/
theorem twistedIntegral_fg (m : ℤ) :
    Q.twistedIntegral m = fgForm (Kuperberg.twistedIntegral P m) := by
  have h : Q.phasePow m = fgVector (phaseElementPow P m) := by
    cases m with
    | ofNat m =>
      change elementPow Q.phase m = _
      rw [phase_fg hμ he, elementPow_fgVector_eq]
      rfl
    | negSucc m =>
      change elementPow (Q.phase ≫ fgEnd (antipode k)) (m + 1) = _
      rw [phase_fg hμ he, fgVector_comp_fgEnd, elementPow_fgVector_eq]
      rfl
  rw [twistedIntegral, h, hμ]
  ext : 1
  refine LinearMap.ext fun (x : A) => ?_
  change P.integral (x * ((1 : k) • phaseElementPow P m)) = Kuperberg.twistedIntegral P m x
  rw [one_smul]
  rfl

include hμ he in
/-- The twisted cointegrals of the system are the vectors of the twisted co-integrals of the
pair. -/
theorem twistedCointegral_fg (m : ℤ) :
    Q.twistedCointegral m = fgVector (Kuperberg.twistedCointegral P m) := by
  have h : Q.dualPhasePow m = fgForm (Kuperberg.dualPhasePow P m) := by
    cases m with
    | ofNat m =>
      change formPow Q.dualPhase m = _
      rw [dualPhase_fg hμ he, formPow_fgForm_eq]
      rfl
    | negSucc m =>
      change formPow (fgEnd (antipode k) ≫ Q.dualPhase) (m + 1) = _
      rw [dualPhase_fg hμ he, fgEnd_comp_fgForm, formPow_fgForm_eq]
      rfl
  rw [twistedCointegral, h, he]
  ext : 1
  refine LinearMap.ext_ring ?_
  change TensorProduct.rid k A ((Kuperberg.dualPhasePow P m).lTensor A
    (Coalgebra.comul ((1 : k) • P.cointegral))) = (1 : k) • Kuperberg.twistedCointegral P m
  rw [one_smul, one_smul]
  rfl

include hμ he in
/-- The endomorphisms of the crossings of the system are those of the pair. -/
theorem crossing_fg (n t : ℤ) : Q.crossing n t = fgEnd (crossingMap P n t) := by
  have hT : Q.tilt = fgEnd (Kuperberg.tilt P) := by
    rw [tilt, endZPow_fgObject_antipode, dualPhase_fg hμ he]
    change fgEnd _ * coadjointEnd (fgForm (Kuperberg.dualPhase P))
      (fgEnd (antipode k) ≫ fgForm (Kuperberg.dualPhase P)) = _
    rw [fgEnd_comp_fgForm]
    change fgEnd _ * fgEnd (coadjoint _ _) = _
    rw [fgEnd_mul]
    congr 1
  have hTt : endZPow Q.tilt t = fgEnd (tiltPow P t) := by
    rw [hT]
    cases t with
    | ofNat m =>
      change fgEnd (Kuperberg.tilt P) ^ m = _
      rw [fgEnd_pow]
      rfl
    | negSucc m =>
      change Ring.inverse (fgEnd (Kuperberg.tilt P)) ^ (m + 1) = _
      have h := ringInverse_fgEnd (LinearEquiv.ofLinearMap (Kuperberg.tilt P) (tiltInv P)
        (tilt_comp_tiltInv P) (tiltInv_comp_tilt P))
      change Ring.inverse (fgEnd (Kuperberg.tilt P)) = fgEnd (tiltInv P) at h
      rw [h, fgEnd_pow]
      rfl
  rw [crossing, endZPow_fgObject_antipode, hTt, fgEnd_mul]
  rfl

include hμ he in
/-- The scalar of the numbers of a framed diagram for the system is the framed contraction of
these numbers for the pair, when every crossing stands once on the lower and once on the upper
circles. -/
theorem isCodeValue_fg_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι k A) {g c : ℕ}
    (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ)
    (hl : ∀ x, ((List.ofFn fun i => (lower i).2).flatten).count x = 1)
    (hu : ∀ x, ((List.ofFn fun j => (upper j).2).flatten).count x = 1) (z : k) :
    IsDiagramValue.IsCodeValue Q.typed k lower upper n t z ↔
      ∃ el mu : Fin g → ℤ,
        (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
        (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
        z = framedContraction b P (List.ofFn fun i => (el i, (lower i).2))
          (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  rw [isCodeValue_typed_iff,
    and_iff_right (List.perm_iff_count.2 fun x => (hl x).trans (hu x).symm)]
  refine exists_congr fun el => exists_congr fun mu => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have hflat : ∀ (w : Fin g → ℤ) (l : Fin g → ℝ × List (Fin c)),
      (List.ofFn fun i => (w i, (l i).2)).flatMap Prod.snd =
        (List.ofFn fun i => (l i).2).flatten := by
    intro w l
    rw [List.flatMap_def, List.map_ofFn]
    rfl
  rw [contraction_fg_eq_smul b Q (Kuperberg.twistedCointegral P) (Kuperberg.twistedIntegral P)
    (crossingMap P) (twistedCointegral_fg hμ he) (twistedIntegral_fg hμ he) (crossing_fg hμ he)
    _ _ (fun x => n x + 1) t]
  · have key : contraction b
        ((List.ofFn fun i => (el i, (lower i).2)).map fun c =>
          (Kuperberg.twistedCointegral P c.1, c.2))
        ((List.ofFn fun j => (mu j, (upper j).2)).map fun c =>
          (Kuperberg.twistedIntegral P c.1, c.2))
        (fun x => crossingMap P (n x + 1) (t x)) =
      framedContraction b P (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
      rfl
    rw [key]
    exact smul_id_tensorUnit_bijective.1.eq_iff
  · intro x
    rw [hflat el lower]
    exact hl x
  · intro x
    rw [hflat mu upper]
    exact hu x

variable {B : Type*} [TopologicalSpace B]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

variable (Q) in
/-- A scalar of a framed Heegaard diagram for a system of integrals of the Hopf object of `A` is
a scalar of the diagram for `A`. -/
theorem IsDiagramValue.isFramedValue_fg {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {z : k} (h : IsDiagramValue Q.typed k o F H₁ H₂ α β z) :
    Kuperberg.IsFramedValue k A o F H₁ H₂ α β z := by
  obtain ⟨P, hμ, he⟩ := Q.exists_integralPair
  obtain ⟨hc, hb, c, lower, upper, n, t, hcode, hz⟩ := isDiagramValue_iff.1 h
  have hH := isHeegaardCode_of_isFramedHeegaardCode hcode
  obtain ⟨el, mu, h1, h2, h3⟩ := (isCodeValue_fg_iff hμ he (Module.finBasis k A) lower upper n t
    hH.count_lower hH.count_upper z).1 hz
  exact ⟨hc, hb, P, _, Module.finBasis k A, c, lower, upper, n, t, el, mu, hcode, h1, h2, h3⟩

variable (Q) in
/-- A value of a framed manifold for a system of integrals of the Hopf object of `A` is a value
of the framed manifold for `A`. -/
theorem IsFramedValue.isFramedManifoldValue_fg {z : k} (h : Q.IsFramedValue k o F z) :
    IsFramedManifoldValue k A o F z := by
  obtain ⟨F', g, H₁, H₂, α, β, hF, hP, hD⟩ := isFramedValue_iff.1 h
  obtain ⟨-, -, -, c, lower, upper, n, t, -, hcode, -⟩ := id hD
  exact ⟨F', g, H₁, H₂, α, β, (isHeegaardCode_of_isFramedHeegaardCode hcode).1, hF, hP,
    IsDiagramValue.isFramedValue_fg Q hD⟩

end Integrals

end Kuperberg
