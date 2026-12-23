/-
Sections of the adjoint bundle and constant potentials of the product of the torus with units.
-/
import Canon.Lemmas.ChernSimons.CircleTorus
import Canon.Lemmas.ChernSimons.PhaseTransport
import Canon.Lemmas.ChernSimons.UnitsTorusGauge
import Canon.Lemmas.Gauge.FormAlongMap
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.PullbackPath

/-!
# The product of the torus with the units of an algebra

On `T² × Rˣ` a linear map `L : ℝ² → R` is the potential of a connection with the curvature `[L, L]`.
A function `f : T² → R` gives the section `g⁻¹ f g` of the adjoint bundle; that of a constant `c` is
the velocity of the multiplications by a path of units with the derivative `c`, and moves the
potential `L` along the commutator `[L, c]`.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.constant`: the connection of a constant potential.
* `FurtherTheorems.ChernSimonsMomentMap.conjSection`: the section of a function.
* `FurtherTheorems.ChernSimonsMomentMap.hasVelocity_leftMul`: the velocity of multiplications.
* `FurtherTheorems.ChernSimonsMomentMap.variation_constant`: the infinitesimal action.
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open ChernSimons ChernSimons.UnitsTorus ChernSimons.UnitsGauge
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] PrincipalBundle.rightMulAction

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The connection of a constant potential. -/
abbrev constant (L : Plane →L[ℝ] R) : (torusUnits R).Connection :=
  ofPotential (fun _ => L) contMDiff_const

/-- The section at one, on the plane. -/
def oneSection (z : Plane) : (torusUnits R).bundle.E :=
  (FlatTorus.proj z, 1)

/-- The section is smooth. -/
theorem contMDiff_oneSection : ContMDiff (𝓡 2) (torusUnits R).IQ ∞ (oneSection (R := R)) :=
  (FlatTorus.contMDiff_proj ∞).prodMk contMDiff_const

/-- The derivative of the section. -/
theorem mfderiv_oneSection (z v : Plane) :
    (mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) z v : Plane × R) = (v, 0) := by
  have h : mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) z =
      (mfderiv (𝓡 2) (𝓡 2) FlatTorus.proj z).prod
        (mfderiv (𝓡 2) 𝓘(ℝ, R) (fun _ : Plane => (1 : Rˣ)) z) :=
    mfderiv_prodMk ((FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_const
  rw [h, FlatTorus.mfderiv_proj, mfderiv_const]
  rfl

/-- The projection of a vector along the section at one. -/
theorem mfderiv_proj_oneSection (z w : Plane) :
    (mfderiv (torusUnits R).IQ (𝓡 2) (torusUnits R).bundle.proj (oneSection z)
      ((w, 0) : Plane × R) : Plane) = w := by
  erw [mfderiv_fst]
  rfl

/-- The value of a constant potential along the section at one. -/
theorem constant_apply_oneSection (L : Plane →L[ℝ] R) (p w : Plane) :
    @id R ((constant L).1 (oneSection p)
      (mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) p w)) = L w := by
  have h : @id R (form (fun _ => L) ((FlatTorus.proj p, 1) : (product R).E)
      (mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) p w)) =
    @id R (form (fun _ => L) ((FlatTorus.proj p, 1) : (product R).E) ((w, 0) : Plane × R)) :=
    congrArg (fun x : Plane × R => @id R (form (fun _ => L)
      ((FlatTorus.proj p, 1) : (product R).E) x)) (mfderiv_oneSection p w)
  refine h.trans ((form_apply _ _ ((w, 0) : Plane × R)).trans ?_)
  simp

/-- The curvature of a constant potential along the section at one is the commutator. -/
theorem curvatureForm_constant (L : Plane →L[ℝ] R) (z u v : Plane) :
    @id R (LieGroup.curvatureForm 𝓘(ℝ, R) (torusUnits R).IQ (constant L).1 (oneSection z)
      ((u, 0) : Plane × R) ((v, 0) : Plane × R)) = L u * L v - L v * L u := by
  have h := LieGroup.curvatureForm_mfderiv (I := 𝓘(ℝ, R)) (G := Rˣ) (I' := (torusUnits R).IQ)
    (X := (torusUnits R).bundle.E) (Θ := (constant L).1) (constant L).2.contMDiff
    (r := oneSection (R := R)) (p₀ := z) (contMDiff_oneSection (R := R) z) u v
  refine (congrArg₂ (fun a b : Plane × R => @id R (LieGroup.curvatureForm 𝓘(ℝ, R)
    (torusUnits R).IQ (constant L).1 (oneSection z) a b)) (mfderiv_oneSection z u).symm
      (mfderiv_oneSection z v).symm).trans ((congrArg (@id R) h).trans ?_)
  have hd : ∀ w w' : Plane, fderiv ℝ (fun p : Plane => @id R ((constant L).1 (oneSection p)
      (mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) p w))) z w' = 0 := fun w w' => by
    rw [funext fun p => constant_apply_oneSection L p w, fderiv_const_apply]
    rfl
  have hl := (Units.lie_eq_mul_sub_mul (𝕜 := ℝ) (R := R)
    ((constant L).1 (oneSection z) (mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) z u))
    ((constant L).1 (oneSection z) (mfderiv (𝓡 2) (torusUnits R).IQ (oneSection (R := R)) z v)))
  rw [constant_apply_oneSection, constant_apply_oneSection] at hl
  refine (congrArg₂ (fun a b : R => a + b)
    (congrArg₂ (fun a b : R => a - b) (hd v u) (hd u v)) hl).trans ?_
  rw [sub_self, zero_add]

/-- A two-form of the torus with the constant value `r` at the coordinate vectors has the integral
`r`. -/
theorem chainIntegral_eq_of_const
    {β : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ}
    (h : ∀ x, β x ![(EuclideanSpace.single 0 1 : Plane), (EuclideanSpace.single 1 1 : Plane)] = r)
    (y : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2) :
    Manifold.chainIntegral (𝓡 2) β y.chain = r := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : (b : Fin 2 → Plane) = ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
    funext i
    fin_cases i <;> simp [b]
  have e : β = fun x => show TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ from r • CircleTorus.area := by
    funext x
    let B : Plane [⋀^Fin 2]→L[ℝ] ℝ := β x
    have h1 := B.toAlternatingMap.eq_smul_basis_det b
    have h2 : B b = r := (congrArg B hb).trans (h x)
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (DFunLike.congr_fun h1 v).trans ?_
    exact congrArg (fun s : ℝ => s * b.det v) h2
  have hs : Manifold.IsSmoothForm (𝓡 2) β := by
    rw [e]
    exact (FlatTorus.isSmoothForm_iff _).2 contDiff_const
  rw [CircleTorus.chainIntegral_eq_square hs y, e]
  exact CircleTorus.chainIntegral_square r

/-- The section `g⁻¹ f g` of the adjoint bundle. -/
def conjSection (f : FlatTorus 2 → R) (q : (torusUnits R).bundle.E) :
    GroupLieAlgebra 𝓘(ℝ, R) Rˣ :=
  show R from ((q.2⁻¹ : Rˣ) : R) * f q.1 * (q.2 : R)

/-- The section of a smooth function is smooth. -/
theorem contMDiff_conjSection {f : FlatTorus 2 → R} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, R) ∞ f) :
    ContMDiff (torusUnits R).IQ 𝓘(ℝ, R) ∞ fun q => @id R (conjSection f q) := by
  have hm : ContDiff ℝ ∞ fun y : R × R × R => y.1 * y.2.1 * y.2.2 :=
    (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).mul (contDiff_snd.comp contDiff_snd)
  exact hm.contMDiff.comp ((Units.contMDiff_val.comp contMDiff_snd.inv).prodMk_space
    ((hf.comp contMDiff_fst).prodMk_space (Units.contMDiff_val.comp contMDiff_snd)))

/-- The section is equivariant. -/
theorem conjSection_smul (f : FlatTorus 2 → R) (g : Rˣ) (q : (torusUnits R).bundle.E) :
    conjSection f (op g • q) = LieGroup.adjoint 𝓘(ℝ, R) Rˣ g⁻¹ (conjSection f q) := by
  refine Eq.trans ?_ (LieGroup.adjoint_units_apply g⁻¹ (conjSection f q)).symm
  show (((q.2 * g)⁻¹ : Rˣ) : R) * f q.1 * ((q.2 * g : Rˣ) : R) =
    ((g⁻¹ : Rˣ) : R) * (((q.2⁻¹ : Rˣ) : R) * f q.1 * (q.2 : R)) * (((g⁻¹)⁻¹ : Rˣ) : R)
  simp only [mul_inv_rev, Units.val_mul, inv_inv, mul_assoc]

/-- The value of the section of a constant at one. -/
theorem conjSection_oneSection (c : R) (z : Plane) :
    @id R (conjSection (fun _ => c) (oneSection z)) = c := by
  show (((1 : Rˣ)⁻¹ : Rˣ) : R) * c * ((1 : Rˣ) : R) = c
  simp

/-- The multiplications by a smooth path of units from one with the derivative `c` are a path of
gauge transformations with the velocity `g⁻¹ c g`. -/
theorem hasVelocity_leftMul {h : ℝ → Rˣ} (hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R) ∞ h) (h0 : h 0 = 1)
    {c : R} (hc : HasDerivAt (fun t => (h t : R)) c 0) :
    HasVelocity (P := torusUnits R) (fun t => leftMul (fun _ => h t) contMDiff_const)
      (conjSection fun _ => c) := by
  refine ⟨?_, fun q => Prod.ext rfl ?_, fun q => ?_⟩
  · exact (contMDiff_fst.comp contMDiff_snd).prodMk
      ((hs.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd))
  · show h 0 * q.2 = q.2
    rw [h0, one_mul]
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) (fun t => h t * q.2) 0 :=
      (hs.mul contMDiff_const).mdifferentiableAt (by simp)
    have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) q.1 (0 : ℝ)).prodMk h1.hasMFDerivAt
    refine (congrArg (fun L : ℝ →L[ℝ] Plane × R => L 1) h2.mfderiv).trans
      (Eq.trans ?_ (mfderiv_orbit_product q _).symm)
    refine Prod.ext rfl ?_
    have h3 := Units.mfderiv_val_comp_apply h1 (1 : ℝ)
    have h4 : HasDerivAt (fun t => ((h t * q.2 : Rˣ) : R)) (c * q.2) 0 := hc.mul_const _
    rw [mfderiv_eq_fderiv, h4.hasFDerivAt.fderiv] at h3
    refine h3.trans ((one_smul ℝ (c * (q.2 : R))).trans ?_)
    show c * (q.2 : R) = (q.2 : R) * (((q.2⁻¹ : Rˣ) : R) * c * (q.2 : R))
    rw [← mul_assoc, Units.mul_inv_cancel_left]

/-- The variation of a constant potential. -/
def constVariation (M : Plane →L[ℝ] R) : (torusUnits R).Variation :=
  ⟨form (fun _ => M) - form (fun _ => 0), form_sub_mem_direction contMDiff_const contMDiff_const⟩

/-- The value of the variation along the section at one. -/
theorem constVariation_apply (M : Plane →L[ℝ] R) (z v : Plane) :
    @id R ((constVariation M).1 (oneSection z) ((v, 0) : Plane × R)) = M v := by
  refine (form_sub_apply (fun _ => M) (fun _ => 0) _ ((v, 0) : Plane × R)).trans ?_
  simp [oneSection]

/-- The derivative of a path of gauge transformations with the velocity `g⁻¹ c g` on a constant
potential is the commutator with `c`. -/
theorem variation_constant {Φ : ℝ → (torusUnits R).Gauge} {γ : ℝ → (torusUnits R).Connection}
    [FiniteDimensional ℝ R] {c : R}
    (hΦ : HasVelocity Φ (conjSection fun _ => c))
    (hγ : ∀ t, (torusUnits R).IsPullback (Φ t) (γ t) (γ 0))
    {L : Plane →L[ℝ] R} (hL : γ 0 = constant L) {a : (torusUnits R).Variation}
    (ha : (torusUnits R).HasVariation γ 0 1 a) (z v : Plane) :
    @id R (a.1 (oneSection z) ((v, 0) : Plane × R)) = L v * c - c * L v := by
  refine (hΦ.variation_eq hγ ha (oneSection z) ((v, 0) : Plane × R)).trans ?_
  have h1 : (mfderiv (torusUnits R).IQ 𝓘(ℝ, R) (fun q => @id R (conjSection (fun _ => c) q))
      (oneSection z) ((v, 0) : Plane × R) : R) = 0 := by
    have h := mfderiv_comp_apply (g := fun q : (torusUnits R).bundle.E =>
      @id R (conjSection (fun _ => c) q)) (f := oneSection (R := R)) z
      ((contMDiff_conjSection contMDiff_const).mdifferentiableAt (by simp))
      (contMDiff_oneSection.mdifferentiableAt (by simp)) v
    rw [show (fun q : (torusUnits R).bundle.E => @id R (conjSection (fun _ => c) q)) ∘
      oneSection (R := R) = fun _ => c from funext fun z => conjSection_oneSection c z,
      mfderiv_const] at h
    exact (congrArg (fun x : Plane × R => (mfderiv (torusUnits R).IQ 𝓘(ℝ, R)
      (fun q => @id R (conjSection (fun _ => c) q)) (oneSection z) x : R))
        (mfderiv_oneSection z v).symm).trans h.symm
  have h2 : @id R ((γ 0).1 (oneSection z) ((v, 0) : Plane × R)) = L v := by
    rw [hL]
    exact (congrArg (fun x : Plane × R => @id R ((constant L).1 (oneSection z) x))
      (mfderiv_oneSection z v).symm).trans (constant_apply_oneSection L z v)
  refine (congrArg₂ (fun a b : R => a + b) h1 (Units.lie_eq_mul_sub_mul (𝕜 := ℝ) (R := R)
    ((γ 0).1 (oneSection z) ((v, 0) : Plane × R))
      (conjSection (fun _ => c) (oneSection z)))).trans ?_
  rw [h2, conjSection_oneSection]
  exact zero_add (L v * c - c * L v)

end FurtherTheorems.ChernSimonsMomentMap
