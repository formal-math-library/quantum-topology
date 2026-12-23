/-
Functions with a given pole whose periods are the derivative of a family of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.RealPeriods
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods

/-!
# Principal parts and deformations of representations

The representations in `SU(N)` with a given central value at the relator near an irreducible one,
multiplied with the characters of the surface group, are a smooth family.  Every principal part at
the marked point, with values in the endomorphisms of the flat bundle, is that of a function whose
periods are the logarithmic derivative of the family in some direction.

## Main definition

* `LaszloRoute.chartValue`: the values of the family at the generators.

## Main result

* `LaszloRoute.exists_pole_of_deformation`
-/

noncomputable section

open Complex Filter Set Topology Metric FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ} {d : ZMod N}

/-- The points of a chart of the moduli space with the angles of a character. -/
abbrev ChartParam (g N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (moduliDim g N)) × (Fin g × Fin 2 → ℝ)

/-- The values at the generators of the family of representations in `U(N)` over a chart of the
moduli space. -/
def chartValue (c : ModuliChart g N d) (y : ChartParam g N) (x : Fin g × Fin 2) :
    Matrix (Fin N) (Fin N) ℂ :=
  exp (y.2 x * I) • (c.family y.1).holonomy (FreeGroup.of x)

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {c : ModuliChart g N d}
  {u₀ : EuclideanSpace ℝ (Fin (moduliDim g N))} {r : ℝ}

/-- The family over a chart is smooth. -/
theorem contDiffAt_chartValue (hu : u₀ ∈ c.target) (τ : Fin g × Fin 2 → ℝ) (x : Fin g × Fin 2) :
    ContDiffAt ℝ ∞ (fun y => chartValue c y x) (u₀, τ) := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ChartParam g N => exp (y.2 x * I)) (u₀, τ) := by
    have h1 : ContDiff ℝ ∞ fun y : ChartParam g N =>
        (y.2 x : ℂ) := ofRealCLM.contDiff.comp (by fun_prop)
    exact (h1.mul contDiff_const).cexp.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z => (c.family z).holonomy (FreeGroup.of x)) u₀ :=
    (c.contDiffAt_family u₀ hu x).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (values_tuple _ x).symm)
  exact h1.smul (ContDiffAt.comp (u₀, τ) (f := Prod.fst)
    (g := fun z => (c.family z).holonomy (FreeGroup.of x)) h2 contDiffAt_fst)

/-- The values of the family are unitary. -/
theorem chartValue_mem_unitaryGroup (c : ModuliChart g N d) (y : ChartParam g N)
    (x : Fin g × Fin 2) : chartValue c y x ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have h1 : exp (y.2 x * I) * conj (exp (y.2 x * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
  rw [Matrix.mem_unitaryGroup_iff, chartValue, star_smul, smul_mul_smul_comm,
    IrreducibleRep.holonomy_mul_star, RCLike.star_def, h1, one_smul]

/-- The values of the family without a character. -/
theorem chartValue_zero (u : EuclideanSpace ℝ (Fin (moduliDim g N))) (x : Fin g × Fin 2) :
    chartValue c (u, 0) x = (c.family u).holonomy (FreeGroup.of x) := by
  simp [chartValue]

/-- The derivative of the family along a curve. -/
theorem fderiv_chartValue (hu : u₀ ∈ c.target) {p : ℝ → EuclideanSpace ℝ (Fin (moduliDim g N))}
    {y : EuclideanSpace ℝ (Fin (moduliDim g N))} (hp0 : p 0 = u₀) (hp : HasDerivAt p y 0)
    (hγ : IsSmoothRepCurve fun t => c.family (p t)) (τ : Fin g × Fin 2 → ℝ) (x : Fin g × Fin 2) :
    fderiv ℝ (fun y => chartValue c y x) (u₀, 0) (y, τ) * star (chartValue c (u₀, 0) x) =
      velocity (fun t => c.family (p t)) (FreeGroup.of x) + (τ x * I) • 1 := by
  subst hp0
  have h1 : HasDerivAt (fun t : ℝ => (p t, t • τ)) (y, τ) 0 := by
    simpa using hp.prodMk ((hasDerivAt_id (0 : ℝ)).smul_const τ)
  have h2 := ((contDiffAt_chartValue hu 0 x).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h3 := hasDerivAt_pi.1 (hasDerivAt_values hγ) x
  have h4 : HasDerivAt (fun t : ℝ => exp ((t • τ) x * I)) (τ x * I) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => ((t • τ) x : ℂ) * I) (τ x * I) 0 := by
      have h6 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (τ x : ℂ)).mul_const I
      simpa using h6
    simpa using h5.cexp
  have h5 := h2.unique ((h4.smul h3).congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp only [values_tuple]
    rfl))
  have h6 : (c.family (p 0)).holonomy (FreeGroup.of x) *
      star ((c.family (p 0)).holonomy (FreeGroup.of x)) = 1 := IrreducibleRep.holonomy_mul_star _ _
  have h7 : (tuple (c.family (p 0)) x).1 = (c.family (p 0)).holonomy (FreeGroup.of x) :=
    values_tuple _ x
  rw [h5, chartValue_zero, h7, values_tuple, zero_smul, Pi.zero_apply, ofReal_zero, zero_mul,
    exp_zero, one_smul, add_mul, mul_assoc, smul_mul_assoc, h6, mul_one]

variable [NeZero N]

/-- Every skew cocycle is, up to a coboundary, the logarithmic derivative of the family. -/
theorem exists_direction (hu : u₀ ∈ c.target)
    {C : FreeGroup (Fin g × Fin 2) → Matrix (Fin N) (Fin N) ℂ} (hC : ∀ w, star (C w) = -C w)
    (hCm : ∀ v w, C (v * w) = C v +
      (c.family u₀).holonomy v * C w * star ((c.family u₀).holonomy v))
    (hC0 : C (FreeGroup.mk (surfaceWord g)) = 0) :
    ∃ (y : ChartParam g N) (X : Matrix (Fin N) (Fin N) ℂ), ∀ x, C (FreeGroup.of x) =
        fderiv ℝ (fun y => chartValue c y x) (u₀, 0) y *
          star (chartValue c (u₀, 0) x) +
        (X - chartValue c (u₀, 0) x * X *
          star (chartValue c (u₀, 0) x)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hm := c.toModuli_family u₀ hu
  have hρ : (c.family u₀).toModuli ∈ c.source := hm ▸ c.map_target hu
  have hF : c.toOpenPartialHomeomorph (c.family u₀).toModuli = u₀ := by
    rw [hm]
    exact c.right_inv hu
  obtain ⟨T, -, hT0, hT⟩ := c.exists_surjective_coordMap hρ (congrArg c.family hF)
  -- the trace-free part of the cocycle
  let t : FreeGroup (Fin g × Fin 2) → ℂ := fun w => (C w).trace / N
  have ht : ∀ w, conj (t w) = -t w := fun w => by
    have h1 : conj (C w).trace = -(C w).trace := by
      rw [← Matrix.trace_neg, ← hC]
      exact (Matrix.trace_conjTranspose _).symm
    simp only [t, map_div₀, h1, map_natCast, neg_div]
  have hU : ∀ w A, ((c.family u₀).holonomy w * A * star ((c.family u₀).holonomy w)).trace =
      A.trace := fun w A => by
    rw [Matrix.trace_mul_cycle, mul_eq_one_comm.1 ((c.family u₀).holonomy_mul_star w), one_mul]
  let C₀ : (c.family u₀).tangentCocycles := ⟨fun w => C w - t w • 1, fun w => ⟨by
    rw [star_sub, hC, star_smul, star_one, RCLike.star_def, ht]
    module, by
    simp only [t, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    field_simp
    simp⟩, fun v w => by
    have h1 : t (v * w) = t v + t w := by
      simp only [t, hCm, Matrix.trace_add, hU, add_div]
    simp only [h1, hCm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      (c.family u₀).holonomy_mul_star]
    module, by simp [t, hC0]⟩
  obtain ⟨p, hp0, hp, hγ⟩ := exists_curve_of_isSmoothFamilyAt (F := c.family) (p := u₀)
    (eventually_of_mem (c.open_target.mem_nhds hu) fun y hy => c.isSmoothFamilyAt hy) (T C₀)
  have h0 : c.family (p 0) = c.family u₀ := congrArg c.family hp0
  have hTv : T (hγ.velocityCocycle h0) = T C₀ := by
    refine (hT _ hγ h0).unique (hp.congr_of_eventuallyEq ?_)
    filter_upwards [hp.continuousAt.eventually (hp0.symm ▸ c.open_target.mem_nhds hu :
      ∀ᶠ y in 𝓝 (p 0), y ∈ c.target)] with t ht
    rw [c.toModuli_family _ ht]
    exact c.right_inv ht
  obtain ⟨X, -, -, hX⟩ := (hT0 (C₀ - hγ.velocityCocycle h0)).1 (by rw [map_sub, hTv, sub_self])
  refine ⟨(T C₀, fun x => (t (FreeGroup.of x)).im), X, fun x => ?_⟩
  have h1 : ((t (FreeGroup.of x)).im : ℂ) * I = t (FreeGroup.of x) := by
    have h2 := congrArg re (ht (FreeGroup.of x))
    rw [conj_re, neg_re] at h2
    exact Complex.ext (by simp; linarith) (by simp)
  have h2 : C (FreeGroup.of x) - t (FreeGroup.of x) • 1 -
      velocity (fun t => c.family (p t)) (FreeGroup.of x) = _ := hX (FreeGroup.of x)
  rw [fderiv_chartValue hu hp0 hp hγ, chartValue_zero, ← h2, h1]
  abel

/-- **Principal parts and deformations.** -/
theorem exists_pole_of_deformation (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hr : IsMarkedDisc (mirrorHom h) r) (hu : u₀ ∈ c.target) {E : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hE : DifferentiableOn ℂ E (ball 0 r \ {0})) :
    ∃ (y : ChartParam g N) (α β : ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ z ∈ offMarked (mirrorHom h), DifferentiableAt ℂ α z) ∧
      (∀ x, ∀ z ∈ offMarked (mirrorHom h), α (moebius (mirrorHom h (PresentedGroup.of x)) z) =
        fderiv ℝ (fun y => chartValue c y x) (u₀, 0) y *
          star (chartValue c (u₀, 0) x) +
        chartValue c (u₀, 0) x * α z *
          star (chartValue c (u₀, 0) x)) ∧
      DifferentiableOn ℂ β (ball 0 r) ∧ ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → α (I + s) = E s + β s := by
  have hpc := isProperCocompact_mirrorHom hg hh
  set ρ := c.family u₀ with hρ
  have : Nonempty (Fin N × Fin N) := ⟨0, 0⟩
  let K : EuclideanSpace ℂ (Fin N × Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N × Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => toVec (star (toVec.symm v))
        map_add' := fun v w => by rw [map_add, star_add, map_add]
        map_smul' := fun a v => by
          rw [← Complex.coe_smul, map_smul, star_smul, map_smul, RCLike.star_def, conj_ofReal,
            Complex.coe_smul, RingHom.id_apply] }
  have hKA : ∀ A, K (toVec A) = toVec (star A) := fun A => rfl
  have hRA : ∀ w A, adjointRep ρ (PresentedGroup.mk _ w) (toVec A) =
      toVec (ρ.holonomy w * A * star (ρ.holonomy w)) := adjointRep_mk ρ
  have hE' : DifferentiableOn ℂ (fun s => toVec (E s)) (ball 0 r \ {0}) :=
    (LinearMap.toContinuousLinearMap
      (toVec (n := N)).toLinearMap).differentiable.comp_differentiableOn hE
  have hK : ∀ (a : ℂ) v, K (a • v) = conj a • K v := fun a v => by
    obtain ⟨A, rfl⟩ := toVec.surjective v
    rw [← map_smul, hKA, star_smul, map_smul, hKA, RCLike.star_def]
  have hKR : ∀ γ v, K (adjointRep ρ γ v) = adjointRep ρ γ (K v) := fun γ v => by
    obtain ⟨A, rfl⟩ := toVec.surjective v
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [hRA, hKA, hKA, hRA, star_mul, star_mul, star_star, mul_assoc]
  obtain ⟨α, β, C, hα, hαe, hC, hβ, hαβ⟩ := exists_pole_of_real (R := adjointRep ρ) hpc hr hK
    (fun v => by
      obtain ⟨A, rfl⟩ := toVec.surjective v
      rw [hKA, hKA, star_star]) hKR hE'
  -- the periods are a cocycle
  have hI : ∃ z, z ∈ offMarked (mirrorHom h) := by
    obtain ⟨s, hs, h0⟩ : ∃ s ∈ ball (0 : ℂ) r, s ≠ 0 := ⟨(r / 2 : ℝ), by
      simpa [abs_of_pos hr.pos] using hr.pos, by simpa using hr.pos.ne'⟩
    exact ⟨I + s, hr.sdiff_subset ⟨by simpa using hs, by simpa using h0⟩⟩
  obtain ⟨z₀, hz₀⟩ := hI
  have hCm : ∀ γ δ, C (γ * δ) = C γ + adjointRep ρ γ (C δ) := fun γ δ => by
    have h1 := hαe (γ * δ) z₀ hz₀
    rw [map_mul, moebius_mul _ _ hz₀.1, hαe γ _ (moebius_mem_offMarked δ hz₀), hαe δ z₀ hz₀,
      map_add, map_mul, ← add_assoc] at h1
    exact (add_right_cancel h1).symm
  let C' : FreeGroup (Fin g × Fin 2) → Matrix (Fin N) (Fin N) ℂ := fun w =>
    toVec.symm (C (PresentedGroup.mk _ w))
  have hC' : ∀ w, toVec (C' w) = C (PresentedGroup.mk _ w) := fun w => toVec.apply_symm_apply _
  have hC1 : ∀ w, star (C' w) = -C' w := fun w => toVec.injective (by
    rw [← hKA, map_neg, hC', hC])
  have hC2 : ∀ v w, C' (v * w) = C' v + ρ.holonomy v * C' w * star (ρ.holonomy v) := fun v w =>
    toVec.injective (by rw [map_add, ← hRA, hC', hC', hC', map_mul, hCm])
  have hC3 : C' (FreeGroup.mk (surfaceWord g)) = 0 := toVec.injective (by
    have h1 := hCm 1 1
    rw [mul_one, map_one] at h1
    rw [hC', PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))), map_zero]
    exact left_eq_add.1 h1)
  obtain ⟨y, X, hX⟩ := exists_direction hu hC1 hC2 hC3
  let S : EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap toVec.symm.toLinearMap
  refine ⟨y, fun z => S (α z) - X, fun s => S (β s) - X, fun z hz => ?_, fun x z hz => ?_, ?_,
    fun s hs h0 => ?_⟩
  · exact (S.differentiableAt.comp z (hα z hz)).sub_const X
  · obtain ⟨A, hA⟩ := toVec.surjective (α z)
    have h1 : S (α (moebius (mirrorHom h (PresentedGroup.of x)) z)) =
        C' (FreeGroup.of x) +
          ρ.holonomy (FreeGroup.of x) * A * star (ρ.holonomy (FreeGroup.of x)) := by
      rw [hαe _ z hz, ← hA, map_add]
      exact congrArg _ (congrArg S (hRA (FreeGroup.of x) A))
    have h2 : S (α z) = A := by rw [← hA]; rfl
    beta_reduce
    rw [h1, h2, hX, chartValue_zero, mul_sub, sub_mul]
    abel
  · exact (S.differentiable.comp_differentiableOn hβ).sub_const X
  · beta_reduce
    rw [hαβ s hs h0, map_add, add_sub_assoc]
    rfl

end LaszloRoute

end
