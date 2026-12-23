import Canon.Bridge.Proofs.Gauge.Connection
import Canon.Geometry.Manifold.ChernSimons.Action.Widening.FurtherChecks2
import Canon.Lemmas.Gauge.KirkKlassen.Family

/-!
# The Chern–Simons three-form

The official three-form `ChernSimons.csForm tr A` is that of a gauge field `A = Σ A^a T_a` with
coefficients relative to the generators `T_a` of a trace. In a matrix realisation `ρ` of the
trace, `A` becomes a form with values in matrices. When this is the form of a connection `B` in the
sense of `Gauge.Connection`, the official form is `Gauge.Connection.csFormOf` for the trace and the
coefficient `2 / 3`, and its real part is `Gauge.Connection.csForm (2 / 3)`. Every connection with
values in the complex span of the generators arises from one gauge field. The density
`Canon.chernSimonsDensity` in coordinates and the density `Gauge.csDensity` on a vector space are
the same form on coordinate vectors.

## Main results

* `csFormOf_traceCLM_eq`, `csForm_eq`: the form of a connection.
* `existsUnique_gaugeField`: the gauge field of a connection.
* `chernSimonsDensity_eq`: the density in coordinates.
* `csDensity_eq`, `csDensity_univ_eq`: the density on a vector space.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open Set Filter ChernSimons

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.ChernSimonsForm

section Derivative

variable {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℝ 𝔸]

/-- The exterior derivative of the coefficients of a smooth one-form `η`, given by a linear map
`L`. -/
theorem dForm_eq (L : 𝔸 →L[ℝ] ι → ℝ) {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) {β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)}
    (hβ : ∀ x v, β x v = L (η x ![v])) (x : M) (v z : TangentSpace (𝓡 3) x) :
    dForm β x v z = L (Manifold.extDeriv (𝓡 3) η x ![v, z]) := by
  refine Eq.trans ?_ (congrArg (fun ζ : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] (ι → ℝ) => ζ ![v, z])
    (Manifold.extDeriv_comp_continuousLinearMap L hη x))
  have h : (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
      (0 : Fin 1) (β ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) =ᶠ[𝓝 (extChartAt (𝓡 3) x x)]
      Manifold.formInChartB (𝓡 3) x fun y => L.compContinuousAlternatingMap (η y) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    refine ContinuousAlternatingMap.ext fun w => ?_
    have h' := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
      (x₀ := x) (x := (extChartAt (𝓡 3) x).symm y)
      (extChartAt_source (𝓡 3) x ▸ (extChartAt (𝓡 3) x).map_target hy)
    rw [(𝓡 3).range_eq_univ, mfderivWithin_univ, (extChartAt (𝓡 3) x).right_inv hy] at h'
    refine (hβ _ _).trans (congrArg L (congrArg _ (funext fun i => ?_)))
    rw [Subsingleton.elim i 0]
    exact DFunLike.congr_fun h' (w 0)
  change extDeriv _ _ _ = extDerivWithin _ _ _ _
  rw [h.extDeriv_eq, (𝓡 3).range_eq_univ, extDerivWithin_univ]
  rfl

end Derivative

attribute [local instance] LieRing.ofAssociativeRing

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {tr : GaugeTrace 𝔤 ι} {ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ}

omit [Fintype ι] in
/-- The square of the sign of a generator is one. -/
theorem sign_mul_sign (tr : GaugeTrace 𝔤 ι) (a : ι) :
    (tr.form (tr.basis a) (tr.basis a) : ℂ) * tr.form (tr.basis a) (tr.basis a) = 1 := by
  rcases tr.isOrthonormal.1 a with h | h <;> simp [h]

/-- The trace with a generator recovers the coefficients of a combination of the generators. -/
theorem sign_mul_trace (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace) (c : ι → ℂ) (a : ι) :
    tr.form (tr.basis a) (tr.basis a) *
      ((∑ b, c b • ρ (tr.basis b)) * ρ (tr.basis a)).trace = c a := by
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_eq_single a]
  · rw [smul_mul_assoc, Matrix.trace_smul, ← hρ, smul_eq_mul, mul_left_comm, sign_mul_sign, mul_one]
  · intro b _ hb
    rw [smul_mul_assoc, Matrix.trace_smul, ← hρ, tr.isOrthonormal.2 hb, Complex.ofReal_zero,
      smul_zero]
  · exact fun h => (h (Finset.mem_univ a)).elim

/-- The quadratic term of the official form. -/
theorem sum_quadratic (p : ι → ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, ∑ b, (tr.form (tr.basis a) (tr.basis b) : ℂ) *
        (p a * (tr.form (tr.basis b) (tr.basis b) * (D * ρ (tr.basis b)).trace)) =
      ((∑ a, p a • ρ (tr.basis a)) * D).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_left_comm,
    ← mul_assoc _ _ (Matrix.trace _), sign_mul_sign, one_mul, Matrix.trace_mul_comm]
  · intro b _ hb
    rw [tr.isOrthonormal.2 hb.symm, Complex.ofReal_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ a)).elim

/-- The cubic term of the official form. -/
theorem sum_cubic (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace) (p q r : ι → ℂ) :
    ∑ a, ∑ b, ∑ c, (tr.form ⁅tr.basis a, tr.basis b⁆ (tr.basis c) : ℂ) * p a * q b * r c =
      ((∑ a, p a • ρ (tr.basis a)) * ((∑ b, q b • ρ (tr.basis b)) * ∑ c, r c • ρ (tr.basis c) -
        (∑ c, r c • ρ (tr.basis c)) * ∑ b, q b • ρ (tr.basis b))).trace := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ (α := ι))
    (f := fun c b => r c • ρ (tr.basis c) * q b • ρ (tr.basis b)), ← Finset.sum_sub_distrib,
    Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← FurtherChecks2.form_lie, hρ, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  simp only [smul_mul_smul_comm, mul_comm (r c), ← smul_sub, Matrix.trace_smul, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- The coefficients relative to the generators, as a continuous linear map. -/
theorem exists_coefficients (tr : GaugeTrace 𝔤 ι) (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ) :
    ∃ f : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ι → ℂ, ∀ X a,
      f X a = tr.form (tr.basis a) (tr.basis a) * (X * ρ (tr.basis a)).trace :=
  ⟨LinearMap.toContinuousLinearMap (LinearMap.pi fun a => (tr.form (tr.basis a) (tr.basis a)) •
    (Matrix.traceLinearMap (Fin n) ℝ ℂ ∘ₗ LinearMap.mulRight ℝ (ρ (tr.basis a)))),
    fun _ _ => Complex.real_smul⟩

/-- A connection with values in the complex span of the generators is the matrix form of exactly one
gauge field. -/
theorem existsUnique_gaugeField (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace)
    (B : Gauge.Connection (𝓡 3) M G)
    (hB : ∀ x v, B x ![v] ∈ Submodule.span ℂ (range fun a => ρ (tr.basis a))) :
    ∃! A : GaugeField ι M, ∀ x v, B x ![v] = ∑ a, A.coeff x v a • ρ (tr.basis a) := by
  obtain ⟨f, hf⟩ := exists_coefficients tr ρ
  let b : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] ι → ℂ := fun x =>
    f ∘L (ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (B x)
  have hb : ∀ x v, b x v = f (B x ![v]) := fun x v =>
    congrArg (fun w => f (B x w)) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  refine ⟨⟨fun x => ContinuousLinearMap.pi fun a =>
      Complex.reCLM ∘L ContinuousLinearMap.proj a ∘L b x,
    fun x => ContinuousLinearMap.pi fun a =>
      Complex.imCLM ∘L ContinuousLinearMap.proj a ∘L b x⟩, fun x v => ?_, fun A hA => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hB x v)
    rw [← hc]
    refine Finset.sum_congr rfl fun a _ => congrArg (· • ρ (tr.basis a)) ?_
    change c a = ((b x v a).re : ℂ) + Complex.I * (b x v a).im
    rw [mul_comm, Complex.re_add_im, hb, hf, ← hc, sign_mul_trace hρ]
  · have h : ∀ x v a, b x v a = A.coeff x v a := fun x v a => by
      rw [hb, hf, hA, sign_mul_trace hρ]
    obtain ⟨w, e⟩ := A
    congr 1 <;> funext x <;> ext v a
    · simpa [GaugeField.coeff] using (congrArg Complex.re (h x v a)).symm
    · simpa [GaugeField.coeff] using (congrArg Complex.im (h x v a)).symm

variable (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace)
  {A : GaugeField ι M} {B : Gauge.Connection (𝓡 3) M G}
  (hB : ∀ x v, B x ![v] = ∑ a, A.coeff x v a • ρ (tr.basis a))

include hρ hB

/-- The exterior derivatives of the coefficients of a gauge field are traces. -/
theorem dForm_add_eq (x : M) (v z : TangentSpace (𝓡 3) x) (a : ι) :
    (dForm A.re x v z a : ℂ) + Complex.I * dForm A.im x v z a =
      tr.form (tr.basis a) (tr.basis a) *
        (Manifold.extDeriv (𝓡 3) B.toFun x ![v, z] * ρ (tr.basis a)).trace := by
  obtain ⟨f, hf⟩ := exists_coefficients tr ρ
  have hc : ∀ x v a, f (B x ![v]) a = A.coeff x v a := fun x v a => by
    rw [hf, hB, sign_mul_trace hρ]
  rw [dForm_eq (ContinuousLinearMap.pi fun a => Complex.reCLM ∘L ContinuousLinearMap.proj a ∘L f)
      B.smooth' fun x v => funext fun a => ?re,
    dForm_eq (ContinuousLinearMap.pi fun a => Complex.imCLM ∘L ContinuousLinearMap.proj a ∘L f)
      B.smooth' fun x v => funext fun a => ?im, ← hf]
  · change ((f _ a).re : ℂ) + Complex.I * (f _ a).im = _
    rw [mul_comm, Complex.re_add_im]
  case re =>
    change _ = (f (B x ![v]) a).re
    simp [hc, GaugeField.coeff]
  case im =>
    change _ = (f (B x ![v]) a).im
    simp [hc, GaugeField.coeff]

/-- If the gauge field `A` has the matrix form of the connection `B`, its official Chern–Simons form
is the form `trace (B ∧ dB + (2 / 3) B ∧ B ∧ B)` of the proofs. -/
theorem csFormOf_traceCLM_eq (x : M) (u v z : TangentSpace (𝓡 3) x) :
    B.csFormOf (Gauge.traceCLM n) (2 / 3) x ![u, v, z] = csForm tr A x u v z := by
  have h1 := sum_cubic hρ (A.coeff x u) (A.coeff x v) (A.coeff x z)
  rw [← hB, ← hB, ← hB] at h1
  have h2 : ∀ p q r, ∑ a, ∑ b, (tr.form (tr.basis a) (tr.basis b) : ℂ) * (A.coeff x p a *
      (dForm A.re x q r b + Complex.I * dForm A.im x q r b)) =
      (B x ![p] * Manifold.extDeriv (𝓡 3) B.toFun x ![q, r]).trace := fun p q r => by
    simp only [dForm_add_eq hρ hB]
    rw [sum_quadratic, ← hB]
  rw [B.csFormOf_apply Gauge.traceCLM_mul_comm, csForm, h1]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2 ⊢
  rw [h2, h2, h2]
  simp only [Gauge.traceCLM_apply, Matrix.trace_add, Matrix.trace_sub, Complex.real_smul]
  norm_num

/-- The form `Re trace (B ∧ dB + (2 / 3) B ∧ B ∧ B)` of the proofs is the real part of the official
Chern–Simons form. -/
theorem csForm_eq (x : M) (u v z : TangentSpace (𝓡 3) x) :
    B.csForm (2 / 3) x ![u, v, z] = (csForm tr A x u v z).re :=
  congrArg Complex.re (csFormOf_traceCLM_eq hρ hB x u v z)

/-- The density of the connection in coordinates `g` is the real part of the official Chern–Simons
form on the images of the three coordinate vectors. -/
theorem chernSimonsDensity_eq {g : (Fin 3 → ℝ) → M} {t : Fin 3 → ℝ}
    (hg : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ g s)
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ᶠ s in 𝓝 t, ∀ v, a s v = B (g s) ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g s v]) :
    Canon.chernSimonsDensity a t = (csForm tr A (g t)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t (Pi.single 0 1 : Fin 3 → ℝ))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t (Pi.single 1 1 : Fin 3 → ℝ))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g t (Pi.single 2 1 : Fin 3 → ℝ))).re := by
  rw [← csForm_eq hρ hB, ← B.csForm_eq_density hg ha]
  exact congrArg _ (Gauge.eq_vecCons_three _)

/-- The density of the connection read in the chart at `x₀` is the official Chern–Simons form on the
tangent vectors with the given coordinates in that chart. -/
theorem csDensity_eq {P : Type*}
    {a : P × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x₀ : M} {p : P}
    (ha : ∀ y, a (p, y) = Manifold.formInChartB (𝓡 3) x₀ B.toFun y)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) x₀).target)
    (u v z : EuclideanSpace ℝ (Fin 3)) :
    Gauge.csDensity (Gauge.traceCLM n) a (extChartAt (𝓡 3) x₀).target (p, y) ![u, v, z] =
      csForm tr A ((extChartAt (𝓡 3) x₀).symm y)
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm y)
          ((extChartAt (𝓡 3) x₀).symm y) u)
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm y)
          ((extChartAt (𝓡 3) x₀).symm y) v)
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm y)
          ((extChartAt (𝓡 3) x₀).symm y) z) := by
  rw [← Gauge.formInChart_chernSimons_form a ha hy]
  exact ((Manifold.formInChart_apply x₀ _ y _).trans
    (congrArg _ (Gauge.eq_vecCons_three _))).trans (csFormOf_traceCLM_eq hρ hB _ _ _ _)

omit [IsManifold (𝓡 3) ∞ M] hB in
/-- On Euclidean three-space, the density of a smooth matrix-valued one-form is the official
Chern–Simons form. -/
theorem csDensity_univ_eq {P : Type*}
    {a : P × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ} {p : P}
    (ha : ContDiff ℝ ∞ fun y => a (p, y)) {A : GaugeField ι (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ y v, a (p, y) ![v] = ∑ b, A.coeff y v b • ρ (tr.basis b))
    (y u v z : EuclideanSpace ℝ (Fin 3)) :
    Gauge.csDensity (Gauge.traceCLM n) a univ (p, y) ![u, v, z] = csForm tr A y u v z := by
  let B : Gauge.Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :=
    ⟨fun y => a (p, y), (Manifold.isSmoothForm_self_iff _).2 ha, fun _ _ _ => trivial⟩
  have h : Manifold.extDeriv (𝓡 3) B.toFun y = extDerivWithin (fun y => a (p, y)) univ y := by
    rw [extDerivWithin_univ]
    exact congrFun (Manifold.extDeriv_self fun y => a (p, y)) y
  refine Eq.trans ?_ (csFormOf_traceCLM_eq (B := B) hρ hA y u v z)
  refine congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℂ => ζ ![u, v, z]) ?_
  rw [Gauge.csDensity]
  dsimp only
  rw [← h]
  rfl

end Published3.Links.ChernSimonsForm
