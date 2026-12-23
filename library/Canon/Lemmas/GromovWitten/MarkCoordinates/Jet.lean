/-
Jets of functions at a point of a Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Jets at a point

The jets of order `N` at a point `x` of a Riemann surface are the functions that are holomorphic
near `x` and zero there, up to functions with a zero of order larger than `N`.  In a coordinate they
are given by `N` Taylor coefficients.

## Main definitions

* `GromovWitten.Jet`: the jets.
* `GromovWitten.IsPatch`: a parametrisation near a point, with a coordinate.
* `GromovWitten.IsPatch.coeff`: the Taylor coefficients of a jet.
-/

open Set Filter Topology StableMappingClass Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- The Taylor coefficients of an analytic function up to order `N` are zero exactly when the
function is small of order `N + 1`. -/
theorem isBigO_pow_succ_iff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    f =O[𝓝 0] (fun z => z ^ (N + 1)) ↔ ∀ j ≤ N, iteratedDeriv j f 0 = 0 := by
  simp only [← Nat.lt_succ_iff, ← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (not_le.1 hlt).ne_top
    obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 hm.symm
    rw [← hm, not_le, Nat.cast_lt, Nat.lt_succ_iff] at hlt
    refine hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (IsBigO.trans_tendsto (g'' := fun z => z ^ (N + 1 - m)) (IsBigO.congr' ((h.mono
        nhdsWithin_le_nhds).mul (isBigO_refl (fun z => (z ^ m)⁻¹) (𝓝[≠] 0))) ?_ ?_) ?_))
    · filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz h0
      rw [hz, sub_zero, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    · filter_upwards [self_mem_nhdsWithin] with z h0
      rw [pow_sub₀ _ h0 (by omega)]
    · exact ((continuous_pow _).tendsto' 0 0 (zero_pow (by omega))).mono_left nhdsWithin_le_nhds
  · obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).1 h
    refine ((isBigO_refl (fun z : ℂ => z ^ (N + 1)) (𝓝 0)).mul
      (hg.continuousAt.tendsto.isBigO_one ℂ)).congr' ?_ (.of_eq (by simp))
    filter_upwards [hfg] with z hz
    rw [hz, sub_zero, smul_eq_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The functions that are holomorphic near a point and zero there. -/
def germs (x : X) : Submodule ℂ (X → ℂ) where
  carrier := {f | (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧ f x = 0}
  add_mem' := fun ⟨h, h0⟩ ⟨h', h0'⟩ => ⟨by
    filter_upwards [h, h'] with y hy hy' using hy.add hy', by simp [h0, h0']⟩
  zero_mem' := ⟨Eventually.of_forall fun _ => mdifferentiableAt_const, rfl⟩
  smul_mem' := fun c _ ⟨h, h0⟩ => ⟨h.mono fun _ hy => hy.const_smul c, by simp [h0]⟩

/-- The functions with a zero of order larger than `N`. -/
def flatGerms (N : ℕ) (x : X) : Submodule ℂ (germs x) where
  carrier := {f | f.1 =O[𝓝 x] fun y => (chartAt ℂ x y - chartAt ℂ x x) ^ (N + 1)}
  add_mem' := fun h h' => h.add h'
  zero_mem' := isBigO_zero _ _
  smul_mem' := fun c _ h => h.const_smul_left c

/-- The jets of order `N` at a point. -/
abbrev Jet (N : ℕ) (x : X) : Type _ :=
  germs x ⧸ flatGerms N x

variable {x : X}

/-- The derivative of germs in the preferred chart. -/
def germDeriv (x : X) : germs x →ₗ[ℂ] ℂ where
  toFun f := Recon.curveDeriv f.1 x 1
  map_add' f f' := DFunLike.congr_fun
    (mfderiv_add f.2.1.self_of_nhds f'.2.1.self_of_nhds) (1 : ℂ)
  map_smul' c f := DFunLike.congr_fun (const_smul_mfderiv f.2.1.self_of_nhds c) (1 : ℂ)

/-- Flat germs have derivative zero. -/
theorem flatGerms_le_ker_germDeriv (N : ℕ) (x : X) :
    flatGerms (N + 1) x ≤ LinearMap.ker (germDeriv x) := fun f hf => by
  have hx := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have h1 : (f.1 ∘ (chartAt ℂ x).symm) =O[𝓝 (chartAt ℂ x x)]
      fun z => ‖z - chartAt ℂ x x‖ ^ (N + 1 + 1) := by
    have h2 := (chartAt ℂ x).continuousAt_symm hx
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2
    refine (hf.comp_tendsto h2).trans (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hx] with z hz
    simp [(chartAt ℂ x).right_inv hz]
  have h3 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f.1 x (0 : ℂ →L[ℂ] ℂ) :=
    ⟨f.2.1.self_of_nhds.continuousAt, (h1.hasFDerivAt (𝕜 := ℂ) (by omega)).hasFDerivWithinAt⟩
  exact DFunLike.congr_fun h3.mfderiv (1 : ℂ)

/-- The derivative of a jet in the preferred chart. -/
def jetDeriv (N : ℕ) (x : X) : Jet (N + 1) x →ₗ[ℂ] ℂ :=
  (flatGerms (N + 1) x).liftQ (germDeriv x) (flatGerms_le_ker_germDeriv N x)

@[simp]
theorem jetDeriv_mk (N : ℕ) (f : germs x) :
    jetDeriv N x (Submodule.Quotient.mk f) = Recon.curveDeriv f.1 x 1 :=
  rfl

/-- The polynomial in a germ with given coefficients and without constant term. -/
def germPolynomial (y : germs x) {N : ℕ} (c : Fin N → ℂ) : germs x where
  val v := ∑ k : Fin N, c k * y.1 v ^ (k.1 + 1)
  property := ⟨by
    filter_upwards [y.2.1] with v hv
    exact (show Differentiable ℂ fun z : ℂ => ∑ k : Fin N, c k * z ^ (k.1 + 1) by
      fun_prop).mdifferentiable.mdifferentiableAt.comp v hv, by simp [y.2.2]⟩

/-- A holomorphic parametrisation `p` near the point `x = p 0`, with its inverse `y`. -/
structure IsPatch (x : X) (p : ℂ → X) (y : germs x) : Prop where
  apply_zero : p 0 = x
  mdifferentiableAt : ∀ᶠ z in 𝓝 0, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z
  left_inv : ∀ᶠ z in 𝓝 0, y.1 (p z) = z
  right_inv : ∀ᶠ v in 𝓝 x, p (y.1 v) = v

namespace IsPatch

variable {p : ℂ → X} {y : germs x} (h : IsPatch x p y)
include h

/-- A germ is analytic in the parametrisation. -/
theorem analyticAt (f : germs x) : AnalyticAt ℂ (f.1 ∘ p) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hp : Tendsto p (𝓝 0) (𝓝 x) := by
    simpa [h.apply_zero] using h.mdifferentiableAt.self_of_nhds.continuousAt.tendsto
  filter_upwards [hp.eventually f.2.1, h.mdifferentiableAt] with z hz hz'
  exact mdifferentiableAt_iff_differentiableAt.1 (hz.comp z hz')

/-- The derivative of a germ is that in the parametrisation times that of the coordinate. -/
theorem curveDeriv_eq (f : germs x) :
    Recon.curveDeriv f.1 x 1 = deriv (f.1 ∘ p) 0 * Recon.curveDeriv y.1 x 1 := by
  have h1 : f.1 =ᶠ[𝓝 x] (f.1 ∘ p) ∘ y.1 := by
    filter_upwards [h.right_inv] with v hv
    simp [hv]
  have h2 : DifferentiableAt ℂ (f.1 ∘ p) (y.1 x) := y.2.2 ▸ (h.analyticAt f).differentiableAt
  rw [Recon.curveDeriv, h1.mfderiv_eq, mfderiv_comp x h2.mdifferentiableAt y.2.1.self_of_nhds,
    mfderiv_eq_fderiv]
  change fderiv ℂ (f.1 ∘ p) (y.1 x) (Recon.curveDeriv y.1 x 1) = _
  rw [fderiv_eq_smul_deriv, y.2.2, smul_eq_mul, mul_comm]

/-- The Taylor coefficients of a germ in the parametrisation. -/
def taylor (N : ℕ) : germs x →ₗ[ℂ] (Fin N → ℂ) where
  toFun f j := iteratedDeriv (j.1 + 1) (f.1 ∘ p) 0 / (j.1 + 1).factorial
  map_add' f f' := funext fun j => by
    have h1 := iteratedDeriv_add (h.analyticAt f).contDiffAt (h.analyticAt f').contDiffAt
      (n := j.1 + 1)
    rw [Pi.add_apply, ← add_div, ← h1]
    rfl
  map_smul' c f := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, RingHom.id_apply,
      ← iteratedDeriv_const_mul_field]
    rfl

/-- The Taylor coefficients of a polynomial in the coordinate. -/
theorem taylor_germPolynomial {N : ℕ} (c : Fin N → ℂ) : h.taylor N (germPolynomial y c) = c := by
  funext j
  have h1 : (germPolynomial y c).1 ∘ p =ᶠ[𝓝 0] fun z => ∑ k : Fin N, c k * z ^ (k.1 + 1) := by
    filter_upwards [h.left_inv] with z hz
    simp only [germPolynomial, Function.comp_apply, hz]
  change iteratedDeriv (j.1 + 1) ((germPolynomial y c).1 ∘ p) 0 / (j.1 + 1).factorial = c j
  rw [h1.iteratedDeriv_eq, iteratedDeriv_fun_sum fun k _ => by fun_prop]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, add_left_inj, Fin.val_inj]
  simp [Finset.sum_ite_eq, Nat.factorial_ne_zero]

/-- All Taylor coefficients occur. -/
theorem taylor_surjective (N : ℕ) : Function.Surjective (h.taylor N) :=
  fun c => ⟨_, h.taylor_germPolynomial c⟩

end IsPatch

variable [RiemannSurface X]

/-- The increment of a holomorphic function is at most of the size of that of the coordinate. -/
theorem isBigO_sub_chartAt {q : X → ℂ} (hq : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q x) :
    (fun y => q y - q x) =O[𝓝 x] fun y => chartAt ℂ x y - chartAt ℂ x x := by
  have hx := mem_chart_source ℂ x
  have h1 : DifferentiableAt ℂ (q ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) ((chartAt ℂ x).map_source hx)))
    rwa [(chartAt ℂ x).left_inv hx]
  refine (h1.isBigO_sub.comp_tendsto ((chartAt ℂ x).continuousAt hx)).congr' ?_ .rfl
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds hx] with y hy
  simp [(chartAt ℂ x).left_inv hy, (chartAt ℂ x).left_inv hx]

/-- Flatness is preserved by holomorphic maps. -/
theorem isBigO_comp {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    {q : Y → X} {v : Y} (hq : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q v) (hv : q v = x) {f : X → ℂ} {N : ℕ}
    (hf : f =O[𝓝 x] fun y => (chartAt ℂ x y - chartAt ℂ x x) ^ N) :
    (fun y => f (q y)) =O[𝓝 v] fun y => (chartAt ℂ v y - chartAt ℂ v v) ^ N := by
  subst hv
  exact (hf.comp_tendsto hq.continuousAt).trans (IsBigO.pow (isBigO_sub_chartAt
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (q v)) (mem_chart_source ℂ (q v))).comp v hq)) _)

section Map

variable {X Y Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [TopologicalSpace Z]
  [ChartedSpace ℂ Z] [RiemannSurface Z] {x : X} {y : Y} {z : Z}

omit [RiemannSurface X] [RiemannSurface Y] in
/-- A holomorphic map pulls germs back to germs. -/
theorem comp_mem_germs {q : Y → X} (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) (h : q y = x) (c : ℂ)
    {f : X → ℂ} (hf : f ∈ germs x) : (fun v => c * f (q v)) ∈ germs y := by
  subst h
  refine ⟨?_, by simp [hf.2]⟩
  filter_upwards [(hq.continuous.tendsto y).eventually hf.1] with v hv
  exact (hv.comp v (hq v)).const_smul c

/-- The germs carried along an isomorphism and multiplied by its derivative. -/
def germMap (e : RiemannSurface.Biholomorph X Y) (h : e.toEquiv x = y) : germs x ≃ₗ[ℂ] germs y where
  toFun f := ⟨fun v => Recon.curveDeriv e.toEquiv x 1 * f.1 (e.toEquiv.symm v),
    comp_mem_germs e.mdifferentiable_invFun (e.toEquiv.symm_apply_eq.2 h.symm) _ f.2⟩
  map_add' f f' := Subtype.ext (funext fun v => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun v => mul_left_comm _ _ _)
  invFun f := ⟨fun v => (Recon.curveDeriv e.toEquiv x 1)⁻¹ * f.1 (e.toEquiv v),
    comp_mem_germs e.mdifferentiable_toFun h _ f.2⟩
  left_inv f := Subtype.ext (funext fun v => by
    simp [Recon.curveDeriv_biholomorph_ne_zero e x one_ne_zero])
  right_inv f := Subtype.ext (funext fun v => by
    simp [Recon.curveDeriv_biholomorph_ne_zero e x one_ne_zero])

/-- The derivative in the preferred charts does not change when germs are carried along. -/
theorem curveDeriv_germMap_symm (e : RiemannSurface.Biholomorph X Y) (h : e.toEquiv x = y)
    (f : germs y) :
    Recon.curveDeriv ((germMap e h).symm f).1 x 1 = Recon.curveDeriv f.1 y 1 := by
  subst h
  have h1 := (f.2.1.self_of_nhds.hasMFDerivAt.comp x
    (e.mdifferentiable_toFun x).hasMFDerivAt).const_smul (Recon.curveDeriv e.toEquiv x 1)⁻¹
  refine (DFunLike.congr_fun h1.mfderiv (1 : ℂ)).trans ?_
  change (Recon.curveDeriv e.toEquiv x 1)⁻¹ • Recon.curveDeriv f.1 (e.toEquiv x)
    (Recon.curveDeriv e.toEquiv x 1) = _
  rw [← map_smul, smul_eq_mul,
    inv_mul_cancel₀ (Recon.curveDeriv_biholomorph_ne_zero e x one_ne_zero)]

/-- Flat germs are carried to flat germs. -/
theorem map_flatGerms (N : ℕ) (e : RiemannSurface.Biholomorph X Y) (h : e.toEquiv x = y) :
    (flatGerms N x).map (germMap e h).toLinearMap = flatGerms N y := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf => ?_) fun f hf =>
    ⟨(germMap e h).symm f, ?_, (germMap e h).apply_symm_apply f⟩
  · exact (isBigO_comp (e.mdifferentiable_invFun y) (e.toEquiv.symm_apply_eq.2 h.symm)
      hf).const_mul_left (Recon.curveDeriv e.toEquiv x 1)
  · exact (isBigO_comp (e.mdifferentiable_toFun x) h hf).const_mul_left
      (Recon.curveDeriv e.toEquiv x 1)⁻¹

/-- **The jets carried along an isomorphism** and multiplied by its derivative. -/
def jetMap (N : ℕ) (e : RiemannSurface.Biholomorph X Y) (h : e.toEquiv x = y) :
    Jet N x ≃ₗ[ℂ] Jet N y :=
  Submodule.Quotient.equiv _ _ (germMap e h) (map_flatGerms N e h)

@[simp]
theorem jetMap_mk {N : ℕ} {e : RiemannSurface.Biholomorph X Y} (h : e.toEquiv x = y)
    (f : germs x) :
    jetMap N e h (Submodule.Quotient.mk f) = Submodule.Quotient.mk (germMap e h f) :=
  rfl

/-- The derivative in the preferred charts does not change when jets are carried along. -/
theorem jetDeriv_jetMap {N : ℕ} {e : RiemannSurface.Biholomorph X Y} (h : e.toEquiv x = y)
    (a : Jet (N + 1) x) : jetDeriv N y (jetMap (N + 1) e h a) = jetDeriv N x a := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [jetMap_mk, jetDeriv_mk, jetDeriv_mk, ← curveDeriv_germMap_symm e h,
    LinearEquiv.symm_apply_apply]

/-- The map of jets of a composite. -/
theorem jetMap_trans {N : ℕ} {e : RiemannSurface.Biholomorph X Y} (h : e.toEquiv x = y)
    {e' : RiemannSurface.Biholomorph Y Z} (h' : e'.toEquiv y = z) (a : Jet N x) :
    jetMap N (Moduli.biholTrans e e') ((congrArg e'.toEquiv h).trans h') a =
      jetMap N e' h' (jetMap N e h a) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  subst h
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun v => ?_))
  have h1 : Recon.curveDeriv (Moduli.biholTrans e e').toEquiv x 1 =
      Recon.curveDeriv e'.toEquiv (e.toEquiv x) 1 * Recon.curveDeriv e.toEquiv x 1 := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact DFunLike.congr_fun
      (Recon.curveDeriv_comp e'.mdifferentiable_toFun e.mdifferentiable_toFun x) 1
  change Recon.curveDeriv (Moduli.biholTrans e e').toEquiv x 1 * _ = _ * (_ * _)
  rw [h1, mul_assoc]
  rfl

end Map

namespace IsPatch

variable {p : ℂ → X} {y : germs x} (h : IsPatch x p y)
include h

/-- A germ is flat exactly when it is so in the parametrisation. -/
theorem mem_flatGerms_iff {N : ℕ} {f : germs x} :
    f ∈ flatGerms N x ↔ (f.1 ∘ p) =O[𝓝 0] fun z => z ^ (N + 1) := by
  have hp : Tendsto p (𝓝 0) (𝓝 x) := by
    simpa [h.apply_zero] using h.mdifferentiableAt.self_of_nhds.continuousAt.tendsto
  have hy : Tendsto y.1 (𝓝 x) (𝓝 0) := by
    simpa [y.2.2] using y.2.1.self_of_nhds.continuousAt.tendsto
  refine ⟨fun hf => (IsBigO.comp_tendsto hf hp).trans (IsBigO.pow ?_ _), fun hf => ?_⟩
  · have h1 : DifferentiableAt ℂ (chartAt ℂ x ∘ p) 0 := by
      refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
        h.mdifferentiableAt.self_of_nhds)
      rw [h.apply_zero]
      exact mdifferentiableAt_atlas (chart_mem_atlas ℂ x) (mem_chart_source ℂ x)
    simpa [h.apply_zero] using h1.isBigO_sub
  · refine IsBigO.trans ((hf.comp_tendsto hy).congr' ?_ .rfl) ?_
    · filter_upwards [h.right_inv] with v hv
      simp [hv]
    · exact IsBigO.pow (by simpa [y.2.2] using isBigO_sub_chartAt y.2.1.self_of_nhds) _

/-- The Taylor coefficients determine a germ up to flat ones. -/
theorem ker_taylor (N : ℕ) : LinearMap.ker (h.taylor N) = flatGerms N x := by
  ext f
  rw [LinearMap.mem_ker, h.mem_flatGerms_iff, isBigO_pow_succ_iff (h.analyticAt f), funext_iff]
  refine ⟨fun hf j hj => ?_, fun hf j => ?_⟩
  · cases j with
    | zero => simp [h.apply_zero, f.2.2]
    | succ j =>
      have h1 : iteratedDeriv (j + 1) (f.1 ∘ p) 0 / (j + 1).factorial = 0 := hf ⟨j, hj⟩
      exact (div_eq_zero_iff.1 h1).resolve_right (by exact_mod_cast (j + 1).factorial_ne_zero)
  · change iteratedDeriv (j.1 + 1) (f.1 ∘ p) 0 / (j.1 + 1).factorial = 0
    rw [hf _ j.2, zero_div]

/-- **The Taylor coefficients of a jet.** -/
def coeff (N : ℕ) : Jet N x ≃ₗ[ℂ] (Fin N → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (h.ker_taylor N).symm).trans
    ((h.taylor N).quotKerEquivOfSurjective (h.taylor_surjective N))

@[simp]
theorem coeff_mk {N : ℕ} (f : germs x) (j : Fin N) :
    h.coeff N (Submodule.Quotient.mk f) j =
      iteratedDeriv (j.1 + 1) (f.1 ∘ p) 0 / (j.1 + 1).factorial :=
  rfl

end IsPatch

end GromovWitten
