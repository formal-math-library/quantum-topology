/-
The derivatives of smooth functions with compact support on the cylinder over the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Adjoints
import Canon.Lemmas.InstantonFloer.TrivialConnection.FrameAlgebra

/-!
# The operator `d/dt + K₀ + Z` on test functions

The smooth functions with compact support on `ℝ × S³`, with values in the imaginary quaternions,
form a vector space on which the derivatives in the time and along the left-invariant frame are
linear maps. The operator `d/dt + K₀ + Z` on pairs of a function and a 1-form is bounded below in
`L²` when the entries of the diagonal matrix `Z` lie strictly between `-3` and `0`.

## Main definitions

* `SingularInstanton.TrivialConnection.testSpace`: the space of test functions.
* `SingularInstanton.TrivialConnection.cylinderMap`: the operator `d/dt + K₀ + Z`.

## Main results

* `SingularInstanton.TrivialConnection.cylinderMap_onPairs_expMap`: multiplication by `exp(ε t)`
  adds `ε` to the matrix `Z`.
* `SingularInstanton.TrivialConnection.le_inner_cylinderMap`: the estimate.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The commutators of the frame on smooth functions on the sphere. -/
theorem frameDeriv_comm_of_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℍ[ℝ] → F} (hf : SmoothOn f (sphere 0 1)) (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv (a + 1) (frameDeriv (a + 2) f) x - frameDeriv (a + 2) (frameDeriv (a + 1) f) x =
      (2 : ℝ) • frameDeriv a f x := by
  have h := SingularInstanton.frameDeriv_comm ((hf.contDiffAt_radial isOpen_univ
    (Set.univ_inter _).symm (mem_sphere_zero_iff_norm.2 hx)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) a
  have h1 : ∀ b c, frameDeriv b (frameDeriv c fun y => f (‖y‖⁻¹ • y)) x =
      frameDeriv b (frameDeriv c f) x := fun b c =>
    frameDeriv_congr_sphere b (fun y hy => frameDeriv_radial c f hy) hx
  rwa [h1, h1, frameDeriv_radial a f hx] at h

/-- The derivatives in the time and along the frame commute. -/
theorem frameDeriv_deriv {V : Set ℍ[ℝ]} {ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hψ : ψ ∈ testFunctions V)
    (a : Fin 3) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a (fun y => deriv (fun s => ψ s y) t) x =
      deriv (fun s => frameDeriv a (ψ s) x) t := by
  have h1 := hψ.1
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  set F : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun p => ψ p.1 (‖p.2‖⁻¹ • p.2)
  have hF : ContDiffAt ℝ 2 F (t, x) :=
    ((h1 (t, x) hx0).contDiffAt (isOpen_snd_ne_zero.mem_nhds hx0)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ F (t, x) := hF.isSymmSndFDerivAt (by simp)
  have hv : ∀ v : ℝ × ℍ[ℝ], HasFDerivAt (fun p => fderiv ℝ F p v)
      ((fderiv ℝ (fderiv ℝ F) (t, x)).flip v) (t, x) := fun v => by
    have h := hd.clm_apply (hasFDerivAt_const v (t, x))
    refine h.congr_fderiv ?_
    ext p <;> simp
  have e1 : HasFDerivAt (fun y => fderiv ℝ F (t, y) (1, 0)) _ x :=
    (hv (1, 0)).comp x (hasFDerivAt_prodMk_right t x)
  have e2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t (hv (0, x * imUnit a))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have e3 : deriv (fun s => frameDeriv a (ψ s) x) t =
      (fderiv ℝ (fderiv ℝ F) (t, x)).flip (0, x * imUnit a) (1, 0) := by
    rw [← e2.deriv]
    exact congrArg (fun f => deriv f t) (funext fun s => fderiv_radial_snd h1 a s hx)
  rw [frameDeriv_congr_sphere a (fun y hy => (fderiv_radial_fst h1 t hy).deriv) hx,
    frameDeriv_eq_of_hasFDerivAt a e1, e3]
  simpa using hs (0, x * imUnit a) (1, 0)

/-- The smooth functions on `ℝ × S³` with compact support and imaginary values as a vector space. -/
def testSpace : Submodule ℝ (ℝ → ℍ[ℝ] → ℍ[ℝ]) where
  carrier := testFunctions (sphere 0 1)
  zero_mem' := zero_mem_testFunctions
  add_mem' {f g} hf hg := by simpa using add_smul_mem_testFunctions hf hg 1
  smul_mem' c f hf := by simpa using add_smul_mem_testFunctions zero_mem_testFunctions hf c

/-- Test functions vanish off the sphere. -/
theorem apply_eq_zero_of_mem_testSpace {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : f ∈ testSpace) (t : ℝ)
    {x : ℍ[ℝ]} (hx : ‖x‖ ≠ 1) : f t x = 0 := by
  obtain ⟨-, -, K, -, hK, h0⟩ := hf
  exact h0 t x fun h => hx (mem_sphere_zero_iff_norm.1 (hK _ h))

/-- Test functions are given by their values over the sphere. -/
theorem testSpace_ext {f g : testSpace} (h : ∀ t x, ‖x‖ = 1 → f.1 t x = g.1 t x) : f = g :=
  Subtype.ext <| funext fun t => funext fun x => by
    by_cases hx : ‖x‖ = 1
    · exact h t x hx
    · rw [apply_eq_zero_of_mem_testSpace f.2 t hx, apply_eq_zero_of_mem_testSpace g.2 t hx]

/-- The inner product of `L²` on test functions. -/
@[instance_reducible]
def testCore : PreInnerProductSpace.Core ℝ testSpace where
  inner f g := pairing f g
  conj_inner_symm f g := by
    simp only [pairing, real_inner_comm, conj_trivial]
  re_inner_nonneg f := integral_nonneg fun p => real_inner_self_nonneg
  add_left f g h := (pairing_add h.2 f.2 g.2).2
  smul_left f g c := by
    simp only [pairing, conj_trivial, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p => inner_smul_left _ _ _)

/-- The derivative along the frame on test functions. -/
def frameMap (a : Fin 3) : testSpace →ₗ[ℝ] testSpace where
  toFun f := ⟨fun t => frameDeriv a (f.1 t), frameDeriv_mem_testFunctions a f.2⟩
  map_add' f g := testSpace_ext fun t x hx => by
    have h := ((hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions f.2 t) a hx
      0).add (hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions g.2 t) a hx
        0)).deriv
    rwa [frameCurve_zero] at h
  map_smul' c f := testSpace_ext fun t x hx => by
    have h := ((hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions f.2 t) a hx
      0).const_smul c).deriv
    rwa [frameCurve_zero] at h

/-- Test functions are differentiable in the time. -/
theorem hasDerivAt_of_mem_testSpace {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : f ∈ testSpace) (t : ℝ) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) : HasDerivAt (fun s => f s x) (deriv (fun s => f s x) t) t :=
  ((contDiff_line hf hx).1.differentiable (by simp) t).hasDerivAt

/-- The derivative in the time on test functions. -/
def timeMap : testSpace →ₗ[ℝ] testSpace where
  toFun f := ⟨fun t x => deriv (fun s => f.1 s x) t, deriv_mem_testFunctions f.2⟩
  map_add' f g := testSpace_ext fun t _ hx =>
    ((hasDerivAt_of_mem_testSpace f.2 t hx).add (hasDerivAt_of_mem_testSpace g.2 t hx)).deriv
  map_smul' c f := testSpace_ext fun t _ hx =>
    ((hasDerivAt_of_mem_testSpace f.2 t hx).const_smul c).deriv

/-- The derivatives of test functions have the commutators of the frame. -/
theorem isFrameAction_frameMap : IsFrameAction testCore frameMap where
  antisymm a f g := (neg_eq_iff_eq_neg.2 (pairing_frameDeriv a f.2 g.2)).symm
  comm a f := testSpace_ext fun t _ hx =>
    frameDeriv_comm_of_smoothOn (smoothOn_of_mem_testFunctions f.2 t) a hx

/-- Multiplication by `exp(ε t)` on test functions. -/
def expMap (ε : ℝ) : testSpace →ₗ[ℝ] testSpace where
  toFun f := ⟨fun t x => Real.exp (ε * t) • f.1 t x, map_mem_testFunctions
    (F := fun t _ y => Real.exp (ε * t) • y)
    (fun _ h => (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffAt.smul h)
    (fun _ _ => smul_zero _) (fun _ _ _ h => by simp [h]) f.2⟩
  map_add' f g := testSpace_ext fun t x _ => smul_add _ _ _
  map_smul' c f := testSpace_ext fun t x _ => smul_comm (Real.exp (ε * t)) c (f.1 t x)

/-- The derivative in the time of `exp(ε t) f`. -/
theorem timeMap_expMap (ε : ℝ) (f : testSpace) :
    timeMap (expMap ε f) = expMap ε (timeMap f) + ε • expMap ε f := testSpace_ext fun t x hx => by
  have h : HasDerivAt (fun s => Real.exp (ε * s)) (Real.exp (ε * t) * ε) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).exp
  refine (h.smul (hasDerivAt_of_mem_testSpace f.2 t hx)).deriv.trans ?_
  show Real.exp (ε * t) • deriv (fun s => f.1 s x) t + (Real.exp (ε * t) * ε) • f.1 t x =
    Real.exp (ε * t) • deriv (fun s => f.1 s x) t + ε • Real.exp (ε * t) • f.1 t x
  module

/-- The derivatives along the frame of `exp(ε t) f`. -/
theorem frameMap_expMap (ε : ℝ) (a : Fin 3) (f : testSpace) :
    frameMap a (expMap ε f) = expMap ε (frameMap a f) := testSpace_ext fun t x hx => by
  have h := hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions f.2 t) a hx 0
  rw [frameCurve_zero] at h
  exact (h.const_smul (Real.exp (ε * t))).deriv

/-- The operator `d/dt + K₀ + Z` on pairs of test functions. -/
def cylinderMap (z₀ : ℝ) (z : Fin 3 → ℝ) :
    (testSpace × (Fin 3 → testSpace)) →ₗ[ℝ] testSpace × (Fin 3 → testSpace) :=
  onPairs timeMap + frameSymbol frameMap z₀ z

/-- Multiplication by `exp(ε t)` adds `ε` to the matrix `Z`. -/
theorem cylinderMap_onPairs_expMap (ε z₀ : ℝ) (z : Fin 3 → ℝ)
    (p : testSpace × (Fin 3 → testSpace)) :
    cylinderMap z₀ z (onPairs (expMap ε) p) =
      onPairs (expMap ε) (cylinderMap (z₀ + ε) (fun a => z a + ε) p) := by
  have h1 : onPairs timeMap (onPairs (expMap ε) p) =
      onPairs (expMap ε) (onPairs timeMap p + ε • p) := by
    rw [map_add, map_smul]
    exact Prod.ext (timeMap_expMap ε p.1) (funext fun a => timeMap_expMap ε (p.2 a))
  have h2 : frameSymbol frameMap (z₀ + ε) (fun a => z a + ε) p =
      frameSymbol frameMap z₀ z p + ε • p := frameSymbol_add frameMap z₀ ε z (fun _ => ε) p
  rw [cylinderMap, LinearMap.add_apply, h1, frameSymbol_onPairs (frameMap_expMap ε), cylinderMap,
    LinearMap.add_apply, h2, ← map_add]
  congr 1
  abel

/-- The operator is bounded below. -/
theorem le_inner_cylinderMap {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 ≤ δ) (h3 : δ < 3 / 2)
    (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ)
    (p : testSpace × (Fin 3 → testSpace)) :
    δ ^ 2 * (pairCore testCore).inner p p ≤
      (pairCore testCore).inner (cylinderMap z₀ z p) (cylinderMap z₀ z p) :=
  isFrameAction_frameMap.le_inner (τ := timeMap)
    (fun f g => (neg_eq_iff_eq_neg.2 (pairing_deriv f.2 g.2)).symm)
    (fun a f => testSpace_ext fun t _ hx => (frameDeriv_deriv f.2 a t hx).symm) h0 h3 hz₀ hz rfl

end SingularInstanton.TrivialConnection
