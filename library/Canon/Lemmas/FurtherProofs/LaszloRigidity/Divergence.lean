/-
The divergence of a holomorphic vector field at its zeros.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Induction
import Mathlib.LinearAlgebra.Trace

/-!
# The divergence at a zero

The sum of the eigenvalues of the derivative of a holomorphic vector field at a zero does not depend
on the coordinates.

## Main definition

* `LaszloRigidity.divergence`

## Main results

* `LaszloRigidity.divergence_eq`: the divergence in coordinates;
* `LaszloRigidity.divergence_selfMap`: the divergence under holomorphic automorphisms.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The divergence of the vector field `X` at a zero `x`: the sum of the eigenvalues of the
derivative in holomorphic coordinates. -/
def divergence (J : M → E → E) (X : M → E) (x : M) : ℂ :=
  Classical.epsilon fun t => ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)),
    IsHolomorphicChart I J z ∧ x ∈ z.source ∧
      LinearMap.trace ℂ (Fin N → ℂ) (fderiv ℂ (fieldIn I z X) (z x)) = t

variable {I} {J : M → E → E} {X : M → E} {x x' : M} {N N' : ℕ}
  {z : OpenPartialHomeomorph M (Fin N → ℂ)} {z' : OpenPartialHomeomorph M (Fin N' → ℂ)}

/-- The derivative of a holomorphic function in the direction of a complex multiple. -/
theorem dComplex_complexMul {x : M} {f : M → ℂ} (hf : IsHolomorphicFunctionAt I J f x) (c : ℂ)
    (v : E) : dComplex I f x (complexMul J x c v) = c * dComplex I f x v := by
  rw [complexMul, map_add, map_smul, map_smul, hf.2, real_smul, real_smul]
  exact (by ring : _ = ((c.re : ℂ) + c.im * Complex.I) * _).trans
    (congrArg (· * _) (re_add_im c))

/-- The complex multiples of a holomorphic vector field are holomorphic. -/
theorem isHolomorphicField_complexMul (hX : IsHolomorphicField I J X) (c : ℂ) :
    IsHolomorphicField I J fun x => complexMul J x c (X x) := by
  intro f x hf
  filter_upwards [hX f x hf, hf.eventually_nhds] with y hy hfy
  refine (hy.const_mul c).congr_of_eventuallyEq ?_
  filter_upwards [hfy] with w hw using dComplex_complexMul hw c (X w)

/-- The tangent vectors in holomorphic coordinates. -/
def coordinateEquiv (hz : IsHolomorphicChart I J z) (hx : x ∈ z.source) : E ≃ₗ[ℝ] Fin N → ℂ :=
  LinearEquiv.ofBijective
    { toFun := vectorIn I z x
      map_add' := vectorIn_add z x
      map_smul' := vectorIn_smul z x }
    ⟨hz.vectorIn_injective hx, fun w => (hz.exists_dComplex_eq hx w).imp fun _ h => funext h⟩

variable (hX : IsHolomorphicField I J X)

include hX

/-- Linear maps that carry leading terms to each other preserve the sum of the eigenvalues. -/
theorem trace_fderiv_eq (hz : IsHolomorphicChart I J z) (hx : x ∈ z.source)
    (hz' : IsHolomorphicChart I J z') (hx' : x' ∈ z'.source) (h : HasZeroOfOrder I J X 1 x)
    (h' : HasZeroOfOrder I J X 1 x') (e : E ≃ₗ[ℝ] E) (he : ∀ v, e (J x v) = J x' (e v))
    (hL : ∀ v : Fin 1 → E,
      leadingTerm I J X 1 x' (fun i => e (v i)) = e (leadingTerm I J X 1 x v)) :
    LinearMap.trace ℂ (Fin N → ℂ) (fderiv ℂ (fieldIn I z X) (z x)) =
      LinearMap.trace ℂ (Fin N' → ℂ) (fderiv ℂ (fieldIn I z' X) (z' x')) := by
  let φ := coordinateEquiv hz hx
  let φ' := coordinateEquiv hz' hx'
  have h1 : ∀ (c : ℂ) w, φ' (e (φ.symm (c • w))) = c • φ' (e (φ.symm w)) := fun c w => by
    obtain ⟨v, rfl⟩ := φ.surjective w
    have h2 : c • φ v = φ (complexMul J x c v) := (hz.vectorIn_complexMul hx c v).symm
    rw [h2, φ.symm_apply_apply, φ.symm_apply_apply, complexMul, map_add, map_smul, map_smul, he]
    exact hz'.vectorIn_complexMul hx' c (e v)
  let A : (Fin N → ℂ) ≃ₗ[ℂ] Fin N' → ℂ :=
    { (φ.symm.trans (e.trans φ')) with map_smul' := h1 }
  rw [← LinearMap.trace_conj' _ A]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  obtain ⟨u, rfl⟩ := A.surjective w
  obtain ⟨v, rfl⟩ := φ.surjective u
  have h2 : fderiv ℂ (fieldIn I z X) (z x) (φ v) = φ (leadingTerm I J X 1 x fun _ => v) :=
    ((h.vectorIn_leadingTerm hX hz hx fun _ => v).trans (iteratedFDeriv_one_apply _)).symm
  have h3 : A (φ v) = φ' (e v) := congrArg (fun v => φ' (e v)) (φ.symm_apply_apply v)
  have h4 : fderiv ℂ (fieldIn I z' X) (z' x') (φ' (e v)) =
      φ' (leadingTerm I J X 1 x' fun _ => e v) :=
    ((h'.vectorIn_leadingTerm hX hz' hx' fun _ => e v).trans (iteratedFDeriv_one_apply _)).symm
  rw [LinearEquiv.conj_apply_apply, A.symm_apply_apply]
  refine (congrArg A h2).trans (Eq.trans ?_ ((congrArg _ h3).trans h4).symm)
  exact (congrArg (fun v => φ' (e v)) (φ.symm_apply_apply _)).trans (congrArg φ' (hL _).symm)

/-- **The divergence in coordinates.** -/
theorem divergence_eq (h : HasZeroOfOrder I J X 1 x) (hz : IsHolomorphicChart I J z)
    (hx : x ∈ z.source) :
    divergence I J X x = LinearMap.trace ℂ (Fin N → ℂ) (fderiv ℂ (fieldIn I z X) (z x)) := by
  obtain ⟨N', z', hz', hx', h1⟩ := Classical.epsilon_spec (p := fun t : ℂ =>
    ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)), IsHolomorphicChart I J z ∧ x ∈ z.source ∧
      LinearMap.trace ℂ (Fin N → ℂ) (fderiv ℂ (fieldIn I z X) (z x)) = t) ⟨_, N, z, hz, hx, rfl⟩
  exact h1.symm.trans (trace_fderiv_eq hX hz' hx' hz hx h h (LinearEquiv.refl ℝ E) (fun _ => rfl)
    fun _ => rfl)

/-- **The divergence is invariant** under the holomorphic automorphisms that preserve the field. -/
theorem divergence_selfMap {T : M ≃ₜ M} (hT : IsHolomorphicSelfMap I J T)
    (hT' : IsHolomorphicSelfMap I J T.symm) (hTX : ∀ m, dSelf I T m (X m) = X (T m))
    (h : HasZeroOfOrder I J X 1 x) : divergence I J X (T x) = divergence I J X x := by
  obtain ⟨N, z, hz, hx, -⟩ := id h
  obtain ⟨h', hL⟩ := leadingTerm_selfMap hX hT hT' hTX h
  obtain ⟨N', z', hz', hx', -⟩ := id h'
  rw [divergence_eq hX h hz hx, divergence_eq hX h' hz' hx']
  refine (trace_fderiv_eq hX hz hx hz' hx' h h' (LinearEquiv.ofBijective (dSelf I T x).toLinearMap
    ⟨fun v w hvw => ?_, fun v => ?_⟩) (hT.2 x) hL).symm
  · rw [← dSelf_symm_dSelf hT.1 hT'.1 x v, ← dSelf_symm_dSelf hT.1 hT'.1 x w]
    exact congrArg _ hvw
  · refine ⟨dSelf I T.symm (T x) v, ?_⟩
    simpa using dSelf_symm_dSelf (T := T.symm) hT'.1 hT.1 (T x) v

/-- **The divergence along families of zeros** is holomorphic. -/
theorem differentiableAt_divergence {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {F : D → M} {a : D} (hz : IsHolomorphicChart I J z) (hx : F a ∈ z.source)
    (hFc : ContinuousAt F a) (hF : ∀ f : M → ℂ,
      (∀ᶠ x in 𝓝 (F a), IsHolomorphicFunctionAt I J f x) → DifferentiableAt ℂ (fun b => f (F b)) a)
    (h : ∀ᶠ b in 𝓝 a, HasZeroOfOrder I J X 1 (F b)) :
    DifferentiableAt ℂ (fun b => divergence I J X (F b)) a := by
  have h1 : (fun b => divergence I J X (F b)) =ᶠ[𝓝 a] fun b =>
      LinearMap.trace ℂ (Fin N → ℂ) (fderiv ℂ (fieldIn I z X) (z (F b))) := by
    filter_upwards [h, hFc.eventually (z.open_source.eventually_mem hx)] with b hb hb'
      using divergence_eq hX hb hz hb'
  let t : ((Fin N → ℂ) →L[ℂ] Fin N → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.trace ℂ (Fin N → ℂ) ∘ₗ ContinuousLinearMap.coeLM ℂ
  have h2 : DifferentiableAt ℂ (fun b => z (F b)) a := differentiableAt_pi.2 fun i =>
    hF _ (hz.eventually hx i)
  exact (t.toContinuousLinearMap.differentiableAt.comp a
    ((hX.analyticAt hz hx).fderiv.differentiableAt.comp a h2)).congr_of_eventuallyEq h1

/-- The divergence of a complex multiple. -/
theorem divergence_complexMul (h : HasZeroOfOrder I J X 1 x) (c : ℂ) :
    HasZeroOfOrder I J (fun x => complexMul J x c (X x)) 1 x ∧
      divergence I J (fun x => complexMul J x c (X x)) x = c * divergence I J X x := by
  obtain ⟨N, z, hz, hx, h0⟩ := id h
  have h1 : fieldIn I z (fun x => complexMul J x c (X x)) =ᶠ[𝓝 (z x)] c • fieldIn I z X := by
    filter_upwards [z.open_target.mem_nhds (z.map_source hx)] with w hw
      using hz.vectorIn_complexMul (z.map_target hw) c _
  have h2 : HasZeroOfOrder I J (fun x => complexMul J x c (X x)) 1 x := by
    refine ⟨N, z, hz, hx, fun j hj => ?_⟩
    rw [(h1.iteratedFDeriv ℂ j).self_of_nhds, iteratedFDeriv_const_smul_apply
      (hX.analyticAt hz hx).contDiffAt, h0 j hj, smul_zero]
  refine ⟨h2, ?_⟩
  rw [divergence_eq (isHolomorphicField_complexMul hX c) h2 hz hx, divergence_eq hX h hz hx,
    h1.fderiv_eq, fderiv_const_smul (hX.analyticAt hz hx).differentiableAt]
  exact map_smul (LinearMap.trace ℂ (Fin N → ℂ)) c _

end LaszloRigidity
