import Canon.Published2.ConnectionForm
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Existence and uniqueness of connection forms

* `Published2.IsConnectionForm.apply_symm`, `Published2.IsConnectionForm.eqOn`: the value of a
  connection form at a vector of the fibre is the covariant derivative of a section that is constant
  in the trivialization, so a covariant derivative has at most one connection form on the base set.
* `Published2.IsConnectionForm.coordChange`: the gauge transformation for a change of the
  trivialization.
* `Published2.isConnectionForm_iff_symm`, `Published2.exists_isConnectionForm`: when the fibre has
  finite dimension, it is enough to look at these sections, and there is a connection form.
-/

open Bundle
open scoped Manifold Topology

namespace Published2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {cov : CovariantDerivative I F V} {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
  {ω ω' : (x : M) → TangentSpace I x →L[𝕜] F →L[𝕜] F} {x : M}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
private theorem mdifferentiableAt_linearMapAt {s : (x : M) → V x} (hx : x ∈ e.baseSet) :
    MDiffAt (T% s) x ↔ MDiffAt (fun y ↦ e.linearMapAt 𝕜 y (s y)) x := by
  rw [e.mdifferentiableAt_section_iff I s hx]
  refine Filter.EventuallyEq.mdifferentiableAt_iff ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (congrFun (e.coe_linearMapAt_of_mem hy) (s y)).symm

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] [ContMDiffVectorBundle 1 F V I] in
private theorem linearMapAt_symm_eventuallyEq (f : F) (hx : x ∈ e.baseSet) :
    (fun y ↦ e.linearMapAt 𝕜 y (e.symm y f)) =ᶠ[𝓝 x] fun _ ↦ f := by
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.linearMapAt_symm hy f

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
private theorem mdifferentiableAt_symm (f : F) (hx : x ∈ e.baseSet) :
    MDiffAt (T% (fun y ↦ e.symm y f)) x :=
  (mdifferentiableAt_linearMapAt (𝕜 := 𝕜) hx).2
    (mdifferentiableAt_const.congr_of_eventuallyEq (linearMapAt_symm_eventuallyEq f hx))

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] [ContMDiffVectorBundle 1 F V I] in
private theorem mvfderiv_symm (f : F) (hx : x ∈ e.baseSet) :
    mvfderiv I (fun y ↦ e.linearMapAt 𝕜 y (e.symm y f)) x = 0 := by
  rw [mvfderiv, (linearMapAt_symm_eventuallyEq f hx).mfderiv_eq, mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

/-- The covariant derivative of a section that is constant in the trivialization. -/
theorem IsConnectionForm.apply_symm (h : IsConnectionForm cov e ω) (hx : x ∈ e.baseSet)
    (v : TangentSpace I x) (f : F) : cov (fun y ↦ e.symm y f) x v = e.symm x (ω x v f) := by
  have h1 := h x hx _ (mdifferentiableAt_symm f hx) v
  rw [mvfderiv_symm f hx, e.linearMapAt_symm hx] at h1
  rw [← e.symm_linearMapAt (R := 𝕜) hx (cov (fun y ↦ e.symm y f) x v), h1]
  simp

/-- A covariant derivative has at most one connection form on the base set of a trivialization. -/
theorem IsConnectionForm.eqOn (h : IsConnectionForm cov e ω) (h' : IsConnectionForm cov e ω')
    (hx : x ∈ e.baseSet) : ω x = ω' x := by
  ext v f
  rw [← e.linearMapAt_symm (R := 𝕜) hx (ω x v f), ← h.apply_symm hx, h'.apply_symm hx,
    e.linearMapAt_symm hx]

/-- The connection forms in two trivializations differ by the gauge transformation of the transition
function `g`: `g ω = dg + ω' g`. -/
theorem IsConnectionForm.coordChange {e' : Trivialization F (π F V)} [MemTrivializationAtlas e']
    (h : IsConnectionForm cov e ω) (h' : IsConnectionForm cov e' ω') (hx : x ∈ e.baseSet)
    (hx' : x ∈ e'.baseSet) (v : TangentSpace I x) (f : F) :
    e.coordChangeL 𝕜 e' x (ω x v f) =
      mvfderiv I (fun y ↦ e.coordChangeL 𝕜 e' y f) x v + ω' x v (e.coordChangeL 𝕜 e' x f) := by
  have h1 {y : M} (hy : y ∈ e.baseSet ∩ e'.baseSet) (f : F) :
      e.coordChangeL 𝕜 e' y f = e'.linearMapAt 𝕜 y (e.symm y f) := by
    rw [e.coordChangeL_apply e' hy, e'.coe_linearMapAt_of_mem hy.2]
  have h2 : (fun y ↦ e.coordChangeL 𝕜 e' y f) =ᶠ[𝓝 x] fun y ↦ e'.linearMapAt 𝕜 y (e.symm y f) := by
    filter_upwards [(e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hx, hx'⟩] with y hy using h1 hy f
  rw [h1 ⟨hx, hx'⟩, ← h.apply_symm hx, h' x hx' _ (mdifferentiableAt_symm f hx), h1 ⟨hx, hx'⟩]
  congr 1
  rw [mvfderiv, mvfderiv, h2.mfderiv_eq, h1 ⟨hx, hx'⟩]

variable (e ω) in
/-- The operator `d + ω` in a trivialization. -/
private noncomputable def ofForm (s : (x : M) → V x) (x : M) : TangentSpace I x →L[𝕜] V x :=
  e.symmL 𝕜 x ∘L (mvfderiv I (fun y ↦ e.linearMapAt 𝕜 y (s y)) x +
    ContinuousLinearMap.apply 𝕜 F (e.linearMapAt 𝕜 x (s x)) ∘L ω x)

private theorem isCovariantDerivativeOn_ofForm : IsCovariantDerivativeOn F (ofForm e ω) e.baseSet where
  add {s s' x} hs hs' hx := by
    rw [mdifferentiableAt_linearMapAt hx] at hs hs'
    ext v
    have h1 := mvfderiv_fun_add hs hs'
    simp only [ofForm, Pi.add_apply, map_add, h1]
    simp
    abel
  leibniz {s g x} hs hg hx := by
    rw [mdifferentiableAt_linearMapAt hx] at hs
    ext v
    have h1 := mvfderiv_fun_smul hg hs
    have h2 : e.symmL 𝕜 x (e.linearMapAt 𝕜 x (s x)) = s x := by
      rw [e.symmL_apply hx, e.symm_linearMapAt hx]
    simp only [ofForm, Pi.smul_apply', map_smul, h1]
    simp [h2, -Trivialization.symmL_apply]
    module

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] [ContMDiffVectorBundle 1 F V I] in
private theorem ofForm_apply_symm (hx : x ∈ e.baseSet) (v : TangentSpace I x) (f : F) :
    ofForm e ω (fun y ↦ e.symm y f) x v = e.symm x (ω x v f) := by
  simp [ofForm, mvfderiv_symm f hx, e.symmL_apply hx, e.linearMapAt_symm hx]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- A one-form is the connection form as soon as it gives the covariant derivatives of the sections
that are constant in the trivialization. -/
theorem isConnectionForm_iff_symm : IsConnectionForm cov e ω ↔
    ∀ x ∈ e.baseSet, ∀ (v : TangentSpace I x) (f : F), cov (fun y ↦ e.symm y f) x v = e.symm x (ω x v f) := by
  refine ⟨fun h x hx ↦ h.apply_symm hx, fun h x hx s hs v ↦ ?_⟩
  have h1 (s : (x : M) → V x) := IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOn
    (isCovariantDerivativeOn_ofForm (e := e) (ω := ω)) hx (σ := s)
  have h2 : cov s x = ofForm e ω s x := by
    rw [← sub_eq_zero, ← h1 s hs, ← e.symm_linearMapAt (R := 𝕜) hx (s x), h1 _ (mdifferentiableAt_symm _ hx)]
    ext v
    simp [h x hx, ofForm_apply_symm hx]
  rw [h2]
  exact e.continuousLinearMapAt_symmL hx _

variable (cov e) in
/-- When the fibre has finite dimension, a covariant derivative has a connection form in every
trivialization. -/
theorem exists_isConnectionForm : ∃ ω, IsConnectionForm cov e ω := by
  let D (x : M) : V x →L[𝕜] TangentSpace I x →L[𝕜] V x := cov.isCovariantDerivativeOn.difference
    (isCovariantDerivativeOn_ofForm (e := e) (ω := 0)) x
  let A (x : M) : F →ₗ[𝕜] E →L[𝕜] F :=
    { toFun f := e.continuousLinearMapAt 𝕜 x ∘L D x (e.symmL 𝕜 x f)
      map_add' f g := by rw [map_add, map_add]; exact ContinuousLinearMap.comp_add _ _ _
      map_smul' c f := by rw [map_smul, map_smul]; exact ContinuousLinearMap.comp_smul _ _ _ }
  refine ⟨fun x ↦ (A x).toContinuousLinearMap.flip, isConnectionForm_iff_symm.2 fun x hx v f ↦ ?_⟩
  have h1 : D x (e.symm x f) v = cov (fun y ↦ e.symm y f) x v := by
    rw [IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOn
      (isCovariantDerivativeOn_ofForm (e := e) (ω := 0)) hx (mdifferentiableAt_symm f hx)]
    simp [ofForm_apply_symm hx, ← e.symmL_apply (R := 𝕜) hx]
  rw [← h1, ← e.symmL_apply (R := 𝕜) hx f]
  exact (e.symm_linearMapAt hx _).symm

end Published2
