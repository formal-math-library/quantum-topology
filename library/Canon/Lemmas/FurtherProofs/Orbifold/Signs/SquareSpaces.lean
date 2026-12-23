/-
Spaces of paths of sections as square integrable sections over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Paths of sections and square integrable sections

Let the paths of smooth sections over a closed manifold in a space be, after a weight, square
integrable over the cylinder.  If the weak solutions of the equation `x' - A x + B(t) x = f` with a
right hand side `f` in the space lie in the space, then the operator is realised by an operator on
the sections of class `L²_1` over the cylinder.

## Main definitions

* `FurtherProofs.Orbifold.IsSquareSpace Φ φ`: the paths are square integrable.
* `FurtherProofs.Orbifold.IsSquareSpace.weakSpaces`: the paths as sections.

## Main result

* `FurtherProofs.Orbifold.IsSquareSpace.realises`: the operator.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (WeakSpaces denseRange_of_smul toLpL)

open OrbifoldSpace

/-- A bounded weak solution without the weight. -/
private theorem isWeak_and_mem {S G : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {i A : S →ₗ[ℝ] G} {B B' : ℝ → G →L[ℝ] G} {φ : ℝ → ℝ} {f : ℝ → G}
    (hφ : ContDiff ℝ ∞ φ) (hB' : ∀ t, B' t = B t - deriv φ t • ContinuousLinearMap.id ℝ G)
    {p : ℝ →ᵇ G} (h : IsWeak i A B' (fun t => Real.exp (φ t) • f t) p) :
    ∃ x ∈ weightedBounded φ, IsWeak i A B f x ∧ ∀ t, Real.exp (φ t) • x t = p t := by
  have hp (t : ℝ) : Real.exp (φ t) • Real.exp (-φ t) • p t = p t := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨fun t => Real.exp (-φ t) • p t, ⟨hφ.continuous.neg.rexp.smul p.continuous, ‖p‖, fun t =>
    (hp t).symm ▸ p.norm_coe_le_norm t⟩,
    .of_expSmul (fun t => (hφ.differentiable (by simp) t).hasDerivAt) ?_, hp⟩
  simpa only [hp, ← hB'] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F}
  {φ : ℝ → ℝ}

/-- The paths of sections `Φ u` are square integrable over the cylinder after the weight `exp φ`,
and all products of a vector with a test function of the time are among them. -/
structure IsSquareSpace (Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F) (φ : ℝ → ℝ) : Prop where
  injective : Function.Injective Φ
  continuous (u : U₀) : Continuous fun t => (Φ u t : Completion (SmoothSection F))
  memLp (u : U₀) :
    MemLp (fun t => Real.exp (φ t) • (Φ u t : Completion (SmoothSection F))) 2 volume
  exists_eq_smul {θ : ℝ → ℝ} : ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ v : SmoothSection F,
    ∃ u, Φ u = fun t => θ t • v

namespace IsSquareSpace

open FurtherProofs.InstantonKnot (WeakSpaces denseRange_of_smul toLpL)

variable (Φ φ) in
/-- The paths after the weight `exp φ`. -/
private def weighted : U₀ →ₗ[ℝ] ℝ → Completion (SmoothSection F) :=
  LinearMap.pi fun t => Real.exp (φ t) • toCompletion ∘ₗ LinearMap.proj t ∘ₗ Φ

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] in
private theorem coeFn_toLpL_weighted (h : IsSquareSpace Φ φ) (u : U₀) :
    toLpL (weighted Φ φ) h.memLp u =ᵐ[volume] fun t =>
      Real.exp (φ t) • (Φ u t : Completion (SmoothSection F)) := (h.memLp u).coeFn_toLp

variable (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] in
include h hφ in
/-- The weighted paths are continuous. -/
private theorem continuous_weighted (u : U₀) :
    Continuous fun t => Real.exp (φ t) • (Φ u t : Completion (SmoothSection F)) :=
  hφ.continuous.rexp.smul (h.continuous u)

/-- **The paths as square integrable sections** over the cylinder, after the weight. -/
def weakSpaces : WeakSpaces U₀ F.cylinder.jets (Lp V 2 T.cylinder.volume) where
  value := F.sliceEquiv.symm.toLinearEquiv.toLinearMap ∘ₗ toLpL (weighted Φ φ) h.memLp
  incl := F.cylinder.jetValue
  value_injective := F.sliceEquiv.symm.injective.comp fun u v huv => h.injective <| by
    have h0 : toLpL (weighted Φ φ) h.memLp u = toLpL (weighted Φ φ) h.memLp v := huv
    have h1 := (h.coeFn_toLpL_weighted u).symm.trans (h0 ▸ h.coeFn_toLpL_weighted v)
    have h2 := (Continuous.ae_eq_iff_eq volume (h.continuous_weighted hφ u)
      (h.continuous_weighted hφ v)).1 h1
    exact funext fun t => Completion.coe_injective _
      (smul_right_injective _ (Real.exp_ne_zero (φ t)) (congrFun h2 t))
  incl_injective := F.cylinder.injective_jetValue
  denseRange_value := by
    refine F.sliceEquiv.symm.surjective.denseRange.comp (denseRange_of_smul
      Completion.denseRange_coe fun θ hθ hc v hv => ?_) F.sliceEquiv.symm.continuous
    obtain ⟨v, rfl⟩ := hv
    obtain ⟨u, hu⟩ := h.exists_eq_smul (hφ.neg.exp.mul hθ) hc.mul_left v
    refine ⟨u, (h.coeFn_toLpL_weighted u).trans (.of_forall fun t => ?_)⟩
    simp [hu, smul_smul, ← mul_assoc, ← Real.exp_add]

/-- The value of a path as a function of the time. -/
theorem coeFn_sliceEquiv_value (u : U₀) : F.sliceEquiv ((h.weakSpaces hφ).value u) =ᵐ[volume]
    fun t => Real.exp (φ t) • (Φ u t : Completion (SmoothSection F)) := by
  have e : F.sliceEquiv ((h.weakSpaces hφ).value u) = toLpL (weighted Φ φ) h.memLp u :=
    F.sliceEquiv.apply_symm_apply _
  rw [e]
  exact h.coeFn_toLpL_weighted u

variable {A : End ℝ (SmoothSection F)} {L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
  {B B' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {D : X → X}

private theorem exists_weak (hL : IsTimeOperator A L)
    (hB' : ∀ t, B' t = B t - deriv φ t • ContinuousLinearMap.id ℝ _) {u f : U₀}
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ A)) B
      (fun t => (Φ f t : Completion (SmoothSection F))) fun t => Φ u t) :
    ∃ J, F.cylinder.jetValue J = (h.weakSpaces hφ).value u ∧
      L J + F.sliceTerm B' (F.cylinder.jetValue J) = (h.weakSpaces hφ).value f := by
  have h1 := hw.expSmul fun t => (hφ.differentiable (by simp) t).hasDerivAt
  simp only [← hB'] at h1
  obtain ⟨J, hJ, hJ'⟩ := hL.exists_jet_of_isWeak (h.continuous_weighted hφ f) (h.memLp f)
    (h.continuous_weighted hφ u) (h.memLp u) h1
  refine ⟨J, F.sliceEquiv.injective (Lp.ext ?_), F.sliceEquiv.injective (Lp.ext ?_)⟩
  · exact (MetricBundle.coeFn_sliceEquiv_jetValue J).trans
      (hJ ▸ (h.coeFn_sliceEquiv_value hφ u).symm)
  · exact hJ'.trans (h.coeFn_sliceEquiv_value hφ f).symm

private theorem exists_good (hA : A.IsSymmetric) (hL : IsTimeOperator A L)
    (hB' : ∀ t, B' t = B t - deriv φ t • ContinuousLinearMap.id ℝ _)
    (hgood : ∀ (f : U₀) (x : ℝ → Completion (SmoothSection F)), x ∈ weightedBounded φ →
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion _)) x →
        ∃ u : U₀, (∀ t, (Φ u t : Completion (SmoothSection F)) = x t) ∧ D u = f)
    {J : F.cylinder.jets} {f : U₀}
    (hf : L J + F.sliceTerm B' (F.cylinder.jetValue J) = (h.weakSpaces hφ).value f) :
    ∃ u : U₀, F.cylinder.jetValue J = (h.weakSpaces hφ).value u ∧ D u = f := by
  have h0 := h.coeFn_sliceEquiv_value hφ f
  rw [← hf] at h0
  obtain ⟨x, hx, hw, hxJ⟩ :=
    isWeak_and_mem hφ hB' (hL.isWeak hA (h.continuous_weighted hφ f) h0)
  obtain ⟨u, hux, hu⟩ := hgood f x hx hw
  refine ⟨u, F.sliceEquiv.injective (Lp.ext ?_), hu⟩
  have h1 : (fun t => Real.exp (φ t) • (Φ u t : Completion (SmoothSection F))) = F.slicePath J :=
    funext fun t => (congrArg _ (hux t)).trans (hxJ t)
  have h2 := h.coeFn_sliceEquiv_value hφ u
  rw [h1] at h2
  exact (MetricBundle.coeFn_sliceEquiv_jetValue J).trans h2.symm

/-- **The operator `d/dt - A + B(t)`** is realised over the cylinder, if weak solutions with a good
right hand side are good. -/
theorem realises (hA : A.IsSymmetric) (hL : IsTimeOperator A L)
    (hB' : ∀ t, B' t = B t - deriv φ t • ContinuousLinearMap.id ℝ _)
    (hlin : IsLinearMap ℝ fun u : U₀ => D u)
    (hD : ∀ u f : U₀, D u = f → IsWeak toCompletion (-(toCompletion ∘ₗ A)) B
      (fun t => (Φ f t : Completion (SmoothSection F))) fun t => Φ u t)
    (hgood : ∀ (f : U₀) (x : ℝ → Completion (SmoothSection F)), x ∈ weightedBounded φ →
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion _)) x →
        ∃ u : U₀, (∀ t, (Φ u t : Completion (SmoothSection F)) = x t) ∧ D u = f) :
    (h.weakSpaces hφ).Realises D (L + F.sliceTerm B' ∘L F.cylinder.jetValue) where
  isLinearMap := hlin
  exists_weak u f hf := h.exists_weak hφ hL hB' (hD u f hf)
  exists_good _ _ := h.exists_good hφ hA hL hB' hgood

end IsSquareSpace

end FurtherProofs.Orbifold
