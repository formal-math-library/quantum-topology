/-
The signs of the four sides of a square of reducible trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GluedPaths

/-!
# Squares of reducible trajectories

One component of the one-form moves from `-1` to `1`, and other constant data in the boundary of
the blow-up move at another time.  The two motions, one after the other in both orders, are the
sides of a square.  The product of the signs of their borders is the sign of a transport along the
equations which depend on both times.

## Main definition

* `TorusCube.squareOperator`: the equations.

## Main result

* `TorusCube.eventually_transportSign_squareOperator`: the product of the signs.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border TransportSign)
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open Manifold.FlatTorus
open scoped Manifold ContDiff RealInnerProductSpace Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

attribute [local instance] SliceDatum.normedSections SliceDatum.innerSections

/-- The equation along a path of constant data which depends on two times: in the first one the
component `k` of the one-form moves from `-1` to `1`, and in the second one the data `m` and `p`
move. -/
def squareOperator (ν : Fin 3 → ℝ) (β : ℝ) (m : EReal → Fin 3 → ℝ) (k : Fin 3) (p : EReal → ℍ[ℝ])
    (a b : EReal) : ExtendedPath (FlatTorus 3) → ExtendedPath (FlatTorus 3) :=
  cubeOperator ν β (fun t => Function.update (m (t + b)) k (crossTime (t + a))) fun t => p (t + b)

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
  {ν : Fin 3 → ℝ} {β : ℝ} {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} {k : Fin 3}

/-- The equations of the square in terms of the operators of its points. -/
theorem squareOperator_eq_iff {K N : EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
    (h : ∀ x : ℝ, HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
      (fun b => cubePoint (Function.update (m b) k x) 0 (p b)) hn 0
        fun b => K b + ((x + 1) / 2) • (N b - K b)) {δ : ℝ} (a b : EReal) :
    (IsLinearMap ℝ fun v : slowPaths datum.Slice δ => squareOperator ν β m k p a b v.1) ∧
    ∀ v w : slowPaths datum.Slice δ, squareOperator ν β m k p a b v.1 = w.1 ↔
      SolvesPath (freeOperator hn)
        (fun t => K (t + b) + ((crossTime (t + a) + 1) / 2) • (N (t + b) - K (t + b)))
        (slowSections datum.isLocalFrameOn δ w) (slowSections datum.isLocalFrameOn δ v) := by
  have h0 : squareOperator ν β m k p a b = _ :=
    cubeOperator_eq ν β (fun t => Function.update (m (t + b)) k (crossTime (t + a)))
      fun t => p (t + b)
  rw [h0]
  exact ⟨isLinearMap_pathOperator datum.contMDiff_field datum.field_ne_zero
    fun t => h (crossTime (t + a)) (t + b),
    pathOperator_eq_iff datum.contMDiff_field datum.field_ne_zero
      fun t => h (crossTime (t + a)) (t + b)⟩

variable {hT : SolvableOperator (freeOperator hn)}
  {K N : EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields datum.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields datum.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields datum.isLocalFrameOn SpinorPair))}

/-- **The product of the signs of the four sides of a square** is the sign of its transport. -/
theorem eventually_transportSign_squareOperator (h₀ : ∀ x : ℝ,
      HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
        (fun b => cubePoint (Function.update (m b) k x) 0 (p b)) hn 0
          fun b => K b + ((x + 1) / 2) • (N b - K b))
    (h : IsSquareTerm hT (fun a b => K b + ((crossTime a + 1) / 2) • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields datum.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {L : 𝓛 → Completion (SmoothSection datum.pairs) →L[ℝ]
        Completion (SmoothSection datum.pairs)}
      {σ : 𝓛 → 𝓛 → BorderFunction datum.pairs.cylinder.jets
        (Lp SlicePair 2 datum.metric.cylinder.volume)},
      datum.AreSigns L σ → ∀ {x x' y y' : 𝓛}, L x = datum.sliceTerms B δ (⊤, ⊥) →
      L x' = datum.sliceTerms B δ (⊥, ⊥) → L y = datum.sliceTerms B δ (⊤, ⊤) →
      L y' = datum.sliceTerms B δ (⊥, ⊤) →
      ∀ {b c f g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
        {sb sc sf sg : ℤ},
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ ⊥ 0) (σ y' x') c sc →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
        SliceDatum.IsSigned hδ (datum.cylinderOperator B δ 0 ⊤) (σ y y') g sg →
        sb * sf * (sc * sg) ≠ 0 ∧ ∀ᶠ T : ℝ in atTop, TransportSign
          (fun x => squareOperator ν β m k p (2 * T * (1 - x) : ℝ) (2 * T * x : ℝ))
          (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))
          (b.append (f.transport (shift (-(2 * T))) (shift (2 * T))))
          ((c.transport (shift (-(2 * T))) (shift (2 * T))).append g)
          ((-1) ^ (b.m * (f.m + f.n) + c.n * (g.m + g.n)) * (sb * sf * (sc * sg))) := by
  have h0 := squareOperator_eq_iff (δ := 0) h₀
  filter_upwards [SliceDatum.eventually_isSwitched h h',
    SliceDatum.eventually_transportSign_zero h h' hgap (fun a b => (h0 a b).1)
      fun a b => (h0 a b).2]
    with δ h1 h2 hδ 𝓛 L σ hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc hf hg
  have h3 := h1 hδ (squareOperator ν β m k p) (fun a b => (squareOperator_eq_iff h₀ a b).1)
    fun a b => (squareOperator_eq_iff h₀ a b).2
  have hfar (w : slowPaths datum.Slice δ) : Tendsto (fun t => Real.exp (δ * t) *
      datum.largestSize (pathsCongr datum.sectionEquiv (slowSections datum.isLocalFrameOn δ) w t))
        (Bornology.cobounded ℝ) (𝓝 0) :=
    (tendsto_exp_mul_largestValue hδ w).congr fun t => congrArg
      (Real.exp (δ * t) * largestValue datum.isLocalFrameOn SpinorPair ·)
        (datum.sectionEquiv.symm_apply_apply _).symm
  obtain ⟨h4, h5⟩ := hσ.eventually_transportSign_iff (τ := shift)
    (Q₀ := evalForms datum.Slice) h3 rfl (arePaths_slowSections.congr datum.sectionEquiv)
    (areLocalForms_evalForms.congr datum.sectionEquiv) (fun l hl c => comp_shift_mem_evalForms hl c)
    (fun v _ hv => eq_zero_of_evalForms hv) hfar hx hx' hy hy' hb.hasSign hc.hasSign hf.hasSign
    hg.hasSign hb.mem_evalForms hc.mem_evalForms hf.mem_evalForms hg.mem_evalForms
  refine ⟨h4, h5.mono fun T hT => ?_⟩
  have h6 := (hT _).2 rfl
  have h7 (b : Border (ExtendedPath datum.Slice) (ExtendedPath datum.Slice)) :
      b.transport (shift 0) (shift (-0)) = b := by
    have h : shift (0 : ℝ) = (id : ExtendedPath datum.Slice → _) :=
      funext fun v => funext fun t => congrArg v (sub_zero t)
    rw [neg_zero, h]
    rfl
  have h8 : (-1 : ℤ) ^ (b.m * (f.m + f.n) + c.m * (g.m + g.n) + (c.m + c.n) * (g.m + g.n)) =
      (-1) ^ (b.m * (f.m + f.n) + c.n * (g.m + g.n)) := by
    rw [show b.m * (f.m + f.n) + c.m * (g.m + g.n) + (c.m + c.n) * (g.m + g.n) =
      b.m * (f.m + f.n) + c.n * (g.m + g.n) + 2 * (c.m * (g.m + g.n)) by ring, pow_add _ _ (2 * _),
      pow_mul, neg_one_sq, one_pow, mul_one]
  erw [h7, h7, h8] at h6
  obtain ⟨h7, h8⟩ := h6.isFraming (mul_ne_zero (by simp) h4)
  exact h2 (p := fun x => 2 * T * (1 - x)) (q := fun x => 2 * T * x) (by fun_prop) (by fun_prop)
    h7 h8 h6

end FurtherTheory.TorusCube
