/-
Targets of holomorphic curves with boundary on a conical Lagrangian, and their families.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Targets and their families

The covectors of three-space without the zero covectors are scaled by the positive numbers.  A
target is an almost complex structure there with a weight `f`; the differential of `f p dq`
measures the energy of holomorphic curves, and its primitive the action of paths with ends on a
conical Lagrangian.  Sizes of vectors are measured in the cylindrical metric, which the scalings
keep.  A family of targets is closed under the scalings and sequentially compact, so limits of
scaled curves are curves for a member.

## Main definitions

* `KnotContact.Compactness.Target`, `KnotContact.Compactness.Target.area`, `KnotContact.Compactness.Target.scale`: targets.
* `KnotContact.Compactness.IsCurve`: holomorphic maps of a part of a closed domain, with edges in a set.
* `KnotContact.Compactness.gradientSize`, `KnotContact.Compactness.Target.energy`, `KnotContact.Compactness.Target.halfAction`:
  their gradient, energy and action.
* `KnotContact.Compactness.IsLagrangianCone`, `KnotContact.Compactness.IsFamily`: the hypotheses of compactness.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KnotContact.Compactness

/-- The pairs of a point and a covector that is not zero. -/
def punctured : Set Phase :=
  {x | x.2 ≠ 0}

/-- The multiplication of the covectors by `c`, as a linear map. -/
def fibreScaling (c : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.id ℝ Space).prodMap (c • ContinuousLinearMap.id ℝ Space)

/-- An almost complex structure and the weight `f` of the form `f p dq`. -/
structure Target where
  /-- The almost complex structure. -/
  acs : Phase → Phase →L[ℝ] Phase
  /-- The weight. -/
  weight : Phase → ℝ

namespace Target

variable (T : Target)

/-- The form `f p dq`. -/
def form (x v : Phase) : ℝ :=
  T.weight x * ⟪x.2, v.1⟫

/-- The differential of the form `f p dq`. -/
def area (x v w : Phase) : ℝ :=
  fderiv ℝ T.weight x v * ⟪x.2, w.1⟫ - fderiv ℝ T.weight x w * ⟪x.2, v.1⟫ +
    T.weight x * liouvillePairing v w

/-- The target seen after multiplication of the covectors by `c`. -/
def scale (c : ℝ) : Target where
  acs x := (fibreScaling c⁻¹).comp ((T.acs (scaleFibre c x)).comp (fibreScaling c))
  weight x := c * T.weight (scaleFibre c x)

/-- The energy density at the point `z` of a map of the closed domain `S`. -/
def density (S : Set ℂ) (u : ℂ → Phase) (z : ℂ) : ℝ :=
  T.area (u z) (fderivWithin ℝ u S z 1) (fderivWithin ℝ u S z Complex.I)

/-- The energy of a map of the closed domain `S` on the set `D`. -/
def energy (S D : Set ℂ) (u : ℂ → Phase) : ℝ≥0∞ :=
  ∫⁻ z in D ∩ S, ENNReal.ofReal (T.density S u z)

/-- The action of the half circle of radius `r` about the real point `x`, from the right to the
left. -/
def halfAction (u : ℂ → Phase) (x r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, T.form (u (x + r * Complex.exp (t * Complex.I)))
    (fderivWithin ℝ u upperHalf (x + r * Complex.exp (t * Complex.I))
      (r * Complex.exp (t * Complex.I) * Complex.I))

end Target

/-- The targets of a cylindrical structure, with the contact form `p dq / ‖p‖`. -/
def cylindricalTargets (J : Phase → Phase →L[ℝ] Phase) : Set Target :=
  {T | EqOn T.acs J punctured ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured}

/-- The map `u` is holomorphic for `J` on the part of the closed domain `S` in the open set `D`,
smooth up to the edges, which it sends into `L`. -/
structure IsCurve (J : Phase → Phase →L[ℝ] Phase) (L : Set Phase) (S D : Set ℂ) (u : ℂ → Phase) :
    Prop where
  isOpen : IsOpen D
  contDiffOn : ContDiffOn ℝ ∞ u (D ∩ S)
  mapsTo : MapsTo u (D ∩ S) punctured
  holomorphic : ∀ z ∈ D ∩ S, fderivWithin ℝ u S z 1 +
    J (u z) (fderivWithin ℝ u S z Complex.I) = 0
  boundary : MapsTo u (D ∩ frontier S) L

/-- The size of the differential of a map of `S` at `z` in the cylindrical metric. -/
def gradientSize (S : Set ℂ) (u : ℂ → Phase) (z : ℂ) : ℝ :=
  ‖(ContinuousLinearMap.fst ℝ Space Space).comp (fderivWithin ℝ u S z)‖ +
    ‖(u z).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ u S z)‖

/-- How far `x` is from `y`, relative to the size of the covector of `y`. -/
def relDist (x y : Phase) : ℝ :=
  ‖x.1 - y.1‖ + ‖y.2‖⁻¹ * ‖x.2 - y.2‖

/-- The maps `f n` of the closed domain `S` converge to `g` with all derivatives, locally uniformly
on the part of `S` in the open set `D`. -/
def TendstoSmoothlyOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S D : Set E) (f : ℕ → E → F) (g : E → F) : Prop :=
  ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) S)
    (iteratedFDerivWithin ℝ k g S) atTop (D ∩ S)

/-- The targets `T n` converge to `T'` with all derivatives, locally uniformly off the zero
covectors. -/
def TendstoTarget (T : ℕ → Target) (T' : Target) : Prop :=
  TendstoSmoothlyOn univ punctured (fun n => (T n).acs) T'.acs ∧
    TendstoSmoothlyOn univ punctured (fun n => (T n).weight) T'.weight

/-- `L` is a Lagrangian submanifold of the covectors that are not zero, closed there, and a cone;
the form `p dq` vanishes on it. -/
structure IsLagrangianCone (L : Set Phase) : Prop where
  subset : L ⊆ punctured
  mem_of_mem_closure : ∀ x ∈ closure L, x.2 ≠ 0 → x ∈ L
  scale_mem : ∀ x ∈ L, ∀ c : ℝ, 0 < c → scaleFibre c x ∈ L
  straight : ∀ x ∈ L, ∃ (φ : OpenPartialHomeomorph Phase Phase) (V : Submodule ℝ Phase),
    x ∈ φ.source ∧ φ.source ⊆ punctured ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧ Module.finrank ℝ V = 3 ∧ ∀ y ∈ φ.source, (y ∈ L ↔ φ y ∈ V)
  inner_eq_zero : ∀ γ : ℝ → Phase, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ L) → ∀ t,
    ⟪(γ t).2, (deriv γ t).1⟫ = 0

/-- A family of targets that is closed under the scalings and sequentially compact.  Each member
tames the form `dp ∧ dq`, and its energy densities are not negative. -/
structure IsFamily (𝒯 : Set Target) : Prop where
  contDiffOn_acs : ∀ T ∈ 𝒯, ContDiffOn ℝ ∞ T.acs punctured
  contDiffOn_weight : ∀ T ∈ 𝒯, ContDiffOn ℝ ∞ T.weight punctured
  apply_apply : ∀ T ∈ 𝒯, ∀ x ∈ punctured, ∀ v, T.acs x (T.acs x v) = -v
  liouvillePairing_pos : ∀ T ∈ 𝒯, ∀ x ∈ punctured, ∀ v ≠ 0, 0 < liouvillePairing v (T.acs x v)
  area_nonneg : ∀ T ∈ 𝒯, ∀ x ∈ punctured, ∀ v, 0 ≤ T.area x v (T.acs x v)
  scale_mem : ∀ T ∈ 𝒯, ∀ c : ℝ, 0 < c → T.scale c ∈ 𝒯
  exists_limit : ∀ T : ℕ → Target, (∀ n, T n ∈ 𝒯) → ∃ T' ∈ 𝒯, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    TendstoTarget (fun n => T (φ n)) T'

end KnotContact.Compactness
