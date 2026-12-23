/-
The linearised Kapustin–Witten operator as the derivative of the equations.
-/
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The linearisation as a derivative

The linearisation of the Kapustin–Witten equations with gauge fixing is their derivative along the
lines through the fields, together with the gauge condition.

## Main results

* `KapustinWitten.hasDerivAt_jetEquations`: the derivative of the equations in jets.
* `KapustinWitten.hasDerivAt_equations`: the operator is the derivative of the equations.
* `KapustinWitten.isLinearisationOn_iff_hasDerivAt`: a bounded operator between the weighted spaces
  is the linearisation if and only if its values are these derivatives and gauge conditions.
-/

open MeasureTheory
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

universe w

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem hasDerivAt_add_smul (X x : 𝔸) : HasDerivAt (fun s : ℝ => X + s • x) x 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add X

/-- The derivative of a commutator along two lines. -/
theorem hasDerivAt_commutator (X Y x y : 𝔸) :
    HasDerivAt (fun s : ℝ => (X + s • x) * (Y + s • y) - (Y + s • y) * (X + s • x))
      ((X * y - y * X) + (x * Y - Y * x)) 0 := by
  have h := hasDerivAt_add_smul (𝔸 := 𝔸)
  refine (((h X x).mul (h Y y)).sub ((h Y y).mul (h X x))).congr_deriv ?_
  simp only [zero_smul, add_zero]
  abel

/-- **The derivative of the Kapustin–Witten equations** at the jets `A`, `φ` on the jets of a pair
`j` consists of the first two components of the linearisation. -/
theorem hasDerivAt_jetEquations (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : OneJet 𝔸)
    (j : OneJet 𝔸 × OneJet 𝔸) :
    HasDerivAt (fun s : ℝ => jetEquations g c (A + s • j.1) (φ + s • j.2))
      ((jetLinearization g c A.1 φ.1 j).1, (jetLinearization g c A.1 φ.1 j).2.1) 0 := by
  have h := hasDerivAt_add_smul (𝔸 := 𝔸)
  refine .prodMk (hasDerivAt_pi.2 fun μ => hasDerivAt_pi.2 fun ν => ?_) ?_
  · refine HasDerivAt.congr_deriv (.add (.sub (.add (.sub (h _ _) (h _ _))
      (hasDerivAt_commutator (A.1 μ) (A.1 ν) (j.1.1 μ) (j.1.1 ν)))
      (hasDerivAt_commutator (φ.1 μ) (φ.1 ν) (j.2.1 μ) (j.2.1 ν)))
      (.const_smul _ <| .fun_sum fun γ _ => .fun_sum fun δ _ => .fun_sum fun κ _ => .fun_sum
        fun l _ => .const_smul _ (.sub (.add (.sub (h _ _) (h _ _))
          (hasDerivAt_commutator (A.1 κ) (φ.1 l) (j.1.1 κ) (j.2.1 l)))
          (hasDerivAt_commutator (A.1 l) (φ.1 κ) (j.1.1 l) (j.2.1 κ))))) ?_
    refine congrArg₂ _ ?_ (congrArg _ <| Fintype.sum_congr _ _ fun γ => Fintype.sum_congr _ _
      fun δ => Fintype.sum_congr _ _ fun κ => Fintype.sum_congr _ _ fun l => congrArg _ ?_) <;>
      beta_reduce <;> abel
  · refine HasDerivAt.congr_deriv (.add (.fun_sum fun ν _ => .const_smul _ (h _ _))
      (.fun_sum fun μ _ => .fun_sum fun ν _ => .const_smul _ (.add (h _ _)
        (hasDerivAt_commutator (A.1 μ) (φ.1 ν) (j.1.1 μ) (j.2.1 ν))))) ?_
    simp only [jetLinearization, divergence, ← add_assoc, smul_add _ _ (_ - _),
      Finset.sum_add_distrib]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W} {𝒰 : Atlas P o} {lam : ℝ}

/-- The components of `η + s ξ`. -/
theorem component_add_smul (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (η ξ : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) (s : ℝ) :
    component φ (η + s • ξ) = component φ η + s • component φ ξ := by
  ext z μ
  by_cases h : param φ z ∈ interiorOpens W <;> simp [component, h]

/-- The jet of `η + s ξ`. -/
theorem jet_add_smul {η ξ : Coord → Fin 4 → 𝔸} {z : Coord}
    (hη : ∀ μ, DifferentiableAt ℝ (fun w => η w μ) z)
    (hξ : ∀ μ, DifferentiableAt ℝ (fun w => ξ w μ) z) (s : ℝ) :
    jet (η + s • ξ) z = jet η z + s • jet ξ z := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h := ((hη ν).hasFDerivAt.add ((hξ ν).hasFDerivAt.const_smul s)).fderiv
  exact congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1)) h

/-- **The operator is the derivative of the equations**: at the interior points of a chart inside
a member of the cover, the left sides of the Kapustin–Witten equations of the fields
`(A + s a, Φ + s ϕ)` have the first two components of the operator at `(A, Φ)` on the jets of
`(a, ϕ)` as their derivative at `s = 0`. -/
theorem hasDerivAt_equations
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} (hi : φ.source ⊆ P.baseSet i)
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) {F : ℝ → Fields P}
    {a ϕ : (interiorBundle P).adjointForms 1}
    (hA : ∀ s, (F s).connection.form = (F 0).connection.form + s • a.1)
    (hΦ : ∀ s, (F s).higgs = (F 0).higgs + s • ϕ) {v : Target 𝔸}
    (hv : v = linearization g (F 0) φ i z
      (jet (component φ (a.1 i)) z, jet (component φ (ϕ.1 i)) z)) :
    HasDerivAt (fun s => equations g (F s) φ i z) (v.1, v.2.1) 0 := by
  have hd (b : (interiorBundle P).adjointForms 1) (μ : Fin 4) :
      DifferentiableAt ℝ (fun w => component φ (b.1 i) w μ) z :=
    (contDiffAt_component hφ hz hpos (fun _ hx => contDiffWithinAt_formInChartB (b.2.1 i)
      (hx ▸ hi (param_mem_source hz))) μ).differentiableAt (by simp)
  have hF := contDiffAt_connectionIn_higgsIn (F 0) hφ hi hz hpos
  have e (s : ℝ) : equations g (F s) φ i z = jetEquations (gram g φ z)
      (divCoeff (gram g φ) (domain φ) z)
      (jet ((F 0).connectionIn φ i) z + s • jet (component φ (a.1 i)) z)
      (jet ((F 0).higgsIn φ i) z + s • jet (component φ (ϕ.1 i)) z) := by
    have h : (F s).connectionIn φ i = (F 0).connectionIn φ i + s • component φ (a.1 i) := by
      rw [Fields.connectionIn, hA]
      exact component_add_smul φ _ _ s
    have h' : (F s).higgsIn φ i = (F 0).higgsIn φ i + s • component φ (ϕ.1 i) := by
      rw [Fields.higgsIn, hΦ]
      exact component_add_smul φ _ _ s
    rw [equations, h, h', jet_add_smul (fun μ => (hF μ).1.differentiableAt (by simp)) (hd a),
      jet_add_smul (fun μ => (hF μ).2.differentiableAt (by simp)) (hd ϕ)]
  rw [funext e, hv]
  exact hasDerivAt_jetEquations _ _ _ _ (_, _)

/-- **The linearisation as a derivative.**  A bounded operator `T : y^λ H¹₀ → y^{λ-1} L²` is the
linearisation of the Kapustin–Witten equations at `(A, Φ)` with gauge fixing if and only if for
every pair `(a, ϕ)`, almost everywhere in each chart, the first two components of `T (a, ϕ)` are
the derivative at `s = 0` of the equations of `(A + s a, Φ + s ϕ)`, and the last one is
`−∇_A^μ a_μ − [Φ^μ, ϕ_μ]`. -/
theorem isLinearisationOn_iff_hasDerivAt [CompleteSpace 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {F : Fields P} {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)} :
    IsLinearisationOn g F T ↔ ∀ f, ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), ∀ h d A Φ a ϕ v,
      h = gram g (𝒰.chart c) z → d = divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z →
      A = jet (F.connectionIn (𝒰.chart c) (𝒰.triv c)) z →
      Φ = jet (F.higgsIn (𝒰.chart c) (𝒰.triv c)) z → a = unweight lam (z 3) (f.rep c z).1 →
      ϕ = unweight lam (z 3) (f.rep c z).2 → v = z 3 ^ (lam - 1) • (T f).rep c z →
      HasDerivAt (fun s : ℝ => jetEquations h d (A + s • a) (Φ + s • ϕ)) (v.1, v.2.1) 0 ∧
        v.2.2 = -(divergence h⁻¹ d A.1 a +
          ∑ μ, ∑ ν, h⁻¹ μ ν • (Φ.1 μ * ϕ.1 ν - ϕ.1 ν * Φ.1 μ)) := by
  refine forall₂_congr fun f c => Filter.eventually_congr ?_
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
  have hz' : 0 < z 3 := hz.2
  rw [← inv_smul_eq_iff₀ (Real.rpow_pos_of_pos hz' _).ne', ← Real.rpow_neg hz'.le, neg_sub]
  have e := hasDerivAt_jetEquations (gram g (𝒰.chart c) z)
    (divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z)
    (jet (F.connectionIn (𝒰.chart c) (𝒰.triv c)) z) (jet (F.higgsIn (𝒰.chart c) (𝒰.triv c)) z)
    (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2)
  refine ⟨?_, fun H => ?_⟩
  · rintro H _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    rw [H]
    exact ⟨e, rfl⟩
  · have H' := H _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    have e' := Prod.ext_iff.1 (H'.1.unique e)
    exact Prod.ext e'.1 (Prod.ext e'.2 H'.2)

end KapustinWitten
