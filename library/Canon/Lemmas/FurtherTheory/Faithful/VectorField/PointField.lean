/-
The vector fields of the points of a surface along a torus of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GaugeFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Generic
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Induction
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentPairing
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusPeriod

/-!
# Vector fields along a torus of representations

Along a torus of monomial representations, every point of the surface and every pair of different
indices give a field of tangent vectors of the irreducible locus, those of the forms with support
near the point.  The fields depend continuously on the point.

## Main definition

* `FurtherTheory.Faithful.InducedTorus.pointVector`: the vector fields.

## Main results

* `FurtherTheory.Faithful.InducedTorus.formInner_pointVector`
* `FurtherTheory.Faithful.InducedTorus.continuous_pointVector`
-/

open Complex Filter FlatConnection Function Matrix QuantumRep.SUn Set Topology
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ ρ₀ : IrreducibleRep g n d} [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d)]

namespace InducedTorus

variable (T : InducedTorus ι σ ρ₀) (a : Fin T.dim → ℂ) {i j : Fin n} {x : ℂ}

variable (h i j) in
/-- The tangent vector of the form with support near the point `x`. -/
def pointVector (x : ℂ) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  Classical.epsilon fun v => IsTangentForm h (T.rep a) v (T.pointSum a i j x)

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
  (hpc : IsProperCocompact ι)

include hA hg hh hι hpc

/-- The form of the vector. -/
theorem isTangentForm_pointVector (hx : x ∈ upperHalfPlaneSet) (hij : i ≠ j) :
    IsTangentForm h (T.rep a) (T.pointVector h a i j x) (T.pointSum a i j x) := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (T.rep a)
  refine Classical.epsilon_spec (exists_isTangentForm hL hg hh hι hpc (fun z hz => ?_)
    (fun z hz => T.trace_pointSum a i j hpc hx hij hz) (T.isEquivariantForm_pointSum a i j hpc hx))
  exact ((T.contDiffAt_pointSum a i j hpc hx hz).comp z (f := fun z => (a, z))
    (by fun_prop)).contDiffWithinAt

/-- The inner product of the vector with a holomorphic form is an entry of the form at the point, up
to a phase. -/
theorem formInner_pointVector {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) (hx : x ∈ upperHalfPlaneSet)
    (hij : i ≠ j) {ψ b : ℂ → Matrix (Fin n) (Fin n) ℂ} (hψ : IsAdjointDifferential h (T.rep a) ψ)
    (hb : IsTangentForm h (T.rep a) (T.pointVector h a i j x) b) :
    formInner χ ψ b = phaseAt (T.weight a i j) x * conj (ψ x i j) := by
  rw [IsTangentForm.formInner_eq hι hpc hχ hψ hb (T.isTangentForm_pointVector a hA hg hh hι hpc hx
    hij)]
  exact T.integral_inner_pointSum a i j hpc hx hχ (toVec_smul_moebius hι hψ)
    ((toVecCLM n).differentiable.comp_differentiableOn (differentiableOn_of_isAdjointDifferential
      hψ))

/-- **The vectors depend continuously on the point.** -/
theorem continuous_pointVector : Continuous fun q : UpperHalfPlane × {q : Fin n × Fin n //
    q.1 ≠ q.2} => T.pointVector h a q.2.1.1 q.2.1.2 (q.1 : ℂ) := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hpc.exists_cutoff
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (T.rep a)
  refine continuous_prod_of_discrete_right.2 fun q => ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_ :
    Continuous fun (x : UpperHalfPlane) k => T.pointVector h a q.1.1 q.1.2 (x : ℂ) k)
  obtain ⟨ψ, hψ, e⟩ := exists_formInner_eq hι hpc ⟨h1, h2, h3, h4, h5⟩ hg hh hL
    (EuclideanSpace.proj k).toLinearMap
  have h6 : ∀ x : UpperHalfPlane, T.pointVector h a q.1.1 q.1.2 (x : ℂ) k =
      (phaseAt (T.weight a q.1.1 q.1.2) x * conj (ψ x q.1.1 q.1.2)).re := fun x => by
    have h7 := T.isTangentForm_pointVector a hA hg hh hι hpc x.2 q.2
    rw [← T.formInner_pointVector a hA hg hh hι hpc ⟨h1, h2, h3, h4, h5⟩ x.2 q.2 hψ h7, ← e _ _ h7]
    rfl
  have hc : ∀ {f : ℂ → ℂ}, ContinuousOn f upperHalfPlaneSet →
      Continuous fun x : UpperHalfPlane => f x := fun hf =>
    hf.comp_continuous UpperHalfPlane.continuous_coe fun x => x.2
  simp only [h6]
  have h7 := hc (T.differentiableOn_weight a q.1.1 q.1.2).continuousOn
  exact continuous_re.comp (((h7.sub (Complex.continuous_conj.comp h7)).cexp).mul
    (Complex.continuous_conj.comp (hc (hψ.1 q.1.1 q.1.2).continuousOn)))

end InducedTorus

end FurtherTheory.Faithful
