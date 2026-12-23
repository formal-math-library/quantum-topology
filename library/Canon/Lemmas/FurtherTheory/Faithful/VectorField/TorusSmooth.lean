/-
The torus of a monomial representation depends smoothly on its parameters.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AdjointFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Torus

/-!
# Smoothness of the torus

The potentials of a torus of monomial representations are linear in the parameters and holomorphic
in the point.  So the gauge transformations and the representations depend smoothly on the
parameters.

## Main results

* `FurtherTheory.Faithful.InducedTorus.contDiffAt_potential`: joint smoothness of the potentials.
* `FurtherTheory.Faithful.InducedTorus.contDiffAt_gauge`: that of the gauge transformations.
* `FurtherTheory.Faithful.InducedTorus.isSmoothFamilyAt`: the representations form a smooth family.
-/

open Complex Filter FlatConnection Matrix QuantumRep.SUn Set Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful.InducedTorus

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
  {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d} (T : InducedTorus ι σ ρ₀)
  (a : Fin T.dim → ℂ) {z : ℂ}

/-- The potentials in coordinates. -/
theorem potential_eq_sum (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    T.potential a z j = ∑ k, a k * T.potential (Pi.single k 1) z j := by
  let L : (Fin T.dim → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => T.potential a z j
      map_add' := fun a b => T.potential_add a b hz j
      map_smul' := fun c a => T.potential_smul c a hz j }
  change L a = ∑ k, a k * L (Pi.single k 1)
  conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The potentials are smooth in the parameter and the point together. -/
theorem contDiffAt_potential (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    ContDiffAt ℝ ∞ (fun p : (Fin T.dim → ℂ) × ℂ => T.potential p.1 p.2 j) (a, z) := by
  have h1 : ∀ k, ContDiffAt ℝ ∞ (fun z => T.potential (Pi.single k 1) z j) z := fun k => by
    have h : DifferentiableOn ℂ (fun z => T.potential (Pi.single k 1) z j) upperHalfPlaneSet :=
      fun w hw => (T.hasDerivAt_potential _ hw j).differentiableAt.differentiableWithinAt
    exact ((h.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
  refine ContDiffAt.congr_of_eventuallyEq (f := fun p : (Fin T.dim → ℂ) × ℂ =>
    ∑ k, p.1 k * T.potential (Pi.single k 1) p.2 j) (ContDiffAt.sum fun k _ => ContDiffAt.mul
      (by fun_prop) ((h1 k).comp (a, z) contDiffAt_snd)) ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz)] with p hp
  exact T.potential_eq_sum p.1 hp j

/-- The potentials are holomorphic in the parameter. -/
theorem differentiableAt_potential (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    DifferentiableAt ℂ (fun a => T.potential a z j) a := by
  rw [funext fun a => T.potential_eq_sum a hz j]
  fun_prop

/-- The gauge transformations are smooth in the parameter and the point together. -/
theorem contDiffAt_gauge (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : (Fin T.dim → ℂ) × ℂ => T.gauge p.1 p.2) (a, z) := by
  refine contDiffAt_matrix_iff.2 fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [gauge, phaseMatrix, diagonal_apply_eq]
    exact ((((ofRealCLM.contDiff.contDiffAt.comp (a, z) (contDiffAt_const.mul
      (imCLM.contDiff.contDiffAt.comp (a, z) (T.contDiffAt_potential a hz i)))).mul
        contDiffAt_const)).cexp)
  · simp only [gauge, phaseMatrix, diagonal_apply_ne _ hij]
    exact contDiffAt_const

/-- **The representations of a torus form a smooth family.** -/
theorem isSmoothFamilyAt : IsSmoothFamilyAt 𝓘(ℝ, Fin T.dim → ℂ) T.rep a := fun x i j => by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h : ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun a => T.gauge a w) a := fun w hw =>
    (T.contDiffAt_gauge a hw).comp a (f := fun a => (a, w)) (by fun_prop)
  have hs := (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff (n := ∞)
  have e : ∀ a, (T.rep a).holonomy (FreeGroup.of x) =
      T.gauge a (moebius (ι (PresentedGroup.mk _ (FreeGroup.of x))) I) *
        ρ₀.holonomy (FreeGroup.of x) * star (T.gauge a I) := fun a => by
    rw [T.gauge_moebius a _ hI, mul_assoc _ (star _), mul_eq_one_comm.1 (ρ₀.holonomy_mul_star _),
      mul_one, mul_assoc, T.gauge_mul_star, mul_one]
  simp only [e]
  exact (contDiffAt_matrix_iff.1 (((h _ (moebius_mem _ hI)).mul contDiffAt_const).mul
    (hs.contDiffAt.comp a (h I hI))) i j).contMDiffAt

end FurtherTheory.Faithful.InducedTorus
