import Canon.Lemmas.FurtherTheory.Faithful.Operator.Deformation
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global

/-!
# Hitchin's operators over the moduli space solve the equation of Hitchin's connection

## Main results

* `FurtherTheory.Faithful.holdsWhereLocally_moduliOperator`: the equation, from holomorphic charts.
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}

/-- Hitchin's operators over the moduli space solve the equation of Hitchin's connection on the
sections holomorphic near a point, if near every point of the moduli space there is a holomorphic
chart with the properties of `IsHitchinChart`. -/
theorem holdsWhereLocally_moduliOperator
    (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
    (hJ : letI := Q.charted; ∀ i j,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
          (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))
    (hφ : letI := Q.charted;
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
    (hψ : letI := Q.charted; ∀ a,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => ψ q.1 a q.2)
    {k : ℕ+} {κ : Type*} [Fintype κ] [DecidableEq κ] (y : EuclideanSpace ℝ (Fin N)) (a : Fin N)
    (hc : letI := Q.charted; ∀ m : irreducibleModuli g n d,
      ∃ (c : OpenPartialHomeomorph (irreducibleModuli g n d) (κ → ℂ))
        (G : Matrix κ κ ((κ → ℂ) → ℂ)), m ∈ c.source ∧
        IsHitchinChart (curvatureMap Q)
          (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
          (coordVariation Q C y a) (φ y) (ψ y a) (Nat.gcd n d.val) c G) :
    HoldsWhereLocally (Q.smoothSections k)
      (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
          (coordVariation Q C y a (Q.projIrr p)) (Q.cov k s p)
          (Q.cov k (moduliOperator Q C X Y W φ ψ k y a s) p) := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro s hs V hV hol p hp
  obtain ⟨c, G, hpc, hcG⟩ := hc (Q.projIrr p)
  have hrot : ∀ {f : IrrTotal Q → ℂ}, f ∈ Q.smoothSections k → ∀ t q,
      f (rotation Q.toPrequantumModuli t q) * Complex.exp ((k : ℕ) * t * Complex.I) = f q :=
    fun {f} hf t q => by
      have h1 := hf.2 (Circle.exp t) q (rotation Q.toPrequantumModuli t q) rfl
      rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc] at h1
      exact h1
  have hus : moduliOperator Q C X Y W φ ψ k y a s ∈ Q.smoothSections k :=
    moduliOperator_mem_smoothSections hF hJ hφ hψ y a hs
  exact hcG.satisfiesDeformationEquation (isCircleConnection Q.toPrequantumModuli) rfl hF
    (eq_zero_of_curvatureMap Q) (Ω₀ := Q.symplecticForm) Q.curvature (fun _ _ _ => rfl)
    (contMDiff_moduliCoeff hF hJ y a) hs.1 (hrot hs) hus.1 (hrot hus) (by positivity) hpc
    (Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => hol q hq)

end FurtherTheory.Faithful

end
