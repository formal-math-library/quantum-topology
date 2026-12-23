import Canon.Lemmas.LatticeDynamics.LocalNet
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Published.Lattice.TraceOut

/-!
# Tracing out sites of a quantum lattice system

Tracing out finitely many sites is defined by matrix units in `Published.Lattice.traceOut`, for the
quasi-local algebra. In `LatticeDynamics.IsLocalNet.expect` it is an average over unitaries of these
sites, for any net of local algebras.

## Main results

* `Published.Links.TraceOut.expect_eq_traceOut`: the two agree on the net of the local algebras of a
  quasi-local algebra.
* `Published.Links.TraceOut.apply_expect_volumeNet`: they agree on the net of a finite volume.
-/

open Quantum.Lattice LatticeDynamics Published.Lattice

namespace Published.Links.TraceOut

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {T : Finset V}

/-- The conditional expectation as a sum over the matrix units. -/
theorem traceOut_eq_sum (a : A) : traceOut hι T a = (∏ x ∈ T, (d x : ℂ))⁻¹ •
    ∑ u, ∑ v, ι T (matrixUnit T u v) * a * ι T (matrixUnit T v u) := by
  simp [traceOut, matrixUnit, LinearMap.sum_apply]

/-- Elements that commute with the operators of the sites are fixed. -/
theorem traceOut_of_commute {a : A} (h : ∀ b, Commute a (ι T b)) : traceOut hι T a = a := by
  nontriviality A
  have h1 : ∀ u v, ι T (matrixUnit T u v) * a * ι T (matrixUnit T v u) =
      a * ι T (matrixUnit T u u) := fun u v => by
    rw [← (h _).eq, mul_assoc, ← map_mul, matrixUnit_mul, if_pos rfl]
  have h2 : (Fintype.card (∀ x : T, Fin (d x)) : ℂ) = ∏ x ∈ T, (d x : ℂ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simpa using Finset.prod_coe_sort T fun x => (d x : ℂ)
  have h3 : (Fintype.card (∀ x : T, Fin (d x)) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Fintype.card_eq_zero_iff]
    intro h0
    have := congrArg (ι T) (sum_matrixUnit_self (d := d) T)
    simp at this
  simp only [traceOut_eq_sum, h1, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
    ← Finset.mul_sum, ← map_sum, sum_matrixUnit_self, map_one, mul_one]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← h2, inv_mul_cancel₀ h3, one_smul]

/-- An operator of the sites may change sides. -/
theorem traceOut_mul_comm (b : VolumeOp d T) (a : A) :
    traceOut hι T (ι T b * a) = traceOut hι T (a * ι T b) := by
  have h : ∀ w z, traceOut hι T (ι T (matrixUnit T w z) * a) =
      traceOut hι T (a * ι T (matrixUnit T w z)) := fun w z => by
    have h1 : ∀ u v, ι T (matrixUnit T u v) * (ι T (matrixUnit T w z) * a) *
        ι T (matrixUnit T v u) =
          if v = w then ι T (matrixUnit T u z) * a * ι T (matrixUnit T w u) else 0 := by
      intro u v
      rw [← mul_assoc, ← map_mul, matrixUnit_mul]
      split_ifs with h <;> simp [h]
    have h2 : ∀ u v, ι T (matrixUnit T u v) * (a * ι T (matrixUnit T w z)) *
        ι T (matrixUnit T v u) =
          if z = v then ι T (matrixUnit T u z) * a * ι T (matrixUnit T w u) else 0 := by
      intro u v
      rw [← mul_assoc, mul_assoc _ (ι T (matrixUnit T w z)), ← map_mul, matrixUnit_mul]
      split_ifs with h <;> simp [h]
    simp only [traceOut_eq_sum, h1, h2, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  rw [eq_sum_opMatrix_smul_matrixUnit b]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]

section

variable {B : Type*} [CStarAlgebra B] {P : Finset V → StarSubalgebra ℂ B} (hP : IsLocalNet P)
  {φ : B →⋆ₐ[ℂ] A} (hφ : ∀ S, ∀ b ∈ P S, φ b ∈ localRange ι S)
include hφ

/-- The average over a set of sites does not change the trace over a larger set. -/
theorem traceOut_map_expect {S : Finset V} (hST : S ⊆ T) (b : B) :
    traceOut hι T (φ (hP.expect S b)) = traceOut hι T (φ b) := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | insert x S hx ih =>
    rw [hP.expect_insert hx, ih fun y hy => hST (Finset.mem_insert_of_mem hy), hP.siteTwirl_apply]
    have h : ∀ u ∈ hP.twirlSet x, traceOut hι T (φ (star u * b * u)) = traceOut hι T (φ b) := by
      intro u hu
      obtain ⟨c, hc⟩ : φ u ∈ localRange ι T := hι.monotone_localRange
        (Finset.singleton_subset_iff.2 (hST (Finset.mem_insert_self x S)))
        (hφ _ u (hP.mem_twirlSet hu).2)
      change ι T c = φ u at hc
      rw [map_mul, ← hc, ← traceOut_mul_comm, hc, ← map_mul, ← mul_assoc,
        Unitary.mul_star_self_of_mem (hP.mem_twirlSet hu).1, one_mul]
    rw [map_smul, map_sum, map_smul, map_sum, Finset.sum_congr rfl h, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (hP.twirlSet_nonempty x).card_pos.ne'), one_smul]

/-- A map of local nets into the quasi-local algebra carries the average over a set of sites to the
trace over the set. -/
theorem map_expect {S : Finset V} {b : B} (hb : b ∈ P S) :
    φ (hP.expect T b) = traceOut hι T (φ b) := by
  obtain ⟨c, hc⟩ := hφ _ _ (hP.expect_mem (T := T) hb)
  change ι _ c = _ at hc
  rw [← traceOut_map_expect hι hP hφ le_rfl, traceOut_of_commute]
  exact fun b' => hc ▸ hι.commute_apply Finset.sdiff_disjoint c b'

end

/-- On the net of the local algebras of a quasi-local algebra, the average
`LatticeDynamics.IsLocalNet.expect` over a finite set of sites is `Published.Lattice.traceOut`. The
average is defined for every local net, from unitaries chosen at each site; on this net the choice
does not matter. -/
theorem expect_eq_traceOut (T : Finset V) (a : A) :
    hι.isLocalNet_localRange.expect T a = traceOut hι T a := by
  refine congrFun (Continuous.ext_on hι.dense (hι.isLocalNet_localRange.expect T).continuous
    ((continuous_congr (traceOut_eq_sum hι)).2 (by fun_prop)) fun b hb => ?_) a
  obtain ⟨S, hS⟩ := Set.mem_iUnion.1 hb
  exact map_expect hι hι.isLocalNet_localRange (φ := StarAlgHom.id ℂ A) (fun _ _ h => h) hS

/-- On the net of a finite volume `Λ`, too, the average `LatticeDynamics.IsLocalNet.expect` over a
finite set of sites is `Published.Lattice.traceOut`, the operators of `Λ` being taken in the
quasi-local algebra. -/
theorem apply_expect_volumeNet (Λ T : Finset V) (b : VolumeOp d Λ) :
    ι Λ ((isLocalNet_volumeNet Λ).expect T b) = traceOut hι T (ι Λ b) := by
  refine map_expect hι (isLocalNet_volumeNet Λ) (S := Λ) (φ := ι Λ) (fun S c hc => ?_) ?_
  · have h : volumeNet d Λ S = volumeNet d Λ (S ∩ Λ) := by simp [volumeNet]
    obtain ⟨a, rfl⟩ := exists_eq_includeOp Finset.inter_subset_right (h ▸ hc)
    exact hι.monotone_localRange Finset.inter_subset_left ⟨a, (hι.apply_includeOp _ a).symm⟩
  · simp [volumeNet, -Finset.univ_eq_attach, operatorNet_univ]

end Published.Links.TraceOut
