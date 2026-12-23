/-
Commutators of an element of a quasi-local algebra with operators of far sites.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# Operators of far sites

Every element of a quasi-local algebra almost commutes with the operators of far sites, as it is a
limit of operators of finite volumes. The entries of an operator of a volume are bounded by its norm.

## Main results

* `Published.QuantumLattice.exists_finset_norm_commutator_le`
* `Published.QuantumLattice.norm_opMatrix_le`
-/

namespace Published.QuantumLattice

open Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The entries of an operator of a volume are bounded by its norm. -/
theorem norm_opMatrix_le {X : Finset V} (T : VolumeOp d X) (u v : ∀ x : X, Fin (d x)) :
    ‖opMatrix T u v‖ ≤ ‖T‖ := by
  have h := (norm_inner_le_norm (𝕜 := ℂ) (EuclideanSpace.single u (1 : ℂ))
    (T (EuclideanSpace.single v (1 : ℂ)))).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  have e : (T (EuclideanSpace.single v (1 : ℂ))) u = opMatrix T u v := by
    obtain ⟨M, rfl⟩ := EquivLike.surjective (Matrix.toEuclideanCLM (𝕜 := ℂ)) T
    show WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single v 1)) u = _
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [opMatrix]
  rw [e] at h
  simpa using h

/-- Off a finite set of sites, the operators of finite volumes almost commute with a given element. -/
theorem exists_finset_norm_commutator_le {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) (v : A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ X : Finset V, ∀ Y, Disjoint X Y → ∀ a : VolumeOp d Y, ‖v * ι Y a - ι Y a * v‖ ≤ ε * ‖a‖ := by
  obtain ⟨b, hb, hvb⟩ := Metric.mem_closure_iff.1 (hι.dense v) (ε / 2) (half_pos hε)
  obtain ⟨X, b, rfl⟩ := Set.mem_iUnion.1 hb
  refine ⟨X, fun Y hXY a => ?_⟩
  have hc := hι.commute_apply hXY b a
  rw [dist_eq_norm] at hvb
  have hn : ‖ι Y a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le (ι Y) a
  rw [show v * ι Y a - ι Y a * v = (v - ι X b) * ι Y a - ι Y a * (v - ι X b) by
    rw [sub_mul, mul_sub, hc.eq]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  nlinarith [norm_nonneg (v - ι X b), norm_nonneg (ι Y a)]

end Published.QuantumLattice
