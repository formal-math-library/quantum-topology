/-
The torus of `U_q(sl_N)` on the quantum symmetric powers.
-/
import Canon.Lemmas.Export.QuantumGroup.Pivotal
import Canon.Lemmas.Links2.QuantumSymmetricPower.Values
import Canon.Lemmas.RootSystem.TypeAForm

/-!
# The root lattice of `sl_N` on monomials

* `rootVector_twoRho`: in `ℤ^N` the sum of the positive roots of `sl_N` is
  `(N - 1, N - 3, …, 1 - N)`.
* `slRep_K_eq_torus`: `K_μ` acts by the torus at the vector of `μ`.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

/-- The root lattice of `sl_N` in `ℤ^N`: the simple roots are `e_i - e_(i+1)`. -/
noncomputable def rootVector (N : ℕ) : (Fin (N - 1) →₀ ℤ) →+ (Fin N → ℤ) :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ ((glLattice N).root i)

/-- The root lattice lies in the vectors with sum zero. -/
theorem sum_rootVector (N : ℕ) (μ : Fin (N - 1) →₀ ℤ) : ∑ i, rootVector N μ i = 0 := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | single i m =>
    have h : ∑ l, (glLattice N).root i l = 0 := by
      change ∑ l, ((Pi.single _ 1 : Fin N → ℤ) l - (Pi.single _ 1 : Fin N → ℤ) l) = 0
      simp [Finset.sum_sub_distrib]
    simp [rootVector, ← Finset.mul_sum, h]

/-- The pairing with a simple root is the difference of two coordinates. -/
theorem rootVector_sub (N : ℕ) (μ : Fin (N - 1) →₀ ℤ) (i : Fin (N - 1)) :
    rootVector N μ ⟨i, by have := i.isLt; omega⟩ -
        rootVector N μ ⟨i + 1, by have := i.isLt; omega⟩ =
      (RootDatum.rootLattice (glCartan N)).pairing i μ := by
  refine DFunLike.congr_fun (f := ((glLattice N).pairing i).comp (rootVector N)) ?_ μ
  ext j
  simp [rootVector, RootDatum.rootLattice, LatticeDatum.pairing_root]

/-- The sum of the positive roots of `sl_N` is `(N - 1, N - 3, …, 1 - N)`. -/
theorem rootVector_twoRho (N : ℕ) (i : Fin N) :
    rootVector N (glCartan N).twoRho i = (N : ℤ) - 1 - 2 * i := by
  obtain _ | N := N
  · exact i.elim0
  set v := rootVector (N + 1) (glCartan (N + 1)).twoRho with hv
  have h : ∀ j : Fin N, v j.castSucc - v j.succ = 2 := fun j =>
    (rootVector_sub (N + 1) _ j).trans
      ((Export.pairing_twoRho (CartanDatum.isFiniteType_typeA N) j).trans rfl)
  have h' : ∀ j : Fin (N + 1), v j = v 0 - 2 * j := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have := h j
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      push_cast
      linarith
  have hs : ∑ j : Fin (N + 1), (v 0 - 2 * (j : ℤ)) = 0 :=
    (Finset.sum_congr rfl fun j _ => (h' j).symm).trans (sum_rootVector (N + 1) _)
  have hj : (∑ j : Fin (N + 1), (j : ℤ)) * 2 = (N + 1) * N := by
    rw [Fin.sum_univ_eq_sum_range fun j => (j : ℤ), ← Nat.cast_sum]
    exact_mod_cast Finset.sum_range_id_mul_two (N + 1)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, mul_comm 2, hj, nsmul_eq_mul] at hs
  have h0 : v 0 = N :=
    mul_left_cancel₀ (a := ((N : ℤ) + 1)) (by omega) (by push_cast at hs; linarith)
  rw [h' i, h0]
  push_cast
  ring

/-- `K_μ` acts by the torus at the vector of `μ`. -/
theorem slRep_K_eq_torus {k : Type*} [Field k] (q : kˣ) (N n : ℕ) (hq : q ^ 2 ≠ 1)
    (μ : Fin (N - 1) →₀ ℤ) :
    slRep q N n hq (Uq.K k q (RootDatum.rootLattice (glCartan N)) μ) =
      torus q (rootVector N μ) := by
  rw [slRep, AlgHom.comp_apply, Uq.mapLattice_K, rep_K]
  rfl

end Published2.QuantumSymmetricPower
