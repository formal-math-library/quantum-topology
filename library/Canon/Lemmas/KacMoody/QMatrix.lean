/-
Properties of the matrices `Q` attached to a Cartan matrix.
-/
import Canon.KacMoody.QMatrix

/-!
# Properties of the matrices `Q` attached to a Cartan matrix

For a matrix `Q` of the kind attached to a Cartan matrix `a`, with `m_st = -a_st`:

* `KacMoody.IsQMatrix.coeff_single_one`: the coefficient of `v ^ m_ts` in `Q_st` is that of
  `u ^ m_ts` in `Q_ts`, so it is a unit;
* `KacMoody.IsQMatrix.eq_C_of_eq_zero`: for `a_st = 0` the entry `Q_st` is a constant;
* `KacMoody.IsQMatrix.map`: the kind is kept by a change of scalars;
* `KacMoody.IsQMatrix.coeff_add_single_swap`: the coefficient of `u ^ r v ^ p` in `Q_st` is that
  of `u ^ p v ^ r` in `Q_ts`.
-/

universe u w w'

open MvPolynomial

namespace KacMoody

namespace IsQMatrix

variable {I : Type u} {k : Type w} [CommRing k] {a : Matrix I I ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The coefficient of `u ^ r v ^ p` in `Q_st` is that of `u ^ p v ^ r` in `Q_ts`. -/
theorem coeff_add_single_swap (hQ : IsQMatrix a Q) (s t : I) (r p : ℕ) :
    coeff (Finsupp.single 0 p + Finsupp.single 1 r) (Q t s) =
      coeff (Finsupp.single 0 r + Finsupp.single 1 p) (Q s t) := by
  rw [hQ.symm s t, show (Finsupp.single 0 p + Finsupp.single 1 r : Fin 2 →₀ ℕ) =
      (Finsupp.single (0 : Fin 2) r + Finsupp.single 1 p).mapDomain (Equiv.swap 0 1) by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]]
  exact coeff_rename_mapDomain _ (Equiv.injective _) _ _

/-- The coefficient of `v ^ p` in `Q_st` is that of `u ^ p` in `Q_ts`. -/
theorem coeff_single_one (hQ : IsQMatrix a Q) (s t : I) (p : ℕ) :
    coeff (Finsupp.single 1 p) (Q s t) = coeff (Finsupp.single 0 p) (Q t s) := by
  simpa using hQ.coeff_add_single_swap t s p 0

/-- If `a_st = 0` then `Q_st` is the constant given by its constant coefficient. -/
theorem eq_C_of_eq_zero (hQ : IsQMatrix a Q) {s t : I} (hst : s ≠ t) (h0 : a s t = 0) :
    Q s t = C (coeff 0 (Q s t)) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hc
    have h0' : a t s = 0 := (hQ.isCartanMatrix.zero_iff s t).1 h0
    rcases hQ.support s t hst m (mem_support_iff.2 hc) with h | h | ⟨h, -⟩
    · exact hm (by rw [h, h0]; simp)
    · exact hm (by rw [h, h0']; simp)
    · rw [h0] at h
      simp at h

/-- The kind attached to `a` is kept by a change of scalars. -/
theorem map {k' : Type w'} [CommRing k'] (hQ : IsQMatrix a Q) (f : k →+* k') :
    IsQMatrix a fun s t => MvPolynomial.map f (Q s t) where
  isCartanMatrix := hQ.isCartanMatrix
  diag s := by simp [hQ.diag s]
  symm s t := by rw [hQ.symm s t, map_rename]
  isUnit_coeff s t hst := by rw [coeff_map]; exact (hQ.isUnit_coeff s t hst).map f
  support s t hst m hm := hQ.support s t hst m (support_map_subset f (Q s t) hm)

end IsQMatrix

end KacMoody
