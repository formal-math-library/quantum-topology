import Canon.Lemmas.Links2.Proofs.Torsion.IntegerGraded
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualComplex
import Canon.Published2.BasedComplex.Dual

/-!
# The dual of a based chain complex

The proofs transpose the matrices of the differentials of a based complex, move their entries by a
homomorphism `σ` of the coefficients and count the degrees down from `m`.  For an involution `σ`
these are the matrices of the official dual over the ring with this involution.

## Main results

* `Published2.Links.Torsion.ofBased_dual`: the matrices of the dual of an official based complex.
* `Published2.Links.Torsion.ofBased_dual_toBased`: the dual of a complex of matrices.
-/

open MulOpposite

universe u

namespace Published2.Links.Torsion

variable {R : Type u} [CommRing R]

/-- Two complexes of matrices with the same length, ranks and entries are equal. -/
private theorem based_ext {B B' : Canon.BasedChainComplex R} (hl : B.length = B'.length)
    (hr : ∀ i, B.rank i = B'.rank i) (hd : ∀ i k j, B.differential i k j =
      B'.differential i (Fin.cast (hr i) k) (Fin.cast (hr (i + 1)) j)) : B = B' := by
  obtain ⟨l, r, h0, d, hm⟩ := B
  obtain ⟨l', r', h0', d', hm'⟩ := B'
  obtain rfl : l = l' := hl
  obtain rfl : r = r' := funext hr
  obtain rfl : d = d' := funext fun i => Matrix.ext (hd i)
  rfl

/-- The official complex of a complex of matrices has no basis vectors in negative degrees. -/
private theorem rank_toBased_of_neg (B : Canon.BasedChainComplex R) :
    ∀ i < 0, (toBased B).rank i = 0
  | .ofNat i, h => absurd h (Int.natCast_nonneg i).not_gt
  | .negSucc _, _ => rfl

variable [StarRing R]

/-- The coordinates of a linear map in the official dual basis are its conjugated values. -/
private theorem unop_repr_dual (m : ℤ) (C : BasedChainComplex R) (j : ℤ)
    (φ : C.complex.X (m - j) →ₗ[Rᵐᵒᵖ] R) (k : Fin (C.rank (m - j))) :
    unop (((BasedComplex.dual m C).basis j).repr φ k) = star (φ (C.basis (m - j) k)) := by
  exact congrArg unop (Module.Basis.ofEquivFun_repr_apply _ _ _)

/-- The matrices of the differentials of the official dual are the conjugate transposes. -/
private theorem repr_dual (m : ℤ) (C : BasedChainComplex R) (i j : ℤ)
    (k : Fin (C.rank (m - j))) (l : Fin (C.rank (m - i))) :
    unop (((BasedComplex.dual m C).basis j).repr
      (((BasedComplex.dual m C).complex.d i j).hom ((BasedComplex.dual m C).basis i l)) k) =
    star (unop ((C.basis (m - i)).repr
      ((C.complex.d (m - j) (m - i)).hom (C.basis (m - j) k)) l)) := by
  have key (φ : C.complex.X (m - i) →ₗ[Rᵐᵒᵖ] R)
      (h : ∀ b, star (φ (C.basis (m - i) b)) = unop (Finsupp.single l (1 : Rᵐᵒᵖ) b))
      (x : C.complex.X (m - i)) : φ x = unop ((C.basis (m - i)).repr x l) := by
    have h' (b) : φ (C.basis (m - i) b) = if l = b then 1 else 0 := by
      rw [← star_star (φ _), h, Finsupp.single_apply]
      split_ifs
      exacts [star_one R, star_zero R]
    conv_lhs => rw [← (C.basis (m - i)).sum_repr x, map_sum]
    simp [h']
  refine (unop_repr_dual m C j _ k).trans (congrArg star ?_)
  exact key ((BasedComplex.dual m C).basis i l) (fun b => (unop_repr_dual m C i _ b).symm.trans
    (congrArg (fun f => unop (f b)) (((BasedComplex.dual m C).basis i).repr_self l))) _

/-- **The dual of an official based complex** `C` without basis vectors in negative degrees has the
matrices that the proofs obtain from those of `C` and the involution of the ring. -/
theorem ofBased_dual (C : BasedChainComplex R) {n : ℕ} (hn : ∀ i : ℕ, n < i → C.rank i = 0)
    (h : ∀ i < 0, C.rank i = 0) (m : ℕ) :
    ofBased (BasedComplex.dual m C) m (fun i hi => h _ (by omega)) =
      (ofBased C n hn).dual (starRingEnd R) m := by
  have hr (j : ℕ) : C.rank (m - j) = if j ≤ m then C.rank (m - j : ℕ) else 0 := by
    split_ifs with hj
    · rw [Nat.cast_sub hj]
    · exact h _ (by omega)
  refine based_ext rfl hr fun j k l => ?_
  have hj : j + 1 ≤ m := by
    by_contra hj
    exact (Fin.cast ((hr (j + 1)).trans (if_neg hj)) l).elim0
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 + j := ⟨m - (j + 1), by omega⟩
  rw [Canon.BasedChainComplex.dual_differential _ _ i j rfl]
  refine (repr_dual _ C _ _ k l).trans ?_
  have key (p q : ℤ) (hp : p = (i + 1 : ℕ)) (hq : q = i) (k : Fin (C.rank p)) (l : Fin (C.rank q)) :
      unop ((C.basis q).repr ((C.complex.d p q).hom (C.basis p k)) l) =
        entry C i (Fin.cast (by rw [hq]) l) (Fin.cast (by rw [hp]) k) := by
    subst hp hq
    rfl
  exact congrArg star (key _ _ (by push_cast; omega) (by push_cast; omega) k l)

/-- **The dual of a complex of matrices** `B`, for the involution of the ring, consists of the
matrices of the official dual of the official complex of `B`. -/
theorem ofBased_dual_toBased (B : Canon.BasedChainComplex R) (m : ℕ) :
    ofBased (BasedComplex.dual m (toBased B)) m
        (fun i hi => rank_toBased_of_neg B _ (by omega)) = B.dual (starRingEnd R) m :=
  (ofBased_dual (toBased B) B.rank_eq_zero (rank_toBased_of_neg B) m).trans
    (congrArg (fun B => B.dual (starRingEnd R) m) (ofBased_toBased B))

end Published2.Links.Torsion
