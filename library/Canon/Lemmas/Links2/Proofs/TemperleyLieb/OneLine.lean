import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.SpinWeight
import Canon.QuantumSl2.GraphicalBasis

/-!
# Planar matchings of one line

A planar matching without top points joins the points of one line in pairs. The proofs write it as a
matching of the two edges of a strip whose top edge has no points; the official notion is a
crossingless matching of the points of a line. The two are the same for every number of points, the
nested caps of the proofs are the official rainbow, and the weights of the proofs' spin model are
the coordinates of the official graphical basis of the invariants of quantum `sl₂`.

## Main results

* `lineEquiv`: matchings of one line are the official crossingless matchings.
* `lineEquiv_nestedCap`: nested caps are the official rainbow.
* `graphicalBasis_lineEquiv`: the vector of the official graphical basis attached to a matching has
  the spin weights of the matching at the parameter `-q` as its coordinates.
-/

namespace Published2.Links.TemperleyLieb

open Canon Function Sum

/-- Planar matchings of `l` bottom points and no top points are the official crossingless matchings
of `l` points of a line: both record the other end of the arc at each point. -/
def lineEquiv (l : ℕ) : PlanarMatching l 0 ≃ Spider.CrossinglessMatching l where
  toFun D :=
    { partner := D.mate
      involutive := D.mate_mate
      ne_self := D.mate_ne
      noncrossing := fun i j h => D.noncrossing (inl i) (inl j) (by
        simpa [PlanarMatching.partner_inl_eq] using h) }
  invFun a :=
    { partner := Sum.map a.partner id
      partner_involutive := by
        rintro (i | i)
        · exact congrArg inl (a.involutive i)
        · exact i.elim0
      partner_ne := by
        rintro (i | i) h
        · exact a.ne_self i (inl_injective h)
        · exact i.elim0
      noncrossing := by
        rintro (i | i) (j | j) h
        · exact a.noncrossing i j h
        · exact j.elim0
        · exact i.elim0
        · exact i.elim0 }
  left_inv D := PlanarMatching.ext_mate fun _ => rfl
  right_inv _ := rfl

@[simp] theorem lineEquiv_partner {l : ℕ} (D : PlanarMatching l 0) (i : Fin l) :
    (lineEquiv l D).partner i = D.mate i :=
  rfl

/-- The `n` nested caps of the proofs are the official rainbow on `n + n` points. -/
theorem lineEquiv_nestedCap (n : ℕ) :
    lineEquiv (n + n) (PlanarMatching.nestedCap n) = Spider.CrossinglessMatching.rainbow n :=
  rfl

/-- A product over the points of a matching of one line, taken arc by arc. -/
theorem prod_eq_prod_arcs {R : Type*} [CommMonoid R] {l : ℕ} (D : PlanarMatching l 0)
    (f : Fin l → R) : ∏ i, f i = ∏ i, if i < D.mate i then f i * f (D.mate i) else 1 := by
  have hD : Involutive D.mate := D.mate_mate
  have h : ∏ i, (if i < D.mate i then f (D.mate i) else 1) = ∏ i, if D.mate i < i then f i else 1 :=
    Fintype.prod_equiv hD.toPerm _ _ fun i => by
      change _ = if D.mate (D.mate i) < D.mate i then f (D.mate i) else 1
      rw [hD]
  calc ∏ i, f i = ∏ i, ((if i < D.mate i then f i else 1) * if D.mate i < i then f i else 1) :=
        Finset.prod_congr rfl fun i _ => by
          rcases (D.mate_ne i).lt_or_gt with hi | hi <;> simp [hi, hi.not_gt]
    _ = ∏ i, ((if i < D.mate i then f i else 1) * if i < D.mate i then f (D.mate i) else 1) := by
        rw [Finset.prod_mul_distrib, ← h, ← Finset.prod_mul_distrib]
    _ = _ := Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

/-- The spin weights of the proofs are the coordinates of the official graphical basis of the
invariants of quantum `sl₂`: at a vector of the product basis with the letters `0` and `1`, the
vector attached to a matching has the spin weight of the matching at the parameter `-q`, for the
colouring by `+` at the factors with the letter `1`. This holds for all matchings, all basis vectors
and all parameters. -/
theorem graphicalBasis_lineEquiv {k : Type*} [Field k] (q : kˣ) (n : ℕ)
    (D : PlanarMatching (2 * n) 0) (s : (BraidRep.tensorPow (QuantumSl2.stdModule q) (2 * n)).ι) :
    QuantumSl2.graphicalBasis q n (lineEquiv (2 * n) D) s =
      D.spinWeight (-(q : k)) fun i => decide (QuantumSl2.tensorLetter q (2 * n) s i = 1) := by
  rw [PlanarMatching.spinWeight, prod_eq_prod_arcs D, QuantumSl2.graphicalBasis,
    QuantumSl2.matchingVector]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lineEquiv_partner]
  by_cases hi : i < D.mate i
  · rw [if_pos hi, if_pos hi, D.mate_mate]
    generalize QuantumSl2.tensorLetter q (2 * n) s i = x
    generalize QuantumSl2.tensorLetter q (2 * n) s (D.mate i) = y
    fin_cases x <;> fin_cases y <;>
      simp [QuantumSl2.cupEntry, PlanarMatching.spinFactor, hi, hi.not_gt]
  · rw [if_neg hi, if_neg hi]

end Published2.Links.TemperleyLieb
