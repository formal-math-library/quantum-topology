import Canon.Lemmas.TemperleyLieb.StackMatrix
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Colouring
import Canon.TemperleyLieb.Compose

/-!
# Planar matchings and Temperley–Lieb diagrams

The proofs work with planar matchings of the points on the two edges of a strip; the official notion
is a Temperley–Lieb diagram. Both record the other end of each arc, and the two are the same for all
numbers of points. The operations agree as well, although they are defined in different ways: the
proofs stack two matchings through the equivalence classes of the points that lie on one curve, the
official version joins the points of the middle line one after the other.

## Main results

* `matchingEquiv`: planar matchings are the official Temperley–Lieb diagrams.
* `stack_partner`: stacking, with the number of closed loops, is the official stacking.
* `matchingEquiv_comp`, `matchingEquiv_reflect`, `matchingEquiv_tensor`, `matchingEquiv_id`,
  `matchingEquiv_capCup`: the operations and the generators correspond.
-/

namespace Published2.Links.TemperleyLieb

open Canon

variable {n m k n' m' : ℕ}

/-- The two versions number the boundary points of a strip in the same way. -/
theorem boundaryPosition_eq (x : Fin n ⊕ Fin m) :
    PlanarMatching.boundaryPosition x = TemperleyLiebB.boundaryPos x := by
  cases x <;> rfl

/-- The partner functions of planar matchings are the pairings of the official diagrams. -/
theorem isDiagram_partner (D : PlanarMatching n m) : TemperleyLiebB.IsDiagram D.partner :=
  ⟨D.partner_involutive, D.partner_ne, fun x y p q r =>
    D.noncrossing x y (by simpa only [boundaryPosition_eq] using ⟨p, q, r⟩)⟩

/-- Planar matchings of `n` bottom and `m` top points are the official Temperley–Lieb diagrams with
these numbers of points: both record the other end of the arc at each point. -/
def matchingEquiv (n m : ℕ) : PlanarMatching n m ≃ TemperleyLiebB.Diagram n m where
  toFun D := ⟨D.partner, isDiagram_partner D⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, fun x y h => by
    simp only [boundaryPosition_eq] at h
    exact f.2.2.2 x y h.1 h.2.1 h.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem matchingEquiv_val (D : PlanarMatching n m) : (matchingEquiv n m D).1 = D.partner :=
  rfl

/-- The partner function of a planar matching is a pairing without fixed points. -/
theorem isPairing_partner (D : PlanarMatching n m) : TemperleyLiebB.IsPairing D.partner ∅ :=
  ⟨D.partner_involutive, fun x => by simpa using D.partner_ne x⟩

/-- The matrix of two-colourings of a planar matching is the official one of its pairing. -/
theorem colourMatrix_eq (D : PlanarMatching n m) :
    D.colourMatrix = TemperleyLiebB.colMatrix Bool D.partner := by
  classical
  ext a b
  exact if_congr Iff.rfl rfl rfl

/-- Stacking two planar matchings is the official stacking of their pairings: the same points are
joined, and the same number of closed loops appears. -/
theorem stack_partner (D : PlanarMatching n m) (E : PlanarMatching m k) :
    TemperleyLiebB.stack D.partner E.partner = ((D.comp E).partner, D.loopCount E) := by
  have h := TemperleyLiebB.colMatrix_mul (C := Bool) (isPairing_partner D) (isPairing_partner E)
  let F := (matchingEquiv n k).symm ((matchingEquiv n m D).comp (matchingEquiv m k E))
  have hF : F.partner = (TemperleyLiebB.stack D.partner E.partner).1 := rfl
  rw [← colourMatrix_eq, ← colourMatrix_eq, ← hF, ← colourMatrix_eq,
    PlanarMatching.colourMatrix_mul, Fintype.card_bool] at h
  obtain ⟨h₁, h₂⟩ := PlanarMatching.eq_of_pow_smul_colourMatrix_eq h
  rw [h₁, h₂, hF]

/-- Stacking of planar matchings is composition of the official diagrams. -/
theorem matchingEquiv_comp (D : PlanarMatching n m) (E : PlanarMatching m k) :
    matchingEquiv n k (D.comp E) = (matchingEquiv n m D).comp (matchingEquiv m k E) :=
  Subtype.ext (congrArg Prod.fst (stack_partner D E)).symm

/-- The closed loops that appear in a stack of planar matchings are those of the official
diagrams. -/
theorem loopCount_eq (D : PlanarMatching n m) (E : PlanarMatching m k) :
    D.loopCount E = (matchingEquiv n m D).loops (matchingEquiv m k E) :=
  (congrArg Prod.snd (stack_partner D E)).symm

/-- The identity matching is the official identity diagram. -/
theorem matchingEquiv_id (n : ℕ) :
    matchingEquiv n n (PlanarMatching.id n) = TemperleyLiebB.Diagram.id n :=
  rfl

/-- Reflection of a planar matching in a horizontal line is the official reflection of diagrams. -/
theorem matchingEquiv_reflect (D : PlanarMatching n m) :
    matchingEquiv m n D.reflect = (matchingEquiv n m D).flip :=
  rfl

/-- Juxtaposition of planar matchings is the official juxtaposition of diagrams. -/
theorem matchingEquiv_tensor (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    matchingEquiv (n + n') (m + m') (D.tensor E) =
      (matchingEquiv n m D).tensor (matchingEquiv n' m' E) :=
  rfl

/-- The matching with a cap and a cup at the points `i` and `i + 1` is the official diagram of the
`i`-th generator. -/
theorem matchingEquiv_capCup (i : Fin (n - 1)) :
    matchingEquiv n n (PlanarMatching.capCup i) =
      TemperleyLiebB.Diagram.cupCap i (by omega) := by
  refine Subtype.ext (funext fun x => ?_)
  rcases x with j | j <;>
    simp only [matchingEquiv_val, PlanarMatching.capCup, PlanarMatching.capCupPartner, Sum.elim_inl,
      Sum.elim_inr, TemperleyLiebB.Diagram.cupCap, TemperleyLiebB.cupCapPartner, Fin.ext_iff] <;>
    by_cases h₁ : (j : ℕ) = i <;> by_cases h₂ : (j : ℕ) = i + 1 <;>
    simp [h₁, h₂, Equiv.swap_apply_def, Fin.ext_iff]

end Published2.Links.TemperleyLieb
