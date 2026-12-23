import Canon.Lemmas.Links2.Proofs.StrandShift.Evaluation
import Canon.Published2.TemperleyLieb.NestedCup

/-!
# Nested cups and caps in an algebra with a strand shift

The products of nested cups and of nested caps that the proofs form in an algebra with a strand
shift are the values of the official nested cup and cap, for every number of arcs.

## Main results

* `evaluate_nestedCap`, `evaluate_nestedCup`: the values of the official diagrams.
-/

namespace Published2.Links.StrandShift

open Canon Canon.PlanarMatching Published2.Links.TemperleyLieb Sum

universe u v

variable {K : Type u} [CommRing K] {δ : K} {A : Type v} [Ring A] [Algebra K A]

/-- The value of a matching of nested caps is the product of the caps. -/
theorem isValue_arcCap (S : Canon.StrandShift δ A) (n : ℕ) {k : ℕ} (hk : k = n + n)
    (D : PlanarMatching k 0) (hD : ∀ j, D.partner (inl j) = inl j.rev) :
    IsValue S D (S.arcCap n) := by
  induction n generalizing k with
  | zero =>
    subst hk
    obtain rfl : D = PlanarMatching.id 0 :=
      PlanarMatching.ext (funext fun x => x.elim finZeroElim finZeroElim)
    exact .id 0
  | succ n ih =>
    obtain rfl : k = n + n + 2 := by omega
    obtain ⟨E, rfl⟩ := exists_eq_insertCap D ⟨n, by omega⟩ ((hD _).trans
      (congrArg inl (Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega))))
    refine (ih rfl E fun j => ?_).cap ⟨n, by omega⟩
    have h := insertCap_partner ⟨n, by omega⟩ E (inr (inl j))
    refine (inr_injective ((insertCapEquiv _).injective (h.symm.trans ((hD _).trans ?_))))
    refine congrArg inl (Fin.ext ?_)
    simp only [Fin.val_rev, skipEquiv_inr]
    split_ifs <;> omega

variable (S : Canon.StrandShift δ A) (n : ℕ)

/-- The product of `n` nested caps is the value of the official nested cap. -/
theorem evaluate_nestedCap :
    evaluate S (n + n) 0 (Published2.TemperleyLieb.nestedCap δ n) = S.arcCap n := by
  obtain ⟨D, hD⟩ := (matchingEquiv (n + n) 0).surjective (TemperleyLiebB.Diagram.rainbowCap n)
  rw [Published2.TemperleyLieb.nestedCap, ← hD]
  exact evaluate_single (isValue_arcCap S n rfl D fun j => congrFun (congrArg Subtype.val hD) _)

/-- The product of `n` nested cups is the value of the official nested cup. -/
theorem evaluate_nestedCup :
    evaluate S 0 (n + n) (Published2.TemperleyLieb.nestedCup δ n) = S.arcCup n := by
  obtain ⟨D, hD⟩ := (matchingEquiv 0 (n + n)).surjective (TemperleyLiebB.Diagram.rainbowCup n)
  rw [Published2.TemperleyLieb.nestedCup, ← hD]
  have h := (isValue_arcCap S.op n rfl D.reflect fun j =>
    congrArg Sum.swap (congrFun (congrArg Subtype.val hD) (inr j))).unop
  rw [S.op_arcCap, PlanarMatching.reflect_reflect] at h
  exact evaluate_single h

end Published2.Links.StrandShift
