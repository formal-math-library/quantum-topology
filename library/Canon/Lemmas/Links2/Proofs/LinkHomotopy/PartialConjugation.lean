/-
Partial conjugations of classes of string links.
-/
import Canon.Lemmas.LinkHomotopy.Decide.MoveBridge

/-!
# Partial conjugations

For points on a circle the proofs write the partial conjugations of Habegger and Lin along the
radial arcs as permutations of the group of classes of configurations.  Officially a partial
conjugate is given by a relation between classes of string links, for every escape arc.  Under the
isomorphism of the two groups, the partial conjugates along a radial arc are exactly the values of
these permutations.
-/

open DiscStringLink (centres HomotopyClass)

namespace Published2.Links.LinkHomotopy

open _root_.LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ DiscStringLink.openDisc} (hp : OnCircle p)

/-- For points on a circle, a class of string links is officially an `i`-th partial conjugate of
another along the radial arc exactly when one of the proofs' partial conjugations, by an element
that the deletion of the `i`-th string kills, carries the second class to the first. -/
theorem isPartialConjugation_iff (i : Fin (n + 1)) (x x' : HomotopyClass p) :
    HomotopyClass.IsPartialConjugation i (radialArc (centres p i)) x x' ↔
      ∃ (y : ConfigClass p) (hy : radialRetract hp i y = 1),
        partialConj hp i y hy (classEquiv p x) = classEquiv p x' := by
  have hinv (y : (HomotopyClass p)ˣ) :
      classEquiv p (↑y⁻¹ : HomotopyClass p) = (classEquiv p (y : HomotopyClass p))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hker (z : HomotopyClass p) : radialRetract hp i (classEquiv p z) = 1 ↔
      HomotopyClass.sublinkHom i.succAboveEmb z = 1 := by
    rw [radialRetract_eq_one_iff, restrictHom_classEquiv, MulEquiv.map_eq_one_iff]
  constructor
  · rintro ⟨-, k, u, y, -, hy, hu, rfl, rfl⟩
    refine ⟨classEquiv p (y : HomotopyClass p), (hker _).2 hy, ?_⟩
    rw [partialConj_apply, radialRetract_classEquiv hp i hu]
    simp only [map_mul, hinv, mul_inv_cancel_right]
  · rintro ⟨y, hy, h⟩
    obtain ⟨y, rfl⟩ := (classEquiv p).surjective y
    obtain ⟨y, rfl⟩ := isUnit_homotopyClass y
    obtain ⟨u, hu⟩ := exists_isStraightInsertion (hp.isEscapeArc_radialArc i)
      (HomotopyClass.sublinkHom i.succAboveEmb x)
    have hx := radialRetract_classEquiv hp i hu
    obtain ⟨u, rfl⟩ := isUnit_homotopyClass u
    refine ⟨hp.isEscapeArc_radialArc i, x * ↑u⁻¹, u, y, (hker _).1 ?_, (hker _).1 hy, hu,
      (Units.inv_mul_cancel_right x u).symm, (classEquiv p).injective ?_⟩
    · rw [map_mul, hinv, ← hx, map_mul, map_inv, radialRetract, retract_retract, mul_inv_cancel]
    · rw [← h, partialConj_apply, hx]
      simp only [map_mul, hinv]

end Published2.Links.LinkHomotopy
