/-
The sign of a corner in the index proofs as the local intersection number.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Published3.HeegaardFloer.LocalIntersection

/-!
# The sign of a common point of the two tori

The proofs about the Maslov index give a sign to a common point of the tori of two families of
curves, written as two tuples that differ by a permutation.  For the circles of a pointed Heegaard
diagram it is the local intersection number of the tori at the generator.

## Main results

* `Published3.Links.CornerSigns.cornerSign_eq`
-/

open FloerAnalysis HeegaardFloer HeegaardFloer.ClassMaslov

namespace Published3.Links.CornerSigns

/-- **The sign of a corner is the local intersection number** of the tori at the generator of the
points `α_j (s j)`, which are the points `β_i (t i)` in another order. -/
theorem cornerSign_eq {D : PointedDiagram} {x : D.Generator} {s t : Fin D.d → Circle}
    {τ : Equiv.Perm (Fin D.d)}
    (h : (fun j => D.upper j (t j)) = (fun j => D.lower j (s j)) ∘ τ)
    (hx : SymmetricProductSpace.mk (fun j => D.lower j (s j)) = x.1) :
    (cornerSign D.lower D.upper s t τ : ℤ) = localIntersectionNumber D x := by
  have hτ : ∀ j, D.lower j (s j) = D.upper (τ.symm j) (t (τ.symm j)) := fun j => by
    have := congrFun h (τ.symm j)
    simpa using this.symm
  rw [localIntersectionNumber_eq hτ hx, cornerSign, Units.val_mul, Equiv.Perm.sign_symm,
    Units.coe_prod]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  exact (FloerTheory.GradingAgreement.crossingSign_eq_lineSign (D.transverse _ _ _ _ (hτ j))).symm

end Published3.Links.CornerSigns
