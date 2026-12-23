/-
The regrading that takes the triply graded homology of braid words to their reduced homology.
-/
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Reduced

/-!
# The regrading between the two triply graded homologies

The Hochschild degree of the homology of Soergel bimodules runs against the first degree of the
homology of matrix factorizations, and it is added to the polynomial degree.  This is an involution
of the group `ℤ³` of tridegrees.  With the shift `(-1, 1, 0)` it takes every tridegree of the
homology of a braid word to the tridegree of the same part of the reduced homology.

## Main results

* `FurtherTheorems.TriplyGraded.regrading`: the involution.
* `FurtherTheorems.TriplyGraded.nonempty_linearEquiv_regrading`: the isomorphism in every tridegree.
-/

namespace FurtherTheorems.TriplyGraded

/-- The map `(i, q, k) ↦ (-i, i + q, k)` of tridegrees, as a homomorphism. -/
def regradingHom : ℤ × ℤ × ℤ →+ ℤ × ℤ × ℤ :=
  (-AddMonoidHom.fst ℤ (ℤ × ℤ)).prod
    ((AddMonoidHom.fst ℤ (ℤ × ℤ) +
      (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))).prod
        ((AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))))

/-- The values of the regrading. -/
theorem regradingHom_apply (i q k : ℤ) : regradingHom (i, q, k) = (-i, i + q, k) :=
  rfl

/-- The regrading is an involution. -/
theorem regradingHom_comp_self : regradingHom.comp regradingHom = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun ⟨i, q, k⟩ => ?_
  rw [AddMonoidHom.comp_apply, regradingHom_apply, regradingHom_apply, neg_neg, neg_add_cancel_left,
    AddMonoidHom.id_apply]

/-- **The regrading** `(i, q, k) ↦ (-i, i + q, k)`, as an automorphism of the group of
tridegrees. -/
def regrading : ℤ × ℤ × ℤ ≃+ ℤ × ℤ × ℤ :=
  regradingHom.toAddEquiv regradingHom regradingHom_comp_self regradingHom_comp_self

/-- **The part of tridegree `d`** of the triply graded homology of a braid word is the part of the
reduced homology whose tridegree is the regraded `d`, shifted by `(-1, 1, 0)`. -/
theorem nonempty_linearEquiv_regrading {m : ℕ} (hm : 1 ≤ m) (σ : List (Fin (m - 1) × Bool))
    (d : ℤ × ℤ × ℤ) :
    Nonempty (Soergel.tripleHomology (rouquierComplex m σ) d.1 d.2.1 d.2.2 ≃ₗ[ℚ]
      reducedHomology m σ (regrading d + (-1, 1, 0)).1 (regrading d + (-1, 1, 0)).2.1
        (regrading d + (-1, 1, 0)).2.2) := by
  obtain ⟨i, q, k⟩ := d
  have hi : -i + -1 = -1 - i := by omega
  have hq : i + q + 1 = q + i + 1 := by omega
  change Nonempty (_ ≃ₗ[ℚ] reducedHomology m σ (-i + -1) (i + q + 1) (k + 0))
  rw [hi, hq, add_zero]
  exact nonempty_tripleHomology_linearEquiv_reducedHomology hm σ i q k

end FurtherTheorems.TriplyGraded
