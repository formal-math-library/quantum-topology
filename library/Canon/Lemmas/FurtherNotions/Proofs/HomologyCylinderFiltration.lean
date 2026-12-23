/-
The Y-filtration of the monoid of homology cylinders exists.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Decomposition
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormFiltration
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.LinkingCalculus

/-!
# The homology cylinders are a filtered monoid

Goussarov and Habiro filter the monoid `C` of the homology cylinders over `F_g` by the
`Y_k`-equivalences, and prove that the quotients `C/Y_k` are groups in which the degrees of
commutators add.  This file proves that the `Y_k`-equivalences are the congruences of exactly one
`CongruenceFiltration` of `C`, in every genus and without a hypothesis, and spells out its laws for
the `Y_k`-equivalences themselves.

## Main results

* `FurtherNotions.HomologyCylinderFiltration.existsUnique_isYFiltration`: the filtration of `C`.
* `FurtherNotions.HomologyCylinderFiltration.mem_yTerm_one`: `C[1]` is all of `C`.
* `FurtherNotions.HomologyCylinderFiltration.exists_yEquivalent_mul_one`: the quotients `C/Y_k` are
  groups.
* `FurtherNotions.HomologyCylinderFiltration.yEquivalent_mul_comm`: cylinders of `C[i]` and `C[j]`
  commute up to `Y_{i+j}`-equivalence.
-/

open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie

namespace FurtherNotions.HomologyCylinderFiltration

/-- **The `Y_k`-equivalences filter the homology cylinders**: in every genus exactly one congruence
filtration of the monoid of homology cylinders has them as its congruences. -/
theorem existsUnique_isYFiltration (g : ℕ) :
    ∃! T : CongruenceFiltration (Cylinder g), IsYFiltration T := by
  obtain ⟨T, hT⟩ := exists_yFiltration_of_rows (g := g)
    (fun S h₁ h₂ h₃ => exists_decomposition S h₁ h₂ h₃) linkingCalculus
  refine ⟨T, hT, fun T' hT' => ?_⟩
  have e : T'.rel = T.rel := funext fun k => by
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [T'.rel_zero, T.rel_zero]
    · exact Con.ext fun {x y} => (hT'.2 ⟨k, hk⟩ x y).trans (hT.2 ⟨k, hk⟩ x y).symm
  cases T; cases T'; cases e; rfl

variable {g : ℕ}

/-- Every homology cylinder is `Y₁`-equivalent to the product: `C[1]` is all of `C`. -/
theorem mem_yTerm_one (x : Cylinder g) : x ∈ yTerm g 1 :=
  mem_yTerm_one_of_calculus linkingCalculus x

/-- **The quotients `C/Y_k` are groups**: every homology cylinder has an inverse up to
`Y_k`-equivalence. -/
theorem exists_yEquivalent_mul_one (k : ℕ+) (x : Cylinder g) :
    ∃ y : Cylinder g, YEquivalent k (x * y) 1 ∧ YEquivalent k (y * x) 1 := by
  obtain ⟨T, hT, -⟩ := existsUnique_isYFiltration g
  obtain ⟨u, hu⟩ := T.isUnit k ((T.rel (k + 1)).mk' x)
  obtain ⟨y, hy⟩ := (T.rel (k + 1)).mk'_surjective (u⁻¹ : (T.rel (k + 1)).Quotientˣ)
  have h : ∀ a b : Cylinder g, (T.rel (k + 1)).mk' a = (T.rel (k + 1)).mk' b →
      YEquivalent k a b := fun a b e =>
    (hT.2 k a b).1 (T.rel_antitone (Nat.le_succ _) ((Con.eq _).1 e))
  exact ⟨y, h _ _ (by rw [map_mul, hy, ← hu, Units.mul_inv, map_one]),
    h _ _ (by rw [map_mul, hy, ← hu, Units.inv_mul, map_one])⟩

/-- **The degrees of commutators add**: cylinders of `C[i]` and `C[j]` commute up to
`Y_{i+j}`-equivalence. -/
theorem yEquivalent_mul_comm {i j : ℕ+} {x y : Cylinder g} (hx : x ∈ yTerm g i)
    (hy : y ∈ yTerm g j) : YEquivalent (i + j : ℕ+) (x * y) (y * x) := by
  obtain ⟨T, hT, -⟩ := existsUnique_isYFiltration g
  have hi := i.natPred_add_one
  have hj := j.natPred_add_one
  have h := T.rel_mul_comm i.natPred j.natPred x y (hi.symm ▸ (hT.2 i x 1).2 hx)
    (hj.symm ▸ (hT.2 j y 1).2 hy)
  rw [show i.natPred + j.natPred + 2 = (i + j : ℕ+) by rw [PNat.add_coe]; omega] at h
  exact (hT.2 (i + j) _ _).1 h

end FurtherNotions.HomologyCylinderFiltration
