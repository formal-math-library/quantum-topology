import Canon.Lemmas.Links.Hecke.SeminormalQInt
import Canon.Lemmas.Links.Young.StandardTableau
import Canon.Published.Hecke.SeminormalRepresentation

/-!
# The seminormal representation in two versions

For a skew diagram `D` and a generic parameter `q` the Hecke algebra acts on the vector space with a
basis indexed by the standard tableaux of `D`. The representation
`Published.Hecke.seminormalRepresentation` is defined for the Hecke algebra with the quadratic
relation `(T - s q) (T + s) = 0`, where `s` is a unit, and `HeckeAlgebraB.Seminormal.rep` for
`s = 1`. The first numbers the cells of a tableau, and the second lists them by their numbers.

## Main definitions

* `Published.Links.SeminormalRepresentation.tableauEquiv`: the isomorphism of the two vector spaces.

## Main results

* `Published.Links.SeminormalRepresentation.rep_tableauEquiv`: the two representations agree for
  `s = 1`.
* `Published.Links.SeminormalRepresentation.smul_rep_tableauEquiv`: for every `s` the generators of
  the first act as `s` times those of the second.
-/

noncomputable section

open HeckeAlgebraB.Seminormal Published.Young
open HeckeAlgebraB.TensorRep (bas posL posR)

namespace Published.Links.SeminormalRepresentation

variable {K : Type*} [Field K] {q : K} {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- The isomorphism of the vector spaces with bases indexed by the two versions of the standard
tableaux of a skew diagram: it takes a tableau to itself. -/
def tableauEquiv (hD : (D : Set (ℕ × ℕ)).OrdConnected) :
    (StandardTableau D m →₀ K) ≃ₗ[K] (Std D m →₀ K) :=
  Finsupp.domLCongr (StandardTableau.stdEquiv hD)

/-- The list of the cells of a filling corresponds to the vector of the filling. -/
theorem toStd_bas (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t : D ≃ Fin m) :
    toStd D m (bas (StandardTableau.fillingEquiv D m t : Fin m → ℕ × ℕ)) =
      tableauEquiv hD (Hecke.tableauVector K t) := by
  by_cases ht : IsStandard t
  · rw [toStd_bas_of_isStd D m ((StandardTableau.isStd_iff hD t).2 ht),
      Hecke.tableauVector_val ⟨t, ht⟩, tableauEquiv, Finsupp.domLCongr_single]
    rfl
  · rw [toStd_bas_of_not_isStd D m fun h => ht ((StandardTableau.isStd_iff hD t).1 h),
      Hecke.tableauVector_of_not ht, map_zero]

/-- The diagonal coefficient at two cells depends only on the difference of their contents. -/
theorem wA_wt (hq : q ≠ 0) (c d : ℕ × ℕ) :
    wA q (wt q) c d = Hecke.diagCoeff q (Young.content d - Young.content c) := by
  have h := Hecke.sub_one_mul_quantumInteger q (Young.content d)
  rw [wA, wt, wt, qInt_sub_qInt hq, SeminormalQInt.qInt_eq_quantumInteger,
    SeminormalQInt.qInt_eq_quantumInteger, StandardTableau.content_eq, h, add_sub_cancel,
    Hecke.diagCoeff, zpow_sub₀ hq, div_mul_eq_div_div]

/-- The operators of the generators correspond. -/
theorem sop_tableauEquiv (hq : HeckeAlgebraB.Seminormal.IsGeneric q)
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) (i : Fin (m - 1)) (v : StandardTableau D m →₀ K) :
    sop q D m i (tableauEquiv hD v) = tableauEquiv hD (Hecke.seminormalOperator q i v) := by
  suffices h : sop q D m i ∘ₗ (tableauEquiv hD).toLinearMap =
      (tableauEquiv hD).toLinearMap ∘ₗ Hecke.seminormalOperator q i from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
  have hd := ((SeminormalQInt.isGeneric_iff q).1 hq).2 _ (Hecke.axialDistance_ne_zero hD t.2 i)
  have hA : wA q (wt q) (t.1.symm (posL i)) (t.1.symm (posR i)) =
      Hecke.diagCoeff q (Hecke.axialDistance t.1 i) := wA_wt hq.1 _ _
  have hB : wB q (wt q) (t.1.symm (posL i)) (t.1.symm (posR i)) =
      Hecke.offCoeff q (Hecke.axialDistance t.1 i) := by
    rw [wB, hA, Hecke.offCoeff, Hecke.quantumInteger_add hq.1, Hecke.quantumInteger_one, mul_one,
      add_div, div_self hd, Hecke.diagCoeff]
  have h1 := toStd_bas (K := K) hD t.1
  have h2 := toStd_bas (K := K) hD (t.1.trans (Braid.BraidGroup.adjSwap m i))
  calc sop q D m i (tableauEquiv hD (Finsupp.single t 1))
      = toStd D m (fop q m i (bas (StandardTableau.fillingEquiv D m t.1 : Fin m → ℕ × ℕ))) := by
        rw [tableauEquiv, Finsupp.domLCongr_single, sop_single]
        rfl
    _ = tableauEquiv hD (Hecke.seminormalOperator q i (Finsupp.single t 1)) := by
        rw [fop, xop_bas, map_add, map_smul, map_smul, h1, ← Hecke.tableauVector_val,
          Hecke.seminormalOperator_apply t.2, map_add, map_smul, map_smul, ← h2, ← hA, ← hB]
        rfl

/-- **The seminormal representation for `s = 1`.** The representations
`HeckeAlgebraB.Seminormal.rep` and `Published.Hecke.seminormalRepresentation` of the Hecke algebra
with the quadratic relation `(T - q) (T + 1) = 0` agree: the isomorphism `tableauEquiv` commutes
with the action of every element. -/
theorem rep_tableauEquiv (hq : HeckeAlgebraB.Seminormal.IsGeneric q)
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) (x : HeckeAlgebraB K (q - 1) q m)
    (v : StandardTableau D m →₀ K) :
    rep hq hD m x (tableauEquiv hD v) = tableauEquiv hD (Hecke.seminormalRepresentation (s := 1)
      ((SeminormalQInt.isGeneric_iff q).1 hq) (by simp) (by simp) D hD m x v) := by
  suffices h : rep hq hD m = ((tableauEquiv hD).conjAlgEquiv K).toAlgHom.comp
      (Hecke.seminormalRepresentation (s := 1) ((SeminormalQInt.isGeneric_iff q).1 hq) (by simp)
        (by simp) D hD m) by
    rw [h]
    simp
  refine HeckeAlgebraB.algHom_ext _ _ fun i => LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := (tableauEquiv hD).surjective w
  rw [rep_T, sop_tableauEquiv hq]
  simp [Hecke.seminormalRepresentation, HeckeAlgebraB.lift_T]

/-- **The seminormal representation for every `s`.** In the representation
`Published.Hecke.seminormalRepresentation` of the Hecke algebra with the quadratic relation
`(T - s q) (T + s) = 0` a generator acts as `s` times the generator with the same index in the
representation `HeckeAlgebraB.Seminormal.rep`. -/
theorem smul_rep_tableauEquiv {a b : K} {s : Kˣ} (hq : HeckeAlgebraB.Seminormal.IsGeneric q)
    (ha : a = s * (q - 1)) (hb : b = s ^ 2 * q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) (v : StandardTableau D m →₀ K) :
    (s : K) • rep hq hD m (HeckeAlgebraB.T (q - 1) q i) (tableauEquiv hD v) =
      tableauEquiv hD (Hecke.seminormalRepresentation ((SeminormalQInt.isGeneric_iff q).1 hq) ha hb
        D hD m (HeckeAlgebraB.T a b i) v) := by
  rw [rep_T, sop_tableauEquiv hq, Hecke.seminormalRepresentation, HeckeAlgebraB.lift_T,
    LinearMap.smul_apply, map_smul]

end Published.Links.SeminormalRepresentation
