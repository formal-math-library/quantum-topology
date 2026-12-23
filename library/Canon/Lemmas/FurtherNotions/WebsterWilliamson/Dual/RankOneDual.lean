import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantExt
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenConstant
import Canon.StatementNotions.WebsterWilliamson.Adic.VerdierDual

/-!
# The Verdier dual of constant sheaves of rank one

A smooth scheme with a smooth map to a quotient stack is a chart. There the Verdier dual of the
constant sheaf of rank one for a unit `u` is the one for `u⁻¹`, up to the shift and the twist of the
dualising complex.

## Main results

* `WebsterWilliamson.Adic.nonempty_verdierDual_rankOneSystem_iso`
* `WebsterWilliamson.Adic.isZero_verdierDual_rankOneSystem`
* `WebsterWilliamson.Adic.hasPointwiseWeights_homology_rankOneSystem`,
  `WebsterWilliamson.Adic.exists_isWeilNumber_of_verdierDual`: the weights.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (u : (IntegerRing E)ˣ) {B : Type} [CommRing B] [Algebra k B] {x : S.Points (B ⧸ (⊥ : Ideal B))}
  (hx : IsSmooth x)

variable (S F) in
/-- The constant sheaf on the whole stack. -/
def closedConstantEmptyIso : closedConstant F u (∅ : Set (SemiInvariant S)) ≅ rankOneSystem S F u :=
  ObjectProperty.isoMk _ (toSystemConstantIso _)

variable (F) in
/-- The inverse image of a constant sheaf of rank one on a chart that is a smooth scheme itself. -/
def chartRankOneImageIso :
    (chartImage F E hx).obj (rankOneSystem S F u) ≅ rankOneSystem (affineStack k B) F u :=
  (chartImage F E hx).mapIso (closedConstantEmptyIso S F u).symm ≪≫
    (adicConstantImageIso hx u (Z' := ∅) fun P ↦ ⟨fun _ ↦ by
      obtain ⟨Q, hQ⟩ := exists_comap_quotientMk_eq (I := ⊥) (P := P) bot_le
      exact ⟨Q, by simp, hQ⟩, fun _ ↦ by simp⟩).symm ≪≫ closedConstantEmptyIso _ F u

theorem nonempty_verdierDual_rankOneSystem_twist_iso (j : ℤ) :
    Nonempty ((verdierDual F E hx j).obj (op ((Plus.singleFunctor _ 0).obj (rankOneSystem S F u))) ≅
      (Weil.unitTwist _ F u⁻¹).obj ((Plus.homologyFunctor _ j).obj ((Plus.singleFunctor _ 0).obj
        (constantSheaf (affineStack k B) F E))).obj) := by
  obtain ⟨i⟩ := nonempty_extSystem_rankOneSystem_iso (S := affineStack k B) (F := F) u j
  let e : (chartImage F E hx).rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj
      (rankOneSystem S F u)) ≅ (Plus.singleFunctor _ 0).obj (rankOneSystem (affineStack k B) F u) :=
    (rightDerivedExactIso (chartImage F E hx)).app _ ≪≫ (singlePlusIso (chartImage F E hx)).app _ ≪≫
      (Plus.singleFunctor _ 0).mapIso (chartRankOneImageIso F u hx)
  exact ⟨((extSystem (affineStack k B) F E j).flip.obj ((Plus.singleFunctor _ 0).obj
    (constantSheaf (affineStack k B) F E))).mapIso e.symm.op ≪≫ i.app _⟩

/-- On a chart that is a smooth scheme itself, the Verdier dual of the constant sheaf of rank one
for a unit `u` is the one for `u⁻¹`. -/
theorem nonempty_verdierDual_rankOneSystem_iso : Nonempty ((verdierDual F E hx 0).obj
    (op ((Plus.singleFunctor _ 0).obj (rankOneSystem S F u))) ≅
      (rankOneSystem (affineStack k B) F u⁻¹).obj) := by
  have i : (constantSheaf (affineStack k B) F E).obj ≅ Weil.constantSystem _ F
      (scalarAut (adicQuotients ℓ (IntegerRing E)) (1 : (IntegerRing E)ˣ)) :=
    eqToIso (by rw [map_one]; rfl)
  have i' : (Weil.unitTwist _ F u⁻¹).obj ((Plus.homologyFunctor _ 0).obj
      ((Plus.singleFunctor _ 0).obj (constantSheaf (affineStack k B) F E))).obj ≅
        (rankOneSystem (affineStack k B) F u⁻¹).obj :=
    (Weil.unitTwist _ F u⁻¹).mapIso ((adicι _ F E).mapIso
      ((singleFunctorCompHomologyFunctorIso _ 0).app _) ≪≫ i) ≪≫
        Weil.constantSystemTwistIso _ F _ (mul_one u⁻¹)
  exact (nonempty_verdierDual_rankOneSystem_twist_iso u hx 0).map (· ≪≫ i')

/-- There are no sheaves in other degrees. -/
theorem isZero_verdierDual_rankOneSystem {j : ℤ} (hj : j ≠ 0) : IsZero ((verdierDual F E hx j).obj
    (op ((Plus.singleFunctor _ 0).obj (rankOneSystem S F u)))) := by
  obtain ⟨i⟩ := nonempty_verdierDual_rankOneSystem_twist_iso (F := F) u hx j
  refine ((adicι _ F E ⋙ Weil.unitTwist _ F u⁻¹).map_isZero ?_).of_iso i
  obtain hj | hj := hj.lt_or_gt
  · exact Plus.isZero_homology_of_isGE _ 0 j hj
  · exact Plus.isZero_homology_of_isLE _ 0 j hj

variable {u} [FiniteDimensional ℚ_[ℓ] E] {T : Type} [CommRing T] [Algebra k T]
  [Algebra.FiniteType k T] [Nontrivial T]

/-- A constant sheaf of rank one has the weight of the Frobenius automorphism. -/
theorem hasPointwiseWeights_homology_rankOneSystem {v j : ℤ} (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) {A : Set ℤ}
    (hA : j = 0 → v ∈ A) : HasPointwiseWeights ((Plus.homologyFunctor _ j).obj
      ((Plus.singleFunctor _ 0).obj (rankOneSystem S F u))).obj A := by
  obtain rfl | hj := eq_or_ne j 0
  · exact ((Weil.hasStalkWeights_scalarAut hu (Set.mem_singleton v)).hasPointwiseWeights
      (hA rfl)).of_iso ((adicι S F E).mapIso
        ((singleFunctorCompHomologyFunctorIso _ 0).app (rankOneSystem S F u)))
  · exact hasPointwiseWeights_of_isZero ((adicι S F E).map_isZero
      (hj.lt_or_gt.elim (Plus.isZero_homology_of_isGE _ 0 j) (Plus.isZero_homology_of_isLE _ 0 j))) A

/-- The weights of a constant sheaf of rank one on a stack with a point. -/
theorem exists_isWeilNumber_of_rankOneSystem {y : S.Points T} (hy : IsSmooth y) {A : Set ℤ}
    (h : HasPointwiseWeights (rankOneSystem S F u).obj A) : ∃ v ∈ A, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  obtain ⟨e, r, hr, he⟩ := exists_algHom_pow_eq k F T
  obtain ⟨f⟩ := nonempty_iterate_atlasPoint_iso F hy e he
  obtain ⟨i⟩ := Weil.nonempty_constantSystem_scalarAut_iso (S := S) (F := F) (u := u)
  obtain ⟨v, hv, h⟩ := (h.of_iso i.symm).hasStalkWeights _ r f hr _
    ((withEigenvalue_rankOneSystem_iff u f).2 rfl)
  exact ⟨v, hv, isWeilNumber_of_pow hr h⟩

/-- If the Verdier dual of the constant sheaf of rank one for a unit `u` has weights in a set `A`,
then the weight of `u` is minus one of them. -/
theorem exists_isWeilNumber_of_verdierDual [Algebra.FiniteType k B] [Nontrivial B] {A : Set ℤ}
    (h : HasPointwiseWeights ((verdierDual F E hx 0).obj (op ((Plus.singleFunctor _ 0).obj
      (rankOneSystem S F u)))) A) : ∃ v, -v ∈ A ∧ IsWeilNumber (Nat.card k) v
        (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  obtain ⟨i⟩ := nonempty_verdierDual_rankOneSystem_iso (F := F) u hx
  obtain ⟨v, hv, h⟩ := exists_isWeilNumber_of_rankOneSystem
    (isSmooth_identityPoint (k := k) (A := B)) (h.of_iso i.symm)
  refine ⟨-v, by simpa, ?_⟩
  have := isWeilNumber_inv h
  rwa [← zpow_neg_one u, algebraMap_units_zpow, zpow_neg_one, inv_inv] at this

end WebsterWilliamson.Adic
