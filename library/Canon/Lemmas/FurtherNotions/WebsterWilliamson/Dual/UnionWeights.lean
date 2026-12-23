import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CoordinateDual

/-!
# The weights of constant sheaves on the union of two closed substacks

Let two smooth closed substacks have a smooth intersection. The constant sheaf of rank one and
weight `v` on their union has weights at least `v - 1`. It may have no better bound: if the two
substacks and their intersection are the common zeros of smooth coordinates, `r` and `r + 1` in
number, then the dual has the weight `2 (r + 1) - v` in degree `2r + 1`.

## Main results

* `FurtherNotions.WebsterWilliamson.hasChartWeights_union`
* `FurtherNotions.WebsterWilliamson.le_of_hasPointwiseWeights_union`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated WebsterWilliamson
  WebsterWilliamson.QuotientStack StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {P : GeometricPoint S F} {n : ℕ} (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)
  {A : Set (AlgebraicClosure ℚ_[ℓ])} {T : Triangle (Plus (WeilSystem S F (IntegerRing E)))}

/-- The eigenvalues of Frobenius on the stalks of the dual of the second object of a distinguished
triangle. -/
theorem isKilledBy_dualStalk_obj₂ (hT : T ∈ distTriang _) {j : ℤ}
    (h₁ : IsKilledBy A ((dualStalk φ j).obj (op T.obj₁)))
    (h₃ : IsKilledBy A ((dualStalk φ j).obj (op T.obj₃))) :
    IsKilledBy A ((dualStalk φ j).obj (op T.obj₂)) := by
  have := flat_algebraicClosure (E := E)
  let D := Weil.dualHomology S F (IntegerRing E) ℓ j
  let X : ShortComplex (WeilSystem S F (IntegerRing E)) := .mk (D.map T.mor₂.op) (D.map T.mor₁.op)
    (by rw [← D.map_comp, ← op_comp, comp_distTriang_mor_zero₁₂ _ hT, op_zero, D.map_zero])
  have hX : X.Exact := (D.rightOp.map_distinguished_exact T hT).unop
  have h := exact_map_extendRep (R := IntegerRing E) (K := AlgebraicClosure ℚ_[ℓ]) _
    (exact_map_productRep φ X hX)
  have h' := IsKilledBy.of_exact h h₃ h₁
  exact h'

/-- The eigenvalues of Frobenius on the stalks of the dual of the first object of a distinguished
triangle. -/
theorem isKilledBy_dualStalk_obj₁ (hT : T ∈ distTriang _) {j : ℤ}
    (h₂ : IsKilledBy A ((dualStalk φ j).obj (op T.obj₂)))
    (h₃ : IsKilledBy A ((dualStalk φ (j + 1)).obj (op T.obj₃))) :
    IsKilledBy A ((dualStalk φ j).obj (op T.obj₁)) := by
  obtain ⟨e⟩ := Weil.nonempty_shift_dualHomology_iso (S := S) (F := F) (R := IntegerRing E) (ℓ := ℓ)
    (a := -1) (b := j + 1) (j := j) (by ring)
  exact isKilledBy_dualStalk_obj₂ φ (inv_rot_of_distTriang _ hT) ((IsKilledBy A).prop_of_iso
    (((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).mapIso (e.symm.app (op T.obj₃))) h₃) h₂

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The eigenvalue of Frobenius on the stalks of a constant sheaf of rank one on a closed
substack. -/
theorem withEigenvalue_constant {Z : Set (SemiInvariant S)} (hZ : Z.Finite) (u : (IntegerRing E)ˣ)
    {P : GeometricPoint S F} (hP : ∀ c ∈ Z, P.point ∉ c.openPart.1 F) {n : ℕ}
    (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {d j : ℤ} (hj : j = -d) :
    withEigenvalue
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u ^ n)
      ((frobeniusStalk φ).obj ((Plus.homologyFunctor _ j).obj
        ((toSystem S F _).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
          (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z))⟦d⟧)))) := by
  subst hj
  let T := toSystem S F (IntegerRing E)
  induction Z, hZ using Set.Finite.induction_on with
  | empty =>
    obtain ⟨i⟩ := Weil.nonempty_constantSystem_scalarAut_iso (S := S) (F := F) (u := u)
    have e := (T.mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso
      ((singlePlusIso T).app (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) ∅) ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso _ ≪≫ i))
    obtain ⟨e⟩ := nonempty_homology_iso ⟨e⟩ rfl
    exact ((withEigenvalue _).prop_iff_of_iso ((frobeniusStalk φ).mapIso e)).2
      ((withEigenvalue_rankOneSystem_iff u φ).2 rfl)
  | @insert c Z _ _ h =>
    obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ (IntegerRing E))
      (scalarAut _ u) Z c d
    obtain ⟨e'⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E) c.openPart false
    obtain ⟨i⟩ := nonempty_systemStalk_closedPart_iso (U := c.openPart) (T.mapDerivedPlus.obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) Z))⟦d⟧)) (-d) φ (hP c (Set.mem_insert ..))
    exact ((withEigenvalue _).prop_iff_of_iso ((mapEndomorphism lim).mapIso ((systemStalk φ).mapIso
      ((Plus.homologyFunctor _ (-d)).mapIso (T.mapDerivedPlus.mapIso e.symm ≪≫ e'.app _)) ≪≫ i))).2
        (h fun c hc ↦ hP c (Set.mem_insert_of_mem _ hc))

variable [NeZero (ℓ : k)] {u : (IntegerRing E)ˣ} {v : ℤ} (hu : IsWeilNumber (Nat.card k) v
  (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u))

include hu

/-- The weights of the constant sheaf on the union of two smooth closed substacks with a smooth
intersection. -/
theorem hasChartWeights_union {Z Z₁ Z₂ Z₃ : Set (SemiInvariant S)} (h₁ : HasSmoothZeros Z₁)
    (h₂ : HasSmoothZeros Z₂) (h₃ : HasSmoothZeros Z₃)
    (h : ∀ p : Chart S F, p.locus Z = p.locus Z₁ ∪ p.locus Z₂)
    (h' : ∀ p : Chart S F, p.locus Z₃ = p.locus Z₁ ∩ p.locus Z₂) :
    Weil.HasChartWeights ℓ (v - 1) ((toSystem S F _).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) Z))) := by
  intro B _ _ _ I x hx j
  let G := Weil.chartImage F hx (IntegerRing E)
  let T := toSystem S F (IntegerRing E)
  let Λ (Z : Set (SemiInvariant S)) :=
    locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z
  obtain ⟨w, hw, hj, hj'⟩ : ∃ w ≤ j + 1 - v, (Even j → j - v = w) ∧
      (Even (j + 1) → j + 1 - v = w) := by
    obtain hj | hj := Int.even_or_odd j
    · exact ⟨j - v, by lia, fun _ ↦ rfl, fun h ↦ absurd h (by simpa [Int.even_add_one] using hj)⟩
    · exact ⟨j + 1 - v, le_rfl, fun h ↦ absurd hj (Int.not_odd_iff_even.2 h), fun _ ↦ rfl⟩
  obtain ⟨δ, hT⟩ := exists_distTriang_single (shortExact_union (F := F)
    (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) h h')
  obtain ⟨δ', hT'⟩ := exists_distTriang_single
    (ShortComplex.Splitting.ofHasBinaryBiproduct (Λ Z₁) (Λ Z₂)).shortExact
  have hT := G.mapDerivedPlus.map_distinguished _ (T.mapDerivedPlus.map_distinguished _ hT)
  have hT' := G.mapDerivedPlus.map_distinguished _ (T.mapDerivedPlus.map_distinguished _ hT')
  refine HasStalkWeights.hasPointwiseWeights (u := w) (hasStalkWeights_of_isKilledBy
    (fun P n φ hn ↦ ?_) (𝟙 _)) (Set.mem_Iic.2 (by lia))
  have key {Z : Set (SemiInvariant S)} (hZ : HasSmoothZeros Z) {i : ℤ} (hi : Even i → i - v = w) :
      IsKilledBy {α | ∃ u ∈ ({w} : Set ℤ), IsWeilNumber (Nat.card k ^ n) u α} ((dualStalk φ i).obj
        (op (G.mapDerivedPlus.obj (T.mapDerivedPlus.obj
          ((Plus.singleFunctor _ 0).obj (Λ Z)))))) := by
    have := hZ.formallySmooth hx
    obtain ⟨p, hp, h, h'⟩ := (IsKilledBy _).prop_of_iso ((dualStalk φ i).mapIso
      (constantComplexImageIso hx (scalarAut _ u) (haveSameZeros_functionsIn x Z)).symm.op)
        (isKilledBy_dualStalk_functionsIn φ hu i)
    exact ⟨p, hp, fun α hα ↦ ⟨w, rfl, hi (h α hα).1 ▸ (h α hα).2 hn⟩, h'⟩
  exact isKilledBy_dualStalk_obj₁ φ hT (isKilledBy_dualStalk_obj₂ φ hT' (key h₁ hj) (key h₂ hj))
    (key h₃ hj')

/-- The dual of the constant sheaf on the union of the common zeros of coordinates has a larger
weight at the points of the intersection. -/
theorem le_of_hasPointwiseWeights_union {r : ℕ} {c₁ c₂ : Fin r → SemiInvariant S}
    {c₃ : Fin (r + 1) → SemiInvariant S}
    (h₁ : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c₁ '' Set.Iio i)) ((c₁ i).value p.point)))
    (h₂ : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c₂ '' Set.Iio i)) ((c₂ i).value p.point)))
    (h₃ : ∀ (p : Chart S F) (i : Fin (r + 1)), IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c₃ '' Set.Iio i)) ((c₃ i).value p.point)))
    {Z : Set (SemiInvariant S)}
    (h : ∀ p : Chart S F, p.locus Z = p.locus (Set.range c₁) ∪ p.locus (Set.range c₂))
    (h' : ∀ p : Chart S F,
      p.locus (Set.range c₃) = p.locus (Set.range c₁) ∩ p.locus (Set.range c₂))
    {P : GeometricPoint S F} (hP : ∀ i, P.point ∉ (c₃ i).openPart.1 F) {n : ℕ} (hn : n ≠ 0)
    (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {w : ℤ}
    (hw : HasPointwiseWeights ((Weil.dualHomology S F (IntegerRing E) ℓ (2 * r + 1)).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z)))))
          (Set.Iic w)) : 2 * (r + 1) - v ≤ w := by
  have hq : (Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit :
    IntegerRing E) = Nat.card k := by simp
  obtain ⟨f, hf⟩ := exists_isogenies_dualHomology_union u h₁ h₂ h h'
  obtain ⟨g, hg⟩ := exists_isogenies_dualHomology_coordinates h₃ u hq (2 * r + 1 + 1)
  have hw := (hasPointwiseWeights_iff_of_isogenies (NeZero.ne ℓ) (isogenies_comp hf hg)
    Set.nonempty_Iic).1 hw
  obtain ⟨x, hx, hx'⟩ := hw.hasStalkWeights P n φ hn _ (((withEigenvalue _).prop_iff_of_iso
    ((frobeniusStalk φ).mapIso (((toSystem S F _).mapDerivedPlusHomologyIso 0).app _))).1
      (withEigenvalue_constant (Set.finite_range c₃) _ (Set.forall_mem_range.2 hP) φ (by lia)))
  have h₄ := eq_of_isWeilNumber (one_lt_pow₀ Finite.one_lt_card hn) hx'
    (isWeilNumber_pow (isWeilNumber_inv_mul_pow Nat.card_pos hq hu (r + 1)) n)
  have := Set.mem_Iic.1 hx
  lia

end FurtherNotions.WebsterWilliamson
