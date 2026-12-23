import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AlgebraicClosure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedUnions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DualIsogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralPurity

/-!
# The dual of a constant sheaf on the common zeros of coordinates

Let each function of a finite sequence on a quotient stack be a smooth coordinate of the common
zeros of the functions before it. Let `Λ_Z(u)` be the constant `ℓ`-adic sheaf of rank one on the
common zeros of the `r` functions, with Frobenius acting by the unit `u`. Up to isogeny, the
cohomology of its dual is `Λ_Z(q ^ r / u)` in degree `2r`, and zero in the other degrees.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isogenies_dualHomology_coordinates`
* `FurtherNotions.WebsterWilliamson.primaryTorsion_dualHomology_coordinates`
* `FurtherNotions.WebsterWilliamson.exists_isogenies_dualHomology_union`: the union of two closed parts.
-/

open CategoryTheory DerivedCategory Limits MorphismProperty Opposite Pretriangulated
  StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson WebsterWilliamson
  WebsterWilliamson.Charts WebsterWilliamson.ObjectProperty WebsterWilliamson.QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] (u : Oˣ) (j : ℤ)

/-- The duals of the constant `ℓ`-adic sheaf and of the constant sheaf with values in the
coefficients are isogenous. -/
theorem isogenies_dual_constantValues [IsDomain O] [CharZero O] (Z : Set (SemiInvariant S)) :
    isogenies _ ℓ (((sheafMaps (etaleTopology S F) O).obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).map ((Plus.singleFunctor _ 0).map
        (locallyConstantMap F (scalarAut_hom_comp u (toQuotients ℓ O)) Z)).op) := by
  obtain ⟨_, h⟩ := exists_shortExact_powerSystem (F := F) (NeZero.ne ℓ) u Z
  obtain ⟨δ, hT⟩ := exists_distTriang_single h
  let P := (Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (powerSystem (ℓ : O))
    (scalarAut _ u) Z)
  let L := (Plus.singleFunctor _ 0).obj (locallyConstantSheaf (S := S) F (adicQuotients ℓ O) 1 ∅)
  have hP (n : ℤ) : primaryTorsion _ ℓ (((sheafMaps (etaleTopology S F) O).obj (L⟦n⟧)).obj
      (op P)) := ⟨1, by
    rw [pow_one, ← Nat.cast_smul_eq_nsmul O]
    exact smul_mapsSheaf_eq_zero _ fun X x ↦
      smul_derivedRestriction_eq_zero (V := locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅)
        (transition_powerSystem (ℓ : O) u Z) (isConstructible_quotients ℓ _ _) X _ x⟩
  refine isogenies_map_op _ (rot_of_distTriang _ hT) ?_ ?_
  · exact (primaryTorsion _ ℓ).prop_of_iso ((sheafMapsShift (etaleTopology S F) O (L⟦j⟧)
      (add_neg_cancel 1)).symm.app (op P)) ((primaryTorsion _ ℓ).prop_of_iso
        (((sheafMaps (etaleTopology S F) O).mapIso
          ((shiftFunctorAdd' _ j (-1) (j - 1) (by ring)).app L)).app (op P)) (hP (j - 1)))
  · exact (primaryTorsion _ ℓ).prop_of_iso
      (((sheafMaps (etaleTopology S F) O).obj (L⟦j⟧)).mapIso (shiftShiftNeg P (1 : ℤ)).op) (hP j)

/-- The dual of the constant sheaf with values in the coefficients on the common zeros of
coordinates. -/
theorem nonempty_dual_coordinates_iso [IsAlgClosed F] [NeZero (ℓ : k)] [Module.Projective ℤ_[ℓ] O]
    [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ} (hq : (q : O) = Nat.card k) {r : ℕ}
    {c : Fin r → SemiInvariant S} (hc : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point))) :
    Nonempty (((sheafMaps (etaleTopology S F) O).obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj (op ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (constantValues O) (scalarAut _ u) (Set.range c)))) ≅
          (Plus.homologyFunctor _ 0).obj (((Plus.singleFunctor _ 0).obj
            (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (u⁻¹ * q ^ r))
              (Set.range c)))⟦j - 2 * r⟧)) := by
  have h₁ := nonempty_foldr_closedPart_locallyConstantSheaf_iso (F := F) (ℓ := ℓ) hq (c := c)
    (Z := ∅) (fun p i ↦ (Set.empty_union _).symm ▸ hc p i) 1 j
  let l := List.ofFn c
  have hl : {c | c ∈ l} = Set.range c := by ext; simp [l]
  have h₂ := nonempty_sheafMaps_locallyConstantSheaf_iso (constantValues O) (scalarAut _ u) l
    (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)
  have h₃ := (nonempty_sheafMaps_constantValues_iso (S := S) (F := F) u).map (·.app
    (l.foldl (fun L c ↦ (closedPart F O c.openPart true).obj L)
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)))
  simp only [Set.empty_union, mul_one, map_one] at h₁
  rw [← List.foldl_reverse, List.reverse_reverse] at h₁
  rw [hl] at h₂
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  obtain ⟨e₄⟩ := nonempty_homology_single_map_iso (unitTwist _ F u⁻¹) (locallyConstantTwistIso F
    (adicQuotients ℓ O) (q ^ r) u⁻¹ (Set.range c)) (j - 2 * r) 0
  exact ⟨e₂ ≪≫ e₃ ≪≫ (unitTwist _ F u⁻¹).mapIso ((Plus.homologyFunctor _ 0).mapIso e₁) ≪≫ e₄⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {r : ℕ}
  {c : Fin r → SemiInvariant S} (hc : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))
  (u : (IntegerRing E)ˣ)

include hc

/-- **The dual of a constant sheaf on the common zeros of coordinates** is isogenous to a constant
sheaf in one degree. -/
theorem exists_isogenies_dualHomology_coordinates {q : (IntegerRing E)ˣ}
    (hq : (q : IntegerRing E) = Nat.card k) (j : ℤ) :
    ∃ f : (Weil.dualHomology S F (IntegerRing E) ℓ j).obj
        (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
            (Set.range c))))) ⟶
      (toSystem _ F _).obj ((Plus.homologyFunctor _ 0).obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
          (scalarAut _ (u⁻¹ * q ^ r)) (Set.range c)))⟦j - 2 * r⟧)), isogenies _ ℓ f := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨b⟩ := Weil.nonempty_toSystem_dualHomology_iso (S := S) (F := F)
    (R := IntegerRing E) (ℓ := ℓ) (j := j)
  obtain ⟨e⟩ := nonempty_dual_coordinates_iso (F := F) (ℓ := ℓ) u j hq hc
  exact ⟨_, isogenies_comp (isogenies_hom ℓ (b.app _)) (isogenies_comp (isogenies_map (toSystem _ F
    _) (isogenies_dual_constantValues u j (Set.range c)))
      (isogenies_hom ℓ ((toSystem _ F _).mapIso e)))⟩

/-- The dual of a constant sheaf on the common zeros of coordinates is torsion in all degrees but
one. -/
theorem primaryTorsion_dualHomology_coordinates {j : ℤ} (hj : j ≠ 2 * r) :
    primaryTorsion _ ℓ ((Weil.dualHomology S F (IntegerRing E) ℓ j).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          (Set.range c)))))) := by
  have hq : (Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit :
    IntegerRing E) = Nat.card k := by simp
  obtain ⟨f, h⟩ := exists_isogenies_dualHomology_coordinates hc u hq j
  exact primaryTorsion_of_isogenies h ⟨0, ((toSystem _ F _).map_isZero
    (isZero_homology ⟨.refl _⟩ (by lia))).eq_of_src _ _⟩

variable {c₁ c₂ : Fin r → SemiInvariant S}
  (h₁ : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c₁ '' Set.Iio i)) ((c₁ i).value p.point)))
  (h₂ : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c₂ '' Set.Iio i)) ((c₂ i).value p.point)))
  {Z Z' : Set (SemiInvariant S)}
  (hZ : ∀ p : Chart S F, p.locus Z = p.locus (Set.range c₁) ∪ p.locus (Set.range c₂))
  (hZ' : ∀ p : Chart S F, p.locus Z' = p.locus (Set.range c₁) ∩ p.locus (Set.range c₂))

include h₁ h₂ hZ hZ' in
omit hc in
/-- The dual of the constant sheaf on the union of the common zeros of coordinates, in the first odd
degree after that of the parts, is isogenous to the dual of the constant sheaf on the
intersection. -/
theorem exists_isogenies_dualHomology_union :
    ∃ f : (Weil.dualHomology S F (IntegerRing E) ℓ (2 * r + 1)).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z)))) ⟶
      (Weil.dualHomology S F (IntegerRing E) ℓ (2 * r + 1 + 1)).obj
        (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
            Z')))), isogenies _ ℓ f := by
  let T := toSystem S F (IntegerRing E)
  obtain ⟨δ, hT⟩ := exists_distTriang_map_single T.mapDerivedPlus (shortExact_union (F := F)
    (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) hZ hZ')
  obtain ⟨δ', hT'⟩ := exists_distTriang_map_single T.mapDerivedPlus
    (ShortComplex.Splitting.ofHasBinaryBiproduct (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) (Set.range c₁)) (locallyConstantSheaf F
        (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) (Set.range c₂))).shortExact
  exact exists_isogenies_of_extension (H := Weil.dualHomology S F (IntegerRing E) ℓ)
    (fun j ↦ Weil.nonempty_shift_dualHomology_iso (by ring)) hT hT'
    (fun j hj ↦ primaryTorsion_dualHomology_coordinates h₁ u (by lia))
    (fun j hj ↦ primaryTorsion_dualHomology_coordinates h₂ u (by lia))

end FurtherNotions.WebsterWilliamson
