import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedPurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedSchemes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.InverseImageWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.MixedCovers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights

/-!
# Weights of duals and smooth closed subschemes

Let `K` be a complex on a smooth closed subscheme of a smooth affine scheme, such that its
cohomology sheaves are compatible with inverse images. Bounds for the weights of its dual are bounds
for the weights of the dual of its direct image.

## Main results

* `RefinedNotions.hasPointwiseWeights_dualHomology_chartImage`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson WebsterWilliamson QuotientStack

noncomputable section

namespace RefinedNotions

section Twist

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {q : Oˣ}
  (hq : (q : O) = Nat.card k) {V : WeilSystem S F O}

include hq

/-- The weight of a Tate twist of a pointwise pure sheaf. -/
theorem isPointwisePure_unitTwist_pow {v : ℤ} (h : IsPointwisePure V v) (c : ℕ) :
    IsPointwisePure ((Weil.unitTwist S F (q ^ c)).obj V) (v + 2 * c) := by
  intro P n f hn α hα
  let K := AlgebraicClosure (FractionRing O)
  have hα' := h P n f hn _ (hasEigenvalue_of_units_smul ((q ^ c) ^ n)
    (pointFrobenius_unitTwist (q ^ c) V f) hα)
  have hq' : 0 < Nat.card k := Nat.card_pos
  have h₁ := isWeilNumber_pow_mul (pow_pos hq' n) hα' c
  have hc : algebraMap O K ((q ^ c) ^ n : Oˣ) = ((Nat.card k ^ n : ℕ) : K) ^ c := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hq]
    simp [pow_right_comm]
  have hc₀ : algebraMap O K ((q ^ c) ^ n : Oˣ) ≠ 0 :=
    (((q ^ c) ^ n : Oˣ).isUnit.map (algebraMap O K)).ne_zero
  rwa [← hc, mul_inv_cancel_left₀ hc₀] at h₁

/-- The weights of a Tate twist of a mixed sheaf. -/
theorem hasPointwiseWeights_unitTwist_pow {A B : Set ℤ} (h : HasPointwiseWeights V A) {c : ℕ}
    (hA : ∀ u ∈ A, u + 2 * c ∈ B) :
    HasPointwiseWeights ((Weil.unitTwist S F (q ^ c)).obj V) B :=
  HasFiniteFiltration.map_functor (Q := hasPureWeight S F O B) (Q' := hasPureWeight S F O A)
    (G := Weil.unitTwist S F (q ^ c)) (fun _ ⟨u, hu, h⟩ ↦
      ⟨u + 2 * c, hA u hu, isPointwisePure_unitTwist_pow hq h c⟩) h

end Twist

section Purity

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]

/-- The sheaves of the maps from a complex that vanishes on an open substack vanish there. -/
theorem isZero_restriction_sheafMaps [Algebra.IsAlgebraic k F] {S : QuotientStack k} {R : Type}
    [CommRing R] {U : OpenPart S} {K : Plus (WeilSheaf S F R)}
    (hK : IsZero ((extension F R U true).obj K)) (L : Plus (WeilSheaf S F R)) :
    IsZero ((restriction F R U).obj (((sheafMaps (etaleTopology S F) R).obj L).obj (op K))) :=
  (isZero_restriction_iff_subsingleton _).2 fun X hX ↦ by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := Plus (WeilSheaf S F R))
    have h := bijective_sheafMaps_map_open hX L (0 : Z ⟶ K)
      (((extension F R U true).map_isZero hZ).isIso hK _)
    have h₀ : IsZero (((sheafMaps (etaleTopology S F) R).obj L).obj (op Z)) :=
      Functor.map_isZero _ hZ.op
    have : Subsingleton ((((sheafMaps (etaleTopology S F) R).obj L).obj (op Z)).obj.obj (op X)) :=
      ModuleCat.subsingleton_of_isZero (((sheafToPresheaf _ _).map_isZero h₀).obj _)
    exact h.1.subsingleton

theorem isZero_systemRestriction [Algebra.IsAlgebraic k F] {S : QuotientStack k} {R : Type}
    [CommRing R] {U : OpenPart S} {X : WeilSheaf S F R} (h : IsZero ((restriction F R U).obj X)) :
    IsZero ((Weil.restriction F U R).obj ((toSystem S F R).obj X)) :=
  ((openSheaves F R U ⋙ toSystem _ F R).map_isZero h).of_iso ((restrictionIso F R U).app X).symm

variable [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O]

/-- The weights of a sheaf that agrees with a mixed sheaf on an open substack. -/
theorem hasPointwiseWeights_systemRestriction {S : QuotientStack k} {U : OpenPart S}
    {X Y : WeilSheaf S F O} (e : (restriction F O U).obj X ≅ (restriction F O U).obj Y) {A : Set ℤ}
    (h : HasPointwiseWeights ((toSystem S F O).obj Y) A) :
    HasPointwiseWeights ((Weil.restriction F U O).obj ((toSystem S F O).obj X)) A :=
  (h.map (Weil.restriction F U O) (·.restriction U)).of_iso (((restrictionIso F O U).app X).symm ≪≫
    (openSheaves F O U ⋙ toSystem _ F O).mapIso e ≪≫ (restrictionIso F O U).app Y)

/-- The weights of the dual of a complex, on the charts. -/
theorem hasPointwiseWeights_sheafMaps_iff {S : QuotientStack k} {K : Plus (WeilSheaf S F O)}
    {K' : Plus (WeilSystem S F O)} (e : (toSystem S F O).mapDerivedPlus.obj K ≅ K') {ℓ : ℕ} {j : ℤ}
    {A : Set ℤ} : HasPointwiseWeights ((toSystem S F O).obj (((sheafMaps _ O).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj
        (op K)) :) A ↔ HasPointwiseWeights ((Weil.dualHomology S F O ℓ j).obj (op K')) A := by
  obtain ⟨e'⟩ := Weil.nonempty_toSystem_dualHomology_iso (S := S) (F := F) (R := O) (ℓ := ℓ)
    (j := j)
  let i := (Weil.dualHomology S F O ℓ j).mapIso e.op ≪≫ e'.app (op K)
  exact ⟨fun h ↦ h.of_iso i, fun h ↦ h.of_iso i.symm⟩

variable {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}

/-- The direct image of a sheaf on a closed subscheme has the weights of the sheaf. -/
theorem hasPointwiseWeights_directImage {W : WeilSheaf (idealEquations (k := k) I).closedStack F O}
    {A : Set ℤ} (h : HasPointwiseWeights ((toSystem _ F O).obj W) A) : HasPointwiseWeights
      ((toSystem (affineStack k B) F O).obj (((idealEquations I).directImage F O).obj W)) A :=
  (hasPointwiseWeights_chartImage (isSmooth_idealPoint I) h).of_iso
    ((directImageIso I F O).app W)

variable [Algebra.Smooth k B] [Algebra.FormallySmooth k (B ⧸ I)] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O] {v : ℤ}

/-- The dual of the direct image of a complex from a smooth closed subscheme has the weights of the
dual of the complex, on the charts. -/
theorem hasPointwiseWeights_sheafMaps_directImage
    {K : Plus (WeilSheaf (idealEquations (k := k) I).closedStack F O)}
    (hK : ∀ n l, IsCartesian _ F O (levelSheaf ((Plus.homologyFunctor _ n).obj K) l))
    (h : ∀ j : ℤ, HasPointwiseWeights ((toSystem _ F O).obj (((sheafMaps _ O).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj
        (op K)) :) (Set.Iic (-v + j))) (j : ℤ) :
    HasPointwiseWeights ((toSystem _ F O).obj (((sheafMaps _ O).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj
        (op (((idealEquations I).directImage F O).mapDerivedPlus.obj K))) :)
          (Set.Iic (-v + j)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨L, hL, hL'⟩ := exists_smoothCoordinates_cover (k := k) (I := I) F
  let q : Oˣ := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit
  have hq : (q : O) = Nat.card k := by simp [q]
  refine hasPointwiseWeights_of_openCover ⟨-v + j, Set.mem_Iic.2 le_rfl⟩
    ((idealEquations I).openPart :: L) (fun V hV ↦ ?_) fun P hP ↦ ?_
  · obtain rfl | hV := List.mem_cons.1 hV
    · exact hasPointwiseWeights_of_isZero (isZero_systemRestriction
        (isZero_restriction_sheafMaps ((idealEquations I).isZero_extension_directImage K) _)) _
    · obtain ⟨r, c, hV, hc⟩ := hL' V hV
      obtain ⟨e⟩ := (idealEquations I).nonempty_sheafMaps_directImage_twist_iso (ℓ := ℓ)
        (FurtherNotions.WebsterWilliamson.nonempty_sheafMaps_directImage_iso _ hK) hV hc hq j
      refine hasPointwiseWeights_systemRestriction e (hasPointwiseWeights_directImage
        ((hasPointwiseWeights_unitTwist_pow hq (h (j - 2 * r)) fun u hu ↦ ?_).of_iso
          ((toSystemTwistIso (q ^ r)).app _)))
      have hu' : u ≤ -v + (j - 2 * r) := hu
      exact Set.mem_Iic.2 (by omega)
  · obtain h | ⟨V, hV, h⟩ := hL P
    · exact (hP _ (List.mem_cons_self ..) h).elim
    · exact (hP _ (List.mem_cons_of_mem _ hV) h).elim

/-- The dual of the direct image of a complex from a smooth closed substack has the weights of the
dual of the complex. -/
theorem hasPointwiseWeights_dualHomology_idealPoint
    {K : Plus (WeilSystem (idealEquations (k := k) I).closedStack F O)}
    (hK : cohomologyProperty (cartesianSystem _ F O) K)
    (h : ∀ j, HasPointwiseWeights ((Weil.dualHomology _ F O ℓ j).obj (op K) :) (Set.Iic (-v + j)))
    (j : ℤ) : HasPointwiseWeights ((Weil.dualHomology (affineStack k B) F O ℓ j).obj
      (op ((Weil.chartImage F (isSmooth_idealPoint I) O).mapDerivedPlus.obj K)) :)
        (Set.Iic (-v + j)) := by
  let t := toSystem (idealEquations (k := k) I).closedStack F O
  let e : t.mapDerivedPlus.obj (t.inv.mapDerivedPlus.obj K) ≅ K :=
    ((t.inv.mapDerivedPlusComp t).symm ≪≫
      NatIso.mapDerivedPlus t.asEquivalence.counitIso ≪≫ Functor.mapDerivedPlusId _).app K
  have h' := hasPointwiseWeights_sheafMaps_directImage
    (FurtherNotions.WebsterWilliamson.isCartesian_homologyFunctor hK)
      (fun j ↦ (hasPointwiseWeights_sheafMaps_iff e).2 (h j)) j
  let e₁ := Functor.mapDerivedPlusSquare _ _ _ _ (directImageIso (k := k) I F O)
  let e₂ := e₁.app (t.inv.mapDerivedPlus.obj K)
  exact (hasPointwiseWeights_sheafMaps_iff
    (K := ((idealEquations I).directImage F O).mapDerivedPlus.obj (t.inv.mapDerivedPlus.obj K))
      (e₂ ≪≫ (Weil.chartImage F (isSmooth_idealPoint I) O).mapDerivedPlus.mapIso e)).1 h'

/-- **Purity**: the dual of the direct image of a complex from a smooth closed subscheme has the
weights of the dual of the complex. -/
theorem hasPointwiseWeights_dualHomology_chartImage
    {K : Plus (WeilSystem (affineStack k (B ⧸ I)) F O)}
    (hK : cohomologyProperty (cartesianSystem _ F O) K)
    (h : ∀ j, HasPointwiseWeights ((Weil.dualHomology (affineStack k (B ⧸ I)) F O ℓ j).obj (op K) :)
      (Set.Iic (-v + j))) (j : ℤ) :
    HasPointwiseWeights ((Weil.dualHomology (affineStack k B) F O ℓ j).obj
      (op ((Weil.chartImage F isSmooth_identityPoint O).mapDerivedPlus.obj K)) :)
        (Set.Iic (-v + j)) := by
  have h' := hasPointwiseWeights_dualHomology_idealPoint
    (cohomologyProperty_cartesianSystem_inverseImage (isSmooth_closedSubscheme I) hK)
      (fun j ↦ hasPointwiseWeights_dualHomology_inverseImage (isSmooth_closedSubscheme I) hK (h j))
        j
  let e := NatIso.mapDerivedPlus (closedChartImageIso (k := k) I F O) ≪≫
    Functor.mapDerivedPlusComp _ _
  exact h'.of_iso ((Weil.dualHomology (affineStack k B) F O ℓ j).mapIso (e.app K).symm.op)

end Purity

end RefinedNotions
