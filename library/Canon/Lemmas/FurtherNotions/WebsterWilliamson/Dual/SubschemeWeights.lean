import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AffineCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartDuals
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Retractions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Retraction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistSystem

/-!
# Weights on smooth closed subschemes

Let a smooth affine scheme contain a smooth closed subscheme. A Weil sheaf on the subscheme is mixed
with the weights of its direct image. Bounds for the weights of the dual of a direct image are
bounds for the weights of the dual of the complex on the subscheme.

## Main results

* `RefinedNotions.hasPointwiseWeights_of_identityPoint`: the weights of a Weil sheaf.
* `RefinedNotions.hasPointwiseWeights_dualHomology_of_chartImage`: the weights of the dual.
-/

open CategoryTheory DerivedCategory Opposite StatementNotions.EtaleCohomology
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson WebsterWilliamson QuotientStack

noncomputable section

namespace RefinedNotions

section Twist

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {q : Oˣ}
  (hq : (q : O) = Nat.card k) {V : WeilSystem S F O}

include hq

/-- The weight of a pointwise pure sheaf with an inverse Tate twist. -/
theorem isPointwisePure_unitTwist_inv {v : ℤ} (h : IsPointwisePure V v) (c : ℕ) :
    IsPointwisePure ((Weil.unitTwist S F (q ^ c)⁻¹).obj V) (v - 2 * c) := by
  intro P n f hn α hα
  let K := AlgebraicClosure (FractionRing O)
  have hα' := h P n f hn _ (hasEigenvalue_of_units_smul ((q ^ c)⁻¹ ^ n)
    (pointFrobenius_unitTwist (q ^ c)⁻¹ V f) hα)
  have hc : (algebraMap O K ((q ^ c)⁻¹ ^ n : Oˣ))⁻¹ = ((Nat.card k ^ n : ℕ) : K) ^ c := by
    rw [Units.val_pow_eq_pow_val, map_pow, map_units_inv, inv_pow, inv_inv,
      Units.val_pow_eq_pow_val, hq, map_pow, map_natCast, pow_right_comm, Nat.cast_pow]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((Nat.card k ^ n : ℕ) : K) two_pos
  have h₁ := isWeilNumber_zpow_mul (pow_pos Nat.card_pos n) hr hα' (-(2 * c : ℕ))
  have hr' : r ≠ 0 := ne_zero_pow two_ne_zero
    (hr.trans_ne (Nat.cast_ne_zero.2 (pow_pos Nat.card_pos n).ne'))
  rw [hc, ← hr, ← pow_mul, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ hr')] at h₁
  exact_mod_cast h₁

/-- The weights of a sheaf with a mixed Tate twist. -/
theorem hasPointwiseWeights_of_unitTwist {A B : Set ℤ} {c : ℕ}
    (h : HasPointwiseWeights ((Weil.unitTwist S F (q ^ c)).obj V) A) (hA : ∀ u ∈ A, u - 2 * c ∈ B) :
    HasPointwiseWeights V B := by
  have h' : HasPointwiseWeights
      ((Weil.unitTwist S F (q ^ c)⁻¹).obj ((Weil.unitTwist S F (q ^ c)).obj V)) B :=
    HasFiniteFiltration.map_functor (Q := hasPureWeight S F O B) (Q' := hasPureWeight S F O A)
      (G := Weil.unitTwist S F (q ^ c)⁻¹) (fun _ ⟨u, hu, h⟩ ↦
        ⟨u - 2 * c, hA u hu, isPointwisePure_unitTwist_inv hq h c⟩) h
  exact h'.of_iso ((Weil.unitTwistEquivalence S F (q ^ c)).unitIso.app V)

end Twist

section Sheaves

open Weil

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {O : Type} [CommRing O] [IsDomain O] [CharZero O] {X : Set ℤ}

/-- The direct image from a closed subscheme of an étale neighbourhood has the weights of the direct
image from the closed subscheme. -/
theorem hasPointwiseWeights_embeddedPoint {B C A : Type} [CommRing B] [CommRing C] [CommRing A]
    [Algebra k B] [Algebra k C] [Algebra k A] {I : Ideal B} {u : B →ₐ[k] C}
    (hu : u.toRingHom.FormallySmooth) {v : B ⧸ I →ₐ[k] A} (hv : v.toRingHom.FormallySmooth)
    {a : A ≃ₐ[k] C ⧸ I.map u} (h : ∀ b, a (v (Ideal.Quotient.mk I b)) = Ideal.Quotient.mk _ (u b))
    {V : WeilSystem (affineStack k (B ⧸ I)) F O}
    (hV : HasPointwiseWeights ((Weil.inverseImage F (isSmooth_affineMap hu) O).obj
      ((Weil.chartImage F (isSmooth_identityPoint (k := k) (A := B ⧸ I)) O).obj V)) X) :
    HasPointwiseWeights ((Weil.chartImage F (isSmooth_embeddedPoint (a := a)) O).obj
      ((Weil.inverseImage F (isSmooth_affineMap hv) O).obj V)) X := by
  have hg : (1 : (affineStack k (B ⧸ I)).Group (C ⧸ I.map u)) •
      (affineMap v).onPoints (embeddedPoint a) = mapPoint (Ideal.quotientMapₐ (I.map u) u
        (Ideal.map_le_iff_le_comap.1 le_rfl)) (identityPoint k (B ⧸ I)) :=
    Ideal.Quotient.algHom_ext _ (AlgHom.ext h)
  exact hV.of_iso ((chartImageBaseChange F hu rfl (isSmooth_affineMap hv) isSmooth_identityPoint
    isSmooth_embeddedPoint hg O).symm.app V)

/-- A Weil sheaf on a smooth closed subscheme has the weights of its direct image. -/
theorem hasPointwiseWeights_of_identityPoint (hX : X.Nonempty) {B : Type} [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] {I : Ideal B} [Algebra.Smooth k (B ⧸ I)]
    {V : WeilSystem (affineStack k (B ⧸ I)) F O} (h : HasPointwiseWeights
      ((Weil.chartImage F (isSmooth_identityPoint (k := k) (A := B ⧸ I)) O).obj V) X) :
    HasPointwiseWeights V X := by
  have key (P : PrimeSpectrum (B ⧸ I)) : ∃ b ∉ P.asIdeal, HasPointwiseWeights ((Weil.inverseImage F
      (isSmooth_affineMap (formallySmooth_algHom (k := k) b)) O).obj V) X := by
    obtain ⟨f, hf, T, _, _, u, r, a, hu, hr, ha, hau⟩ := exists_away_retraction (k := k)
      (P := P.asIdeal.comap (Ideal.Quotient.mk I)) (I := I) (fun c hc ↦ by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hc]
        exact zero_mem _)
    have hu' : u.toRingHom.FormallySmooth :=
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hu).2.formallySmooth
    have : Algebra.FiniteType k T := by
      let : Algebra B T := u.toRingHom.toAlgebra
      have : IsScalarTower k B T := .of_algebraMap_eq fun c ↦ (u.commutes c).symm
      have : Algebra.Etale B T := hu
      exact .trans (S := B) inferInstance inferInstance
    exact ⟨Ideal.Quotient.mk I f, hf, hasPointwiseWeights_of_chartImage ha hr
      (hasPointwiseWeights_embeddedPoint hu' (formallySmooth_algHom _) hau
        (hasPointwiseWeights_inverseImage (isSmooth_affineMap hu') h))⟩
  choose b hb hb' using key
  have hs : Ideal.span (Set.range b) = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hP'⟩ := Ideal.exists_le_maximal _ h
    exact hb ⟨P, hP.isPrime⟩ (hP' (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s, hs', hs⟩ := (Ideal.span_eq_top_iff_finite _).1 hs
  refine hasPointwiseWeights_of_localizations hX hs fun c hc ↦ ?_
  obtain ⟨P, rfl⟩ := hs' hc
  exact hb' P

end Sheaves

section Purity

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {O : Type} [CommRing O] [IsDomain O] [CharZero O] {B : Type} [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] {I : Ideal B} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {v : ℤ}

/-- The direct image of the dual of a complex on a smooth closed subscheme has the weights of the
dual of the direct image, on the charts. -/
theorem hasPointwiseWeights_directImage_sheafMaps [Algebra.FormallySmooth k (B ⧸ I)]
    {K : Plus (WeilSheaf (idealEquations (k := k) I).closedStack F O)}
    (hK : ∀ n l, IsCartesian _ F O (levelSheaf ((Plus.homologyFunctor _ n).obj K) l))
    (h : ∀ j : ℤ, HasPointwiseWeights ((toSystem _ F O).obj (((sheafMaps _ O).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj
        (op (((idealEquations I).directImage F O).mapDerivedPlus.obj K))) :) (Set.Iic (-v + j)))
    (j : ℤ) : HasPointwiseWeights ((toSystem _ F O).obj (((idealEquations I).directImage F O).obj
      (((sheafMaps _ O).obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj (op K))) :)
          (Set.Iic (-v + j)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨L, hL, hL'⟩ := exists_smoothCoordinates_cover (k := k) (I := I) F
  let q : Oˣ := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit
  have hq : (q : O) = Nat.card k := by simp [q]
  refine hasPointwiseWeights_of_openCover ⟨-v + j, Set.mem_Iic.2 le_rfl⟩
    ((idealEquations I).openPart :: L) (fun V hV ↦ ?_) fun P hP ↦ ?_
  · obtain rfl | hV := List.mem_cons.1 hV
    · exact hasPointwiseWeights_of_isZero (isZero_systemRestriction
        ((idealEquations I).isZero_restriction_directImage F O _)) _
    · obtain ⟨r, c, hV, hc⟩ := hL' V hV
      obtain ⟨e⟩ := (idealEquations I).nonempty_sheafMaps_directImage_twist_iso (ℓ := ℓ)
        (FurtherNotions.WebsterWilliamson.nonempty_sheafMaps_directImage_iso _ hK) hV hc hq (j + 2 * r)
      rw [add_sub_cancel_right] at e
      refine hasPointwiseWeights_of_unitTwist hq (c := r) ((hasPointwiseWeights_systemRestriction
        e.symm (h (j + 2 * r))).of_iso ((Weil.restriction F V O).mapIso
          ((toSystemTwistIso (q ^ r)).app _).symm)) fun u hu ↦ ?_
      have hu' : u ≤ -v + (j + 2 * r) := hu
      exact Set.mem_Iic.2 (by omega)
  · obtain h | ⟨V, hV, h⟩ := hL P
    · exact (hP _ (List.mem_cons_self ..) h).elim
    · exact (hP _ (List.mem_cons_of_mem _ hV) h).elim

/-- **Purity**: the dual of a complex on a smooth closed subscheme has the weights of the dual of
the direct image. -/
theorem hasPointwiseWeights_dualHomology_of_chartImage [Algebra.Smooth k (B ⧸ I)]
    {K : Plus (WeilSystem (affineStack k (B ⧸ I)) F O)}
    (hK : cohomologyProperty (cartesianSystem _ F O) K)
    (h : ∀ j, HasPointwiseWeights ((Weil.dualHomology (affineStack k B) F O ℓ j).obj
      (op ((Weil.chartImage F isSmooth_identityPoint O).mapDerivedPlus.obj K)) :)
        (Set.Iic (-v + j))) (j : ℤ) :
    HasPointwiseWeights ((Weil.dualHomology (affineStack k (B ⧸ I)) F O ℓ j).obj (op K) :)
      (Set.Iic (-v + j)) := by
  let t := toSystem (idealEquations (k := k) I).closedStack F O
  have hφ : (closedSubscheme (k := k) I).IsSmooth := isSmooth_closedSubscheme I
  let K₁ := (Weil.inverseImage F hφ O).mapDerivedPlus.obj K
  let K₀ := t.inv.mapDerivedPlus.obj K₁
  have hK₁ := cohomologyProperty_cartesianSystem_inverseImage hφ hK
  let e : t.mapDerivedPlus.obj K₀ ≅ K₁ :=
    ((t.inv.mapDerivedPlusComp t).symm ≪≫
      NatIso.mapDerivedPlus t.asEquivalence.counitIso ≪≫ Functor.mapDerivedPlusId _).app K₁
  let e₁ := Functor.mapDerivedPlusSquare _ _ _ _ (directImageIso (k := k) I F O)
  let e₂ := e₁.app K₀
  let e₃ := NatIso.mapDerivedPlus (closedChartImageIso (k := k) I F O) ≪≫
    Functor.mapDerivedPlusComp _ _
  have h₁ := hasPointwiseWeights_directImage_sheafMaps
    (FurtherNotions.WebsterWilliamson.isCartesian_homologyFunctor hK₁)
      (fun j ↦ (hasPointwiseWeights_sheafMaps_iff
        (K := ((idealEquations I).directImage F O).mapDerivedPlus.obj K₀)
          (e₂ ≪≫ (Weil.chartImage F (isSmooth_idealPoint I) O).mapDerivedPlus.mapIso e ≪≫
            (e₃.app K).symm)).2 (h j)) j
  obtain ⟨e₄⟩ := Weil.nonempty_toSystem_dualHomology_iso
    (S := (idealEquations (k := k) I).closedStack) (F := F) (R := O) (ℓ := ℓ) (j := j)
  obtain ⟨e₅⟩ := nonempty_dualHomology_obj_iso (ℓ := ℓ) hφ hK j
  exact hasPointwiseWeights_of_identityPoint ⟨-v + j, Set.mem_Iic.2 le_rfl⟩ (h₁.of_iso
    ((closedChartImageIso I F O).app _ ≪≫ (Weil.chartImage F (isSmooth_idealPoint I) O).mapIso
      (e₅ ≪≫ (Weil.dualHomology _ F O ℓ j).mapIso e.op ≪≫ e₄.app (op K₀)) ≪≫
        (directImageIso (k := k) I F O).symm.app _))

end Purity

end RefinedNotions
