import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LargeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedPurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedUnions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CoordinateCovers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.QuotientWeights

/-!
# The dual of the constant sheaf on a smooth closed subscheme

Let `J` be an ideal of a smooth algebra `B`, such that `B ⧸ J` is smooth. The constant `ℓ`-adic
sheaf of rank one and weight `v` on the spectrum of `B ⧸ J` is a sheaf on the spectrum of `B`. By
purity the cohomology of its dual in degree `j` has the weight `j - v`, and it is torsion if `j` is
odd.

## Main results

* `WebsterWilliamson.isKilledBy_dualStalk_functionsIn`: the eigenvalues of Frobenius on the stalks.
* `WebsterWilliamson.hasStalkWeights_dualHomology_functionsIn`: the weights.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {V : OpenPart S}

/-- On an open substack, the sheaves of the maps to a complex only depend on its restriction. -/
theorem nonempty_sheafMaps_target_iso {R : Type} [CommRing R] {L B : Plus (WeilSheaf S F R)}
    (e : (extension F R V false).obj L ≅ (extension F R V false).obj B) :
    Nonempty ((sheafMaps _ R).obj L ⋙ restriction F R V ≅
      (sheafMaps _ R).obj B ⋙ restriction F R V) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R V false
  have h := isLocalisation_extension (extensionByZeroAdjunction F R V) (restrictionAdjunction F R V)
  let s (M) : (extension F R V false).obj M ⟶ M :=
    (derivedMap (extensionByZeroAdjunction F R V).counit ≫ (rightDerivedIdIso _).hom).app M
  let i (M : Plus (WeilSheaf S F R)) : (sheafMaps _ R).obj ((extension F R V false).obj M) ⋙
      restriction F R V ≅ (sheafMaps _ R).obj M ⋙ restriction F R V :=
    have (K : (Plus (WeilSheaf S F R))ᵒᵖ) : IsIso ((Functor.whiskerRight
        ((sheafMaps _ R).map (s M)) (restriction F R V)).app K) :=
      isIso_of_bijective_app fun X ↦ bijective_sheafMaps_target_open X.property (s M)
        (IsLocalisation.isIso_map_left (A := extension F R V false) h M) K.unop
    have := NatIso.isIso_of_isIso_app (Functor.whiskerRight ((sheafMaps _ R).map (s M))
      (restriction F R V))
    asIso (Functor.whiskerRight ((sheafMaps _ R).map (s M)) (restriction F R V))
  exact ⟨(i L).symm ≪≫ Functor.isoWhiskerRight ((sheafMaps _ R).mapIso e) _ ≪≫ i B⟩

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
  {q : Oˣ} (hq : (q : O) = Nat.card k) {U : OpenPart S} {r : ℕ} {c : Fin r → SemiInvariant S}
  {l : List (SemiInvariant S)}
  (hl : ∀ p : Chart S F, p.point ∈ U.1 p.ring ↔ p.locusIdeal {b | b ∈ l} = ⊤)
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A →
    (x ∈ U.1 A ↔ Ideal.span (Set.range fun i ↦ (c i).value x) = ⊤))
  (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point))) (u : Oˣ) (j : ℤ)

include hq hl hU hc

/-- The dual of the constant sheaf with values in the coefficients on a closed substack, on an open
substack with smooth coordinates. -/
theorem nonempty_restriction_dual_iso :
    Nonempty ((restriction F O V).obj (((sheafMaps (etaleTopology S F) O).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj
        (op ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (constantValues O)
          (scalarAut _ u) {b | b ∈ l})))) ≅
      (restriction F O V).obj ((Plus.homologyFunctor _ 0).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (u⁻¹ * q ^ r)) (Set.range c)))⟦j - 2 * r⟧))) := by
  let L := ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf (S := S) F (adicQuotients ℓ O) 1
    ∅))⟦j⟧
  obtain ⟨e₁⟩ := nonempty_sheafMaps_locallyConstantSheaf_iso (constantValues O) (scalarAut _ u) l L
  obtain ⟨e₂⟩ := nonempty_closedPart_iso_foldr (l := l.reverse) (by simpa using hl) L
  obtain ⟨e₃⟩ := RefinedNotions.nonempty_extension_closedPart_constant_iso (F := F) (ℓ := ℓ) hU hc hq j
  rw [List.foldr_reverse] at e₂
  obtain ⟨e₄⟩ := nonempty_sheafMaps_target_iso ((extension F O V false).mapIso e₂.symm ≪≫ e₃)
  obtain ⟨e₅⟩ := nonempty_sheafMaps_constantValues_iso (S := S) (F := F) u
  obtain ⟨e₆⟩ := nonempty_homology_single_map_iso (unitTwist _ F u⁻¹) (locallyConstantTwistIso F
    (adicQuotients ℓ O) (q ^ r) u⁻¹ (Set.range c)) (j - 2 * r) 0
  exact ⟨(restriction F O V).mapIso e₁ ≪≫ e₄.app _ ≪≫ (restriction F O V).mapIso (e₅.app _ ≪≫ e₆)⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {V : OpenPart S} {P : GeometricPoint S F} {n : ℕ} (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)

/-- Sheaves that are isomorphic on an open substack have the same stalks at its points. -/
theorem nonempty_systemStalk_iso {R : Type} [CommRing R] (hP : P.point ∈ V.1 F)
    {A B : Charts.WeilSheaf S F R}
    (h : Nonempty ((restriction F R V).obj A ≅ (restriction F R V).obj B)) :
    Nonempty ((systemStalk φ).obj ((toSystem S F R).obj A) ≅
      (systemStalk φ).obj ((toSystem S F R).obj B)) :=
  (nonempty_comp_systemStalk_iso φ hP (A := Functor.fromPUnit.{0} A) (B := Functor.fromPUnit B)
    (h.map fun e ↦ Discrete.natIso fun _ ↦ e)).map (·.app ⟨⟨⟩⟩)

omit [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] in
/-- The stalks of the dual of a complex that vanishes on an open substack. -/
theorem isZero_dualStalk (hP : P.point ∈ V.1 F) {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : IsZero ((Weil.restriction F V _).mapDerivedPlus.obj K)) (j : ℤ) :
    IsZero ((dualStalk φ j).obj (op K)) := by
  have hg : IsIso ((extendedPart F (IntegerRing E) V).rightDerivedFunctorPlus.map (0 : K ⟶ K)) :=
    (FurtherNotions.WebsterWilliamson.isZero_extendedPart hK).isIso
      (FurtherNotions.WebsterWilliamson.isZero_extendedPart hK) _
  have := isIso_systemStalk_map_of_restriction φ hP
    (isIso_restriction_dualHomology_map hg (ℓ := ℓ) (j := j))
  have h : IsIso ((dualStalk φ j).map (0 : K ⟶ K).op) := inferInstanceAs (IsIso
    ((productRep _ ⋙ extendRep _ _ _).map ((systemStalk φ).map
      ((Weil.dualHomology S F (IntegerRing E) ℓ j).map (0 : K ⟶ K).op))))
  rw [op_zero, Functor.map_zero] at h
  exact ((isIsoZero_iff_source_target_isZero _ _).1 h).1

section

variable {U : OpenPart S} {r : ℕ} {c : Fin r → SemiInvariant S} {l : List (SemiInvariant S)}
  (hl : ∀ p : Chart S F, p.point ∈ U.1 p.ring ↔ p.locusIdeal {b | b ∈ l} = ⊤)
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A →
    (x ∈ U.1 A ↔ Ideal.span (Set.range fun i ↦ (c i).value x) = ⊤))
  (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))
  (hP : P.point ∈ V.1 F)

include hl hU hc hP

/-- Frobenius on the stalks of the dual of the constant sheaf on a closed substack, at a point with
smooth coordinates. -/
theorem isKilledBy_dualStalk_coordinates [S.IsAlgebraic] {u : (IntegerRing E)ˣ} {v : ℤ}
    (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (j : ℤ) :
    IsKilledBy {α | Even j ∧ (n ≠ 0 → IsWeilNumber (Nat.card k ^ n) (j - v) α)}
      ((dualStalk φ j).obj (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          {b | b ∈ l}))))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let q : (IntegerRing E)ˣ := Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
    (isUnit_natCard k ℓ).unit
  have hq : (q : IntegerRing E) = Nat.card k := by simp [q]
  let T := toSystem S F (IntegerRing E)
  let L := locallyConstantSheaf (S := S) F (adicQuotients ℓ (IntegerRing E))
    (scalarAut _ (u⁻¹ * q ^ r)) (Set.range c)
  obtain ⟨b⟩ := Weil.nonempty_toSystem_dualHomology_iso (S := S) (F := F)
    (R := IntegerRing E) (ℓ := ℓ) (j := j)
  obtain ⟨e⟩ := nonempty_restriction_dual_iso (ℓ := ℓ) hq hl hU hc u j
  obtain ⟨i⟩ := nonempty_systemStalk_iso φ hP ⟨e⟩
  refine IsKilledBy.of_embedsUpTo φ (NeZero.ne ℓ)
    (((embedsUpTo_dual_constantValues (F := F) (ℓ := ℓ) u {b | b ∈ l} j).map T).of_iso (b.app _)
      (.refl _)) ((IsKilledBy _).prop_of_iso ((productRep _ ⋙ extendRep _ _ _).mapIso
        ((systemStalk φ).mapIso ((T.mapDerivedPlusHomologyIso 0).app _) ≪≫ i.symm))
          (isKilledBy_productRep (a := (ℓ : IntegerRing E)) ?_ (isNearlyAdic_homology
            (latticeComplex_toSystem _ F E ⟨_, ?_⟩) 0 P) fun α hα ↦ ?_))
  · rw [map_natCast]
    exact Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  · exact ObjectProperty.le_shift _ _ _ (isConstructible_quotients ℓ _ _).constructibleComplex
  have h := hasStalkWeights_constant (F := F) (Set.finite_range c)
    (isWeilNumber_inv_mul_pow Nat.card_pos hq hu r) (j - 2 * r) 0
  obtain hj | hj := eq_or_ne j (2 * r)
  · refine ⟨hj ▸ even_two_mul _, fun hn ↦ ?_⟩
    obtain ⟨_, rfl, h⟩ := h.exists_isWeilNumber φ hn hα
    convert h using 1
    ring
  · exact absurd hα (not_withEigenvalue_frobeniusStalk φ fun m ↦
      (memberStalk P.toPoint m).map_isZero
        (isZero_homology ⟨mapDerivedPlusSingleShiftIso T L _⟩ (by lia)))

end

variable {B : Type} [CommRing B] [Algebra k B]

/-- An affine scheme of finite type is a variety. -/
instance QuotientStack.isAlgebraic_affineStack {k : Type} [Field k] {B : Type} [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] : (affineStack k B).IsAlgebraic :=
  .of_corepresentableBy (H := .of k k) (A := .of k B)
    (corepresentableByOfExistsUnique (1 : (affineStack k B).Group k) fun A _ ↦
      ⟨CommAlgCat.ofHom (Algebra.ofId k A), rfl,
        fun _ _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩)
    (corepresentableByOfExistsUnique (AlgHom.id k B) fun _ f ↦
      ⟨CommAlgCat.ofHom f, rfl, fun _ h ↦ CommAlgCat.hom_ext h⟩)

open FurtherNotions.WebsterWilliamson RefinedNotions

/-- Frobenius on the stalks of the dual of the constant sheaf on a smooth closed subscheme of a
smooth affine scheme. -/
theorem isKilledBy_dualStalk_functionsIn [Algebra.Smooth k B] {J : Ideal B}
    [Algebra.FormallySmooth k (B ⧸ J)] {P : GeometricPoint (affineStack k B) F} {n : ℕ}
    (φ : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {u : (IntegerRing E)ˣ} {v : ℤ}
    (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (j : ℤ) :
    IsKilledBy {α | Even j ∧ (n ≠ 0 → IsWeilNumber (Nat.card k ^ n) (j - v) α)}
      ((dualStalk φ j).obj (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          (functionsIn J)))))) := by
  classical
  choose s hs using exists_semiInvariant (k := k) (S := affineStack k B) (y := AlgHom.id k B)
    fun A _ _ ↦ bijective_mapPoint_id A
  replace hs (b : B) (A : Type) [CommRing A] [Algebra k A] (f : B →ₐ[k] A) :
    (s b).value (S := affineStack k B) f = f b := hs b A f
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian J
  let l := T.toList.map s
  have hl (p : Chart (affineStack k B) F) :
      p.locusIdeal {b | b ∈ l} = (idealEquations J).ideal p.point := by
    let f : B →ₐ[k] p.ring := p.point
    have h : (fun c : SemiInvariant (affineStack k B) ↦ c.value p.point) '' {b | b ∈ l} =
        f '' (T : Set B) := by
      ext a
      simp [l, hs _ _ f, f]
    rw [Chart.locusIdeal, h, ← hT]
    exact (Ideal.map_span f _).symm
  have hJ (p : Chart (affineStack k B) F) : p.locus (functionsIn J) = p.locus {b | b ∈ l} := by
    refine Set.ext fun P ↦ ⟨fun h c hc ↦ h c ?_, fun h c hc ↦ ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact (congrArg (· ∈ J) (hs b B (AlgHom.id k B))).mpr
        (hT ▸ Ideal.subset_span (Finset.mem_toList.1 hb))
    · let f : B →ₐ[k] p.ring := p.point
      have h₁ : J.map f ≤ P.asIdeal := (hl p).ge.trans (Ideal.span_le.2 (Set.forall_mem_image.2 h))
      exact h₁ ((congrArg (· ∈ J.map f) (c.map_value f (AlgHom.id k B :))).mp
        (Ideal.mem_map_of_mem f hc))
  have hl' (p : Chart (affineStack k B) F) :
      p.point ∈ (idealEquations J).openPart.1 p.ring ↔ p.locusIdeal {b | b ∈ l} = ⊤ := by
    rw [hl]
    rfl
  refine (IsKilledBy _).prop_of_iso ((dualStalk φ j).mapIso ((toSystem _ F _).mapDerivedPlus.mapIso
    ((Plus.singleFunctor _ 0).mapIso (locusIso (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
      hJ))).op) ?_
  obtain ⟨L, hL, hL'⟩ := exists_smoothCoordinates_cover (k := k) (I := J) F
  obtain hP | ⟨V, hV, hP⟩ := hL P
  · let Λ := locallyConstantSheaf (S := affineStack k B) F (adicQuotients ℓ (IntegerRing E))
      (scalarAut _ u) {b | b ∈ l}
    have h := (isZero_restriction_iff hl' Λ).2 fun c hc ↦ isZero_restriction _ _ c hc
    let T := toSystem (affineStack k B) F (IntegerRing E)
    let U := (idealEquations (k := k) J).openPart
    let R := Weil.restriction F U (IntegerRing E)
    have h' : IsZero (R.obj (T.obj Λ)) := ((openSheaves F _ U ⋙ toSystem _ F _).map_isZero h).of_iso
      ((restrictionIso F _ U).symm.app Λ)
    exact .of_isZero (isZero_dualStalk φ hP (((Plus.singleFunctor _ 0).map_isZero h').of_iso
      (R.mapDerivedPlus.mapIso ((singlePlusIso T).app Λ) ≪≫ (singlePlusIso R).app (T.obj Λ))) j)
  · obtain ⟨r, c, h, hc⟩ := hL' V hV
    exact isKilledBy_dualStalk_coordinates φ hl' (fun A _ _ x hx ↦ by rw [← h A x hx]; rfl) hc hP
      hu j

/-- The weights of the dual of the constant sheaf on a smooth closed subscheme of a smooth affine
scheme. -/
theorem hasStalkWeights_dualHomology_functionsIn [Algebra.Smooth k B] (J : Ideal B)
    [Algebra.FormallySmooth k (B ⧸ J)] {u : (IntegerRing E)ˣ} {v : ℤ}
    (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (j : ℤ) :
    HasStalkWeights ((Weil.dualHomology (affineStack k B) F (IntegerRing E) ℓ j).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          (functionsIn J)))))) {j - v} := by
  refine hasStalkWeights_of_isKilledBy (fun P n φ hn ↦ ?_) (𝟙 _)
  obtain ⟨p, hp, h, h'⟩ := isKilledBy_dualStalk_functionsIn (J := J) φ hu j
  exact ⟨p, hp, fun α hα ↦ ⟨_, rfl, (h α hα).2 hn⟩, h'⟩

end WebsterWilliamson
