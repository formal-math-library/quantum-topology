import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Core

/-!
# The dual of a complex near a general point of its support

Let `U` and `V` be open parts of a quotient stack, such that the points of `V` outside `U` are the
zeros of smooth coordinates. Let a complex have no stalks on `U`, and stalks in one degree only on
`V`. Near a general point of `V` outside `U`, the stalks of the dual complex are dual to those of
the complex.

## Main results

* `RefinedNotions.exists_isOpen_isDualAt`: the stalks of a sheaf.
* `RefinedNotions.exists_isOpen_hasEigenvaluesIn`: the eigenvalues of Frobenius.
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite WebsterWilliamson QuotientStack Weil
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {U V : OpenPart S} {r : ℕ} {c : Fin r → SemiInvariant S}
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ V.1 A →
    (x ∈ U.1 A ↔ Ideal.span (Set.range fun i ↦ (c i).value x) = ⊤))

section Purity

variable [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O]
  (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))
  {q : Oˣ} (hq : (q : O) = Nat.card k)

include hU hc hq

/-- **Purity**: the sections of the constant sheaf with support in the complement of `U` are a
constant sheaf on `V`. -/
theorem nonempty_extension_closedPart_constant_iso (d : ℤ) :
    Nonempty ((Charts.extension F O V false).obj ((Charts.closedPart F O U true).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d⟧)) ≅
      (Charts.extension F O V false).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ (q ^ r)) (Set.range c)))⟦d - 2 * r⟧)) := by
  obtain ⟨E, -, ⟨e⟩⟩ := exists_extension_false_iso F V O
  have hl : {b | b ∈ (List.ofFn c).reverse} = Set.range c := by
    ext b
    simp
  obtain ⟨e₁⟩ := nonempty_openRestriction_closedPart_iso (F := F) (U := U) (V := V)
    (l := (List.ofFn c).reverse) (fun p hp ↦ by
      rw [hl, hU _ _ hp, Chart.locusIdeal, ← Set.range_comp]
      rfl) (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d⟧)
  obtain ⟨e₂⟩ := nonempty_openRestriction_foldr_iso (F := F) (ℓ := ℓ) hq (V := V) (Z := ∅) (c := c)
    (fun p hp i ↦ (Set.empty_union (c '' Set.Iio i)).symm ▸ hc p hp i) 1 d
  rw [mul_one, Set.empty_union, map_one] at e₂
  exact ⟨e.app _ ≪≫ E.mapIso (e₁ ≪≫ e₂) ≪≫ (e.app _).symm⟩

/-- For the sheaves `G` that vanish on `U`, the sheaf `Ext` of `G` by the constant sheaf in twice
the codimension is on `V` the sheaf of the maps from `G` to a constant sheaf. -/
theorem nonempty_sheafMaps_constant_iso {D : Type*} [Category* D] (H : D ⥤ Charts.WeilSheaf S F O)
    (hH : ∀ X, IsZero ((Charts.restriction F O U).obj (H.obj X))) :
    Nonempty (H.op ⋙ (Plus.singleFunctor (Charts.WeilSheaf S F O) 0).op ⋙
        (sheafMaps _ O).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
          (adicQuotients ℓ O) 1 ∅))⟦(2 * r : ℤ)⟧) ⋙ Charts.restriction F O V ≅
      H.op ⋙ (mapsSheaf _ O (extendedRestriction _ O)).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ (q ^ r)) (Set.range c)) ⋙ Charts.restriction F O V) := by
  obtain ⟨e⟩ := nonempty_extension_closedPart_constant_iso (ℓ := ℓ) hU hc hq (2 * r)
  exact nonempty_single_sheafMaps_restriction_iso (e ≪≫ (Charts.extension F O V false).mapIso
    ((shiftFunctorZero' _ _ (sub_self _)).app _)) H hH

end Purity

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T} (hx : IsAtlas x)
  (hVU : ¬ V.1 ≤ U.1)
  (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)))

include hU hx hVU hc

/-- Let `W` be a uniform Weil sheaf without stalks on `U`. Let the points of `V` outside `U` be the
zeros of smooth coordinates. Near one of these points, the stalks of the dual of `W` are dual to
those of `W`. -/
theorem exists_isOpen_isDualAt {W : WeilSystem S F (IntegerRing E)} (hW : uniformSystem _ F _ W)
    (hW' : ∀ P : GeometricPoint S F, IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj W))
    (h₀ : ∀ P : GeometricPoint S F, P.point ∈ U.1 F → ∀ m,
      IsZero ((memberStalk P.toPoint m).obj W)) :
    ∃ (O : Set (PrimeSpectrum (hx.1.scheme F).ring)) (x₀ : T →ₐ[k] F), IsOpen O ∧
      (atlasPoint F hx.1 x₀).prime ∈ O ∧ (atlasPoint F hx.1 x₀).point ∈ V.1 F ∧
      (atlasPoint F hx.1 x₀).point ∉ U.1 F ∧
      ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ hx.1.scheme F),
        Weil.spectrumMap f P.prime ∈ O → P.point ∈ V.1 F → P.point ∉ U.1 F →
        ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (e : ℤ),
          IsDualAt (K := AlgebraicClosure ℚ_[ℓ]) ((Nat.card k ^ s : ℕ) ^ r)
            (largeDual E φ (2 * r - e)) (largeCohomology φ e)
              ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj
                (((Plus.singleFunctor _ 0).obj W)⟦-e⟧)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hZ (y) (hy : y ∈ V.1 F) : y ∉ U.1 F ↔ ∀ b ∈ Set.range c, b.value y = 0 := by
    have h₁ {I : Ideal F} : I ≠ ⊤ ↔ I = ⊥ :=
      ⟨(Ideal.eq_bot_or_top I).resolve_right, fun h ↦ h.trans_ne bot_ne_top⟩
    rw [hU F y hy, ← ne_eq, h₁, Ideal.span_eq_bot, Set.forall_mem_range, Set.forall_mem_range]
  obtain ⟨O, x₀, hO, h₁, h₂, h₃, h₄⟩ := hx.exists_isConstantOver (F := F) hW hVU hZ
  refine ⟨O, x₀, hO, h₁, h₂, h₃, fun P f hf hV hPU s φ e ↦ ?_⟩
  let G := (toSystem S F (IntegerRing E)).objPreimage W
  let i : (toSystem S F (IntegerRing E)).obj G ≅ W := (toSystem S F _).objObjPreimageIso W
  have hG : IsZero ((Charts.restriction F _ U).obj G) := isZero_restriction_of_memberStalk hx hW h₀ i
  have hG' : IsNearlyAdic (ℓ : IntegerRing E) (levelSystem G ⋙ P.toPoint.sheafFiber) :=
    ObjectProperty.prop_of_iso (IsNearlyAdic _) ((stalkSystem P.toPoint).mapIso i.symm) (hW' P)
  have hP : P.prime ∈ (P.scheme.toChart 0).locus (Set.range c) ∩ Weil.spectrumMap f ⁻¹' O :=
    ⟨fun c hc ↦ (congrArg (· = 0) (c.map_value ..)).mpr ((hZ _ hV).1 hPU c hc), hf⟩
  have hG'' (m : ℕ) : IsConstantOver ((P.scheme.toChart 0).locus (Set.range c) ∩
      Weil.spectrumMap f ⁻¹' O) (levelSheaf G m) :=
    ObjectProperty.prop_of_iso (IsConstantOver _) ((member (op m)).mapIso i.symm)
      (((h₄ (op m)).preimage f).mono fun T hT ↦ ⟨(spectrumMap_mem_locus f).2 hT.1, hT.2⟩)
  let q : (IntegerRing E)ˣ := Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
    (isUnit_natCard k ℓ).unit
  have hq : (q : IntegerRing E) = Nat.card k := by simp [q]
  let A : ObjectProperty (Charts.WeilSheaf S F (IntegerRing E)) := fun G ↦
    IsZero ((Charts.restriction F _ U).obj G)
  obtain ⟨ε⟩ := nonempty_systemStalk_locallyConstantSheaf_iso (Z := Set.range c) (scalarAut
    (adicQuotients ℓ (IntegerRing E)) (q ^ r)) hP.1 φ
  rw [← map_pow (scalarAut (adicQuotients ℓ (IntegerRing E))) (q ^ r) s] at ε
  have h := isDualAt_largeDual_of_mapsSheaf (A := A) (nonempty_sheafMaps_constant_iso
    (ℓ := ℓ) hU hc hq A.ι fun X ↦ X.property) hG hV hG' (Chart.isClosed_locus (Set.range c) _)
      (hO.preimage (Weil.spectrumMap f).continuous) hP hG''
        (vanishesOutside_locallyConstantSheaf _ _ (Set.range c) _) φ ε e
  have hu : algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
      (((q ^ r) ^ s : (IntegerRing E)ˣ) : IntegerRing E) = (Nat.card k ^ s : ℕ) ^ r := by
    simp [hq, pow_right_comm]
  rw [hu] at h
  exact h.of_retract
    (.ofIso ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).mapIso
      ((shiftFunctor _ (-e)).mapIso ((Plus.singleFunctor _ 0).mapIso i.symm))))

/-- Let `C` have no stalks on `U`, and stalks in degree `e` only on `V`. Let the points of `V`
outside `U` be the zeros of smooth coordinates. Near one of these points, every eigenvalue on the
stalks of `C` gives an eigenvalue on the stalks of the dual complex. -/
theorem exists_isOpen_hasEigenvaluesIn [S.IsAlgebraic] {C : RationalComplex S F E} {e : ℤ}
    (hC : ∀ P : GeometricPoint S F, P.point ∈ U.1 F → IsZeroAt P ((toLarge _ F E).obj C))
    (hC' : ∀ P : GeometricPoint S F, P.point ∈ V.1 F →
      ∀ (s : ℕ) (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → ∀ j ≠ e,
        ∀ v : (largeCohomology φ j).obj ((toLarge _ F E).obj C),
          ((largeCohomology φ j).obj ((toLarge _ F E).obj C)).ρ (1, .ofAdd 1) v = v → v = 0) :
    ∃ (O : Set (PrimeSpectrum (hx.1.scheme F).ring)) (x₀ : T →ₐ[k] F), IsOpen O ∧
      (atlasPoint F hx.1 x₀).prime ∈ O ∧ (atlasPoint F hx.1 x₀).point ∈ V.1 F ∧
      (atlasPoint F hx.1 x₀).point ∉ U.1 F ∧
      ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ hx.1.scheme F),
        Weil.spectrumMap f P.prime ∈ O → P.point ∈ V.1 F → P.point ∉ U.1 F →
        ∀ {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint), s ≠ 0 → ∀ {B},
          HasEigenvaluesIn B ((largeDual E φ (2 * r - e)).obj ((toLarge _ F E).obj C)).unop →
          HasEigenvaluesIn {α | ∃ β ∈ B, β * α = (Nat.card k ^ s : ℕ) ^ r}
            ((largeCohomology φ e).obj ((toLarge _ F E).obj C)) := by
  obtain ⟨W, hW, hW', h₀, ⟨t⟩⟩ := exists_retract_largeOpen hx (fun P _ ↦ hC P) hC'
  obtain ⟨O, x₀, hO, h₁, h₂, h₃, h⟩ := exists_isOpen_isDualAt hU hx hVU hc hW hW' h₀
  refine ⟨O, x₀, hO, h₁, h₂, h₃, fun P f hf hV hPU s φ _ B hB ↦ ?_⟩
  obtain ⟨i⟩ := nonempty_largeOpen_largeDual_iso φ hV E (2 * r - e)
  exact (((h P f hf hV hPU φ e).of_retract t).comp.of_iso i.symm
    (largeOpenStalkIso E φ hV e).symm).hasEigenvaluesIn
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ Nat.card_pos.ne'))) hB

end RefinedNotions
