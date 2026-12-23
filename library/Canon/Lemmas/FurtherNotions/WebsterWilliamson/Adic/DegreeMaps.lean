import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ExtendedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HasDegree
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LargeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TorsionMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks

/-!
# Maps to sections with support, and the degrees of the complexes

On an open substack let the restriction of a complex `X` to a closed substack lie in degrees at most
`e`, and let the sections of a complex `Y` with support there lie in degrees at least `e`, both up
to torsion. Then a map from `X` to these sections is determined up to torsion by the map in the
cohomology of degree `e`.

## Main results

* `FurtherNotions.WebsterWilliamson.largeOpen_map_eq_zero_of_hasDegree`
* `FurtherNotions.WebsterWilliamson.largeOpen_map_eq_zero_of_lt`: there are no such maps, if the degrees
  of `X` are smaller.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

variable {U U' V : OpenPart S} {e e' : ℤ}

/-- On `V`, the cohomology of the sections with support outside `U` is torsion in the degrees where
that of the sections with support outside `U'` is. -/
theorem HasDegree.isTorsion_homology {R : Type} [CommRing R] {ℓ : ℕ} {M : Plus (WeilSystem S F R)}
    (hM : HasDegree ℓ U' V e' M) (hU : U.1 ≤ U'.1) (hV : V.1 ⊓ U'.1 ≤ U.1) (he : e < e') :
    IsTorsion ℓ ((Plus.homologyFunctor _ e).obj ((extendedPart F R V).rightDerivedFunctorPlus.obj
      ((supportPart F R U).rightDerivedFunctorPlus.obj M))) :=
  have ⟨i⟩ := nonempty_restriction_support_iso hU hV (F := F) M
  (((hM.isTorsion_support e he).of_iso
    (((Weil.restriction F V R).mapDerivedPlusHomologyIso e).symm.app _ ≪≫
      (Plus.homologyFunctor _ e).mapIso i ≪≫
        ((Weil.restriction F V R).mapDerivedPlusHomologyIso e).app _)).map
          (Weil.restriction F V R).leftAdjoint).of_iso ((homologyExtendedIso F R V e).app _)

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A map from a bounded complex to the sections of another complex with support outside `U` is
torsion on `V`, if it vanishes there in the cohomology of the degree of the first complex. -/
theorem exists_smul_extendedPart_map_eq_zero {L M : Plus (WeilSystem S F (IntegerRing E))}
    (hU : U.1 ≤ U'.1) (hV : V.1 ⊓ U'.1 ≤ U.1) {b : ℤ} (hb : L.IsLE b) (hL : HasDegree ℓ U' V e L)
    (hM : HasDegree ℓ U' V e' M) (he : e ≤ e')
    {f : L ⟶ (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj M}
    (hf : (Plus.homologyFunctor _ e).map
      ((extendedPart F (IntegerRing E) V).rightDerivedFunctorPlus.map f) = 0) :
    ∃ n : ℕ, ℓ ^ n • (extendedPart F (IntegerRing E) V).rightDerivedFunctorPlus.map f = 0 := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U' (IntegerRing E))
  refine exists_smul_eq_zero_of_isZero E adj (.ofIsLeftAdjoint _) (isLE_extendedPart V hb)
    (fun j hj ↦ ?_) (isZero_extendedPart
      (isZero_restriction_extension_system hV (isZero_restriction_support_self _ M)))
        (fun j hj ↦ hM.isTorsion_homology hU hV (hj.trans_le he)) hf
  exact (isTorsion_cokernel_extension adj (.ofIsLeftAdjoint _) (.ofIsRightAdjoint _)
    (hL.isTorsion_cokernel j hj)).of_iso
      ((cokernel adj.counit).mapIso ((homologyExtendedIso F (IntegerRing E) V j).app L))

/-- Let a functor `H` detect whether the values of a functor `G` at the maps between two complexes
are torsion. Then its extension detects whether they are zero for the direct summands, with
coefficients in the algebraic closure. -/
theorem large_map_eq_zero_of_comp
    {G : Plus (WeilSystem S F (IntegerRing E)) ⥤ Plus (WeilSystem S F (IntegerRing E))} [G.Additive]
    [G.Linear (IntegerRing E)]
    {H : Plus (WeilSystem S F (IntegerRing E)) ⥤ WeilSystem S F (IntegerRing E)} [H.Additive]
    [H.Linear (IntegerRing E)] {M N : Plus (WeilSystem S F (IntegerRing E))}
    (h : ∀ f : M ⟶ N, H.map (G.map f) = 0 → ∃ n : ℕ, ℓ ^ n • G.map f = 0) {X Y : LargeComplex S F E}
    (r : Retract X ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj M))
    (s : Retract Y ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj N))
    {G' : LargeComplex S F E ⥤ LargeComplex S F E} {H' : LargeComplex S F E ⥤ LargeSheaf S F E}
    (hG : G' = ScalarExtension.mapKaroubi _ _ G) (hH : H' = ScalarExtension.mapKaroubi _ _ H)
    {f : X ⟶ Y} (hf : H'.map (G'.map f) = 0) : G'.map f = 0 := by
  have := flat_algebraicClosure (E := E)
  refine mapKaroubi_eq_zero_of_comp (fun f hf ↦ ?_) r s hG hH hf
  obtain ⟨n, hn⟩ := h f hf
  refine ⟨(ℓ ^ n : ℕ), ?_, by rwa [Nat.cast_smul_eq_nsmul]⟩
  rw [map_natCast]
  exact (Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero)).isUnit

variable (F E) in
/-- The sections with support in a closed part, on complexes that have coefficients in a finite
extension. -/
def largeSupportIso (U : OpenPart S) : Functor.comp (D := LargeComplex S F E)
      (ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _) (largeSupport E U) ≅
    (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus ⋙
      ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _ :=
  ScalarExtension.ofKaroubiIso _ _

variable {X Y : LargeComplex S F E} {L M : Plus (WeilSystem S F (IntegerRing E))}
  (r : Retract X ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj L))
  (s : Retract Y ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj M)) (hU : U.1 ≤ U'.1)
  (hV : V.1 ⊓ U'.1 ≤ U.1) {b : ℤ} (hb : L.IsLE b) (hL : HasDegree ℓ U' V e L)
  (hM : HasDegree ℓ U' V e' M)

include r s hU hV hb hL hM

/-- A map from a bounded complex `X` to the sections of `Y` with support outside `U` vanishes
on `V`, if it does so in the cohomology of the degree of `X`, and this is at most the degree
of `Y`. -/
theorem largeOpen_map_eq_zero_of_hasDegree (he : e ≤ e') {g : X ⟶ (largeSupport E U).obj Y}
    (hg : (largeHomology E e).map ((largeOpen E V).map g) = 0) : (largeOpen E V).map g = 0 := by
  obtain ⟨s'⟩ := nonempty_retract_of_iso (largeSupportIso F E U) s
  exact large_map_eq_zero_of_comp (G' := largeOpen E V) (H' := largeHomology E e)
    (fun _ ↦ exists_smul_extendedPart_map_eq_zero hU hV hb hL hM he) r s' rfl rfl hg

/-- A map from a bounded complex `X` to the sections of `Y` with support outside `U` vanishes
on `V`, if the degree of `X` is less than that of `Y`. -/
theorem largeOpen_map_eq_zero_of_lt (he : e < e') (g : X ⟶ (largeSupport E U).obj Y) :
    (largeOpen E V).map g = 0 :=
  largeOpen_map_eq_zero_of_hasDegree r s hU hV hb hL hM he.le (IsZero.eq_of_tgt
    (isZero_of_retract_comp_comp s (largeSupportIso F E U) (largeOpenIso F E V)
      (largeHomologyIso S F E e)
        (ScalarExtension.isZero_iff.2 (hM.isTorsion_homology hU hV he))) _ _)

end FurtherNotions.WebsterWilliamson
