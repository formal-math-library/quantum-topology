import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ConstantParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.PurityStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ClosedConstant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ClosedTorsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionStalks

/-!
# The dual of a sheaf near a general point of its support

Let the sections of the constant `ℓ`-adic sheaf with support in the complement of an open substack
`U` be a sheaf of rank one in the degree `2 * r`, on an open part. Then the dual of a sheaf without
stalks on `U` has stalks in this degree only, near the general points of the complement, and they
are dual to those of the sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.hasDualStalks`
* `FurtherNotions.WebsterWilliamson.exists_hasDualStalks`: the quotient stacks of webs.
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite WebsterWilliamson
  StatementNotions.WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The sections with support commute with shifts. -/
theorem nonempty_extension_closedPart_shift_iso {R : Type} [CommRing R] {U V : OpenPart S} {r : ℤ}
    {L B : Plus (Charts.WeilSheaf S F R)}
    (e : Nonempty ((Charts.extension F R V false).obj ((Charts.closedPart F R U true).obj L) ≅
      (Charts.extension F R V false).obj (B⟦-r⟧))) :
    Nonempty ((Charts.extension F R V false).obj ((Charts.closedPart F R U true).obj (L⟦r⟧)) ≅
      (Charts.extension F R V false).obj B) := by
  obtain ⟨e⟩ := e
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R V false
  exact ⟨(Charts.extension F R V false).mapIso
      (((Charts.closedPart F R U true).commShiftIso r).app L) ≪≫
    ((Charts.extension F R V false).commShiftIso r).app _ ≪≫ (shiftFunctor _ r).mapIso e ≪≫
      ((Charts.extension F R V false).commShiftIso r).symm.app _ ≪≫
        (Charts.extension F R V false).mapIso ((shiftFunctorCompIsoId _ (-r) r (by lia)).app B)⟩

/-- Let the sections of the constant sheaf with support in the complement of `U` be a sheaf of rank
one in the degree `2 * r`, on an open part that meets this complement. Near a general point of the
complement, the dual of a uniform sheaf without stalks on `U` has stalks in the degree `2 * r` only,
and they are dual to those of the sheaf. -/
theorem hasDualStalks [S.IsAlgebraic] {T : Type} [CommRing T] [Algebra k T]
    [Algebra.FiniteType k T] {x : S.Points T} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
      (y : S.Points B), ∃! f : T →ₐ[k] B, mapPoint f x = y) (hx' : IsAtlas x)
    {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) {r : ℕ} {q : (IntegerRing E)ˣ}
    (hq : (q : IntegerRing E) = Nat.card k) {X : Charts.WeilSheaf S F (IntegerRing E)}
    (hX : IsZero ((Charts.restriction F _ U).obj X))
    (e : Nonempty ((Charts.extension F _ V false).obj ((Charts.closedPart F _ U true).obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1
          ∅))) ≅
      (Charts.extension F _ V false).obj (((Plus.singleFunctor _ 0).obj X)⟦(-(2 * r) : ℤ)⟧)))
    (hX' : ∀ P : GeometricPoint S F, P.point ∉ U.1 F → ∀ {n : ℕ}
      (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), Nonempty ((systemStalk f).obj
        ((toSystem _ F _).obj X) ≅ ⟨adicQuotients ℓ (IntegerRing E),
          (scalarAut _ (q ^ (r * n))).hom⟩)) :
    HasDualStalks F E U r := by
  refine ⟨fun W hW hW' h₀ ↦ ?_⟩
  obtain ⟨V', hV', hV'U, H⟩ := exists_openPart_isConstantOver hx hx'.1 hW h
  refine ⟨V', hV'U, fun P hP hPU s φ ↦ ?_⟩
  let T := toSystem S F (IntegerRing E)
  let G := T.objPreimage W
  let i : T.obj G ≅ W := T.objObjPreimageIso W
  have hG : IsZero ((Charts.restriction F _ U).obj G) :=
    isZero_restriction_of_memberStalk hx' hW h₀ i
  have hG' : IsNearlyAdic (ℓ : IntegerRing E) (levelSystem G ⋙ P.toPoint.sheafFiber) :=
    ObjectProperty.prop_of_iso (IsNearlyAdic _) ((stalkSystem P.toPoint).mapIso i.symm) (hW' P)
  obtain ⟨D, hD, hDU, hD'⟩ := exists_vanishesOutside F (IntegerRing E) U P.scheme
  obtain ⟨O, hO, hPO, h₁⟩ := H P hP hPU D fun f hf ↦ (hDU f).1 hf
  have hPD : P.prime ∈ D ∩ O := ⟨(hDU (𝟙 P.scheme)).2 hPU, hPO⟩
  have hGD (m : ℕ) : IsConstantOver (D ∩ O) (levelSheaf G m) :=
    ObjectProperty.prop_of_iso (IsConstantOver _) ((member (op m)).mapIso i.symm) (h₁ (op m))
  have hPV : P.point ∈ V.1 F := hV' F _ _ hP
  let A : ObjectProperty (Charts.WeilSheaf S F (IntegerRing E)) := fun G ↦
    IsZero ((Charts.restriction F _ U).obj G)
  obtain ⟨e'⟩ := nonempty_extension_closedPart_shift_iso e
  have a := nonempty_single_sheafMaps_restriction_iso e' A.ι fun X ↦ X.property
  obtain ⟨ε⟩ := hX' P hPU φ
  have hu : algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
      ((q ^ (r * s) : (IntegerRing E)ˣ) : IntegerRing E) = (Nat.card k ^ s : ℕ) ^ r := by
    simp [hq, pow_mul, pow_right_comm]
  refine ⟨fun n hn ↦ ?_, fun B hB ↦ ?_, fun e ↦ ?_⟩
  · have (m : ℕᵒᵖ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj m) :=
      finite_quotient_span_pow ℓ (IntegerRing E) m.unop
    let Λ := locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1 (∅ : Set (SemiInvariant S))
    let C := (cokernel (Charts.extensionByZeroAdjunction F (IntegerRing E) U).counit).obj Λ
    have := (Charts.restrictionAdjunction F (IntegerRing E) U).leftAdjoint_preservesColimits
    have hC : IsZero ((Charts.restriction F _ U).obj C) :=
      kernel_cokernel_counit (Charts.extensionByZeroAdjunction F (IntegerRing E) U) Λ
    have hCD (m : ℕ) : IsConstantOver (D ∩ O) (levelSheaf C m) :=
      isConstantOver_cokernel (fun f hf ↦ (hDU f).1 hf.1)
        ((isConstantOver_locallyConstantSheaf 1 ∅ P.scheme m).mono fun _ _ _ hc ↦ hc.elim)
    obtain ⟨b₁⟩ := nonempty_systemStalk_cokernel_iso hPU φ Λ
    obtain ⟨b₂⟩ := nonempty_systemStalk_locallyConstantSheaf_iso (Z := ∅) (P := P)
      (1 : Aut (adicQuotients ℓ (IntegerRing E))) (fun _ hc ↦ hc.elim) φ
    obtain ⟨c⟩ := nonempty_dualStalk_iso (ℓ := ℓ) φ n G
    have hℓ : (ℓ : IntegerRing E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
    refine (isZero_chartStalk_sheafMaps hℓ hD hO hPD hGD (hD' G hG) hCD (hD' C hC)
      ((Endofunctor.Algebra.forget _).mapIso (b₁.symm ≪≫ b₂)) hG' hPV hℓ
        (smul_restriction_dual_closedConstant_eq_zero e hn) φ).of_iso
          ((dualStalk φ n).mapIso ((Plus.singleFunctor _ 0).mapIso i).op ≪≫ c)
  · rw [← hu]
    exact ObjectProperty.prop_of_retract (P := IsKilledBy _) (.ofIso ((dualStalk φ (2 * r)).mapIso
      ((Plus.singleFunctor _ 0).mapIso i).op)) (isKilledBy_dualStalk_of_mapsSheaf (A := A) a hG hPV
        hG' hD hO hPD hGD (hD' X hX) φ ε (ObjectProperty.prop_of_retract (P := HasEigenvaluesIn B)
          (.ofIso (((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).mapIso i)) hB))
  · rw [← hu]
    exact (isDualAt_largeDual_of_mapsSheaf (A := A) a hG hPV hG' hD hO hPD hGD (hD' X hX) φ ε e
      ).of_retract (.ofIso ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).mapIso
        ((shiftFunctor _ (-e)).mapIso ((Plus.singleFunctor _ 0).mapIso i.symm))))

variable (F E) in
/-- Near the general points of a closed substack of the quotient stack of a web, the dual of a
uniform sheaf without stalks outside this substack has stalks in one degree only, and they are dual
to those of the sheaf. -/
theorem exists_hasDualStalks [NeZero (ℓ : k)] {N : ℕ} {w : Web N} [Finite w.Vertex] [Finite w.Edge]
    {U V : OpenPart (w.stack k)} (h : ¬ V.1 ≤ U.1) : ∃ r : ℕ, HasDualStalks F E U r := by
  have := Fintype.ofFinite w.Vertex
  let q : (IntegerRing E)ˣ := Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
    (isUnit_natCard k ℓ).unit
  have hq : (q : IntegerRing E) = Nat.card k := by simp [q]
  obtain ⟨V', r, X, -, hV', hX, e, H⟩ := Web.exists_extension_closedPart_iso h F (ℓ := ℓ)
    (O := IntegerRing E) hq
  exact ⟨r, hasDualStalks (fun _ _ _ ↦ w.existsUnique_mapPoint) (w.isAtlas_universalPoint k) hV' hq
    hX e H⟩

end FurtherNotions.WebsterWilliamson
