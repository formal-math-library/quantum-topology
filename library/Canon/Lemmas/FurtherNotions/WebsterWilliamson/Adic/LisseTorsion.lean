import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ChartGenerisation
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup

/-!
# Torsion cohomology sheaves on a stratum

Let the cohomology sheaves of a constructible complex be locally constant on an irreducible part of
a variety. If one of them is torsion on a nonempty open subset, then it is torsion on the whole
part.

## Main results

* `FurtherNotions.WebsterWilliamson.isTorsion_closedRestriction_of_isLisseOn`
-/

open AlgebraicGeometry CategoryTheory DerivedCategory Limits Opposite
open WebsterWilliamson QuotientStack Adic

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {U V V' : OpenPart S}

/-- A number that kills the restriction of a Weil system to an open part kills the stalks there. -/
theorem nsmul_id_memberStalk_eq_zero {A : WeilSystem S F R} {n : ℕ}
    (h : n • 𝟙 ((Weil.restriction F V R).obj A) = 0) {P : GeometricPoint S F}
    (hP : P.point ∈ V.1 F) (m : ℕᵒᵖ) : n • 𝟙 ((memberStalk P.toPoint m).obj A) = 0 := by
  have := isIso_memberStalk_counit hP A m
  exact smul_id_eq_zero (asIso ((memberStalk P.toPoint m).map
    ((Adjunction.ofIsRightAdjoint (Weil.restriction F V R)).counit.app A)))
      (((Weil.restriction F V R).leftAdjoint ⋙ memberStalk P.toPoint m).nsmul_id_obj_eq_zero h)

variable [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)]
  {X : Over (Spec (.of k))} (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

/-- A geometric point lies over the complement of an open part of the variety if and only if it does
not lie in this part. -/
theorem schemePoint_spectrumMap_mem_complement_iff {P : GeometricPoint S F} {p : LisseEtale S F}
    (f : P.scheme ⟶ p) : schemePoint e p.point (Weil.spectrumMap f P.prime) ∈ complement U e ↔
      P.point ∉ U.1 F := by
  rw [schemePoint_spectrumMap, ← mem_complement_iff e, GeometricPoint.point, schemePoint_mapPoint]
  rfl

variable [S.IsAlgebraic] [LocallyOfFiniteType X.hom]

/-- If a sheaf is locally constant on an irreducible part of a variety and torsion on a nonempty
open subset, then it is torsion on the whole part. -/
theorem isTorsion_cokernel_of_isConstantOver (hU : IsIrreducible (complement U e))
    (hV' : ¬ V'.1 ≤ U.1) {A : WeilSystem S F R} (hA : ∀ (m : ℕᵒᵖ) (p : LisseEtale S F),
      IsConstantOver (schemePoint e p.point ⁻¹' (complement U e \ complement V e)) (A.obj.a.obj m))
    {ℓ : ℕ} (h : IsTorsion ℓ ((Weil.restriction F V' R).obj ((cokernel
      (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit).obj A))) :
    IsTorsion ℓ ((Weil.restriction F V R).obj ((cokernel
      (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit).obj A)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨N, hN⟩ := h
  let C := (cokernel (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit).obj A
  have key (m : ℕᵒᵖ) (Q : GeometricPoint S F) (hQ : Q.point ∈ V.1 F) :
      ℓ ^ N • 𝟙 ((memberStalk Q.toPoint m).obj C) = 0 := by
    have hmem {U : OpenPart S} {P : GeometricPoint S F} {p : LisseEtale S F} (f : P.scheme ⟶ p) :=
      schemePoint_spectrumMap_mem_complement_iff (U := U) e f
    by_cases hQU : Q.point ∈ U.1 F
    · exact (isZero_memberStalk_closed hQU A m).eq_of_src _ _
    have hQ' := (hmem (𝟙 Q.scheme)).2 hQU
    have hQV := mt (hmem (𝟙 Q.scheme)).1 (not_not.2 hQ)
    have hC : IsConstantOver (schemePoint e Q.scheme.point ⁻¹' (complement U e \ complement V e))
        (C.obj.a.obj m) :=
      (hA m Q.scheme).of_isIso ((member m).map ((cokernel.π
        (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit).app A))
          fun P f hf ↦ isIso_memberStalk_cokernel_π ((hmem f).1 hf.1) A m
    obtain ⟨-, Q₁, a, σ, -, hσ⟩ := hC Q (𝟙 _) .id ⟨hQ', hQV⟩
    have hO (V : OpenPart S) := (isClosed_complement (U := V) e).isOpen_compl
    have hc := (e.hom.app (.of k Q₁.scheme.ring) Q₁.scheme.point).left.continuous
    have ha : schemePoint e Q.scheme.point Q.prime = schemePoint e Q₁.scheme.point Q₁.prime :=
      (congrArg _ (GeometricPoint.comap_prime a).symm).trans (schemePoint_spectrumMap e a.1 _)
    obtain ⟨T, -, hT, hT'⟩ := exists_specializes_of_isIrreducible e hU
      (isClosed_complement e).isLocallyClosed ((hO V).inter (hO V'))
        (hU.2 _ _ (hO V) (hO V') ⟨_, hQ', hQV⟩
          (Set.inter_compl_nonempty_iff.2 (mt (openPart_le_iff e).2 hV'))) (ha ▸ hQ')
    obtain ⟨P, g, -, hP, hTP⟩ := exists_point (((hO V).inter (hO V')).preimage hc) hT'
    have hPU := ((isClosed_complement e).preimage hc).stableUnderSpecialization
      ((PrimeSpectrum.le_iff_specializes _ _).1 hTP) hT
    have := hσ P g ⟨(hmem _).2 ((hmem g).1 hPU), mt (hmem _).1 (mt (hmem g).2 hP.1)⟩
    exact smul_id_eq_zero (asIso (σ ≫ (valueTrans g).app _)).symm
      (nsmul_id_memberStalk_eq_zero hN (not_not.1 (mt (hmem g).2 hP.2)) m)
  refine ⟨N, ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun m ↦ Sheaf.hom_ext (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
      (LinearMap.ext fun s ↦ ?_))))))⟩
  let p := (Weil.openInclusion F V).obj q.unop
  let s' : (C.obj.a.obj m).obj.obj (op p) := s
  have h₀ : ℓ ^ N • s' = 0 := Weil.eq_zero_of_vanishesAt fun T ↦ by
    obtain ⟨z, hz, hT⟩ := p.exists_value T
    let Q : GeometricPoint S F := ⟨p, z, hz⟩
    refine (isOpen_setOf_vanishesAt _).stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes T Q.prime).1 fun a ha ↦ hT a ha)
        ((germ_eq_zero_iff (C.obj.a.obj m) (𝟙 Q) _).1 ?_)
    exact (map_nsmul (germ (C.obj.a.obj m) (𝟙 Q)).hom _ s').trans
      congr($(key m Q (OpenPart.map z q.unop.point.2)) (germ (C.obj.a.obj m) (𝟙 Q) s'))
  exact h₀

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  [∀ (B : Type) [CommRing B] [Algebra k B], Subsingleton (S.Group B)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

/-- **Let the cohomology sheaves of a constructible complex be locally constant on an irreducible
part of a variety. If the restriction of the complex to this part has a cohomology sheaf that is
torsion on a nonempty open subset, then the sheaf is torsion.** -/
theorem isTorsion_closedRestriction_of_isLisseOn {L : (constructibleComplex S F E).FullSubcategory}
    {U V V' : OpenPart S} (hU : IsIrreducibleComplement U)
    (hL : IsLisseOn e L (complement U e \ complement V e)) (hV' : ¬ V'.1 ≤ U.1) {j : ℤ}
    (h : IsTorsion ℓ ((closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙ closedImage F E U ⋙
      restriction F E V').obj L.obj)) :
    IsTorsion ℓ ((closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙ closedImage F E U ⋙
      restriction F E V).obj L.obj) := by
  have i (W : OpenPart S) := (isTorsion_adicι_iff (L := L.obj)
    (nonempty_homology_closedRestriction_iso F E U W j)).trans ((IsTorsion ℓ).prop_iff_of_iso
      ((Weil.restriction F W (IntegerRing E)).mapIso
        (((Weil.closedImage F _ U).mapDerivedPlusHomologyIso j).symm.app _ ≪≫
          (nonempty_homology_closedPart_iso U _ j).some ≪≫
            (cokernel (Adjunction.ofIsRightAdjoint (Weil.restriction F U _)).counit).mapIso
              (((adicι S F E).mapDerivedPlusHomologyIso j).app L.obj))))
  have hL' := Supplements.ModuleSystem.triangEnvelope_eq.le _ L.property
  exact (i V).2 (isTorsion_cokernel_of_isConstantOver e ((isIrreducibleComplement_iff e).1 hU) hV'
    (fun m p ↦ (hL j m.unop p).isConstantOver (hL'.1 j m.unop).2) ((i V').1 h))

end FurtherNotions.WebsterWilliamson
