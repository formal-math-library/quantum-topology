import Canon.Lemmas.GeometricCanonicalBasis.LisseConnected
import Canon.Lemmas.GeometricCanonicalBasis.PerverseCostalk
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPair.Lisse

/-!
# Perverse sheaves on smooth schemes

Let `X` be a smooth scheme of dimension `d` over an algebraically closed field in which `ℓ` is
invertible. A lisse sheaf on `X`, placed in degree `-d`, is perverse. If `X` is irreducible, the
constant sheaf is a simple perverse sheaf in that degree.

## Main results

* `isPerverse_of_isLisse`, `isSimplePerverse_constant_smooth`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {d : ℕ} (s : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension d s] [CompactSpace X]

include hℓ s

/-- A lisse sheaf on a smooth scheme of dimension `d`, placed in degree `-d`, is perverse. -/
theorem isPerverse_of_isLisse {F : AdicSheaf ℓ X} (hF : F.IsLisse) :
    AdicComplex.IsPerverse (((Plus.singleFunctor _ 0).obj F)⟦(d : ℤ)⟧) := by
  have : Smooth s := SmoothOfRelativeDimension.smooth d s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsNoetherian X := {}
  have hd (x : X) : pointDim x ≤ d := (pointDim_le_and_of_field s d x).1
  have hc := isConstructible_shift (isConstructible_single (isConstructible_of_isLisse hF) 0) d
  refine isPerverse_of_isCostalkGE s hc ((supportLE_iff_forall_isLEAt s hc).2 fun x ↦ ?_)
    fun x ↦ ((isCostalkGE_of_isLisse (d := d) s hℓ hF x).shift d).mono (by have := hd x; lia)
  have : Plus.IsLE (((Plus.singleFunctor _ 0).obj F)⟦(d : ℤ)⟧) (-d) :=
    Plus.TStructure.t.isLE_shift ((Plus.singleFunctor _ 0).obj F) 0 d (-d) (by lia)
  exact AdicComplex.IsLEAt.mono (isLE_pullback _ this) (by have := hd x; lia)

/-- The constant sheaf on an irreducible smooth scheme of dimension `d`, placed in degree `-d`, is a
simple perverse sheaf. -/
theorem isSimplePerverse_constant_smooth [IrreducibleSpace X] :
    AdicComplex.IsSimplePerverse ((AdicComplex.constant ℓ X)⟦(d : ℤ)⟧) where
  isPerverse := isPerverse_of_isLisse hℓ s (isLisse_of_iso unitIsoFree.symm (isLisse_free PUnit))
  not_isZero := not_isZero_constant_shift _
  isZero_or_isZero {A B} f g h hT hA hB := by
    have : Smooth s := SmoothOfRelativeDimension.smooth d s
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    have : IsNoetherian X := {}
    let η := genericPoint X
    have hη : pointDim η = d := (pointDim_le_and_of_field s d η).2 fun y hy ↦
      (hy.antisymm (genericPoint_specializes y)).eq
    have hlt {x : X} (hx : x ≠ η) : pointDim x < d :=
      hη ▸ pointDim_lt s (genericPoint_specializes x) hx.symm
    have hd : topologicalKrullDim X ≤ d := (topologicalKrullDim_of_smoothOfRelativeDimension s d).le
    let ξ := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField η)
      (AlgebraicClosure (X.residueField η)))) ≫ X.fromSpecResidueField η
    have hξ (y) : ξ y = η := X.fromSpecResidueField_apply η _
    have hp {C : AdicComplex ℓ X} (hC : C.IsPerverse) :
        AdicComplex.IsPerverse (((AdicComplex.pullback ℓ ξ).obj C)⟦(-d : ℤ)⟧) := by
      have := isGE_of_isPerverse hd hC
      have := isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ ξ) C (-d)
      have := (isLE_pullback_iff_forall_isLEAt (m := -d) hC.isConstructible ξ).2 fun y ↦ by
        simpa [hξ y, hη] using isLEAt_of_supportLE s hC.supportLE (ξ y)
      exact isPerverse_point_iff.2 ⟨isConstructible_shift (hC.isConstructible.pullback ξ) _,
        Plus.TStructure.t.isLE_shift _ (-d) (-d) 0 (by lia),
        Plus.TStructure.t.isGE_shift _ (-d) (-d) 0 (by lia)⟩
    have hz {C : AdicComplex ℓ X} (hC : IsZero (((AdicComplex.pullback ℓ ξ).obj C)⟦(-d : ℤ)⟧))
        (m : ℤ) : C.IsLEAt η m := by
      refine hξ default ▸ isLEAt_of_isLE_pullback ξ default ((plus_isLE_iff _ m).2 fun n _ ↦ ?_)
      exact Functor.map_isZero _ (((shiftFunctor _ (d : ℤ)).map_isZero hC).of_iso
        (shiftNegShift _ (d : ℤ)).symm)
    have e := (shiftShiftNeg (AdicComplex.constant ℓ _) (d : ℤ)).symm ≪≫
      (shiftFunctor _ (-d : ℤ)).mapIso (((AdicComplex.pullback ℓ ξ).commShiftIso (d : ℤ)).app _ ≪≫
        (shiftFunctor _ (d : ℤ)).mapIso (AdicComplex.pullbackConstantIso ℓ ξ)).symm
    obtain h₀ | h₀ := (isSimplePerverse_of_iso e isSimplePerverse_constant).isZero_or_isZero _ _ _
      (Triangle.shift_distinguished _ ((AdicComplex.pullback ℓ ξ).map_distinguished _ hT) (-d))
        (hp hA) (hp hB)
    · refine .inl (isZero_of_mor₁_eq_zero hT hA hB (eq_zero_of_isCostalkGE _ (fun x ↦
        (isCostalkGE_of_isLisse (d := d) s hℓ (isLisse_of_iso unitIsoFree.symm
          (isLisse_free PUnit)) x).shift d) hA.isConstructible (fun x ↦ ?_) f))
      obtain rfl | hx := eq_or_ne x η
      · exact hz h₀ _
      · exact (isLEAt_of_supportLE s hA.supportLE x).mono (by have := hlt hx; lia)
    · obtain ⟨U, hU, _⟩ := exists_isLE_pullback (x := η) (m := -d - 1) hB.isConstructible
        fun y hy ↦ (hy.antisymm (genericPoint_specializes y)).eq ▸ hz h₀ _
      have := isGE_of_isPerverse hd hB
      have := isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ U.ι) B (-d)
      obtain ⟨Z, i, _, hi⟩ := exists_isCompl_range U.ι
      let u := (AdicComplex.pullbackPushforwardAdjunction ℓ i).unit
      have : IsIso (u.app B) := (isRecollement hi).isIso_unit_app
        (Plus.TStructure.t.isZero _ (-d - 1) (-d))
      have hP : Plus.IsLE ((AdicComplex.constant ℓ X)⟦(d : ℤ)⟧) (-d) :=
        Plus.TStructure.t.isLE_shift ((Plus.singleFunctor _ 0).obj _) 0 d (-d) (by lia)
      have hc := isConstructible_pushforward_of_isClosedImmersion i
        ((isConstructible_constant_shift (ℓ := ℓ) (X := X) d).pullback i)
      have h₁ := hB.eq_zero _ ((AdicComplex.pullback ℓ i ⋙ AdicComplex.pushforward ℓ i).map g ≫
        inv (u.app B)) hc ((supportLE_iff_forall_isLEAt s hc).2 fun x ↦
          isLEAt_pushforward_pullback i fun hx ↦ AdicComplex.IsLEAt.mono (isLE_pullback _ hP) (by
            have := hlt fun h ↦ hi.disjoint.ne_of_mem hx ⟨⟨η, hU⟩, rfl⟩ h
            lia))
      refine .inr (isZero_of_mor₂_eq_zero hT hA hB ?_)
      rw [← cancel_mono (u.app B), zero_comp]
      exact (u.naturality g).trans ((congrArg (u.app _ ≫ ·) (((IsIso.comp_inv_eq _).1 h₁).trans
        zero_comp)).trans comp_zero)

end ComparisonTheorems.GeometricCanonicalBasis
