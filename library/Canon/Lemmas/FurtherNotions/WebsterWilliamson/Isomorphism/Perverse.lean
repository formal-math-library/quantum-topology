import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.VarietyDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Supports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Constructible
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Dimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.KernelStack

/-!
# Perverse complexes on equivalent quotient stacks

The inverse image under an equivalence of quotient stacks keeps the degrees of a perverse complex on
the quotient, after a shift by the difference of the dimensions of the varieties. If a map back is a
left inverse on the groups, then it also keeps the perverse complexes.

## Main results

* `FurtherNotions.WebsterWilliamson.HasPerverseDegrees.inverseImage_shift`: the degrees on the quotient.
* `FurtherNotions.WebsterWilliamson.isPerverse_inverseImage`: the perverse complexes.
-/

open AlgebraicGeometry CategoryTheory Functor Limits DerivedCategory WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Complement

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}
  [hφ : Fact φ.IsEquivalence] {U V : OpenPart T}

/-- Every open substack of the source corresponds to one of the target. -/
theorem exists_openPreimage_eq (U : OpenPart S) : ∃ V : OpenPart T, openPreimage φ V = U := by
  have key {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) (h : T.Group A) :
      (∃ x' ∈ U.1 A, ∃ h' : T.Group A, h' • φ.onPoints x' = h • φ.onPoints x) ↔ x ∈ U.1 A := by
    refine ⟨fun ⟨x', hx, h', e⟩ ↦ ?_, fun hx ↦ ⟨x, hx, h, rfl⟩⟩
    obtain ⟨g, ⟨rfl, -⟩, -⟩ := (hφ.out A).1 x' x (h⁻¹ * h') (by rw [mul_smul, e, inv_smul_smul])
    exact (U.1 A).smul_mem g hx
  refine ⟨⟨fun A _ _ ↦ ⟨{y | ∃ x ∈ U.1 A, ∃ h : T.Group A, h • φ.onPoints x = y},
    fun h y ⟨x, hx, h', e⟩ ↦ ⟨x, hx, h * h', by rw [mul_smul, e]⟩⟩, fun A _ _ y ↦ ?_⟩,
    Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦ ?_)⟩
  · obtain ⟨x, h, rfl⟩ := (hφ.out A).2 y
    obtain ⟨I, hI⟩ := U.2 A x
    refine ⟨I, fun B _ _ f ↦ ?_⟩
    rw [← hI, ← key _ (mapGroup f h), φ.onPoints_mapPoint, ← mapPoint_smul]
    rfl
  · rw [← key x 1, one_smul]
    rfl

/-- The correspondence of the open substacks keeps inclusions. -/
theorem openPreimage_le_iff : (openPreimage φ U).1 ≤ (openPreimage φ V).1 ↔ U.1 ≤ V.1 :=
  ⟨fun h A _ _ y hy ↦ by
    obtain ⟨x, h', rfl⟩ := (hφ.out A).2 y
    exact ((V.1 A).smul_mem_iff' h').2 (h A _ _ (((U.1 A).smul_mem_iff' h').1 hy)),
      fun h A _ _ _ hx ↦ h A _ _ hx⟩

/-- The correspondence of the open substacks keeps irreducible complements. -/
theorem isIrreducibleComplement_of_openPreimage
    (h : Adic.IsIrreducibleComplement (openPreimage φ U)) : Adic.IsIrreducibleComplement U := by
  refine ⟨fun h₀ ↦ h.1 (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦ ?_),
    fun V W hVW ↦ ?_⟩
  · exact iff_of_true (h₀ ▸ trivial : φ.onPoints x ∈ U.1 A) trivial
  · rw [← openPreimage_le_iff (φ := φ), ← openPreimage_le_iff (φ := φ)]
    exact h.2 _ _ fun A _ _ x hx ↦ hVW A _ _ hx

end Complement

section Degrees

variable {k : Type} [Field k] [Fintype k] {S T U : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- The inverse images of sheaves for the composite of two maps. -/
theorem nonempty_inverseImage_comp_iso {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map T U}
    (hθ : θ.IsSmooth) {ψ : Map S U} (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ) :
    Nonempty (inverseImage (F := F) hθ R ⋙ inverseImage hφ R ≅ inverseImage hψ R) := by
  subst h
  exact ⟨NatIso.ofComponents fun X ↦ ObjectProperty.isoMk _ (.refl _)⟩

/-- The inverse images of complexes of Weil systems for the composite of two maps. -/
theorem nonempty_mapDerivedPlus_inverseImage_comp_iso {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map T U}
    (hθ : θ.IsSmooth) {ψ : Map S U} (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ)
    (X : Plus (WeilSystem U F R)) :
    Nonempty ((Weil.inverseImage F hφ R).mapDerivedPlus.obj
        ((Weil.inverseImage F hθ R).mapDerivedPlus.obj X) ≅
      (Weil.inverseImage F hψ R).mapDerivedPlus.obj X) := by
  obtain ⟨e⟩ := nonempty_inverseImage_comp_iso (F := F) (R := R) hφ hθ hψ h
  let T' := (toSystem U F R).mapDerivedPlus
  let i := (T'.objObjPreimageIso X).symm
  let K := T'.objPreimage X
  let s {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) :=
    derivedSquare (inverseImageSystemIso F hφ R).symm
  let e' := (Functor.mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus e
  exact ⟨Functor.mapIso _ (Functor.mapIso _ i ≪≫ (s hθ).app K) ≪≫ (s hφ).app _ ≪≫
    (toSystem S F R).mapDerivedPlus.mapIso (e'.app K) ≪≫ ((s hψ).app K).symm ≪≫
      (Weil.inverseImage F hψ R).mapDerivedPlus.mapIso i.symm⟩

/-- The inverse image under an equivalence of quotient stacks keeps the degrees of a perverse
complex, after a shift by the difference of the dimensions. -/
theorem HasPerverseDegrees.inverseImage_shift {φ : Map S T} [Fact φ.IsEquivalence]
    (hφ : φ.IsSmooth) {c : ℤ} (hc : HasRelativeDim φ c) {X : Plus (WeilSystem T F R)}
    (hX : HasPerverseDegrees ℓ X) :
    HasPerverseDegrees ℓ (((Weil.inverseImage F hφ R).mapDerivedPlus.obj X)⟦c⟧) := by
  let G := (toSystem T F R).mapDerivedPlus
  let i := (G.objObjPreimageIso X).symm
  let K := G.objPreimage X
  let K' := (inverseImage (F := F) hφ R).mapDerivedPlus.obj K
  let e : ((Weil.inverseImage F hφ R).mapDerivedPlus.obj X)⟦c⟧ ≅
      (toSystem S F R).mapDerivedPlus.obj (K'⟦c⟧) :=
    (shiftFunctor _ c).mapIso (Functor.mapIso _ i ≪≫
      (derivedSquare (inverseImageSystemIso F hφ R).symm).app K) ≪≫
        ((toSystem S F R).mapDerivedPlus.commShiftIso c).symm.app K'
  intro U d hU hd
  obtain ⟨U, rfl⟩ := exists_openPreimage_eq (φ := φ) U
  obtain ⟨d', hd', hd⟩ := hc U d hd
  obtain ⟨V, hV, h₁, h₂⟩ := hX U d' (isIrreducibleComplement_of_openPreimage hU) hd
  have key (b : Bool) (j : ℤ) (h : IsTorsion ℓ ((Weil.closedPart F R U b ⋙
      Plus.homologyFunctor _ (c + j) ⋙ Weil.closedImage F R U ⋙ Weil.restriction F V R).obj X)) :
      IsTorsion ℓ ((Weil.closedPart F R (openPreimage φ U) b ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F R _ ⋙ Weil.restriction F (openPreimage φ V) R).obj
          (((Weil.inverseImage F hφ R).mapDerivedPlus.obj X)⟦c⟧)) := by
    rw [isTorsion_homology_closedPart_iff i] at h
    rw [isTorsion_homology_closedPart_iff e]
    obtain ⟨e₁⟩ := nonempty_closedCohomology_shift_iso (U := openPreimage φ U)
      (V := openPreimage φ V) b K' (rfl : c + j = _)
    obtain ⟨e₂⟩ := nonempty_homology_closedPart_inverseImage_iso F U hφ (b := b) (j := c + j) K
    refine ((IsTorsion ℓ).prop_iff_of_iso (e₁ ≪≫ (Charts.restriction F R _).mapIso e₂)).2 ?_
    rw [isTorsion_restriction_iff] at h ⊢
    exact h.imp fun n h p hp y ↦ h ((chartMap hφ).obj p) hp y
  exact ⟨openPreimage φ V, fun h ↦ hV (openPreimage_le_iff.1 h), fun j hj ↦ key _ j (h₁ _ (by lia)),
    fun j hj ↦ key _ j (h₂ _ (by lia))⟩

end Degrees

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [S.IsAlgebraic]

/-- The properties of the lattices of a shifted complex. -/
theorem hasLattice_shift [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {c : ℤ}
    {P P' : ObjectProperty (Plus (Adic.ModuleSystem S F E))}
    (h : ∀ {L L'}, P L → (L⟦c⟧ ≅ L') → P' L') {K : Adic.RationalComplex S F E}
    (hK : Adic.HasLattice P K) : Adic.HasLattice P' (K⟦c⟧) := by
  obtain ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ := hK
  exact ⟨_, ⟨X⟦c⟧, h hX (((Adic.constructibleComplex S F E).ι.commShiftIso c).symm.app X),
    ⟨Iso.refl _⟩⟩, ⟨((r.trans (.ofIso e.symm)).map (shiftFunctor _ c)).trans
      (.ofIso (((Adic.ofLattice S F E).commShiftIso c).symm.app X))⟩⟩

variable {φ : Map S T} [hφ' : Fact φ.IsEquivalence] (hφ : φ.IsSmooth) [T.IsAlgebraic] {c : ℤ}

section Lattice

variable [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {K : Adic.RationalComplex T F E}

/-- The inverse image under an equivalence keeps the degrees on the quotient, after a shift. -/
theorem hasLattice_degrees_inverseImage (hc : HasRelativeDim φ c) (hK : Adic.HasLattice
      ((HasPerverseDegrees ℓ).inverseImage (adicι T F E).mapDerivedPlus) K) :
    Adic.HasLattice ((HasPerverseDegrees ℓ).inverseImage (adicι S F E).mapDerivedPlus)
      (((complexInverseImage F hφ E).obj K)⟦c⟧) := by
  refine hasLattice_shift (P := fun L ↦ ∀ L', (L⟦c⟧ ≅ L') → _) (fun h e ↦ h _ e)
    (hasLattice_inverseImage hφ (fun L hL L' i ↦ ?_) hK)
  let I := (adicι S F E).mapDerivedPlus
  let e : adicInverseImage F hφ E ⋙ adicι S F E ≅
    adicι T F E ⋙ Weil.inverseImage F hφ (IntegerRing E) := .refl _
  exact (HasPerverseDegrees ℓ).prop_of_iso ((shiftFunctor _ c).mapIso
    ((derivedSquare e).symm.app L) ≪≫ (I.commShiftIso c).symm.app _ ≪≫ I.mapIso i)
      (HasPerverseDegrees.inverseImage_shift hφ hc hL)

end Lattice

variable {ψ : Map T S}
  (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A), ψ.onGroup A (φ.onGroup A g) = g)
  (hc : HasRelativeDim (ψ.toKernelStack φ) c)

include h hc

/-- Let an equivalence of quotient stacks have a left inverse on the groups. Then the inverse image
keeps the degrees of a perverse complex on the varieties, after a shift. -/
theorem hasPerverseDegrees_fromSpace_inverseImage {R : Type} [CommRing R]
    {X : Plus (WeilSystem T F R)} (hX : HasPerverseDegrees ℓ
      ((Weil.inverseImage F T.isSmooth_fromSpace R).mapDerivedPlus.obj X)) :
    HasPerverseDegrees ℓ (((Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus.obj
      ((Weil.inverseImage F hφ R).mapDerivedPlus.obj X))⟦c⟧) := by
  have := Map.isAlgebraic_kernelStack h
  have hi : ψ.fromKernelStack.IsSmooth := ψ.isSmooth_fromKernelStack
  have hχ := Map.isEquivalence_toKernelStack hφ'.out h
  have hχ' : (ψ.toKernelStack φ).IsSmooth := hχ.isSmooth
  have : Fact (ψ.toKernelStack φ).IsEquivalence := ⟨hχ⟩
  have h₁ : ψ.fromKernelStack.comp ψ.kernelStack.fromSpace = T.fromSpace :=
    Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  have h₂ : ψ.fromKernelStack.comp (ψ.toKernelStack φ) = φ.comp S.fromSpace :=
    Map.ext (fun A _ _ _ ↦ (map_one (φ.onGroup A)).symm) fun _ _ _ _ ↦ rfl
  have h₃ : (φ.comp S.fromSpace).IsSmooth := hφ.comp S.isSmooth_fromSpace
  obtain ⟨e₁⟩ := nonempty_mapDerivedPlus_inverseImage_comp_iso
    ψ.kernelStack.isSmooth_fromSpace hi T.isSmooth_fromSpace h₁ X
  obtain ⟨e₂⟩ := nonempty_mapDerivedPlus_inverseImage_comp_iso hχ' hi h₃ h₂ X
  obtain ⟨e₃⟩ := nonempty_mapDerivedPlus_inverseImage_comp_iso S.isSmooth_fromSpace hφ h₃ rfl X
  exact (HasPerverseDegrees ℓ).prop_of_iso ((shiftFunctor _ c).mapIso (e₂ ≪≫ e₃.symm))
    ((hasPerverseDegrees_of_inverseImage ((HasPerverseDegrees ℓ).prop_of_iso e₁.symm
      hX)).inverseImage_shift hχ' hc)

/-- The inverse image of a perverse complex is perverse after a shift. -/
theorem isPerverse_inverseImage [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {K : Adic.RationalComplex T F E} (hK : Adic.IsPerverse K) :
    Adic.IsPerverse (((complexInverseImage F hφ E).obj K)⟦c⟧) := by
  rw [isPerverse_eq] at hK ⊢
  refine hasLattice_shift (P := fun L ↦ ∀ L', (L⟦c⟧ ≅ L') → _) (fun h e ↦ h _ e)
    (hasLattice_inverseImage hφ (fun L hL L' i ↦ ?_) hK)
  let I := (adicι S F E).mapDerivedPlus
  let G := (Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E)).mapDerivedPlus
  let e : adicInverseImage F hφ E ⋙ adicι S F E ≅
    adicι T F E ⋙ Weil.inverseImage F hφ (IntegerRing E) := .refl _
  exact (HasPerverseDegrees ℓ).prop_of_iso ((G.commShiftIso c).symm.app _ ≪≫ G.mapIso
    ((shiftFunctor _ c).mapIso ((derivedSquare e).symm.app L) ≪≫ (I.commShiftIso c).symm.app _ ≪≫
      I.mapIso i)) (hasPerverseDegrees_fromSpace_inverseImage hφ h hc hL)

omit hφ' h hc in
/-- The inverse image of a perverse complex under an isomorphism is perverse. -/
theorem isPerverse_inverseImage_of_isIsomorphism [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (hφ' : IsIsomorphism φ) {K : Adic.RationalComplex T F E} (hK : Adic.IsPerverse K) :
    Adic.IsPerverse (((complexInverseImage F hφ E).obj K)⟦(0 : ℤ)⟧) :=
  have : Fact φ.IsEquivalence := ⟨hφ'.isEquivalence⟩
  isPerverse_inverseImage hφ (ψ := inverseMap hφ')
    (fun A _ _ ↦ (MulEquiv.ofBijective _ (hφ' A).1).symm_apply_apply)
      (Map.hasRelativeDim_toKernelStack_inverseMap hφ') hK

end FurtherNotions.WebsterWilliamson
