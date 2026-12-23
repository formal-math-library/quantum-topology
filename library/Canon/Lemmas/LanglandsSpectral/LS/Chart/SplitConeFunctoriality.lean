import Canon.Lemmas.DerivedGeometry.Postnikov.LevelUnits
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConeNat
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospanFamily

/-!
# Functoriality of the squares of split extensions

The maps of squares of split extensions respect identities and composites, and so do the maps of
the chains `(T ⊕ N[j]) ⧸ N → C → E` that go around the square from its discrete corner to its
base by the section.

## Main definitions and results

* `LanglandsSpectral.splitConeNat_eq_id`, `LanglandsSpectral.splitConeNat_eq_comp`.
* `LanglandsSpectral.splitChain`, `LanglandsSpectral.splitChainNat`: the chains and their maps.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat

noncomputable section

open DerivedGeometry

namespace LanglandsSpectral

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k]

section Connective

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] {j : ℤ}

/-- The square of a connective split extension is connective. -/
theorem splitCone_connective (hj : 0 ≤ j) (l : WithInitial WalkingCospan) :
    ∀ i < 0, ((coneFunctor (splitSquareZero k T N j).squareCone).obj l).obj.deg i = ⊥ := by
  have h := squareZeroShift_connective k T N hj
  match l with
  | WithInitial.star => exact h
  | WithInitial.of WalkingCospan.left => exact cover_connective _ h
  | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ h
  | WithInitial.of WalkingCospan.one => exact commQuotient_connective _ (cover_connective _ h)

end Connective

variable {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
  [CommRing T''] [Algebra k T''] {N N' N'' : Type u} [AddCommGroup N] [Module k N] [Module T N]
  [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] [AddCommGroup N'] [Module k N']
  [Module T' N'] [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N']
  [AddCommGroup N''] [Module k N''] [Module T'' N''] [Module T''ᵐᵒᵖ N''] [IsCentralScalar T'' N'']
  [IsScalarTower k T'' N'']

/-- Maps of squares along identities are identities. -/
theorem splitConeNat_eq_id (φ : T →ₐ[k] T) (ψ : N →+ N) (hψ : ∀ t x, ψ (t • x) = φ t • ψ x)
    (hφ : ∀ t, φ t = t) (hψ' : ∀ x, ψ x = x) (j : ℤ) : splitConeNat φ ψ hψ j = 𝟙 _ := by
  have h := shiftNat_eq_id φ ψ hψ hφ hψ' j
  refine NatTrans.ext (funext fun x => ?_)
  match x with
  | WithInitial.star => exact h
  | WithInitial.of WalkingCospan.left =>
    exact hom_ext_apply fun z => by
      refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
  | WithInitial.of WalkingCospan.right =>
    exact DGQuotient.hom_ext (hom_ext_apply fun z =>
      congrArg (commQuotientMap _).hom.toAlgHom (apply_eq_of_eq h z))
  | WithInitial.of WalkingCospan.one =>
    refine DGQuotient.hom_ext (hom_ext_apply fun z => congrArg
      (splitSquareZero k _ _ j).toBase.hom.toAlgHom ?_)
    refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _

/-- Maps of squares compose. -/
theorem splitConeNat_eq_comp {φ : T →ₐ[k] T'} {φ' : T' →ₐ[k] T''} {φ'' : T →ₐ[k] T''}
    {ψ : N →+ N'} {ψ' : N' →+ N''} {ψ'' : N →+ N''} (hψ : ∀ t x, ψ (t • x) = φ t • ψ x)
    (hψ' : ∀ t x, ψ' (t • x) = φ' t • ψ' x) (hψ'' : ∀ t x, ψ'' (t • x) = φ'' t • ψ'' x)
    (hφc : ∀ t, φ'' t = φ' (φ t)) (hψc : ∀ x, ψ'' x = ψ' (ψ x)) (j : ℤ) :
    splitConeNat φ'' ψ'' hψ'' j = splitConeNat φ ψ hψ j ≫ splitConeNat φ' ψ' hψ' j := by
  have h := shiftNat_eq_comp hψ hψ' hψ'' hφc hψc j
  refine NatTrans.ext (funext fun x => ?_)
  match x with
  | WithInitial.star => exact h
  | WithInitial.of WalkingCospan.left =>
    exact hom_ext_apply fun z => by
      refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
  | WithInitial.of WalkingCospan.right =>
    exact DGQuotient.hom_ext (hom_ext_apply fun z =>
      congrArg (commQuotientMap _).hom.toAlgHom (apply_eq_of_eq h z))
  | WithInitial.of WalkingCospan.one =>
    refine DGQuotient.hom_ext (hom_ext_apply fun z => congrArg
      (splitSquareZero k _ _ j).toBase.hom.toAlgHom ?_)
    refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _

/-- The sections commute with the maps of split extensions. -/
theorem splitSection_shiftNat (φ : T →ₐ[k] T') (ψ : N →+ N')
    (hψ : ∀ t x, ψ (t • x) = φ t • ψ x) (j : ℤ) :
    splitSection k T N j ≫ shiftNat φ ψ hψ j =
      quotientNat _ _ _ (map_mem_shiftIdeal φ ψ hψ j) ≫ splitSection k T' N' j := by
  refine DGQuotient.hom_ext (hom_ext_apply fun (x : TrivSqZeroExt T N) => ?_)
  show extensionMap φ ψ hψ (inl x.fst) = inl (TrivSqZeroExt.fst (extensionMap φ ψ hψ x))
  exact TrivSqZeroExt.ext (by simp) (by simp)

variable (k T N) in
/-- **The chain from the discrete corner around the square to its base.** -/
abbrev splitChain (j : ℤ) : ComposableArrows (CommDGAlgCat.{u} k) 2 :=
  ComposableArrows.mk₂ (splitSection k T N j ≫ (splitSquareZero k T N j).incl)
    (splitSquareZero k T N j).toBase

/-- The map of chains. -/
def splitChainNat (φ : T →ₐ[k] T') (ψ : N →+ N') (hψ : ∀ t x, ψ (t • x) = φ t • ψ x) (j : ℤ) :
    splitChain k T N j ⟶ splitChain k T' N' j :=
  ComposableArrows.homMk₂ ((splitConeNat φ ψ hψ j).app (WithInitial.of WalkingCospan.right))
    ((splitConeNat φ ψ hψ j).app (WithInitial.of WalkingCospan.left))
    ((splitConeNat φ ψ hψ j).app (WithInitial.of WalkingCospan.one))
    (by
      show (splitSection k T N j ≫ (splitSquareZero k T N j).incl) ≫ splitCoverNat φ ψ hψ j =
        quotientNat _ _ _ (map_mem_shiftIdeal φ ψ hψ j) ≫
          splitSection k T' N' j ≫ (splitSquareZero k T' N' j).incl
      exact (Category.assoc _ _ _).trans ((congrArg (splitSection k T N j ≫ ·)
        (incl_coverNat _ (map_mem_shiftIdeal φ ψ hψ j))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (splitSquareZero k T' N' j).incl)
            (splitSection_shiftNat φ ψ hψ j)).trans (Category.assoc _ _ _)))))
    (toBase_baseNat _ (map_mem_shiftIdeal φ ψ hψ j) (map_mem_shiftIdeal φ ψ hψ j))

/-- Maps of chains along identities are identities. -/
theorem splitChainNat_eq_id (φ : T →ₐ[k] T) (ψ : N →+ N) (hψ : ∀ t x, ψ (t • x) = φ t • ψ x)
    (hφ : ∀ t, φ t = t) (hψ' : ∀ x, ψ x = x) (j : ℤ) : splitChainNat φ ψ hψ j = 𝟙 _ := by
  have h := splitConeNat_eq_id φ ψ hψ hφ hψ' j
  exact ComposableArrows.hom_ext₂ (congr_app h (WithInitial.of WalkingCospan.right))
    (congr_app h (WithInitial.of WalkingCospan.left))
    (congr_app h (WithInitial.of WalkingCospan.one))

/-- Maps of chains compose. -/
theorem splitChainNat_eq_comp {φ : T →ₐ[k] T'} {φ' : T' →ₐ[k] T''} {φ'' : T →ₐ[k] T''}
    {ψ : N →+ N'} {ψ' : N' →+ N''} {ψ'' : N →+ N''} (hψ : ∀ t x, ψ (t • x) = φ t • ψ x)
    (hψ' : ∀ t x, ψ' (t • x) = φ' t • ψ' x) (hψ'' : ∀ t x, ψ'' (t • x) = φ'' t • ψ'' x)
    (hφc : ∀ t, φ'' t = φ' (φ t)) (hψc : ∀ x, ψ'' x = ψ' (ψ x)) (j : ℤ) :
    splitChainNat φ'' ψ'' hψ'' j = splitChainNat φ ψ hψ j ≫ splitChainNat φ' ψ' hψ' j := by
  have h := splitConeNat_eq_comp hψ hψ' hψ'' hφc hψc j
  exact ComposableArrows.hom_ext₂ (congr_app h (WithInitial.of WalkingCospan.right))
    (congr_app h (WithInitial.of WalkingCospan.left))
    (congr_app h (WithInitial.of WalkingCospan.one))

end LanglandsSpectral

end
