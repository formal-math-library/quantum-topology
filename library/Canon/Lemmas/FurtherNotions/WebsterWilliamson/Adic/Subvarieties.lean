import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Translates

/-!
# Restrictions of equivariant complexes to arbitrary closed subvarieties

Let a variety carry an action of an affine algebraic group. The group need not preserve a closed
subvariety `Z`, but there is a smallest closed subvariety that contains `Z` and that the group
preserves. The restriction of an equivariant complex to `Z` can be computed from the restriction to
this larger subvariety.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_openPreimage_le_iff`: the complement of this subvariety.
* `FurtherNotions.WebsterWilliamson.HasPerverseDegrees.exists_isTorsion_restriction`: the degrees of the
  restriction of a perverse complex to any irreducible closed subvariety.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] {S T : QuotientStack k}

/-- The open substacks with preimage in a given open part have a largest one. -/
theorem exists_openPreimage_le_iff (φ : Map T S) (U : OpenPart T) :
    ∃ V : OpenPart S, ∀ W : OpenPart S, (openPreimage φ W).1 ≤ U.1 ↔ W.1 ≤ V.1 := by
  obtain ⟨V, hV⟩ := exists_openPart_of_forall_field (P := fun L _ _ (x : S.Points L) ↦
    ∃ W : OpenPart S, (openPreimage φ W).1 ≤ U.1 ∧ x ∈ W.1 L)
      (fun L _ _ t x ⟨W, hW, h⟩ ↦ ⟨W, hW, (W.1 L).smul_mem t h⟩) fun A _ _ x ↦ by
    choose I hI using fun W : OpenPart S ↦ W.2 A x
    refine ⟨⨆ (W) (_ : (openPreimage φ W).1 ≤ U.1), I W, fun L _ _ f ↦ ?_⟩
    simp_rw [hI, Ideal.map_iSup]
    refine ⟨fun ⟨W, hW, h⟩ ↦ top_le_iff.1 (h.ge.trans (le_iSup₂_of_le W hW le_rfl)), fun h ↦ ?_⟩
    by_contra! h'
    exact bot_ne_top ((iSup₂_eq_bot.2 fun W hW ↦
      (Ideal.eq_bot_or_top _).resolve_right (h' W hW)).symm.trans h)
  refine ⟨V, fun W ↦ ⟨fun h A _ _ x hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦
    (hV L _).2 ⟨W, h, OpenPart.map f hx⟩, fun h A _ _ x hx ↦
      OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_⟩⟩
  obtain ⟨W', hW', h'⟩ := (hV L (mapPoint f (φ.onPoints x))).1 (OpenPart.map f (h A _ _ hx))
  refine hW' L _ _ (show φ.onPoints _ ∈ W'.1 L from ?_)
  rwa [φ.onPoints_mapPoint]

/-- A closed substack that is contained in another one does not have a larger dimension. -/
theorem _root_.WebsterWilliamson.Adic.IsComplementDim.le {U V : OpenPart S} {d e : ℕ}
    (he : Adic.IsComplementDim V e) (hd : Adic.IsComplementDim U d) (h : U.1 ≤ V.1) : e ≤ d := by
  obtain ⟨X, i, hd⟩ := hd
  obtain ⟨Y, j, he⟩ := he
  rw [Adic.topologicalKrullDim_complement_eq V j i] at he
  have h' : Adic.complement V i ⊆ Adic.complement U i := fun x hx A y hy ↦ hx A y (h A _ _ hy)
  have := (Topology.IsEmbedding.inclusion h').isInducing.topologicalKrullDim_le
  rw [hd, he] at this
  exact_mod_cast this

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- The cohomology sheaves of the restriction of a complex to a closed substack are torsion on an
open part, if those of the restriction to a larger closed substack are. -/
theorem isTorsion_closedPart_of_le {U V W : OpenPart S} (h : U.1 ≤ V.1) {j : ℤ}
    {X : Plus (WeilSystem S F R)} (hX : IsTorsion ℓ ((Weil.closedPart F R U false ⋙
      Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙ Weil.restriction F W R).obj X)) :
    IsTorsion ℓ ((Weil.closedPart F R V false ⋙ Plus.homologyFunctor _ j ⋙
      Weil.closedImage F R V ⋙ Weil.restriction F W R).obj X) := by
  let T := (toSystem S F R).mapDerivedPlus
  let e := (T.objObjPreimageIso X).symm
  have key (U : OpenPart S) : Nonempty ((Plus.homologyFunctor _ j).obj
      ((Charts.closedPart F R U false).obj (T.objPreimage X)) ≅
        closedPartObj (Charts.openSubstack_of_hom F U)
          ((Plus.homologyFunctor _ j).obj (T.objPreimage X))) := by
    let adj := Charts.extensionByZeroAdjunction F R U
    obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R U)
    exact ⟨(homologyRightDerivedIso (cokernel adj.counit) j).app _ ≪≫
      ((isOpenQuotient_toClosedPart _ _).exists_iso (isOpenQuotient_cokernel_π U _)).choose.symm⟩
  let G := Charts.restriction F R W
  let f := closedPartHom (hP := Charts.openSubstack_of_hom F U)
    (hQ := Charts.openSubstack_of_hom F V) (fun _ hp ↦ h _ _ _ hp)
      (𝟙 ((Plus.homologyFunctor _ j).obj (T.objPreimage X)))
  have : Epi f := epi_of_epi_fac ((toClosedPart_closedPartHom _ _).trans (Category.id_comp _))
  have := Functor.preservesEpimorphisms_of_adjunction (Charts.restrictionAdjunction F R W)
  exact (isTorsion_homology_closedPart_iff e).2 (((((isTorsion_homology_closedPart_iff e).1
    hX).of_iso (G.mapIso (key U).some.symm)).of_epi (G.map f)).of_iso (G.mapIso (key V).some))

variable [S.IsAlgebraic]

/-- Let a complex on the quotient of a variety have the degrees of a perverse complex. Then the
restriction of the complex on the variety to any irreducible closed subvariety of dimension `d` has
no cohomology in the degrees above `-d` on a nonempty open part, up to torsion. The group need not
preserve the subvariety. -/
theorem HasPerverseDegrees.exists_isTorsion_restriction
    (hS : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
    {X : Plus (WeilSystem S F R)} (h : HasPerverseDegrees ℓ X) {U : OpenPart S.spaceStack} {d : ℕ}
    (hU : Adic.IsIrreducibleComplement U) (hd : Adic.IsComplementDim U d) :
    ∃ V : OpenPart S.spaceStack, ¬ V.1 ≤ U.1 ∧ ∀ j > -(d : ℤ), IsTorsion ℓ
      ((Weil.closedPart F R U false ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
        Weil.restriction F V R).obj
          ((Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus.obj X)) := by
  obtain ⟨U', hU'⟩ := exists_openPreimage_le_iff S.fromSpace U
  have hle : (openPreimage S.fromSpace U').1 ≤ U.1 := (hU' U').2 le_rfl
  have hirr : Adic.IsIrreducibleComplement U' := by
    refine ⟨fun h ↦ hU.1 (top_le_iff.1 (le_trans (fun A _ _ x _ ↦ ?_) hle)), fun V W h ↦ ?_⟩
    · exact (congrArg (fun P ↦ S.fromSpace.onPoints x ∈ P A) h).mpr trivial
    · rw [← hU', ← hU']
      exact hU.2 _ _ (le_trans (fun A _ _ x hx ↦ h A _ _ hx) hle)
  obtain ⟨m, hm⟩ := hS U' hirr
  have hdm : d ≤ m := hd.le (U := openPreimage S.fromSpace U') hm hle
  obtain ⟨V, hV, h, -⟩ := h U' m hirr hm
  exact ⟨openPreimage S.fromSpace V, fun h' ↦ hV ((hU' V).1 h'), fun j hj ↦
    isTorsion_closedPart_of_le hle ((isTorsion_homology_closedPart_fromSpace_iff X).2
      (h j (by lia)))⟩

end FurtherNotions.WebsterWilliamson
