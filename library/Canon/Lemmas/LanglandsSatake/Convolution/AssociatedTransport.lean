import Canon.Lemmas.LanglandsSatake.Convolution.ComparisonNaturality

/-!
# Associated pairings are carried along maps of modules

Pairings `μ^* M_U → M_P ⊠ M_Q`, `μ^* M_W → M_U ⊠ M_R` and `μ^* M_V → M_Q ⊠ M_R`,
`μ^* M_W' → M_P ⊠ M_V` for the two bracketings of a threefold product are associated along a map
`M_W ⟶ M_W'` when their composites agree.  If the modules `M_U`, `M_V`, `M_W` and `M_W'` are
replaced by isomorphic ones, and the pairings with them, nothing changes.

## Main results

* `LanglandsSatake.IsAssociatedPairings.carry`
* `LanglandsSatake.isAssociatedPairings_iff_of_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod

variable {k : Type u} [Field k] [CharZero k]

variable {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV = prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU NU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV NV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' NW NW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {x : ∀ n, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) n}
  {y : ∀ n, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) n}
  {x' : ∀ n, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) n}
  {y' : ∀ n, Abelian.Ext ((modulePullback μPV).obj MW') (((externalProduct P V).obj MP).obj MV) n}
  {y₁ : ∀ n, Abelian.Ext ((modulePullback μUR).obj NW) (((externalProduct U R).obj NU).obj MR) n}
  {y₁' : ∀ n, Abelian.Ext ((modulePullback μPV).obj NW')
    (((externalProduct P V).obj MP).obj NV) n}
  {α : MW ⟶ MW'} {β : NW ⟶ NW'}

omit [Smooth W.hom] in
/-- The inverse images along the maps of the threefold product of associated pairings are exact. -/
theorem IsAssociatedPairings.exact
    (h : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α) :
    (PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R))) ∧
        PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))) ∧
      (PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR)) ∧
        PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))) ∧
      PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom) ∧
        PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom) := by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := h
  exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩

variable [PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))]
  [PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))]
  [PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom)]
  [PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom)]

set_option maxHeartbeats 1000000 in
/-- **Associated pairings are carried along maps of modules.** -/
theorem IsAssociatedPairings.carry
    (h : IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      x y x' y' α) (i : NU ⟶ MU) (j : NV ⟶ MV) {l : NW ⟶ MW} {l' : NW' ⟶ MW'}
    (hβ : β ≫ l' = l ≫ α)
    (hy : gradedPost y₁ (((externalProduct U R).map i).app MR) =
      gradedPre ((modulePullback μUR).map l) y)
    (hy' : gradedPost y₁' (((externalProduct P V).obj MP).map j) =
      gradedPre ((modulePullback μPV).map l') y') :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      (gradedPre ((modulePullback μPQ).map i) x) y₁ (gradedPre ((modulePullback μQR).map j) x') y₁'
      β := by
  obtain ⟨θ, -, hθ⟩ := SatakeTheory.exists_isPairingPullback_left MU MR μPQ
  obtain ⟨θ', -, hθ'⟩ := SatakeTheory.exists_isPairingPullback_right MP MV μQR
  obtain ⟨γ, hγ, -⟩ := SatakeTheory.existsUnique_isPullbackComposition
    (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW
  obtain ⟨γ', hγ', -⟩ := SatakeTheory.existsUnique_isPullbackComposition
    (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW'
  obtain ⟨γT, hγT, -⟩ := SatakeTheory.existsUnique_isPullbackComposition hμ MW'
  obtain ⟨θ₁, -, hθ₁⟩ := SatakeTheory.exists_isPairingPullback_left NU MR μPQ
  obtain ⟨θ₁', -, hθ₁'⟩ := SatakeTheory.exists_isPairingPullback_right MP NV μQR
  obtain ⟨γ₁, hγ₁, -⟩ := SatakeTheory.existsUnique_isPullbackComposition
    (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) NW
  obtain ⟨γ₁', hγ₁', -⟩ := SatakeTheory.existsUnique_isPullbackComposition
    (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) NW'
  obtain ⟨γT₁, hγT₁, -⟩ := SatakeTheory.existsUnique_isPullbackComposition hμ NW'
  obtain ⟨a, ha, -⟩ := SatakeTheory.existsUnique_isPairingAssociator MP MQ MR
  have e := (SatakeTheory.isAssociatedPairings_iff hθ hθ' hγ hγ' hγT ha).1 h
  refine (SatakeTheory.isAssociatedPairings_iff hθ₁ hθ₁' hγ₁ hγ₁' hγT₁ ha).2 ?_
  exact equation_of_natural (modulePullback (prod.map μPQ (𝟙 R)))
    ((externalProduct (P ⨯ Q) R).flip.obj MR) (modulePullback (prod.map (𝟙 P) μQR))
    ((externalProduct P (Q ⨯ R)).obj MP) (modulePullback (prod.associator P Q R).hom)
    (hγ.natural l hγ₁) (hθ.natural_left i hθ₁) (hγ'.natural l' hγ₁') (hθ'.natural_right j hθ₁')
    (hγT.natural l' hγT₁) (by rw [← Functor.map_comp, ← Functor.map_comp, hβ]) hy hy' e

/-- **Association is preserved by isomorphisms of the modules.** -/
theorem isAssociatedPairings_iff_of_iso (i : NU ⟶ MU) [IsIso i] (j : NV ⟶ MV) [IsIso j]
    {l : NW ⟶ MW} [IsIso l] {l' : NW' ⟶ MW'} [IsIso l'] (hβ : β ≫ l' = l ≫ α)
    (hy : gradedPost y₁ (((externalProduct U R).map i).app MR) =
      gradedPre ((modulePullback μUR).map l) y)
    (hy' : gradedPost y₁' (((externalProduct P V).obj MP).map j) =
      gradedPre ((modulePullback μPV).map l') y') :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
        (gradedPre ((modulePullback μPQ).map i) x) y₁ (gradedPre ((modulePullback μQR).map j) x')
        y₁' β ↔
      IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
        x y x' y' α := by
  refine ⟨fun h => ?_, fun h => h.carry i j hβ hy hy'⟩
  have h' := h.carry (inv i) (inv j) (l := inv l) (l' := inv l') (β := α) (y₁ := y) (y₁' := y')
    (by rw [IsIso.eq_inv_comp, ← Category.assoc, ← hβ, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]) ?_ ?_
  · simpa only [gradedPre_gradedPre, ← Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, gradedPre_id] using h'
  · have e := congrArg (fun z => gradedPost (gradedPre ((modulePullback μUR).map (inv l)) z)
      (((externalProduct U R).map (inv i)).app MR)) hy
    simp only [gradedPre_gradedPost, gradedPost_gradedPost, gradedPre_gradedPre,
      ← Functor.map_comp, ← NatTrans.comp_app, IsIso.hom_inv_id, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, gradedPost_id, gradedPre_id] at e
    exact e.symm
  · have e := congrArg (fun z => gradedPost (gradedPre ((modulePullback μPV).map (inv l')) z)
      (((externalProduct P V).obj MP).map (inv j))) hy'
    simp only [gradedPre_gradedPost, gradedPost_gradedPost, gradedPre_gradedPre,
      ← Functor.map_comp, IsIso.hom_inv_id, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, gradedPost_id, gradedPre_id] at e
    exact e.symm

end LanglandsSatake
