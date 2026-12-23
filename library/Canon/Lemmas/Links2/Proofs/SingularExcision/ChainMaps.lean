import Canon.Models.LocalHomologyLimit
import Canon.Published2.SingularExcision

/-!
# The chain maps of excision

The proofs of excision use the map of relative singular chains of a map of pairs, which is the
official one. For subspaces `A` and `B` of a space `X` they also use the map of quotient complexes
`S_*(B) / S_*(A ∩ B) → S_*(A + B) / S_*(A)`. Here `S_*(A + B)` consists of the chains on the
singular simplices that lie in `A` or in `B`. Officially it is the sum of the subcomplexes `S_*(A)`
and `S_*(B)` of `S_*(X)`.

## Main results

* `Published2.Links.SingularExcision.relMap_eq`: the maps of relative singular chains agree.
* `Published2.Links.SingularExcision.relToSmallRel_comp`: the maps of quotient complexes agree.
-/

universe v u w

open CategoryTheory Limits AlgebraicTopology SingularExcision Published2.SingularExcision

noncomputable section

namespace Published2.Links.SingularExcision

section Pairs

variable (R : Type u) [CommRing R]

/-- The map of relative singular chains of a map of pairs is the official one. -/
theorem relMap_eq {P Q : TopPair.{u}} (f : P ⟶ Q) : relMap R f = relativeChainMap R f :=
  rfl

/-- The map `S_*(X, A) → S_*(X, B)` for `A ⊆ B` is the official map of relative singular chains. -/
theorem relMap_pairIncl {X : TopCat.{u}} {A B : Set X} (h : A ⊆ B) :
    LocalHomologyLimit.relMap R h = relativeChainMap R (LocalHomologyLimit.pairIncl h) :=
  rfl

end Pairs

section Quotients

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (M : C)
  {X : TopCat.{u}} (A B : Set X)

/-- The functor of singular chains with coefficients in `M`. -/
abbrev singularChains : TopCat.{u} ⥤ ChainComplex C ℕ := (singularChainComplexFunctor C).obj M

instance : Mono ((singularChains M).map (subspaceι A)) :=
  mono_chainsIncl M X A

/-- The chains of a subspace are a subcomplex of the chains of the space. -/
def chainsIso : (singularChains M).obj (TopCat.of A) ≅ (chains M A : ChainComplex C ℕ) :=
  Subobject.isoOfMkEq ((singularChains M).map (subspaceι A)) _ (imageSubobject_mono _).symm

theorem chainsIso_hom_arrow :
    (chainsIso M A).hom ≫ (chains M A).arrow = (singularChains M).map (subspaceι A) :=
  Subobject.ofMkLE_arrow _

/-- The chains of `A ∩ B`, as a subspace of `B`, are a subcomplex of the chains of the space. -/
def interIso : (singularChains M).obj (TopCat.of (interIn X A B)) ≅
    (chains M (A ∩ B) : ChainComplex C ℕ) :=
  (singularChains M).mapIso (TopCat.isoOfHomeo (Y := TopCat.of (A ∩ B : Set X))
    ⟨⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun _ => rfl, fun _ => rfl⟩,
      by fun_prop, by fun_prop⟩) ≪≫ chainsIso M (A ∩ B)

theorem interIso_hom_arrow : (interIso M A B).hom ≫ (chains M (A ∩ B)).arrow =
    (singularChains M).map (subspaceι (interIn X A B)) ≫ (singularChains M).map (subspaceι B) := by
  rw [interIso, Iso.trans_hom, Category.assoc, chainsIso_hom_arrow, Functor.mapIso_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The complex of the chains on the simplices that lie in `A` or in `B`. -/
abbrev smallChains : ChainComplex C ℕ := (smallSSet X A B).chainComplex M

/-- The chains on the simplices that lie in `A` or in `B`, among all chains. -/
abbrev smallι : smallChains M A B ⟶ (singularChains M).obj X := smallChainsι M X A B

/-- The chains of `A`, among those on the simplices that lie in `A` or in `B`. -/
abbrev smallInl : (singularChains M).obj (TopCat.of A) ⟶ smallChains M A B := chainsInl M X A B

/-- The chains of `B`, among those on the simplices that lie in `A` or in `B`. -/
abbrev smallInr : (singularChains M).obj (TopCat.of B) ⟶ smallChains M A B := chainsInr M X A B

theorem smallInl_smallι : smallInl M A B ≫ smallι M A B = (singularChains M).map (subspaceι A) :=
  chainsInl_comp_smallChainsι M X A B

theorem smallInr_smallι : smallInr M A B ≫ smallι M A B = (singularChains M).map (subspaceι B) :=
  chainsInr_comp_smallChainsι M X A B

instance : Mono (smallι M A B) :=
  mono_chainComplexMap M _ fun _ => Subtype.val_injective

/-- The chains on the simplices that lie in `A` or in `B` are the sum of those of `A` and of `B`. -/
theorem mk_smallι : Subobject.mk (smallι M A B) = chains M A ⊔ chains M B := by
  have hP : IsPushout ((singularChains M).map (subspaceι (interIn X A B)))
      ((singularChains M).map (interι X A B)) (smallInr M A B) (smallInl M A B) :=
    (isUnionSquare_smallSSet X A B).isPushout_chainComplexMap M
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · let P := chains M A ⊔ chains M B
    refine Subobject.mk_le_of_comm (hP.desc ((chainsIso M B).hom ≫ Subobject.ofLE _ P le_sup_right)
      ((chainsIso M A).hom ≫ Subobject.ofLE _ P le_sup_left) ?_) (hP.hom_ext ?_ ?_)
    · rw [← cancel_mono P.arrow]
      simp only [Category.assoc, Subobject.ofLE_arrow, chainsIso_hom_arrow]
      exact chainsInter_comp_chainsIncl M X A B
    · rw [hP.inl_desc_assoc, Category.assoc, Subobject.ofLE_arrow, chainsIso_hom_arrow,
        smallInr_smallι]
    · rw [hP.inr_desc_assoc, Category.assoc, Subobject.ofLE_arrow, chainsIso_hom_arrow,
        smallInl_smallι]
  · exact Subobject.le_mk_of_comm ((chainsIso M A).inv ≫ smallInl M A B) (by
      rw [Category.assoc, Iso.inv_comp_eq, chainsIso_hom_arrow, smallInl_smallι])
  · exact Subobject.le_mk_of_comm ((chainsIso M B).inv ≫ smallInr M A B) (by
      rw [Category.assoc, Iso.inv_comp_eq, chainsIso_hom_arrow, smallInr_smallι])

/-- The chains on the simplices that lie in `A` or in `B` are the sum of the subcomplexes of the
chains of `A` and of `B`. -/
def smallIso : smallChains M A B ≅ ((chains M A ⊔ chains M B : Subobject _) : ChainComplex C ℕ) :=
  Subobject.isoOfMkEq (smallι M A B) _ (mk_smallι M A B)

theorem smallIso_hom_arrow :
    (smallIso M A B).hom ≫ (chains M A ⊔ chains M B).arrow = smallι M A B :=
  Subobject.ofMkLE_arrow _

/-- The quotient complex `S_*(B) / S_*(A ∩ B)` of the proofs is the official one. -/
def quotientInterIso : cokernel ((singularChains M).map (subspaceι (interIn X A B))) ≅
    cokernel ((chains M (A ∩ B)).ofLE (chains M B) (chains_mono M Set.inter_subset_right)) :=
  cokernel.mapIso _ _ (interIso M A B) (chainsIso M B) (by
    rw [← cancel_mono (chains M B).arrow, Category.assoc, Category.assoc, chainsIso_hom_arrow,
      Subobject.ofLE_arrow, interIso_hom_arrow])

/-- The quotient complex `S_*(A + B) / S_*(A)` of the proofs is the official one. -/
def quotientSumIso : cokernel (smallInl M A B) ≅
    cokernel ((chains M A).ofLE (chains M A ⊔ chains M B) le_sup_left) :=
  cokernel.mapIso _ _ (chainsIso M A) (smallIso M A B) (by
    rw [← cancel_mono (chains M A ⊔ chains M B).arrow, Category.assoc, Category.assoc,
      smallIso_hom_arrow, Subobject.ofLE_arrow, chainsIso_hom_arrow, smallInl_smallι])

/-- **The map of quotient complexes.**  The map `S_*(B) / S_*(A ∩ B) → S_*(A + B) / S_*(A)` of the
proofs is the official one. -/
theorem relToSmallRel_comp : relToSmallRel M X A B ≫ (quotientSumIso M A B).hom =
    (quotientInterIso M A B).hom ≫ quotientMap M A B := by
  have h₁ : cokernel.π ((singularChains M).map (subspaceι (interIn X A B))) ≫
      relToSmallRel M X A B = smallInr M A B ≫ cokernel.π (smallInl M A B) :=
    cokernel.π_desc _ _ _
  have h₂ : smallInr M A B ≫ (smallIso M A B).hom =
      (chainsIso M B).hom ≫ (chains M B).ofLE (chains M A ⊔ chains M B) le_sup_right := by
    rw [← cancel_mono (chains M A ⊔ chains M B).arrow, Category.assoc, Category.assoc,
      smallIso_hom_arrow, Subobject.ofLE_arrow, chainsIso_hom_arrow, smallInr_smallι]
  refine (cancel_epi (cokernel.π ((singularChains M).map (subspaceι (interIn X A B))))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (quotientSumIso M A B).hom) h₁).trans ?_)
  simp [quotientSumIso, quotientInterIso, quotientMap, reassoc_of% h₂]

end Quotients

end Published2.Links.SingularExcision

end
