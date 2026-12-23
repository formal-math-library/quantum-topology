import Canon.Published3.Frobenius.KnowledgeableEvaluation

/-!
# Evaluation at a free knowledgeable Frobenius algebra

If a knowledgeable Frobenius algebra generates its symmetric monoidal category freely, evaluation at
it is an equivalence from the symmetric monoidal functors to the knowledgeable Frobenius algebras of
the target.

## Main definitions

* `Published3.KnowledgeableFrobenius.isoMk`: an isomorphism from its two components.
* `Published3.KnowledgeableFrobenius.isoA`, `Published3.KnowledgeableFrobenius.isoC`: the components
  of an isomorphism.

## Main statement

* `Published3.KnowledgeableFrobenius.isEquivalence_evaluation`.
-/

open CategoryTheory MonoidalCategory

universe v v' u u'

namespace Published3.KnowledgeableFrobenius

/-- Isomorphisms of the underlying objects that respect the ten structure maps give an isomorphism
of knowledgeable Frobenius algebras. -/
def isoMk {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V]
    {P Q : KnowledgeableFrobenius V} (a : P.A ≅ Q.A) (c : P.C ≅ Q.C)
    [IsFrobeniusHom a.hom] [IsFrobeniusHom c.hom] (h : P.ι ≫ a.hom = c.hom ≫ Q.ι)
    (h' : P.ιStar ≫ c.hom = a.hom ≫ Q.ιStar) : P ≅ Q where
  hom := { homA := a.hom, homC := c.hom, ι_comm := h, ιStar_comm := h' }
  inv :=
    { homA := a.inv
      homC := c.inv
      isFrobeniusHomA := {}
      isFrobeniusHomC := {}
      ι_comm := by rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
      ιStar_comm := by rw [Iso.comp_inv_eq, Category.assoc, h', Iso.inv_hom_id_assoc] }
  hom_inv_id := KnowledgeableFrobenius.Hom.ext a.hom_inv_id c.hom_inv_id
  inv_hom_id := KnowledgeableFrobenius.Hom.ext a.inv_hom_id c.inv_hom_id

/-- The isomorphism of the open parts. -/
@[simps]
def isoA {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V]
    {P Q : KnowledgeableFrobenius V} (e : P ≅ Q) : P.A ≅ Q.A where
  hom := e.hom.homA
  inv := e.inv.homA
  hom_inv_id := congrArg KnowledgeableFrobenius.Hom.homA e.hom_inv_id
  inv_hom_id := congrArg KnowledgeableFrobenius.Hom.homA e.inv_hom_id

/-- The isomorphism of the closed parts. -/
@[simps]
def isoC {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V]
    {P Q : KnowledgeableFrobenius V} (e : P ≅ Q) : P.C ≅ Q.C where
  hom := e.hom.homC
  inv := e.inv.homC
  hom_inv_id := congrArg KnowledgeableFrobenius.Hom.homC e.hom_inv_id
  inv_hom_id := congrArg KnowledgeableFrobenius.Hom.homC e.inv_hom_id

attribute [local instance] FrobeniusObj.map in
/-- Evaluation at a free knowledgeable Frobenius algebra is an equivalence. -/
theorem isEquivalence_evaluation {X : Type u} [Category.{v} X] [MonoidalCategory X]
    [SymmetricCategory X] {P : KnowledgeableFrobenius X}
    (h : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{v, u, v', u'} P)
    (V : Type u') [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V] :
    (evaluation V P).IsEquivalence := by
  have hff (F G : BraidedFunctor X V) (g : (evaluation V P).obj F ⟶ (evaluation V P).obj G) :
      ∃! t : F ⟶ G, (evaluation V P).map t = g := by
    obtain ⟨t, ⟨ht, h₁, h₂⟩, hu⟩ := @h.existsUnique_natTrans V _ _ _ F.toFunctor G.toFunctor _ _
      g.homA g.homC g.isFrobeniusHomA.toIsMonHom g.isFrobeniusHomA.toIsComonHom
      g.isFrobeniusHomC.toIsMonHom g.isFrobeniusHomC.toIsComonHom g.ι_comm g.ιStar_comm
    exact ⟨⟨t, ht⟩, KnowledgeableFrobenius.Hom.ext h₁ h₂, fun s hs => BraidedFunctor.Hom.ext
      (hu s.hom ⟨s.isMonoidal, congrArg KnowledgeableFrobenius.Hom.homA hs,
        congrArg KnowledgeableFrobenius.Hom.homC hs⟩)⟩
  exact
    { faithful := ⟨fun {F G} s t hst => (hff F G _).unique hst rfl⟩
      full := ⟨fun {F G} g => (hff F G g).exists⟩
      essSurj := ⟨fun Q => by
        obtain ⟨F, hF, eA, eC, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.exists_functor V Q
        exact ⟨⟨F, hF⟩, ⟨@isoMk V _ _ _ (map F P) Q eA eC
          (@IsFrobeniusHom.mk _ _ _ _ _ (FrobeniusObj.map F P.A) _ _ h₁ h₂)
          (@IsFrobeniusHom.mk _ _ _ _ _ (FrobeniusObj.map F P.C) _ _ h₃ h₄) h₅ h₆⟩⟩⟩ }

end Published3.KnowledgeableFrobenius
