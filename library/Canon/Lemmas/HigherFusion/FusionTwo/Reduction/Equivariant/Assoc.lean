/-
The associativity equivalence of equivariant objects.
-/
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocNaturality

/-!
# The associativity of the action on equivariant objects

* `HigherFusion.Reduction.ModuleMerge.assocTrans`: the transformation.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The associativity as a transformation between the two iterated actions. -/
def assocTrans : (MC.tensor.prod (Pseudofunctor.id W.mergeData.Equivariant)).comp W.act ⟶
    (Prod.reassoc C C W.mergeData.Equivariant).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod W.act).comp W.act) where
  app p := ⟨W.assocPointed p.1.1 p.1.2 p.2.toPointed, W.mem_assocPointed p.1.1 p.1.2 p.2⟩
  naturality f := MergeData.Equivariant.isoMk
    (Pointed.isoMk (A.assocNat f.1.1 f.1.2 f.2.1.hom) (W.isCompat_assocNat f.1.1 f.1.2 f.2.1))
  naturality_naturality {_ _ f g} η := Pointed.hom₂_ext
    (A.assoc.hom.naturality_naturality (f := f.1 ×ₘ f.2.1.hom) (g := g.1 ×ₘ g.2.1.hom)
      (η.1 ×ₘ η.2.1))
  naturality_id p := Pointed.hom₂_ext (A.assoc.hom.naturality_id (p.1, p.2.obj))
  naturality_comp f g := Pointed.hom₂_ext
    (A.assoc.hom.naturality_comp (f.1 ×ₘ f.2.1.hom) (g.1 ×ₘ g.2.1.hom))

/-- The components are equivalences. -/
theorem isEquivalence_assocTrans_app (p : (C × C) × W.mergeData.Equivariant) :
    Bicategory.IsEquivalence (W.assocTrans.app p) :=
  MergeData.Equivariant.isEquivalence_of_hom _
    ⟨A.assoc.inv.app (p.1, p.2.obj), ⟨modAppIso A.assoc.unit (p.1, p.2.obj)⟩,
      ⟨modAppIso A.assoc.counit (p.1, p.2.obj)⟩⟩

end HigherFusion.Reduction.ModuleMerge
