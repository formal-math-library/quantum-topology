/-
Excision for functors on a class of manifolds.
-/
import Canon.FactorizationHomology.Excision
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic

/-!
# ⊗-excision for a class of manifolds

⊗-excision for a symmetric monoidal functor on the manifolds of a class `P`, in the form of
`FactorizationHomology.IsExcisive`: at a collar-gluing whose pieces and collar belong to the class
the preimages of the disc-like subsets of `[-1, 1]` have the value at the manifold for colimit.

## Main definitions

* `FurtherTheory.GluedHomology.DiscLikeIndex P f`, `FurtherTheory.GluedHomology.preimageCocone P f`:
  the disc-like subsets with preimage in the class, and the cocone of their preimages.
* `FurtherTheory.GluedHomology.IsExcisive P q F`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} (P : ManifoldClass.{u} n) {M : Mfld P} (f : C(M, ℝ))

/-- The disc-like open subsets of `[-1, 1]` whose preimage belongs to the class. -/
def DiscLikeIndex : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // FactorizationHomology.IsExcisive.IsDiscLike U ∧ P.Mem (f ⁻¹' U)}

/-- The disc-like sets with preimage in the class are ordered by inclusion. -/
instance DiscLikeIndex.instCategory : Category.{u} (DiscLikeIndex P f) where
  Hom X Y := ULift.{u} (PLift (X.down.1 ⊆ Y.down.1))
  id _ := ⟨⟨subset_rfl⟩⟩
  comp a b := ⟨⟨a.down.down.trans b.down.down⟩⟩

/-- The diagram of the preimages of the disc-like sets and their inclusions. -/
def preimageFunctor : DiscLikeIndex P f ⥤ Mfld P where
  obj X := ⟨TopCat.of (f ⁻¹' X.down.1), X.down.2.2⟩
  map a := ⟨⟨Set.inclusion (Set.preimage_mono a.down.down), by fun_prop⟩,
    Topology.IsEmbedding.inclusion (Set.preimage_mono a.down.down)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone of the inclusions of the preimages in the manifold. -/
def preimageCocone : Limits.Cocone (preimageFunctor P f) where
  pt := M
  ι :=
    { app := fun _ => ⟨⟨Subtype.val, continuous_subtype_val⟩, Topology.IsEmbedding.subtypeVal⟩
      naturality := fun _ _ _ => rfl }

/-- A symmetric monoidal functor on the manifolds of a class *satisfies ⊗-excision* when it sends
the cocone of preimages of a collar-gluing, with pieces and collar in the class, to a colimit
cocone. -/
def IsExcisive {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
    (F : MfldOp P ⟶ V) : Prop :=
  IsSymMonFunctor (MfldOp.proj P) q F ∧
    ∀ (M : Mfld P) (f : C(M, ℝ)), IsCollarGluing n f → P.Mem (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
      P.Mem (f ⁻¹' Set.Ioc (-1 : ℝ) 1) → P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
      ∃ (h : nerve (DiscLikeIndex P f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
        (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
        h ≫ (underlying q).ι = nerveCocone (preimageCocone P f) ≫ MfldOp.ofNerve P ≫ F ∧
          IsColimitCocone h x

end FurtherTheory.GluedHomology

end
