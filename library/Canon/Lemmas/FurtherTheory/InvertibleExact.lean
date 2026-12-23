/-
Invertible bimodule categories over finite tensor categories are exact module categories.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.ActionExact
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionExact
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Invertible bimodule categories are exact

Let `M ⊠_C N` and `N ⊠_C M` both be `C`. Some pure tensor `y ⊠ n` with `y` projective maps onto
the unit of `C`; write `q` for its image. By associativity `q ⊙ m` is carried by an equivalence
to `y ⊙ (n ⊠ m)`, which is projective as `y` is, so `P ⊙ m`, a retract of `P ⊙ (q ⊙ m)` for
projective `P`, is projective.

* `FurtherTheory.isExactModuleCategory_of_isInvertible`: no semisimplicity is assumed.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- Acting on the right keeps a projective object projective. -/
theorem projective_actionObjRight (M : FinBimodCat k C C) {y : M.carrier} (hy : Projective y)
    (c : C.carrier) : Projective (y ⊙ᵣ c) := by
  obtain ⟨_⟩ := C.rigid
  let _ := MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
  let _ : RigidCategory C.carrierᴹᵒᵖ :=
    { toRightRigidCategory := rightRigidCategoryMop C.carrier
      toLeftRigidCategory := leftRigidCategoryMop C.carrier }
  exact Ostrik.projective_actionObj (B := C.carrierᴹᵒᵖ) (q := y) (mop c)

/-- An invertible bimodule category over a finite tensor category is an exact module category
for its left action. -/
theorem isExactModuleCategory_of_isInvertible {M : FinBimodCat k C C} (hM : M.IsInvertible) :
    IsExactModuleCategory k C.carrier M.carrier := by
  obtain ⟨N, ⟨cP⟩, ⟨cQ⟩⟩ := hM
  obtain ⟨_⟩ := C.rigid
  obtain ⟨a, a', ⟨-, -, -, -, e, -⟩, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.Composite.exists_isAssociator cP
    (FinBimodCat.Composite.leftUnit M) cQ (FinBimodCat.Composite.rightUnit M)
  obtain ⟨y₀, n, π₀, hπ⟩ := cP.exists_epi_pure (𝟙_ C.carrier : (FinBimodCat.regular C).carrier)
  have := M.isFiniteAbelian.enoughProjectives
  let G : M.carrier ⥤ C.carrier := cP.functor.functor.flip.obj n
  have : PreservesFiniteColimits G := (cP.functor.isRightExactBilinear.2 n).2.2
  let π : G.obj (Projective.over y₀) ⟶ 𝟙_ C.carrier := G.map (Projective.π y₀) ≫ π₀
  have : G.PreservesEpimorphisms := preservesEpimorphisms_of_preservesColimitsOfShape G
  have : Epi π := @epi_comp _ _ _ _ _ _ (G.map_epi (Projective.π y₀)) _ hπ
  have hq : ∀ m : M.carrier, Projective (G.obj (Projective.over y₀) ⊙ₗ m) := by
    intro m
    have : a.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' a'.toFunctor
      (FinBimodCat.toFunctorIso η₁).symm (FinBimodCat.toFunctorIso η₂)
    refine (Equivalence.map_projective_iff a.toFunctor.asEquivalence _).1 ?_
    exact Projective.of_iso (e (Projective.over y₀) n m).symm
      (projective_actionObjRight M (Projective.projective_over y₀) _)
  have := actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  have := M.isFiniteAbelian.toIsLocallyFinite
  refine
    { preservesFiniteLimits_actionRight := fun m =>
        C.preservesFiniteLimits_leftAction_flip_obj M.isFiniteAbelian.abelian
          M.leftAction_bilinear m
      preservesFiniteColimits_actionRight := fun m => (M.leftAction_bilinear.2 m).2.2
      projective_actionObj := fun P m hP => ?_ }
  have : Projective (G.obj (Projective.over y₀) ⊙ₗ m) := hq m
  have hPq : Projective (P ⊙ₗ (G.obj (Projective.over y₀) ⊙ₗ m)) :=
    Ostrik.projective_actionObj (B := C.carrier) (q := G.obj (Projective.over y₀) ⊙ₗ m) P
  have : Epi (P ◁ π) := by
    have := (tensorLeftAdjunction (ᘁP) P).leftAdjoint_preservesColimits.{0, 0}
    have : (tensorLeft P).PreservesEpimorphisms :=
      preservesEpimorphisms_of_preservesColimitsOfShape (tensorLeft P)
    exact inferInstanceAs (Epi ((tensorLeft P).map π))
  have : Epi (P ◁ π ≫ (ρ_ P).hom) := inferInstance
  let s : P ⟶ P ⊗ G.obj (Projective.over y₀) :=
    Projective.factorThru (𝟙 P) (P ◁ π ≫ (ρ_ P).hom)
  let r : Retract (P ⊙ₗ m) (P ⊙ₗ (G.obj (Projective.over y₀) ⊙ₗ m)) :=
    (Retract.map { i := s, r := P ◁ π ≫ (ρ_ P).hom, retract := Projective.factorThru_comp _ _ }
      (MonoidalLeftAction.actionRight C.carrier m)).trans
      (Retract.ofIso (MonoidalLeftAction.actionAssocIso P _ m))
  exact r.projective

end FurtherTheory

end
