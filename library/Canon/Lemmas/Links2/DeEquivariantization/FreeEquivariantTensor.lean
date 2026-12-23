import Canon.Published2.DeEquivariantization.FreeEquivariant
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# The tensor comparisons of free modules are equivariant
-/

open CategoryTheory MonoidalCategory TensorCat

universe v₁ u₁ u

namespace Published2.DeEquivariantization

open FreeModule

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

omit [MonoidalCategory D] [IsIdempotentComplete D] in
/-- Two composites out of an object that both reduce to the same morphism. -/
theorem comp_comp_eq {W F P E Q : D} {a : W ⟶ F} {d : F ⟶ P} {b : W ⟶ E} {m : E ⟶ P} {t : P ⟶ Q}
    {m' : E ⟶ Q} {v : Q ⟶ P} {r : E ⟶ E} {r' : F ⟶ F} (had : a ≫ d = b ≫ m) (hmt : m ≫ t = m')
    (hmv : m' ≫ v = r ≫ m) (hbr : b ≫ r = b) (har : a ≫ r' = a) :
    a ≫ d ≫ t ≫ v = a ≫ r' ≫ d := by
  rw [reassoc_of% had, reassoc_of% hmt, hmv, reassoc_of% hbr, reassoc_of% har, had]

/-- The unit comparison of a translation lies over the identity. -/
theorem epsilon_eta (g : G) :
    Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
        (Functor.OplaxMonoidal.η (T.deEquivAction.F g)).hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) := by
  have h1 : Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
        (Functor.LaxMonoidal.ε (T.deEquivAction.F g)).hom =
      Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) :=
    (T.tensorCategory_spec.2.1 g).1
  have h2 := congrArg Mod.Hom.hom (Functor.Monoidal.εIso (T.deEquivAction.F g)).hom_inv_id
  exact (congrArg (· ≫ _) h1).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _)))

/-- The tensor comparison of a translation lies over the identity. -/
theorem mu_delta (g : G) (M N : Mod D T.regularAlgebra.X) :
    Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X) M N ≫
        (Functor.OplaxMonoidal.δ (T.deEquivAction.F g) M N).hom =
      Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X)
        ((T.translationFunctor g).obj M) ((T.translationFunctor g).obj N) := by
  have h1 : Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X)
        ((T.translationFunctor g).obj M) ((T.translationFunctor g).obj N) ≫
      (Functor.LaxMonoidal.μ (T.deEquivAction.F g) M N).hom =
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X) M N :=
    (T.tensorCategory_spec.2.1 g).2 M N
  have h2 := congrArg Mod.Hom.hom (Functor.Monoidal.μIso (T.deEquivAction.F g) M N).hom_inv_id
  exact (congrArg (· ≫ _) h1).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _)))

/-- The unit comparison of the free module functor is equivariant. -/
theorem isHom_eta :
    letI := oplaxMonoidal T
    Equivariant.IsHom ((freeEquivariant T).obj (𝟙_ D)) (𝟙_ (Equivariant T.deEquivAction))
      (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)) := by
  let _ := oplaxMonoidal T
  intro g
  refine translation_hom_ext T g (𝟙_ D) _ _ ?_
  have e : freeUnit T.regularAlgebra.X (𝟙_ D) ≫
      (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)).hom =
        Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) :=
    ((adjunction T.regularAlgebra.X).homEquiv (𝟙_ D) _).apply_symm_apply _
  have l := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (Functor.OplaxMonoidal.η (T.deEquivAction.F g)).hom) e).trans (epsilon_eta T g))
  have r := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)).hom)
      (freeUnit_translation T g (𝟙_ D))).trans e)
  exact l.trans r.symm

/-- The tensor comparison of the free module functor is equivariant. -/
theorem isHom_delta (X Y : D) :
    letI := oplaxMonoidal T
    Equivariant.IsHom ((freeEquivariant T).obj (X ⊗ Y))
      ((freeEquivariant T).obj X ⊗ (freeEquivariant T).obj Y)
      (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y) := by
  let _ := oplaxMonoidal T
  intro g
  refine translation_hom_ext T g (X ⊗ Y) _ _ ?_
  have e : freeUnit T.regularAlgebra.X (X ⊗ Y) ≫
      (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y).hom =
        (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
          Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X)
            ((freeLeft T.regularAlgebra.X).obj X) ((freeLeft T.regularAlgebra.X).obj Y) :=
    ((adjunction T.regularAlgebra.X).homEquiv (X ⊗ Y) _).apply_symm_apply _
  have n : Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X)
        ((T.translationFunctor g).obj ((freeLeft T.regularAlgebra.X).obj X))
        ((T.translationFunctor g).obj ((freeLeft T.regularAlgebra.X).obj Y)) ≫
          ((freeTranslation T g X).hom ⊗ₘ (freeTranslation T g Y).hom).hom =
      ((T.regularTranslation g).hom ▷ X ⊗ₘ (T.regularTranslation g).hom ▷ Y) ≫
        Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X)
          ((freeLeft T.regularAlgebra.X).obj X) ((freeLeft T.regularAlgebra.X).obj Y) :=
    (Functor.LaxMonoidal.μ_natural (Mod.forget (D := D) T.regularAlgebra.X)
      (freeTranslation T g X).hom (freeTranslation T g Y).hom).symm
  have u : (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
      ((T.regularTranslation g).hom ▷ X ⊗ₘ (T.regularTranslation g).hom ▷ Y) =
        (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) := by
    rw [tensorHom_comp_tensorHom, freeUnit_translation, freeUnit_translation]
  exact comp_comp_eq e (mu_delta T g _ _) n u (freeUnit_translation T g (X ⊗ Y))

end Published2.DeEquivariantization
