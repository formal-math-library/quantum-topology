/-
Monoidal isomorphisms between functors of two pairs of variables.
-/
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# Monoidal transformations of functors of two pairs of variables

For monoidal functors `S : A₁ × A₂ ⥤ A`, `T : B₁ × B₂ ⥤ B`, `W : P₁ × P₂ ⥤ P` and
`F₁ : A₁ × B₁ ⥤ P₁`, `F₂ : A₂ × B₂ ⥤ P₂`, `F : A × B ⥤ P`, a transformation from
`W (F₁ (a₁, b₁), F₂ (a₂, b₂))` to `F (S (a₁, a₂), T (b₁, b₂))` is monoidal when it is compatible
with the tensorators and the units.

* `FurtherTheorems.CentreMonoidality.isMonoidal_of_pair`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherTheorems.CentreMonoidality

attribute [local instance] prodFstMonoidal prodSndMonoidal

variable {A₁ A₂ A B₁ B₂ B P₁ P₂ P : Type*} [Category A₁] [MonoidalCategory A₁] [Category A₂]
  [MonoidalCategory A₂] [Category A] [MonoidalCategory A] [Category B₁] [MonoidalCategory B₁]
  [Category B₂] [MonoidalCategory B₂] [Category B] [MonoidalCategory B] [Category P₁]
  [MonoidalCategory P₁] [Category P₂] [MonoidalCategory P₂] [Category P] [MonoidalCategory P]
  {S : A₁ × A₂ ⥤ A} [S.Monoidal] {T : B₁ × B₂ ⥤ B} [T.Monoidal] {W : P₁ × P₂ ⥤ P} [W.Monoidal]
  {F₁ : A₁ × B₁ ⥤ P₁} [F₁.Monoidal] {F₂ : A₂ × B₂ ⥤ P₂} [F₂.Monoidal] {F : A × B ⥤ P} [F.Monoidal]

/-- A transformation of functors of two pairs of variables is monoidal when it is compatible with
the tensorators and the units of the functors. -/
theorem isMonoidal_of_pair
    (θ : F₁.prod F₂ ⋙ W ⟶
      ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S).prod'
        ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T) ⋙ F)
    (hε : ε W ≫ W.map (Prod.mkHom (ε F₁) (ε F₂)) ≫ θ.app (𝟙_ _) =
      ε F ≫ F.map (Prod.mkHom (ε S) (ε T)))
    (hμ : ∀ (p p' : A₁ × B₁) (q q' : A₂ × B₂),
      μ W (F₁.obj p, F₂.obj q) (F₁.obj p', F₂.obj q') ≫
          W.map (Prod.mkHom (μ F₁ p p') (μ F₂ q q')) ≫ θ.app (p ⊗ p', q ⊗ q') =
        (θ.app (p, q) ⊗ₘ θ.app (p', q')) ≫
          μ F (S.obj (p.1, q.1), T.obj (p.2, q.2)) (S.obj (p'.1, q'.1), T.obj (p'.2, q'.2)) ≫
            F.map (Prod.mkHom (μ S (p.1, q.1) (p'.1, q'.1)) (μ T (p.2, q.2) (p'.2, q'.2)))) :
    NatTrans.IsMonoidal θ := by
  let L := (CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S
  let R := (CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T
  refine { unit := ?_, tensor := fun x y => ?_ }
  · refine (Category.assoc _ _ _).trans (hε.trans ?_)
    refine congrArg (fun t => ε F ≫ F.map t) (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (Functor.prod'_ε_fst L R).symm
      exact ((congrArg (fun t => ε S ≫ t) (S.map_id _)).trans (Category.comp_id _)).symm
    · refine Eq.trans ?_ (Functor.prod'_ε_snd L R).symm
      exact ((congrArg (fun t => ε T ≫ t) (T.map_id _)).trans (Category.comp_id _)).symm
  · refine (Category.assoc _ _ _).trans ((hμ x.1 y.1 x.2 y.2).trans ?_)
    refine congrArg (fun t => _ ≫ μ F _ _ ≫ F.map t) (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (Functor.prod'_μ_fst L R x y).symm
      exact ((congrArg (fun t => μ S (x.1.1, x.2.1) (y.1.1, y.2.1) ≫ t) (S.map_id _)).trans
        (Category.comp_id _)).symm
    · refine Eq.trans ?_ (Functor.prod'_μ_snd L R x y).symm
      exact ((congrArg (fun t => μ T (x.1.2, x.2.2) (y.1.2, y.2.2) ≫ t) (T.map_id _)).trans
        (Category.comp_id _)).symm

end FurtherTheorems.CentreMonoidality
