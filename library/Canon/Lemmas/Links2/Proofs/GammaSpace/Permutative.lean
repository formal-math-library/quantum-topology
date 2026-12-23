/-
Sum diagrams in symmetric monoidal categories and in permutative categories.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative
import Canon.Lemmas.Links2.GammaCategory.SumDiagram
import Mathlib.CategoryTheory.IsoCat

/-!
# Sum diagrams in permutative categories

The proofs use the Γ-category of a permutative category, with values at all finite pointed sets.  At
the pointed sets `⟨m⟩` it is the Γ-category of the symmetric monoidal category.

## Main result

* `Published2.SumDiagram.gammaCategoryIso`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat

namespace Published2.SumDiagram

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The pointed sets `⟨m⟩ = {0, …, m}` of Segal's category among all finite pointed sets. -/
def pointedSet : SegalGamma ⥤ FinBasedSet :=
  ObjectProperty.lift _ (inducedFunctor _) fun m => inferInstanceAs (Finite (Fin (Nat.succ m)))

variable {C} in
/-- The isomorphism of a sum diagram at two equal unions. -/
theorem sum_eq {m : ℕ} (X : SumDiagram C m) {S T U V : Index m} (h : S.IsSum T U)
    (h' : S.IsSum T V) : (X.sum h').hom =
      (X.sum h).hom ≫ eqToHom (congrArg X.obj (h.union_eq.symm.trans h'.union_eq)) := by
  obtain rfl := h.union_eq.symm.trans h'.union_eq
  exact (Category.comp_id _).symm

/-- A sum diagram over `⟨m⟩` in the sense of permutative categories. -/
def permutativeFunctor (m : SegalGamma) :
    SumDiagram C m ⥤ PermutativeCategory.SumDiagram C (pointedSet.obj m) where
  obj X :=
    { X := X.obj
      ρ S T h := X.sum (S := S) (T := T) ⟨h, rfl⟩
      X_empty := X.obj_empty
      ρ_empty S _ := (X.sum_eq (Index.isSum_empty S) _).trans
        ((congrArg (· ≫ eqToHom _) (X.sum_empty _)).trans (Category.assoc _ _ _))
      ρ_comm S T h := (X.sum_comm (S := S) (T := T) ⟨h, Set.union_comm _ _⟩ ⟨h.symm, rfl⟩).trans
        (X.sum_eq _ _)
      ρ_assoc S T U h₁ h₂ h₃ h₄ := (X.sum_assoc (S := S) (T := T) (U := U) ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
        ⟨h₃, rfl⟩ ⟨h₄, (Set.union_assoc _ _ _).symm⟩).trans
          (congrArg (fun t => (α_ _ _ _).hom ≫ X.obj S ◁ _ ≫ t) (X.sum_eq _ _)) }
  map f :=
    { f := f.1
      f_empty := f.2.1
      comm S T h := f.2.2 ⟨h, rfl⟩ }

section Inverse

variable {C} {m : SegalGamma} (Z : PermutativeCategory.SumDiagram C (pointedSet.obj m))
  {S T U ST TU V : Index m}

/-- The isomorphism at two disjoint sets and at a set that is equal to their union. -/
private def sumIso (h : S.IsSum T U) : Z.X S ⊗ Z.X T ≅ Z.X U :=
  Z.ρ S T h.1 ≪≫ eqToIso (congrArg Z.X h.union_eq)

private theorem sumIso_union (h : Disjoint S.1 T.1) :
    sumIso Z (Index.isSum_union h) = Z.ρ S T h :=
  Iso.ext (Category.comp_id _)

/-- A sum diagram in the sense of permutative categories as a sum diagram. -/
private def ofPermutative : SumDiagram C m where
  obj := Z.X
  sum := sumIso Z
  obj_empty := Z.X_empty
  sum_empty {S} h := by
    refine (congrArg (· ≫ eqToHom (congrArg Z.X h.union_eq)) (Z.ρ_empty S h.1)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)
  sum_comm {S T U} h h' := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ eqToHom (congrArg Z.X h'.union_eq)) (Z.ρ_comm S T h.1)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))
  sum_assoc {S T U ST TU V} h₁ h₂ h₃ h₄ := by
    obtain rfl := h₁.union_eq
    obtain rfl := h₂.union_eq
    obtain rfl := h₃.union_eq
    rw [sumIso_union, sumIso_union, sumIso_union]
    exact Z.ρ_assoc S T U h₁.1 h₂.1 h₃.1 h₄.1

private theorem mk_eq {A : FinBasedSet} (Z : PermutativeCategory.SumDiagram C A) {ρ} (h : ρ = Z.ρ)
    (h₁ h₂ h₃ h₄) : (⟨Z.X, ρ, h₁, h₂, h₃, h₄⟩ : PermutativeCategory.SumDiagram C A) = Z := by
  subst h
  rfl

end Inverse

/-- **Sum diagrams in the two senses are the same.** -/
instance isIso_permutativeFunctor (m : SegalGamma) : (permutativeFunctor C m).IsIso where
  faithful := ⟨fun h => Subtype.ext (congrArg PermutativeCategory.SumDiagram.Hom.f h)⟩
  full := ⟨fun {X Y} f => ⟨⟨f.f, f.f_empty, fun {S T U} h => by
    obtain rfl := h.union_eq
    exact f.comm S T h.1⟩, rfl⟩⟩
  bijective_obj := by
    refine ⟨fun X Y h => ?_, fun Z => ⟨ofPermutative Z, ?_⟩⟩
    · have h₀ : X.obj = Y.obj := congrArg PermutativeCategory.SumDiagram.X h
      have h₁ : ((permutativeFunctor C m).obj X).ρ ≍ ((permutativeFunctor C m).obj Y).ρ := by
        rw [h]
      obtain ⟨X, ρ, _, _, _, _⟩ := X
      obtain ⟨Y, σ, _, _, _, _⟩ := Y
      obtain rfl : X = Y := h₀
      congr 1
      funext S T U hS
      obtain rfl := hS.union_eq
      exact congrFun (congrFun (congrFun (eq_of_heq h₁) S) T) hS.1
    · exact mk_eq Z (funext fun S => funext fun T => funext fun h => sumIso_union Z h) _ _ _ _

/-- **The Γ-category of a permutative category** in the proofs is at the pointed sets `⟨m⟩` that of
the symmetric monoidal category. -/
noncomputable def gammaCategoryIso [PermutativeCategory C] :
    gammaCategory C ≅ pointedSet ⋙ PermutativeCategory.gammaCategory C :=
  NatIso.ofComponents fun m =>
    let F := (permutativeFunctor C m).asIsomorphism
    { hom := F.functor.toCatHom
      inv := F.inverse.toCatHom
      hom_inv_id := congrArg Functor.toCatHom F.unit_eq.symm
      inv_hom_id := congrArg Functor.toCatHom F.counit_eq }

end Published2.SumDiagram
