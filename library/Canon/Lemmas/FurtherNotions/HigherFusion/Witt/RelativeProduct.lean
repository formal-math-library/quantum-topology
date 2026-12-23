import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaDiagram
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal
import Canon.Lemmas.TensorCat.SquareProduct

/-!
# Composites in the Morita 4-category are relative Deligne products

In the Morita 4-category of braided multifusion categories the endomorphisms of a composite `x ⊗ y`
are the relative tensor product of those of `x` and of `y`, given by its objects and morphisms.
This is the relative Deligne tensor product, defined by its universal property.

## Main results

* `FurtherNotions.MugerFibre.isRelativeProduct_iff`: the two descriptions agree.
-/

universe w u

open CategoryTheory HigherFusion TensorCat MonoidalCategory Functor.LaxMonoidal
open FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}

/-- Tensoring with a 1-morphism is monoidal on endomorphisms. -/
noncomputable instance rightMonoidal (x : D.hom i j) (y : D.hom j l) :
    ((D.right y).map x x).Monoidal :=
  ((D.right y).endCore x rfl).toMonoidal

/-- Tensoring with a 1-morphism is monoidal on endomorphisms. -/
noncomputable instance leftMonoidal (x : D.hom i j) (y : D.hom j l) :
    ((D.left x).map y y).Monoidal :=
  ((D.left x).endCore y rfl).toMonoidal

private theorem comp_castEnd_comp_heq {B C : LinearTwoCat.{w, u} k} {f : B → C}
    (Φ : LinearTwoFun B C f) {A : Type*} [Category A] {a b : B} (h : a = b) (P : A ⥤ (a ⟶ a)) :
    HEq ((P ⋙ LinearTwoCat.castEnd h) ⋙ Φ.map b b) (P ⋙ Φ.map a a) := by
  subst h
  rfl

/-- The two actions of the endomorphisms of the unit of `j` in the middle of a composite through `j`
agree. -/
def middleIso (x : D.hom i j) (y : D.hom j l) :
    D.actLeft x ⋙ (D.right y).map x x ≅ D.actRight y ⋙ (D.left x).map y y :=
  eqToIso <| eq_of_heq <| (comp_castEnd_comp_heq (D.right y) (D.tensor_unit x) _).trans
    ((D.left_right x y (D.unit j) (D.unit j)).symm.trans
      (comp_castEnd_comp_heq (D.left x) (D.unit_tensor y) _).symm)

theorem middleIso_hom_app (x : D.hom i j) (y : D.hom j l) (z : D.EndUnit j) :
    (middleIso D x y).hom.app z = eqToHom (D.act_middle x y z) := by
  simp [middleIso, eqToHom_app]

private theorem eqToHom_tensorHom {V : Type*} [Category V] [MonoidalCategory V] {a b c d : V}
    (h : a = b) (h' : c = d) : eqToHom h ⊗ₘ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h
  subst h'
  simp

instance (x : D.hom i j) (y : D.hom j l) : NatTrans.IsMonoidal (middleIso D x y).hom where
  unit := by
    obtain ⟨h, h'⟩ := D.ε_actLeft x
    obtain ⟨h₁, h₁'⟩ := D.ε_actRight y
    have h₂ : ε ((D.right y).map x x) = eqToHom ((D.right y).map_id x).symm := rfl
    have h₃ : ε ((D.left x).map y y) = eqToHom ((D.left x).map_id y).symm := rfl
    rw [comp_ε, comp_ε, h', h₁', h₂, h₃, middleIso_hom_app, eqToHom_map, eqToHom_map]
    simp
  tensor z z' := by
    have h₂ (c d : x ⟶ x) : μ ((D.right y).map x x) c d =
        eqToHom ((D.right y).map_comp c d).symm := rfl
    have h₃ (c d : y ⟶ y) : μ ((D.left x).map y y) c d =
        eqToHom ((D.left x).map_comp c d).symm := rfl
    rw [comp_μ, comp_μ, D.μ_actLeft, D.μ_actRight, h₂, h₃, middleIso_hom_app, middleIso_hom_app,
      middleIso_hom_app, eqToHom_map, eqToHom_map, eqToHom_tensorHom]
    simp

instance (x : D.hom i j) (y : D.hom j l) : ((D.right y).map x x).Additive :=
  ((D.right y).linear x x).1

instance (x : D.hom i j) (y : D.hom j l) : ((D.right y).map x x).Linear k :=
  ((D.right y).linear x x).2

instance (x : D.hom i j) (y : D.hom j l) : ((D.left x).map y y).Additive :=
  ((D.left x).linear y y).1

instance (x : D.hom i j) (y : D.hom j l) : ((D.left x).map y y).Linear k :=
  ((D.left x).linear y y).2

/-- The right action `c ≫ (x ⊗ z)` of the endomorphisms `z` of the unit of `j` on the endomorphisms
`c` of a 1-morphism `x` to `j`. -/
@[instance_reducible]
noncomputable def endRightAction (x : D.hom i j) : MonoidalRightAction (D.EndUnit j) (x ⟶ x) :=
  rightActionThrough (D.actLeft x)

/-- The left action `(z ⊗ y) ≫ d` of the endomorphisms `z` of the unit of `j` on the endomorphisms
`d` of a 1-morphism `y` from `j`. -/
@[instance_reducible]
noncomputable def endLeftAction (y : D.hom j l) : MonoidalLeftAction (D.EndUnit j) (y ⟶ y) :=
  leftActionThrough (D.actRight y)

attribute [local instance] endRightAction endLeftAction

/-- The functor `(c, d) ↦ (c ⊗ 1) ≫ (1 ⊗ d)` to the endomorphisms of a composite `x ⊗ y` through
`j`, balanced over the endomorphisms of the unit of `j`, when it is right exact. -/
noncomputable def compositeFunctor (x : D.hom i j) (y : D.hom j l) (h : IsRightExactBilinear k
    (squareFunctor ((D.right y).map x x) ((D.left x).map y y))) :
    TensorCat.BalancedFunctor k (D.EndUnit j) (x ⟶ x) (y ⟶ y) (D.tensor x y ⟶ D.tensor x y) :=
  squareBalanced (middleIso D x y) h

/-- **Composites are relative Deligne products.**  The endomorphisms of a composite `x ⊗ y` are the
relative tensor product of those of `x` and of `y` if and only if `(c, d) ↦ (c ⊗ 1) ≫ (1 ⊗ d)` is
the universal balanced functor. -/
theorem isRelativeProduct_iff (x : D.hom i j) (y : D.hom j l) [IsMultifusion k (D.EndUnit j)]
    [IsMultifusion k (x ⟶ x)] [IsMultifusion k (y ⟶ y)]
    [IsMultifusion k (D.tensor x y ⟶ D.tensor x y)] :
    IsRelativeProduct D x y ↔ ∃ h, IsRelativeDeligneProduct k (compositeFunctor D x y h) := by
  have h : IsRelativeProduct D x y ↔ IsRelativeDeligneProduct k (compositeFunctor D x y
      (isRightExactBilinear_squareFunctor.{w, u, u} _ _)) := by
    refine Iff.trans ?_ (isRelativeDeligneProduct_squareBalanced_iff.{w, u, u}
      (middleIso D x y)).symm
    have h (c : x ⟶ x) (d : y ⟶ y) {S : (y ⟶ y) ⥤ D.EndUnit j} (A : D.actRight y ⊣ S) :
        (fun φ : c ⟶ (D.actLeft x).obj (S.obj d) => ((D.right y).map x x).map φ ≫
          (middleIso D x y).hom.app (S.obj d) ≫ ((D.left x).map y y).map (A.counit.app d)) =
        fun φ => ((D.right y).map x x).map φ ≫ eqToHom (D.act_middle x y (S.obj d)) ≫
          ((D.left x).map y y).map (A.counit.app d) :=
      funext fun φ => by rw [middleIso_hom_app]
    exact ⟨fun h' => ⟨h'.1, fun A c d => (h c d A).symm ▸ h'.2 A c d⟩,
      fun h' => ⟨h'.1, fun A c d => h c d A ▸ h'.2 A c d⟩⟩
  exact ⟨fun h' => ⟨_, h.1 h'⟩, fun ⟨_, h'⟩ => h.2 h'⟩

end FurtherNotions.MugerFibre
