import Canon.Lemmas.AlgebraicTopology.FirstVertexPath
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cylinder

/-!
# Slices of the first vertex

The simplices of a cylinder on the nerve of a category have a first vertex in the category.  An
object `a` of the category with a morphism to that vertex is a new first vertex of the simplex, so
the slice of the first vertex under `a` contracts.

## Main definitions

* `SignedSimplex.cons`: adjoining a first vertex with the trivial sign.
* `consSlice s a`: the objects of a slice of the first vertex as new first vertices.

## Main results

* `contracts_positiveSlice_firstVertex`: the positive slices of the first vertex contract.
-/

universe v w

open CategoryTheory Simplicial Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

namespace SignedSimplex

/-- Adjoining a first vertex with the trivial sign. -/
def cons : SignedSimplex ⥤ SignedSimplex where
  obj m := ⟨SimplexCategory.consVertex.obj m.of⟩
  map f := (Fin.cases 1 f.1, SimplexCategory.consVertex.map f.2)
  map_id m := Prod.ext (funext (Fin.cases rfl fun _ => rfl))
    (SimplexCategory.consVertex.map_id m.of)
  map_comp f g := Prod.ext (funext (Fin.cases (one_mul 1).symm fun _ => rfl))
    (SimplexCategory.consVertex.map_comp f.2 g.2)

/-- The inclusion of the old vertices. -/
def consIncl : 𝟭 SignedSimplex ⟶ cons where
  app m := (1, SimplexCategory.consVertexIncl.app m.of)
  naturality _ _ f := Prod.ext ((mul_one f.1).trans (one_mul f.1).symm)
    (SimplexCategory.consVertexIncl.naturality f.2)

/-- The inclusion of the first vertex. -/
def consPoint : (Functor.const SignedSimplex).obj ⟨⦋0⦌⟩ ⟶ cons where
  app m := (1, SimplexCategory.consVertexPoint.app m.of)
  naturality _ _ f := Prod.ext (funext fun _ => rfl)
    (SimplexCategory.consVertexPoint.naturality f.2)

end SignedSimplex

variable {Q : Type w} [Category.{v} Q] {τ : IdInvolution Q} {n : SimplexCategory}

variable (τ n) in
/-- The simplices of a cylinder on the nerve of a category. -/
noncomputable abbrev nerveCylinder : SignedSimplexᵒᵖ ⥤ Type max w v :=
  SignedSimplex.toAction.op ⋙
    (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n

/-- Operators without signs act on the string of morphisms and on the operator. -/
theorem nerveCylinder_map_one {m m' : SimplexCategory} (φ : m' ⟶ m)
    (x : (nerveCylinder τ n).obj (op ⟨m⟩)) :
    (nerveCylinder τ n).map (Quiver.Hom.op (X := ⟨m'⟩) (Y := ⟨m⟩) (1, φ)) x =
      ((nerve Q).map φ.op x.1, φ ≫ x.2) :=
  Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((congrArg (_ ≫ ·) ((congrArg (τ.pow · _) (mul_one 1)).trans (τ.pow_one _))).trans
      (Category.comp_id _)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm) rfl

/-- The string of morphisms of a simplex of a cylinder. -/
abbrev cylinderString {m : SignedSimplexᵒᵖ} (x : (nerveCylinder τ n).obj m) :
    ComposableArrows Q m.unop.of.len := x.1

/-- A simplex of a cylinder with a new first vertex. -/
noncomputable def consSimplex {m : SignedSimplexᵒᵖ} (x : (nerveCylinder τ n).obj m) {a : Q}
    (f : a ⟶ (cylinderString x).obj 0) :
    (nerveCylinder τ n).obj (SignedSimplex.cons.{max w v}.op.obj m) :=
  ((cylinderString x).precomp f,
    SimplexCategory.consVertex.map x.2 ≫ SimplexCategory.σ (n := n.len) 0)

theorem consSimplex_eq {m : SignedSimplexᵒᵖ} {x y : (nerveCylinder τ n).obj m} (h : x = y) {a : Q}
    (f : a ⟶ (cylinderString x).obj 0) :
    consSimplex x f =
      consSimplex y (f ≫ eqToHom (congrArg (fun z => (cylinderString z).obj 0) h)) := by
  subst h
  exact congrArg (consSimplex x) (Category.comp_id f).symm

/-- The morphisms of a string from its new first vertex. -/
theorem precomp_map_zero_succ {k : ℕ} (c : ComposableArrows Q k) {a : Q} (f : a ⟶ c.obj 0)
    (j : Fin (k + 1)) :
    (c.precomp f).map (homOfLE (Fin.zero_le j.succ)) = f ≫ c.map (homOfLE (Fin.zero_le j)) := by
  obtain ⟨_ | j, hj⟩ := j
  · exact ((congrArg (f ≫ ·) (c.map_id 0)).trans (Category.comp_id f)).symm
  · rfl

/-- The new first vertex remains when a simplex changes. -/
theorem map_consSimplex {m m' : SignedSimplexᵒᵖ} (g : m ⟶ m') (x : (nerveCylinder τ n).obj m)
    {a : Q} (f : a ⟶ (cylinderString x).obj 0) :
    (nerveCylinder τ n).map (SignedSimplex.cons.op.map g) (consSimplex x f) =
      consSimplex ((nerveCylinder τ n).map g x) (f ≫ (cylinderString x).map
        (homOfLE (Fin.zero_le (g.unop.2.toOrderHom 0))) ≫ τ.pow (g.unop.1 0) _) := by
  refine Prod.ext (ComposableArrows.ext_succ rfl rfl ?_) ?_
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg₂ (fun u z => u ≫ τ.pow z _) (precomp_map_zero_succ _ f _)
      (mul_one (g.unop.1 0))).trans (Category.assoc _ _ _)
  · exact (congrArg (· ≫ SimplexCategory.σ (n := n.len) 0)
      (SimplexCategory.consVertex.map_comp g.unop.2 x.2)).symm

variable (s : Sign τ)

/-- The objects of a slice of the first vertex as new first vertices. -/
noncomputable def consSlice (a : Q) :
    PositiveSlice s (firstVertex τ n) a ⥤ PositiveSlice s (firstVertex τ n) a where
  obj x :=
    { right := ⟨SignedSimplex.cons.op.obj x.right.1, consSimplex x.right.2 x.hom⟩
      hom := 𝟙 a
      sign_hom := s.sign_id a }
  map {x y} g := ⟨⟨SignedSimplex.cons.op.map g.1.1, (map_consSimplex g.1.1 x.right.2 x.hom).trans
    ((consSimplex_eq g.1.2 _).trans (congrArg (consSimplex y.right.2)
      ((Category.assoc _ _ _).trans g.2)))⟩, (Category.id_comp _).trans ((Category.comp_id _).trans
        ((congrArg₂ (· ≫ ·) (((cylinderString x.right.2).precomp x.hom).map_id 0)
          (τ.pow_one a)).trans (Category.id_comp _)))⟩
  map_id x := Subtype.ext (Subtype.ext (SignedSimplex.cons.op.map_id x.right.1))
  map_comp f g := Subtype.ext (Subtype.ext (SignedSimplex.cons.op.map_comp f.1.1 g.1.1))

/-- A simplex is a face of the simplex with a new first vertex. -/
noncomputable def consSliceIncl (a : Q) : consSlice (n := n) s a ⟶ 𝟭 _ where
  app x := ⟨⟨(SignedSimplex.consIncl.app x.right.1.unop).op,
    (nerveCylinder_map_one _ (consSimplex x.right.2 x.hom)).trans (Prod.ext rfl
      ((congrArg (· ≫ SimplexCategory.σ (n := n.len) 0)
        (SimplexCategory.consVertexIncl.naturality x.right.2.2).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (x.right.2.2 ≫ ·)
            (SimplexCategory.δ_comp_σ_self (n := n.len) (i := 0))).trans (Category.comp_id _)))))⟩,
    (Category.id_comp _).trans ((Category.comp_id _).trans
      ((congrArg (_ ≫ ·) (τ.pow_one _)).trans (Category.comp_id _)))⟩
  naturality _ _ g := Subtype.ext (Subtype.ext (Quiver.Hom.unop_inj
    (SignedSimplex.consIncl.naturality g.1.1.unop).symm))

/-- An object as the first vertex of a simplex of dimension zero. -/
noncomputable def consSliceZero (n : SimplexCategory) (a : Q) :
    PositiveSlice s (firstVertex τ n) a where
  right := ⟨op ⟨⦋0⦌⟩, (ComposableArrows.mk₀ a, SimplexCategory.const ⦋0⦌ n 0)⟩
  hom := 𝟙 a
  sign_hom := s.sign_id a

/-- The new first vertex is a face. -/
noncomputable def consSlicePoint (a : Q) :
    consSlice (n := n) s a ⟶ (Functor.const _).obj (consSliceZero s n a) where
  app x := ⟨⟨(SignedSimplex.consPoint.app x.right.1.unop).op,
    (nerveCylinder_map_one _ (consSimplex x.right.2 x.hom)).trans (Prod.ext
      (ComposableArrows.ext₀ rfl)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))⟩,
    (Category.id_comp _).trans ((Category.comp_id _).trans
      ((congrArg₂ (· ≫ ·) (((cylinderString x.right.2).precomp x.hom).map_id 0)
        (τ.pow_one _)).trans (Category.comp_id _)))⟩
  naturality _ _ g := Subtype.ext (Subtype.ext (Quiver.Hom.unop_inj
    (SignedSimplex.consPoint.naturality g.1.1.unop).symm))

/-- The positive slices of the first vertex contract. -/
theorem contracts_positiveSlice_firstVertex (n : SimplexCategory) (a : Q) :
    Contracts (PositiveSlice s (firstVertex τ n) a) :=
  ⟨consSliceZero s n a, .of_inv_hom (consSliceIncl s a) (consSlicePoint s a)⟩

end FurtherProofs.MultifusionClassification
