import Canon.Lemmas.InfinityCat.CoherentCartesian
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The relative lifting property against boundaries

Composition with a morphism has the relative lifting property over a simplicial functor as soon as
it has it for the boundary inclusions of the simplices.

* `CoherentNerve.isLiftingCoCartesianRel_of_boundary_lift`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory
  CartesianMonoidalCategory

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D) {X Y : C} (e : X ⟶ Y) (Z : C)

/-- The pairs of a simplex out of `X` and one out of `G Y` over the same simplex out of `G X`. -/
def relativeTarget : (sHom X Z ⊗ sHom (G.obj Y) (G.obj Z) : SSet.{v}).Subcomplex where
  obj d := {p | (G.map X Z).app d p.1 = sComp (constSimplex ((underlying G).map e) d) p.2}
  map {d d'} θ := by
    rintro ⟨a, b⟩ hp
    change (G.map X Z).app d' ((sHom X Z).map θ a) = sComp _ ((sHom (G.obj Y) (G.obj Z)).map θ b)
    refine (NatTrans.naturality_apply (G.map X Z) θ a).trans
      ((congrArg ((sHom (G.obj X) (G.obj Z)).map θ) hp).trans
        ((sComp_map θ (constSimplex ((underlying G).map e) d) b).trans ?_))
    exact congrArg (fun t => sComp t ((sHom (G.obj Y) (G.obj Z)).map θ b))
      (map_constSimplex ((underlying G).map e) θ)

/-- The simplex out of `Y` gives such a pair. -/
noncomputable def relativeMap : sHom Y Z ⟶ (relativeTarget G e Z : SSet.{v}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (sPrecomp e Z) (G.map Y Z)) (by
    rintro d _ ⟨y, rfl⟩
    exact (map_app_sComp G _ _).trans
      (congrArg (fun a => sComp a ((G.map Y Z).app d y)) (map_app_constSimplex G e d)))

omit G in
/-- Composition with an opposite morphism is composition with the morphism on the other side. -/
theorem sComp_constSimplex_op {X₀ Y₀ : C} (f : X₀ ⟶ Y₀) (W : Cᵒᵖ) {d : SimplexCategoryᵒᵖ}
    (H : (sHom (op X₀) W).obj d) :
    sComp (constSimplex f.op d) H =
      sComp (C := C) (X := W.unop) (Y := X₀) (Z := Y₀) H (constSimplex f d) :=
  rfl

/-- Composition with a morphism has the relative lifting property if it has it against the
boundaries of the simplices. -/
theorem isLiftingCoCartesianRel_of_boundary_lift
    (hlift : ∀ (Z : C) (n : ℕ) (y₀ : (∂Δ[n] : SSet.{v}) ⟶ sHom Y Z) (x : (sHom X Z) _⦋n⦌)
      (g : (sHom (G.obj Y) (G.obj Z)) _⦋n⦌),
      (G.map X Z).app _ x = sComp (constSimplex ((underlying G).map e) _) g →
      y₀ ≫ G.map Y Z = ∂Δ[n].ι ≫ yonedaEquiv.symm g →
      y₀ ≫ sPrecomp e Z = ∂Δ[n].ι ≫ yonedaEquiv.symm x →
        ∃ y : (sHom Y Z) _⦋n⦌, ∂Δ[n].ι ≫ yonedaEquiv.symm y = y₀ ∧
          (G.map Y Z).app _ y = g ∧ sComp (constSimplex e _) y = x) :
    IsLiftingCoCartesianRel G e := by
  intro Z K S y₀ x g hy₀g hy₀x hxg
  have hp : (MorphismProperty.monomorphisms SSet.{v}).rlp (relativeMap G e Z) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {b σ} sq => ?_⟩
    let s := yonedaEquiv σ
    obtain ⟨y, hyb, hyg, hyx⟩ := hlift Z n b s.1.1 s.1.2 s.2
      (by
        refine (congrArg (· ≫ (relativeTarget G e Z).ι ≫ snd _ _) sq.w).trans ?_
        rw [Category.assoc]
        refine congrArg (∂Δ[n].ι ≫ ·) (SSet.yonedaEquiv.injective ?_)
        rw [Equiv.apply_symm_apply]
        rfl)
      (by
        refine (congrArg (· ≫ (relativeTarget G e Z).ι ≫ fst _ _) sq.w).trans ?_
        rw [Category.assoc]
        refine congrArg (∂Δ[n].ι ≫ ·) (SSet.yonedaEquiv.injective ?_)
        rw [Equiv.apply_symm_apply]
        rfl)
    refine ⟨⟨{ l := yonedaEquiv.symm y, fac_left := hyb, fac_right := yonedaEquiv.injective ?_ }⟩⟩
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext hyx hyg)
  have := hp S.ι inferInstance
  let b : K ⟶ (relativeTarget G e Z : SSet.{v}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift x g) (by
      rintro d _ ⟨c, rfl⟩
      exact hxg d c)
  have sq : CommSq y₀ S.ι (relativeMap G e Z) b := by
    constructor
    rw [← cancel_mono (relativeTarget G e Z).ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · ext d s
      exact hy₀x d s
    · exact hy₀g
  refine ⟨sq.lift, sq.fac_left, ?_, fun d c => ?_⟩
  · exact congrArg (· ≫ (relativeTarget G e Z).ι ≫ snd _ _) sq.fac_right
  · exact congrArg (fun φ : K ⟶ (relativeTarget G e Z : SSet.{v}) => (φ.app d c).1.1) sq.fac_right

end CoherentNerve
