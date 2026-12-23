import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FurtherTheory.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.ConstantSections

/-!
# Morphisms of algebras in a join-semilattice

An inequality of elements is a morphism of the constant sections of the finite families, and of
their restrictions along the cut functor; a morphism in the fibre over one point is an inequality.

## Main results

* `FurtherTheory.JoinAlgebraMorphisms.exists_associative_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheory.JoinAlgebraMorphisms

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {x y : L}

/-- An inequality, as a transformation of constant sections. -/
def constTransformation (h : x ≤ y) : JoinFam.constSection x ⟶ JoinFam.constSection y where
  app _ := ⟨some, fun _ _ _ => h⟩
  naturality _ _ _ := Subtype.ext (funext fun _ => Option.bind_fun_some _)

omit [OrderBot L] in
/-- The transformation lies over the identity. -/
theorem nerveHomotopy_comp_proj (h : x ≤ y) :
    nerveHomotopy (constTransformation h) ≫ JoinFam.proj L = fst NFin.{u} Δ[1] := by
  have he : transformationFunctor (constTransformation h) ⋙ JoinFam.index L =
      CategoryTheory.Prod.snd (Fin 2) FinPtd.{u} := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, a⟩
      fin_cases i <;> rfl
    · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨g, f⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (funext fun _ => rfl)
      · exact heq_of_eq (Category.id_comp f)
      · exact absurd (leOfHom g) (not_le.2 Fin.zero_lt_one)
      · exact heq_of_eq (funext fun _ => rfl)
  ext Δ σ
  exact congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ ·) he

/-- The constant section, restricted along the cut functor. -/
noncomputable def cutSection (x : L) :
    NDelta.{u} 1 ⟶ pullback (JoinFam.proj L) (NDelta.cut.{u} 1) :=
  pullback.lift (NDelta.cut 1 ≫ nerveMap (JoinFam.constSection x)) (𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (NDelta.cut 1 ≫ ·)
      (JoinFam.nerveMap_constSection_comp_proj x)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

omit [OrderBot L] in
/-- An inequality gives a morphism of associative algebras of constant families. -/
theorem exists_associative_edge (h : x ≤ y)
    (α β : (DeltaAlg (𝟙 (NDelta.{u} 1)) (pullback.snd (JoinFam.proj L) (NDelta.cut.{u} 1)) :
      SSet.{u}) _⦋0⦌)
    (hα : α.1 = homVertexEquiv _ _ (cutSection x))
    (hβ : β.1 = homVertexEquiv _ _ (cutSection y)) :
    Nonempty (Edge α β) := by
  let H : NDelta.{u} 1 ⊗ Δ[1] ⟶ pullback (JoinFam.proj L) (NDelta.cut.{u} 1) :=
    pullback.lift ((NDelta.cut.{u} 1 ▷ Δ[1]) ≫ nerveHomotopy (constTransformation h))
      (fst _ _) ((Category.assoc _ _ _).trans ((congrArg ((NDelta.cut.{u} 1 ▷ Δ[1]) ≫ ·)
        (nerveHomotopy_comp_proj h)).trans (whiskerRight_fst _ _)))
  refine SectionEdges.nonempty_edge_of_cylinder (pullback.snd (JoinFam.proj L) _) (𝟙 _) _ H
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) α β ?_ ?_
  · refine (congrArg (homVertexEquiv _ _) ?_).trans hα.symm
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      exact congrArg (NDelta.cut.{u} 1 ≫ ·) (ι₀_nerveHomotopy (constTransformation h))
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      rfl
  · refine (congrArg (homVertexEquiv _ _) ?_).trans hβ.symm
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      exact congrArg (NDelta.cut.{u} 1 ≫ ·) (ι₁_nerveHomotopy (constTransformation h))
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      rfl

omit [OrderBot L] in
/-- A morphism between one-member families in the fibre over one point is an inequality. -/
theorem le_of_edge {v w : (underlying (JoinFam.proj L) : SSet.{u}) _⦋0⦌} (e : Edge v w)
    (hv : v.1 = ComposableArrows.mk₀ (JoinFam.point x))
    (hw : w.1 = ComposableArrows.mk₀ (JoinFam.point y)) : x ≤ y := by
  obtain ⟨a, b, hab, he⟩ := JoinFam.exists_pointHom_of_mem_fibre_one e.edge.1 e.edge.2
  have hs : e.edge.1 = ComposableArrows.mk₁ (JoinFam.pointHom hab) := he
  have ha : a = x := JoinFam.mk₀_point_eq_iff.1 (((JoinFam.δ_one_mk₁ _).symm.trans
    ((congrArg ((nerve (JoinFam L)).δ 1) hs).symm.trans
      (congrArg Subtype.val e.src_eq))).trans hv)
  have hb : b = y := JoinFam.mk₀_point_eq_iff.1 (((JoinFam.δ_zero_mk₁ _).symm.trans
    ((congrArg ((nerve (JoinFam L)).δ 0) hs).symm.trans
      (congrArg Subtype.val e.tgt_eq))).trans hw)
  exact ha ▸ hb ▸ hab

end FurtherTheory.JoinAlgebraMorphisms
