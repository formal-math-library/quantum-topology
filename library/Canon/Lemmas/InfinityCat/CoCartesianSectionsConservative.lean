import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.CoCartesianInvertible

/-!
# Evaluation of coCartesian sections at a weakly initial vertex is conservative

Let `q : X ⟶ S` be an inner fibration over a quasicategory and `g : K ⊗ Z ⟶ S`.  A morphism of
coCartesian sections over a fixed vertex of the parameters and an edge of `K` give a square with
two coCartesian sides, so if the value at the source of the edge is invertible, then so is the value
at its target.  Hence evaluation at a vertex with edges to all vertices detects invertibility.  For
nerves this is `IntegralTransform.TotalisationConservative`.

## Main results

* `InfinityCat.isCoCartesianEdge_eval_of_edge`: coCartesian values spread along edges;
* `InfinityCat.isInvertibleEdge_eval_of_edge`: invertibility spreads along edges.
* `InfinityCat.isInvertibleEdge_coCartesianFamilies_of_eval`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K S X Z : SSet.{u}} {q : X ⟶ S} {g : K ⊗ Z ⟶ S}

/-- The value at a vertex of a family of edges of coCartesian sections, as a value of the family. -/
theorem coCartesianSectionsEval_app_one (k : K _⦋0⦌)
    (ε : (coCartesianSections q g : SSet.{u}) _⦋1⦌) :
    (coCartesianSectionsEval q g k).app _ ε =
      (MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _ (K.σ 0 k, ε) :=
  congrArg ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _)
    (Prod.ext (const_app_one k ε) rfl)

/-- The family of the coCartesian sections has coCartesian edges along `K`. -/
theorem isCoCartesianEdge_uncurry_coCartesianSections_ι (f : K _⦋1⦌)
    (w : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q ((MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)).app _
      (f, (coCartesianSections q g : SSet.{u}).σ 0 w)) := by
  have h : IsCoCartesianEdge q (((homVertexEquiv K X).symm
      (((coCartesianSections q g).ι ≫ fst _ _).app _ w)).app _ f) :=
    (vertex_mem_fullSubcomplex_iff _).1 w.2.2 f
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
    lift_id_const_app_one] at h
  exact h

/-- If the value of a morphism of coCartesian sections is coCartesian at the source of an edge,
then it is coCartesian at the target. -/
theorem isCoCartesianEdge_eval_of_edge [InnerFibration q] [Quasicategory S]
    {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (ε : Edge s t)
    {x y : K _⦋0⦌} (f : Edge x y)
    (h : IsCoCartesianEdge q ((coCartesianSectionsEval q g x).app _ ε.edge)) :
    IsCoCartesianEdge q ((coCartesianSectionsEval q g y).app _ ε.edge) := by
  let Γ : SSet.{u} := coCartesianSections q g
  let u : K ⊗ Γ ⟶ X := MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)
  rw [coCartesianSectionsEval_app_one] at h ⊢
  let t₁ : X _⦋2⦌ := u.app _ (K.σ 1 f.edge, Γ.σ 0 ε.edge)
  let t₂ : X _⦋2⦌ := u.app _ (K.σ 0 f.edge, Γ.σ 1 ε.edge)
  have hδ : ∀ (j : Fin 3) (a : K _⦋2⦌) (b : Γ _⦋2⦌),
      X.δ j (u.app _ (a, b)) = u.app _ (K.δ j a, Γ.δ j b) := fun j a b =>
    (δ_naturality_apply u j ((a, b) : (K ⊗ Γ : SSet.{u}) _⦋2⦌)).symm
  have hl : IsCoCartesianEdge q (X.δ 2 t₂) := by
    have e : X.δ 2 t₂ = u.app _ (K.σ 0 x, ε.edge) := by
      rw [hδ]
      refine congrArg (u.app _) (Prod.ext ?_ ?_)
      · exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) f.edge).trans
          (congrArg (K.σ 0) f.src_eq)
      · exact δ_comp_σ_succ_apply (1 : Fin 2) ε.edge
    rw [e]
    exact h
  have he' : IsCoCartesianEdge q (X.δ 0 t₂) := by
    have e : X.δ 0 t₂ = u.app _ (f.edge, Γ.σ 0 t) := by
      rw [hδ]
      refine congrArg (u.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_self_apply (0 : Fin 2) f.edge
      · exact (ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_le Γ (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
            ε.edge).trans (congrArg (Γ.σ 0) ε.tgt_eq)
    rw [e]
    exact isCoCartesianEdge_uncurry_coCartesianSections_ι _ _
  have he : IsCoCartesianEdge q (X.δ 2 t₁) := by
    have e : X.δ 2 t₁ = u.app _ (f.edge, Γ.σ 0 s) := by
      rw [hδ]
      refine congrArg (u.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_succ_apply (1 : Fin 2) f.edge
      · exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) ε.edge).trans
          (congrArg (Γ.σ 0) ε.src_eq)
    rw [e]
    exact isCoCartesianEdge_uncurry_coCartesianSections_ι _ _
  have hd : X.δ 1 t₂ = X.δ 1 t₁ := by
    rw [hδ, hδ]
    refine congrArg (u.app _) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_succ_apply (0 : Fin 2) f.edge).trans
        (δ_comp_σ_self_apply (1 : Fin 2) f.edge).symm
    · exact (δ_comp_σ_self_apply (1 : Fin 2) ε.edge).trans
        (δ_comp_σ_succ_apply (0 : Fin 2) ε.edge).symm
  have hr := IsCoCartesianEdge.second_of_triangle inferInstance t₁ he
    (hd ▸ IsCoCartesianEdge.long_of_triangle inferInstance t₂ hl he')
  have e : X.δ 0 t₁ = u.app _ (K.σ 0 y, ε.edge) := by
    rw [hδ]
    refine congrArg (u.app _) (Prod.ext ?_ ?_)
    · exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le K (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
          f.edge).trans (congrArg (K.σ 0) f.tgt_eq)
    · exact δ_comp_σ_self_apply (0 : Fin 2) ε.edge
  exact e ▸ hr

/-- If the value of a morphism of coCartesian sections over a fixed parameter is invertible at the
source of an edge, then it is invertible at the target. -/
theorem isInvertibleEdge_eval_of_edge [InnerFibration q] [Quasicategory S]
    {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (ε : Edge s t) {z : Z _⦋0⦌}
    (hε : (coCartesianSectionsProj q g).app _ ε.edge = Z.σ 0 z)
    {x y : K _⦋0⦌} (f : Edge x y)
    (h : X.IsInvertibleEdge ((coCartesianSectionsEval q g x).app _ ε.edge)) :
    X.IsInvertibleEdge ((coCartesianSectionsEval q g y).app _ ε.edge) := by
  let Γ : SSet.{u} := coCartesianSections q g
  let u : K ⊗ Γ ⟶ X := MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)
  have hr := isCoCartesianEdge_eval_of_edge ε f
    (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _) h)
  rw [coCartesianSectionsEval_app_one] at hr ⊢
  have hu : u ≫ q = K ◁ coCartesianSectionsProj q g ≫ g := by
    have h' : ((coCartesianSections q g).ι ≫ fst _ _) ≫ (ihom K).map q =
        coCartesianSectionsProj q g ≫ MonoidalClosed.curry g :=
      (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp q g)
    rw [← MonoidalClosed.uncurry_natural_right, h', MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
  have hover : q.app _ (u.app _ (K.σ 0 y, ε.edge)) = S.σ 0 (g.app _ (y, z)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋1⦌))
      ((K.σ 0 y, ε.edge) : (K ⊗ Γ : SSet.{u}) _⦋1⦌)).trans ?_
    refine Eq.trans ?_ (σ_naturality_apply g 0 ((y, z) : (K ⊗ Z : SSet.{u}) _⦋0⦌))
    exact congrArg (g.app _) (Prod.ext rfl hε)
  exact hr.invStruct_of_degenerate hover

/-- A morphism of coCartesian sections over a fixed parameter is invertible if its value at a
vertex with edges to all vertices is. -/
theorem isInvertibleEdge_coCartesianFamilies_of_eval [InnerFibration q] [Quasicategory S]
    [Quasicategory Z] {x₀ : K _⦋0⦌} (h₀ : ∀ x, Nonempty (Edge x₀ x))
    {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (ε : Edge s t) {z : Z _⦋0⦌}
    (hε : (coCartesianSectionsProj q g).app _ ε.edge = Z.σ 0 z)
    (h : X.IsInvertibleEdge ((coCartesianSectionsEval q g x₀).app _ ε.edge)) :
    (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge :=
  isInvertibleEdge_coCartesianFamilies_of_forall ε hε fun x =>
    isInvertibleEdge_eval_of_edge ε hε (h₀ x).some h

end InfinityCat
