import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OrderedMonoidBar

/-!
# Sections of a product over the opposite of the simplex category

The nerve of the product of `Δᵒᵖ` with a category `X` projects to `N(Δᵒᵖ)`.  The constant sections
send every edge to a coCartesian one; the diagonal section of the product with `Δᵒᵖ` itself does
not.  Over the identity of `N(Δᵒᵖ)` there is one algebra, the identity.

## Main results

* `InfinityCat.isCoCartesianEdge_sectL`: the constant sections.
* `InfinityCat.not_isCoCartesianEdge_diagonal`: the diagonal.
* `InfinityCat.isDeltaAlg_id`: the algebra over the identity of the base.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The opposite of the simplex category. -/
abbrev DeltaOp : Type := (DeltaN.{0} 1)ᵒᵖ

/-- A constant section of a product sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_sectL {X : Type} [Category.{0} X] (x : X) (e : (NDelta.{0} 1) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst DeltaOp X))
      ((nerveMap (CategoryTheory.Prod.sectL DeltaOp x)).app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge _)
    (nerveMap_app_mk₁ (CategoryTheory.Prod.sectL DeltaOp x) f)).mpr ?_
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w hw => ?_
  exact ⟨(w, g.2), ⟨rfl, Prod.ext hw (Category.id_comp _)⟩, fun k hk =>
    Prod.ext hk.1 ((Category.id_comp _).symm.trans (congrArg Prod.snd hk.2))⟩

/-- The inclusion of `[0]` at the last vertex of `[1]`, as a morphism of `Δᵒᵖ`. -/
abbrev deltaOpLast : op (DeltaN.of.{0} fun _ : Fin 1 => ⦋1⦌) ⟶ op (DeltaN.of fun _ => ⦋0⦌) :=
  Quiver.Hom.op fun _ => SimplexCategory.δ (0 : Fin 2)

/-- The inclusion at the last vertex is inert and keeps the last vertex. -/
theorem isInertEdge_deltaOpLast : NDelta.IsInertEdge (ComposableArrows.mk₁ deltaOpLast) :=
  fun _ i => by fin_cases i; rfl

/-- The diagonal section sends the inclusion at the last vertex to an edge that is not
coCartesian. -/
theorem not_isCoCartesianEdge_diagonal :
    ¬ IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst DeltaOp DeltaOp))
      ((nerveMap (Functor.diag DeltaOp)).app _ (ComposableArrows.mk₁ deltaOpLast)) := by
  intro h
  replace h := (congrArg (IsCoCartesianEdge _)
    (nerveMap_app_mk₁ (Functor.diag DeltaOp) deltaOpLast)).mp h
  obtain ⟨k, ⟨-, hk⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff _ _).1 h
    (z := (op (DeltaN.of.{0} fun _ : Fin 1 => ⦋1⦌), op (DeltaN.of fun _ => ⦋1⦌)))
    (deltaOpLast ≫ (Quiver.Hom.op fun _ => SimplexCategory.σ (0 : Fin 1) :
      op (DeltaN.of.{0} fun _ : Fin 1 => ⦋0⦌) ⟶ op (DeltaN.of fun _ => ⦋1⦌)), 𝟙 _) _ rfl
  have e := congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom)
    (congrFun (congrArg Quiver.Hom.unop (congrArg Prod.snd hk)) 0)
  have key : ∀ (u : ⦋1⦌ ⟶ ⦋0⦌) (v : ⦋0⦌ ⟶ ⦋1⦌), (u ≫ v).toOrderHom 0 = (u ≫ v).toOrderHom 1 :=
    fun u v => congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd (((congrArg (fun φ => φ 0) e).symm.trans (key _ _)).trans
    (congrArg (fun φ => φ 1) e)) (show (0 : Fin 2) ≠ 1 by decide)

/-- The identity of the base is an algebra over it. -/
theorem isDeltaAlg_id : IsDeltaAlg (𝟙 (NDelta.{0} 1)) (𝟙 _) (𝟙 _) :=
  ⟨Category.id_comp _, fun _ h _ => h⟩

/-- The algebra over the identity of the base, as a vertex. -/
noncomputable def idAlgebra : (algebraObjects (𝟙 (NDelta.{0} 1))) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (𝟙 _), (vertex_mem_fibre_iff _ _ _).2
      (congrArg (homVertexEquiv _ _) (Category.id_comp _)),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact isDeltaAlg_id)⟩

/-- It is the only one. -/
theorem eq_idAlgebra (α : (algebraObjects (𝟙 (NDelta.{0} 1))) _⦋0⦌) : α = idAlgebra := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
  have h : IsDeltaAlg (𝟙 (NDelta.{0} 1)) (𝟙 _) ((homVertexEquiv _ _).symm α.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 α.2.2
  exact (Category.comp_id _).symm.trans h.1

/-- A constant section of a product is an algebra over it. -/
theorem isDeltaAlg_sectL {X : Type} [Category.{0} X] (x : X) :
    IsDeltaAlg (𝟙 (NDelta.{0} 1)) (nerveMap (CategoryTheory.Prod.fst DeltaOp X))
      (nerveMap (CategoryTheory.Prod.sectL DeltaOp x)) :=
  ⟨rfl, fun e _ _ => isCoCartesianEdge_sectL x e⟩

/-- A map into the algebras over the identity of the base is the constant one. -/
theorem hom_algebraObjects_id_ext {K : SSet.{0}} (φ ψ : K ⟶ algebraObjects (𝟙 (NDelta.{0} 1))) :
    φ = ψ := by
  ext n x
  apply Subtype.ext
  have key : ∀ v : (algebraObjects (𝟙 (NDelta.{0} 1))).obj n, v.1 =
      ((ihom (NDelta.{0} 1)).obj (NDelta.{0} 1)).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op (homVertexEquiv _ _ (𝟙 _)) := fun v => by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 v.2.1
    rw [Subsingleton.elim (SimplexCategory.const n.unop ⦋0⦌ 0) f]
    refine Eq.trans ?_ hf.symm
    exact (congrArg (fun φ => φ.app n v.1) ((ihom (NDelta.{0} 1)).map_id _)).symm
  exact (key _).trans (key _).symm

end InfinityCat
