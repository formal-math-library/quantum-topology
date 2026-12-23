import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits

/-!
# Suspension in families of exact functors

For a functor of two variables that preserves pushouts and zero objects in the first one, suspension
of the first variable is suspension of the values, naturally in the second one.

## Main definitions and results

* `InfinityCat.suspensionFamily`: the suspension squares of the values.
* `InfinityCat.hoValue`: the values.
* `InfinityCat.nonempty_suspension_family_iso`: suspension of the values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C D P : SSet.{u}} [Quasicategory C] [Quasicategory D] {T : C ⊗ P ⟶ D}

omit [Quasicategory D] in
/-- The value of a curried map at a vertex. -/
theorem curry_app_vertex {K : SSet.{u}} (h : K ⊗ P ⟶ D) (p : P _⦋0⦌) :
    (curry h).app _ p = diagramVertex (lift (𝟙 K) (SSet.const p) ≫ h) := by
  have hp : K ◁ SSet.yonedaEquiv.symm p = fst K Δ[0] ≫ lift (𝟙 K) (SSet.const p) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [yonedaEquiv_symm_zero])
  apply SSet.yonedaEquiv.symm.injective
  rw [diagramVertex, Equiv.symm_apply_apply, ← Category.assoc, ← hp, curry_natural_left,
    SSet.yonedaEquiv_symm_comp]

omit [Quasicategory D] in
/-- A curried map, evaluated at a vertex. -/
theorem curry_comp_evalAt {K : SSet.{u}} (h : K ⊗ P ⟶ D) (v : K _⦋0⦌) :
    curry h ≫ evalAt D v = lift (SSet.const v) (𝟙 P) ≫ h := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const v) (curry h) = lift (const v) (𝟙 P) ≫ K ◁ curry h by simp, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]

variable
  (hT : ∀ p : P _⦋0⦌, PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (lift (𝟙 C) (SSet.const p) ≫ T))
  (hT₀ : ∀ (p : P _⦋0⦌) x, IsZeroVertex C x →
    IsZeroVertex D ((lift (𝟙 C) (SSet.const p) ≫ T).app _ x))
  (z : (suspensionDiagrams C : SSet.{u}) _⦋0⦌)

/-- The family of suspension squares of the values of a family of functors. -/
def suspensionFamily : P ⟶ (suspensionDiagrams D : SSet.{u}) :=
  Subcomplex.lift (curry (homOfVertex z.1 ▷ P ≫ T)) (by
    rintro n _ ⟨σ, rfl⟩ f
    have h := mem_suspensionDiagrams_map (hT (P.map f.op σ)) (hT₀ _) z.2
    have key : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).map (lift (𝟙 C) (SSet.const (P.map f.op σ)) ≫
        T)).app _ z.1 = ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj D).map f.op
          ((curry (homOfVertex z.1 ▷ P ≫ T)).app n σ) := by
      rw [← NatTrans.naturality_apply, curry_app_vertex]
      conv_lhs => rw [← diagramVertex_homOfVertex_eq z.1]
      rw [ihom_map_app_diagramVertex]
      simp [comp_lift_assoc]
    rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred, key] at h
    exact h)

theorem suspensionFamily_source : suspensionFamily hT hT₀ z ≫ suspensionSource D =
    lift (SSet.const ((suspensionSource C).app _ z)) (𝟙 P) ≫ T := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D (unitSquareVertex 0 0))
    (Subcomplex.lift_ι _ _))).trans ((curry_comp_evalAt _ _).trans ?_)
  have h : (suspensionSource C).app _ z = (homOfVertex z.1).app _ (unitSquareVertex 0 0) :=
    evalAt_app_eq_homOfVertex_app z.1 _
  rw [h]
  simp

theorem suspensionFamily_target : suspensionFamily hT hT₀ z ≫ suspensionTarget D =
    lift (SSet.const ((suspensionTarget C).app _ z)) (𝟙 P) ≫ T := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D (unitSquareVertex 1 1))
    (Subcomplex.lift_ι _ _))).trans ((curry_comp_evalAt _ _).trans ?_)
  have h : (suspensionTarget C).app _ z = (homOfVertex z.1).app _ (unitSquareVertex 1 1) :=
    evalAt_app_eq_homOfVertex_app z.1 _
  rw [h]
  simp

variable (T) in
/-- The values of a functor of two variables at a fixed first one, on homotopy categories. -/
abbrev hoValue (a : C _⦋0⦌) : hoFunctor.obj P ⥤ hoFunctor.obj D :=
  (hoFunctor.map (lift (SSet.const a) (𝟙 P) ≫ T)).toFunctor

include hT hT₀ in
/-- **Suspension of the argument of a family of exact functors** is suspension of the values,
naturally in the parameter. -/
theorem nonempty_suspension_family_iso {S : hoFunctor.obj D ⥤ hoFunctor.obj D}
    (ψ : SuspensionIso D S) : Nonempty (hoValue T ((suspensionSource C).app _ z) ⋙ S ≅
      hoValue T ((suspensionTarget C).app _ z)) := by
  rw [hoValue, hoValue, ← suspensionFamily_source hT hT₀, ← suspensionFamily_target hT hT₀,
    Functor.map_comp, Functor.map_comp]
  exact ⟨Functor.isoWhiskerLeft (hoFunctor.map (suspensionFamily hT hT₀ z)).toFunctor ψ.toIso⟩

end InfinityCat

end
