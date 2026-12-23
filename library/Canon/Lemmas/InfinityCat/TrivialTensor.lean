import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# Relative tensor products and composite algebras of the trivial monoidal infinity-category

An isomorphism onto the nerve of the opposite of `Δ` has good relative tensor products: its
underlying infinity-category is a point.  So each underlying monoidal infinity-category of an
isomorphism onto the base `N((Δⁿ)ᵒᵖ)` has good relative tensor products, and the unique
algebra of each shape `I` over such an isomorphism is composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ}

/-- An isomorphism onto the nerve of the opposite of `Δ` has good relative tensor products:
its underlying infinity-category is a point, in which every cocone is a colimit cocone. -/
theorem hasGoodRelativeTensorProducts_of_isIso {D : SSet.{u}} (r : D ⟶ NDelta.{u} 1)
    [IsIso r] : HasGoodRelativeTensorProducts r := by
  refine ⟨isDeltaMonoidal_of_isIso r, fun A d G _ _ _ _ => ?_⟩
  have hx : (inv r).app _ (NDelta.corolla.{u} 1) ∈
      (fibre r (NDelta.corolla 1)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (app_app_inv r _)
  exact ⟨⟨const ⟨_, hx⟩, ⟨_, hx⟩, fibre_iso_hom_ext r _ _ _ _,
    isColimitCocone_of_subsingleton_hom (fibre_iso_hom_ext r _) _ _⟩,
    fun _ _ _ _ _ _ _ => isColimitCocone_of_subsingleton_hom (fibre_iso_hom_ext r _) _ _⟩

/-- Each underlying monoidal infinity-category of an isomorphism onto the base has good
relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso {S : SSet.{u}}
    (q : S ⟶ NDelta.{u} n) [IsIso q] (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1)
    (h : IsUnderlyingMonoidal q k r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, sq⟩ := h
  have : IsIso r := sq.isIso_snd_of_isIso
  exact hasGoodRelativeTensorProducts_of_isIso r

/-- The composite of the face `Δ[1] ⟶ Δ[2]` opposite to the vertex `0` with the degeneracy
`Δ[2] ⟶ Δ[1]` that identifies the vertices `1` and `2` is constant at the vertex `1`. -/
theorem stdSimplex_δ_zero_σ_one :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- The face `Δ[1] ⟶ Δ[2]` opposite to the vertex `1` is a section of the degeneracy
`Δ[2] ⟶ Δ[1]` that identifies the vertices `1` and `2`. -/
theorem stdSimplex_δ_one_σ_one :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- The face `Δ[1] ⟶ Δ[2]` opposite to the vertex `2` is a section of the degeneracy
`Δ[2] ⟶ Δ[1]` that identifies the vertices `1` and `2`. -/
theorem stdSimplex_δ_two_σ_one :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- The projection to the base sends the edge of a morphism of objects over `I` to an active
edge exactly when the underlying morphism of `Δⁿ` is active. -/
theorem isActiveEdge_overProj_mk₁ {I : Fin n → SimplexCategory} {X Y : Over (DeltaN.of.{u} I)}
    (f : X ⟶ Y) :
    NDelta.IsActiveEdge ((NDelta.overProj.{u} I).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f.op : (nerve (Over (DeltaN.of.{u} I))ᵒᵖ) _⦋1⦌)) ↔
      DeltaN.IsActive f.left :=
  Iff.rfl

/-- For an isomorphism `q` onto the base, the map from the nerve of the opposite of `Δⁿ_{/I}`
that lies over the projection is a composite algebra of shape `I`: relative tensor products
are good, every edge is coCartesian and the colimits asked for are taken in a point. -/
theorem isComposite_overProj_comp_inv {S : SSet.{u}} (q : S ⟶ NDelta.{u} n) [IsIso q]
    (I : Fin n → SimplexCategory) :
    DeltaAlg.IsComposite q I (NDelta.overProj.{u} I ≫ inv q) := by
  refine ⟨isDeltaMonoidal_of_isIso q,
    hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso q,
    (isDeltaAlg_iso_iff q _ _).2 (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]),
    fun ξ => ?_⟩
  have hx : (inv q).app _ (NDelta.corolla.{u} n) ∈
      (fibre q (NDelta.corolla n)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (app_app_inv q _)
  refine ⟨(_ ◁ stdSimplex.σ 1) ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ NDelta.overProj I ≫
      inv q, SSet.const ⟨_, hx⟩, ⟨_, hx⟩, ?_, ?_, ?_,
    isColimitCocone_of_subsingleton_hom (fibre_iso_hom_ext q _) _ _⟩
  · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stdSimplex_δ_one_σ_one,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stdSimplex_δ_two_σ_one,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    intro k
    refine ⟨isCoCartesianEdge_of_isIso q _, ?_⟩
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    have e1 : yonedaEquiv (lift (const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
        nerveCocone (DeltaN.ActCell.cocone ξ) ≫ NDelta.overProj I) =
        (NDelta.overProj.{u} I).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((DeltaN.ActCell.cocone ξ).ι.app a) :
            (nerve (Over (DeltaN.of.{u} I))ᵒᵖ) _⦋1⦌) :=
      (component_comp _ _ _).trans (congrArg _ (component_nerveHomotopy _ a))
    have e2 : q.app _ (yonedaEquiv (lift (const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
        nerveCocone (DeltaN.ActCell.cocone ξ) ≫ NDelta.overProj I ≫ inv q)) =
        yonedaEquiv (lift (const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
          nerveCocone (DeltaN.ActCell.cocone ξ) ≫ NDelta.overProj I) := by
      rw [← SSet.yonedaEquiv_comp]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [e2, e1]
    exact (isActiveEdge_overProj_mk₁ _).2 a.unop.2.1
  · have hw : nerve (DeltaN.ActCell ξ)ᵒᵖ ◁
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        fst _ _ ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, comp_const]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, stdSimplex_δ_zero_σ_one, hw,
      Category.assoc, ι₁_nerveCocone_assoc]
    refine (congrArg (fun φ => fst _ _ ≫ φ) (const_comp _ _)).trans ((comp_const _ _).trans ?_)
    exact (const_comp (⟨_, hx⟩ : (fibre q (NDelta.corolla n) : SSet.{u}) _⦋0⦌)
      (fibre q (NDelta.corolla n)).ι).symm

/-- For the identity of the base, the projection from the nerve of the opposite of `Δⁿ_{/I}`
is a composite algebra of shape `I`: the colimits asked for are taken in a point. -/
theorem isComposite_id_overProj (I : Fin n → SimplexCategory) :
    DeltaAlg.IsComposite (𝟙 (NDelta.{u} n)) I (NDelta.overProj.{u} I) := by
  have h := isComposite_overProj_comp_inv (𝟙 (NDelta.{u} n)) I
  rwa [IsIso.inv_id, Category.comp_id] at h

end InfinityCat
