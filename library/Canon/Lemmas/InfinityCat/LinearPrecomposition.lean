import Canon.InfinityCat.LinearAdjunction
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Restriction along linear functors

The linear functors out of tensored infinity-categories depend contravariantly on the source: a
linear functor restricts them, and an adjunction of linear functors gives an adjunction of the
infinity-categories of linear functors, with restriction along the left adjoint as right adjoint.
These are cases of the restriction of sections with a property along maps over the base.
All of this holds inside any full subcategories that the restrictions respect, such as the
colimit-preserving linear functors.

## Main definitions and results

* `InfinityCat.linearFunctorsOn`: linear functors with a property, a full subcategory.
* `InfinityCat.linearRestriction`: restriction along a linear functor.
* `InfinityCat.IsLinearAdjunction.restriction`: the adjunction of restrictions.
* `InfinityCat.IsLinearAdjunction.cocontinuousRestriction`: its cocontinuous case.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M N L E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}
  {s : E ⟶ A}

/-- The identity is linear. -/
theorem isLinearFunctor_id (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    IsLinearFunctor p r r (𝟙 M) :=
  ⟨Category.id_comp r, fun _ he => he⟩

/-- A composite of linear functors is linear. -/
theorem IsLinearFunctor.comp {l : L ⟶ A} {F : L ⟶ M} {G : M ⟶ N}
    (hF : IsLinearFunctor p l r F) (hG : IsLinearFunctor p r r' G) :
    IsLinearFunctor p l r' (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he => hG.2 _ (hF.2 e he)⟩

/-- The underlying functor of a composite of linear functors is the composite of theirs. -/
theorem IsLinearFunctor.underlying_comp {l : L ⟶ A} {F : L ⟶ M} {G : M ⟶ N}
    (hF : IsLinearFunctor p l r F) (hG : IsLinearFunctor p r r' G) :
    (hF.comp hG).underlying = hF.underlying ≫ hG.underlying :=
  (cancel_mono (tensoredUnderlying p r').ι).1 rfl

/-- A vertex of the simplicial set of maps is a linear functor exactly when its map is. -/
theorem vertex_mem_linearFunctors_iff (x : ((ihom M).obj E) _⦋0⦌) :
    x ∈ (linearFunctors p r s).obj (op ⦋0⦌) ↔
      IsLinearFunctor p r s ((homVertexEquiv M E).symm x) := by
  refine (and_congr (vertex_mem_fibre_iff _ _ _) (vertex_mem_fullSubcomplex_iff _)).trans
    ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine (homVertexEquiv M A).symm.injective ?_
  rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply]
  exact h.1

variable (p r s) in
/-- The linear functors with the property `P`: a full subcategory of the linear functors. -/
noncomputable abbrev linearFunctorsOn (P : (M ⟶ E) → Prop) : ((ihom M).obj E).Subcomplex :=
  linearFunctors p r s ⊓ fullSubcomplex _ {x | P ((homVertexEquiv M E).symm x)}

/-- The colimit-preserving linear functors are the linear functors with that property. -/
theorem cocontinuousLinearFunctors_eq :
    cocontinuousLinearFunctors.{w} p r s =
      linearFunctorsOn p r s fun F =>
        ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying :=
  rfl

/-- The linear functors into a tensored infinity-category form an infinity-category, as the map
to `A` is an inner fibration. -/
instance quasicategory_linearFunctors [InnerFibration s] :
    Quasicategory (linearFunctors p r s : SSet.{u}) :=
  quasicategory_inf_fullSubcomplex (fibre ((ihom M).map s) (homVertexEquiv M A r)) _

/-- The linear functors with a property form an infinity-category. -/
instance quasicategory_linearFunctorsOn [InnerFibration s] (P : (M ⟶ E) → Prop) :
    Quasicategory (linearFunctorsOn p r s P : SSet.{u}) :=
  quasicategory_inf_fullSubcomplex _ _

variable (p r s) in
/-- The infinity-category of linear functors with a property, bundled. -/
noncomputable abbrev linearFunctorsOnQCat [InnerFibration s] (P : (M ⟶ E) → Prop) :
    SSet.QCat.{u} :=
  ⟨linearFunctorsOn p r s P, inferInstanceAs (Quasicategory (linearFunctorsOn p r s P : SSet.{u}))⟩

/-- A vertex of the linear functors with a property is a linear functor with that property. -/
theorem linearFunctorsOn_vertex {P : (M ⟶ E) → Prop}
    (x : (linearFunctorsOn p r s P : SSet.{u}) _⦋0⦌) :
    IsLinearFunctor p r s ((homVertexEquiv M E).symm x.1) ∧
      P ((homVertexEquiv M E).symm x.1) :=
  ⟨(vertex_mem_linearFunctors_iff _).1 x.2.1, (vertex_mem_fullSubcomplex_iff _).1 x.2.2⟩

/-- The linear functors with a property are the sections over `A` that are linear and have it. -/
theorem linearFunctorsOn_eq (P : (M ⟶ E) → Prop) :
    linearFunctorsOn p r s P = sectionsWith s r fun F => IsLinearFunctor p r s F ∧ P F :=
  le_antisymm (fun _ _ hx => ⟨hx.1.1, fun f => ⟨hx.1.2 f, hx.2 f⟩⟩)
    fun _ _ hx => ⟨⟨hx.1, fun f => (hx.2 f).1⟩, fun f => (hx.2 f).2⟩

section Transformation

variable {P : (M ⟶ E) → Prop} {Q : (N ⟶ E) → Prop}

/-- Restriction along a linear functor carries linear functors to linear functors. -/
theorem range_linearRestriction_le {F : M ⟶ N} (hF : IsLinearFunctor p r r' F)
    (hPQ : ∀ G : N ⟶ E, IsLinearFunctor p r' s G → Q G → P (F ≫ G)) :
    Subcomplex.range ((linearFunctorsOn p r' s Q).ι ≫ (MonoidalClosed.pre F).app E) ≤
      linearFunctorsOn p r s P := by
  rw [linearFunctorsOn_eq Q, linearFunctorsOn_eq P]
  exact range_sectionsPrecomposition_le hF.1 fun G _ hG =>
    ⟨hF.comp hG.1, hPQ G hG.1 hG.2⟩

/-- Restriction of linear functors along a linear functor. -/
noncomputable def linearRestriction {F : M ⟶ N} (hF : IsLinearFunctor p r r' F)
    (hPQ : ∀ G : N ⟶ E, IsLinearFunctor p r' s G → Q G → P (F ≫ G)) :
    (linearFunctorsOn p r' s Q : SSet.{u}) ⟶ (linearFunctorsOn p r s P : SSet.{u}) :=
  Subcomplex.lift _ (range_linearRestriction_le hF hPQ)

/-- Restriction of linear functors is precomposition. -/
@[reassoc]
theorem linearRestriction_ι {F : M ⟶ N} (hF : IsLinearFunctor p r r' F)
    (hPQ : ∀ G : N ⟶ E, IsLinearFunctor p r' s G → Q G → P (F ≫ G)) :
    linearRestriction hF hPQ ≫ (linearFunctorsOn p r s P).ι =
      (linearFunctorsOn p r' s Q).ι ≫ (MonoidalClosed.pre F).app E :=
  rfl

/-- The underlying functor of a linear composite preserves small colimits if both do. -/
theorem exists_preservesSmallColimits_comp {F : M ⟶ N} (hF : IsLinearFunctor p r r' F)
    (hFc : SSet.PreservesSmallColimits.{w} hF.underlying) {G : N ⟶ E}
    (hG : ∃ h : IsLinearFunctor p r' s G, SSet.PreservesSmallColimits.{w} h.underlying) :
    ∃ h : IsLinearFunctor p r s (F ≫ G), SSet.PreservesSmallColimits.{w} h.underlying := by
  obtain ⟨hG, hGc⟩ := hG
  refine ⟨hF.comp hG, ?_⟩
  rw [hF.underlying_comp hG]
  exact PresentableObj.preservesSmallColimits_comp hFc hGc

end Transformation

section Adjunction

variable {M₀ N₀ : SSet.QCat.{u}} {r₀ : M₀.obj ⟶ A} {r₁ : N₀.obj ⟶ A} {F : M₀ ⟶ N₀} {G : N₀ ⟶ M₀}
  {adj : Adjunction F G} [InnerFibration s] {P : (M₀.obj ⟶ E) → Prop} {Q : (N₀.obj ⟶ E) → Prop}

/-- An adjunction of linear functors lies over `A`. -/
theorem IsLinearAdjunction.isOver (hadj : IsLinearAdjunction p r₀ r₁ adj) :
    adj.IsOver r₀ r₁ :=
  ⟨hadj.1.1, hadj.2.1.1, hadj.2.2⟩

/-- An adjunction of linear functors gives an adjunction of infinity-categories of linear
functors: restriction along the right adjoint is left adjoint to restriction along the left
adjoint. -/
noncomputable def IsLinearAdjunction.restriction (hadj : IsLinearAdjunction p r₀ r₁ adj)
    (hF : ∀ H, IsLinearFunctor p r₁ s H → Q H → P (F.hom ≫ H))
    (hG : ∀ H, IsLinearFunctor p r₀ s H → P H → Q (G.hom ≫ H)) :
    Adjunction (C := linearFunctorsOnQCat p r₀ s P) (D := linearFunctorsOnQCat p r₁ s Q)
      (ObjectProperty.homMk (linearRestriction hadj.2.1 hG))
      (ObjectProperty.homMk (linearRestriction hadj.1 hF)) :=
  hadj.isOver.restrictionOfEq (fun H _ hH => ⟨hadj.1.comp hH.1, hF H hH.1 hH.2⟩)
    (fun H _ hH => ⟨hadj.2.1.comp hH.1, hG H hH.1 hH.2⟩) (linearFunctorsOn_eq P)
    (linearFunctorsOn_eq Q) _ _

/-- An adjunction of linear functors with colimit-preserving underlying functors gives an
adjunction of the infinity-categories of colimit-preserving linear functors. -/
noncomputable def IsLinearAdjunction.cocontinuousRestriction
    (hadj : IsLinearAdjunction p r₀ r₁ adj)
    (hF : SSet.PreservesSmallColimits.{w} hadj.1.underlying)
    (hG : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying) :
    Adjunction
      (C := linearFunctorsOnQCat p r₀ s fun H =>
        ∃ h : IsLinearFunctor p r₀ s H, SSet.PreservesSmallColimits.{w} h.underlying)
      (D := linearFunctorsOnQCat p r₁ s fun H =>
        ∃ h : IsLinearFunctor p r₁ s H, SSet.PreservesSmallColimits.{w} h.underlying)
      (ObjectProperty.homMk (linearRestriction hadj.2.1 fun _ _ hH =>
        exists_preservesSmallColimits_comp hadj.2.1 hG hH))
      (ObjectProperty.homMk (linearRestriction hadj.1 fun _ _ hH =>
        exists_preservesSmallColimits_comp hadj.1 hF hH)) :=
  hadj.restriction _ _

end Adjunction

end InfinityCat
