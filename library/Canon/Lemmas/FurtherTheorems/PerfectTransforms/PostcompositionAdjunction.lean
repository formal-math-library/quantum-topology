import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition

/-!
# Composition with adjoint linear functors

An adjunction of linear functors gives, by composition, an adjunction between the
infinity-categories of linear functors into its two ends, whose counit is composition with the
counit.  This holds inside any properties that composition respects.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_adjunction_linearPostcomposition`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheorems.PerfectTransforms

section Families

variable {A M E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A} {s' : E' ⟶ A}
  {P : (M ⟶ E) → Prop} {P' : (M ⟶ E') → Prop}

/-- Two maps into the linear functors with a property agree if their maps of two variables do. -/
theorem linearFunctorsOn_hom_ext {T : SSet.{u}} {f g : T ⟶ (linearFunctorsOn p r s P : SSet.{u})}
    (h : MonoidalClosed.uncurry (f ≫ (linearFunctorsOn p r s P).ι) =
      MonoidalClosed.uncurry (g ≫ (linearFunctorsOn p r s P).ι)) : f = g :=
  (cancel_mono _).1 (MonoidalClosed.uncurry_injective h)

/-- A transformation over `A` acts on linear functors by composition, if its values do. -/
theorem exists_postcompositionFamily {S : SSet.{u}} (h : E ⊗ S ⟶ E') (hh : h ≫ s' = fst E S ≫ s)
    (hv : ∀ (K : M ⟶ E) (v : S _⦋0⦌), IsLinearFunctor p r s K → P K →
      IsLinearFunctor p r s' (K ≫ lift (𝟙 E) (SSet.const v) ≫ h) ∧
        P' (K ≫ lift (𝟙 E) (SSet.const v) ≫ h)) :
    ∃ t : (linearFunctorsOn p r s P : SSet.{u}) ⊗ S ⟶ (linearFunctorsOn p r s' P' : SSet.{u}),
      MonoidalClosed.uncurry (t ≫ (linearFunctorsOn p r s' P').ι) =
        (α_ M _ S).inv ≫ MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι ▷ S ≫ h := by
  have hev : MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι ≫ s = fst _ _ ≫ r :=
    uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  refine exists_hom_linearFunctorsOn _ ?_ fun ⟨x, v⟩ => ?_
  · rw [Category.assoc, Category.assoc, hh, whiskerRight_fst_assoc, hev]
    simp
  · have e : lift (𝟙 M) (SSet.const (X := M) (Y := (linearFunctorsOn p r s P : SSet.{u}) ⊗ S)
          (x, v)) ≫ (α_ M _ S).inv ≫
          MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι ▷ S ≫ h =
        (homVertexEquiv M E).symm x.1 ≫ lift (𝟙 E) (SSet.const v) ≫ h := by
      have hx : (homVertexEquiv M E).symm x.1 = lift (𝟙 M) (SSet.const x) ≫
          MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι :=
        homVertexEquiv_symm_family (linearFunctorsOn p r s P).ι x
      rw [hx]
      simp only [← Category.assoc]
      refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [Category.assoc, whiskerRight_fst, lift_fst, Category.comp_id]
        simp only [← Category.assoc]
        refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · simp
        · simp
          rfl
      · simp
        rfl
    rw [e]
    exact hv _ v (linearFunctorsOn_vertex x).1 (linearFunctorsOn_vertex x).2

/-- The start of a family of composites. -/
theorem ι₀_postcompositionFamily {K X Y Z : SSet.{u}} (e : K ⊗ X ⟶ Y) (h : Y ⊗ Δ[1] ⟶ Z) :
    K ◁ (ι₀ : X ⟶ X ⊗ Δ[1]) ≫ (α_ K X Δ[1]).inv ≫ e ▷ Δ[1] ≫ h = e ≫ ι₀ ≫ h := by
  simp only [← Category.assoc]
  congr 1

/-- The end of a family of composites. -/
theorem ι₁_postcompositionFamily {K X Y Z : SSet.{u}} (e : K ⊗ X ⟶ Y) (h : Y ⊗ Δ[1] ⟶ Z) :
    K ◁ (ι₁ : X ⟶ X ⊗ Δ[1]) ≫ (α_ K X Δ[1]).inv ≫ e ▷ Δ[1] ≫ h = e ≫ ι₁ ≫ h := by
  simp only [← Category.assoc]
  congr 1

/-- A family of composites along a map of parameters. -/
theorem whiskerLeft_postcompositionFamily {K X Y Z S T : SSet.{u}} (e : K ⊗ X ⟶ Y) (d : S ⟶ T)
    (h : Y ⊗ T ⟶ Z) :
    K ◁ (X ◁ d) ≫ (α_ K X T).inv ≫ e ▷ T ≫ h = (α_ K X S).inv ≫ e ▷ S ≫ Y ◁ d ≫ h := by
  simp only [← Category.assoc]
  congr 1

/-- A family of composites along a map of the first functors. -/
theorem whiskerRight_postcompositionFamily {K W X Y Z S : SSet.{u}} (e : K ⊗ X ⟶ Y) (g : W ⟶ X)
    (h : Y ⊗ S ⟶ Z) :
    K ◁ (g ▷ S) ≫ (α_ K X S).inv ≫ e ▷ S ≫ h = (α_ K W S).inv ≫ (K ◁ g ≫ e) ▷ S ≫ h := by
  simp only [← Category.assoc]
  congr 1

/-- A constant family of composites. -/
theorem fst_postcompositionFamily {K X Y Z S : SSet.{u}} (e : K ⊗ X ⟶ Y) (g : Y ⟶ Z) :
    (α_ K X S).inv ≫ e ▷ S ≫ fst _ _ ≫ g = K ◁ fst X S ≫ e ≫ g := by
  rw [whiskerRight_fst_assoc, ← Category.assoc]
  congr 1

/-- Composition with linear functors, as a map of two variables. -/
theorem uncurry_comp_linearPostcomposition {T : SSet.{u}} {F : E ⟶ E'}
    (hF : IsLinearFunctor p s s' F)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F))
    (t : T ⟶ (linearFunctorsOn p r s P : SSet.{u})) :
    MonoidalClosed.uncurry ((t ≫ linearPostcomposition hF hPQ) ≫
        (linearFunctorsOn p r s' P').ι) =
      MonoidalClosed.uncurry (t ≫ (linearFunctorsOn p r s P).ι) ≫ F := by
  rw [Category.assoc, linearPostcomposition_ι, ← Category.assoc,
    MonoidalClosed.uncurry_natural_right]

/-- Composition with a linear functor, as a map of two variables. -/
theorem uncurry_linearPostcomposition {F : E ⟶ E'} (hF : IsLinearFunctor p s s' F)
    (hPQ : ∀ K : M ⟶ E, IsLinearFunctor p r s K → P K → P' (K ≫ F)) :
    MonoidalClosed.uncurry (linearPostcomposition hF hPQ ≫ (linearFunctorsOn p r s' P').ι) =
      MonoidalClosed.uncurry (linearFunctorsOn p r s P).ι ≫ F := by
  rw [linearPostcomposition_ι, MonoidalClosed.uncurry_natural_right]

end Families

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {N N' : SSet.QCat.{u}}
  {s : N.obj ⟶ A} {s' : N'.obj ⟶ A} {F : N ⟶ N'} {G : N' ⟶ N}
  {adj : InfinityCat.Adjunction F G} [InnerFibration s] [InnerFibration s']
  {P : (M ⟶ N.obj) → Prop} {P' : (M ⟶ N'.obj) → Prop}

/-- **Composition with adjoint linear functors is an adjunction**, whose counit is composition with
the counit. -/
theorem exists_adjunction_linearPostcomposition (hadj : IsLinearAdjunction p s s' adj)
    (hF : ∀ K, IsLinearFunctor p r s K → P K → P' (K ≫ F.hom))
    (hG : ∀ K, IsLinearFunctor p r s' K → P' K → P (K ≫ G.hom)) :
    ∃ a : InfinityCat.Adjunction (C := linearFunctorsOnQCat p r s P)
        (D := linearFunctorsOnQCat p r s' P')
        (ObjectProperty.homMk (linearPostcomposition hadj.1 hF))
        (ObjectProperty.homMk (linearPostcomposition hadj.2.1 hG)),
      MonoidalClosed.uncurry (a.counit ≫ (linearFunctorsOn p r s' P').ι) =
        (α_ M _ Δ[1]).inv ≫ MonoidalClosed.uncurry (linearFunctorsOn p r s' P').ι ▷ Δ[1] ≫
          adj.counit := by
  obtain ⟨hFl, hGl, hu, hc, ⟨σ, hσ, hσ₂, hσ₀, hσ₁⟩, τ, hτ, hτ₂, hτ₀, hτ₁⟩ := hadj
  have hFG : ∀ K, IsLinearFunctor p r s K → P K →
      IsLinearFunctor p r s (K ≫ F.hom ≫ G.hom) ∧ P (K ≫ F.hom ≫ G.hom) := fun K hK hP => by
    rw [← Category.assoc]
    exact ⟨(hK.comp hFl).comp hGl, hG _ (hK.comp hFl) (hF K hK hP)⟩
  have hGF : ∀ K, IsLinearFunctor p r s' K → P' K →
      IsLinearFunctor p r s' (K ≫ G.hom ≫ F.hom) ∧ P' (K ≫ G.hom ≫ F.hom) := fun K hK hP => by
    rw [← Category.assoc]
    exact ⟨(hK.comp hGl).comp hFl, hF _ (hK.comp hGl) (hG K hK hP)⟩
  obtain ⟨η, hη⟩ := exists_postcompositionFamily (r := r) (P := P) (P' := P) adj.unit hu
    fun K v hK hP => forall_lift_const_one
      (R := fun φ => IsLinearFunctor p r s (K ≫ φ) ∧ P (K ≫ φ)) _
      (by rw [adj.ι₀_unit, Category.comp_id]; exact ⟨hK, hP⟩)
      (by rw [adj.ι₁_unit]; exact hFG K hK hP) v
  obtain ⟨ε, hε⟩ := exists_postcompositionFamily (r := r) (P := P') (P' := P') adj.counit hc
    fun K v hK hP => forall_lift_const_one
      (R := fun φ => IsLinearFunctor p r s' (K ≫ φ) ∧ P' (K ≫ φ)) _
      (by rw [adj.ι₀_counit]; exact hGF K hK hP)
      (by rw [adj.ι₁_counit, Category.comp_id]; exact ⟨hK, hP⟩) v
  obtain ⟨σ', hσ'⟩ := exists_postcompositionFamily (r := r) (P := P) (P' := P') σ hσ
    fun K v hK hP => forall_lift_const_two
      (R := fun φ => IsLinearFunctor p r s' (K ≫ φ) ∧ P' (K ≫ φ)) _
      (by rw [hσ₁, ι₀_fst_assoc]; exact ⟨hK.comp hFl, hF K hK hP⟩)
      (by
        rw [hσ₂, ← Category.assoc ι₁, adj.ι₁_unit, ← Category.assoc]
        exact ⟨(hFG K hK hP).1.comp hFl, hF _ (hFG K hK hP).1 (hFG K hK hP).2⟩)
      (by rw [hσ₁, ι₁_fst_assoc]; exact ⟨hK.comp hFl, hF K hK hP⟩) v
  obtain ⟨τ', hτ'⟩ := exists_postcompositionFamily (r := r) (P := P') (P' := P) τ hτ
    fun K v hK hP => forall_lift_const_two
      (R := fun φ => IsLinearFunctor p r s (K ≫ φ) ∧ P (K ≫ φ)) _
      (by rw [hτ₁, ι₀_fst_assoc]; exact ⟨hK.comp hGl, hG K hK hP⟩)
      (by
        rw [hτ₂, ι₁_comp_assoc, adj.ι₁_unit, ← Category.assoc]
        exact hFG _ (hK.comp hGl) (hG K hK hP))
      (by rw [hτ₁, ι₁_fst_assoc]; exact ⟨hK.comp hGl, hG K hK hP⟩) v
  refine ⟨{
    unit := η
    counit := ε
    ι₀_unit := linearFunctorsOn_hom_ext ?_
    ι₁_unit := linearFunctorsOn_hom_ext ?_
    ι₀_counit := linearFunctorsOn_hom_ext ?_
    ι₁_counit := linearFunctorsOn_hom_ext ?_
    left_triangle := ⟨σ', linearFunctorsOn_hom_ext ?_, linearFunctorsOn_hom_ext ?_,
      linearFunctorsOn_hom_ext ?_⟩
    right_triangle := ⟨τ', linearFunctorsOn_hom_ext ?_, linearFunctorsOn_hom_ext ?_,
      linearFunctorsOn_hom_ext ?_⟩ }, hε⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hη, ι₀_postcompositionFamily,
      adj.ι₀_unit]
    exact (Category.comp_id _).trans (congrArg _ (Category.id_comp _).symm)
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hη, ι₁_postcompositionFamily,
      adj.ι₁_unit]
    exact ((uncurry_comp_linearPostcomposition hGl hG _).trans
      ((congrArg (· ≫ _) (uncurry_linearPostcomposition hFl hF)).trans
        (Category.assoc _ _ _))).symm
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hε, ι₀_postcompositionFamily,
      adj.ι₀_counit]
    exact ((uncurry_comp_linearPostcomposition hFl hF _).trans
      ((congrArg (· ≫ _) (uncurry_linearPostcomposition hGl hG)).trans
        (Category.assoc _ _ _))).symm
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hε, ι₁_postcompositionFamily,
      adj.ι₁_counit]
    exact (Category.comp_id _).trans (congrArg _ (Category.id_comp _).symm)
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hσ']
    refine Eq.trans ?_ (uncurry_comp_linearPostcomposition hFl hF η).symm
    rw [hη]
    rw [Category.assoc, Category.assoc, ← hσ₂, whiskerLeft_postcompositionFamily]
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hσ', whiskerLeft_postcompositionFamily]
    refine (congrArg (fun z => (α_ M _ Δ[1]).inv ≫ MonoidalClosed.uncurry _ ▷ Δ[1] ≫ z)
      hσ₀).trans ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hε]
    refine Eq.trans ?_ (whiskerRight_postcompositionFamily _ _ _).symm
    rw [← comp_whiskerRight_assoc]
    refine congrArg (fun e => (α_ M _ Δ[1]).inv ≫ e ▷ Δ[1] ≫ adj.counit) ?_
    exact (uncurry_linearPostcomposition hFl hF).symm.trans
      (MonoidalClosed.uncurry_natural_left _ _)
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hσ', whiskerLeft_postcompositionFamily]
    refine (congrArg (fun z => (α_ M _ Δ[1]).inv ≫ MonoidalClosed.uncurry _ ▷ Δ[1] ≫ z)
      hσ₁).trans ?_
    refine Eq.trans ?_ (uncurry_comp_linearPostcomposition hFl hF (fst _ _)).symm
    rw [MonoidalClosed.uncurry_natural_left, Category.assoc]
    exact fst_postcompositionFamily _ _
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hτ', whiskerLeft_postcompositionFamily]
    refine (congrArg (fun z => (α_ M _ Δ[1]).inv ≫ MonoidalClosed.uncurry _ ▷ Δ[1] ≫ z)
      hτ₂).trans ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hη]
    refine Eq.trans ?_ (whiskerRight_postcompositionFamily _ _ _).symm
    rw [← comp_whiskerRight_assoc]
    refine congrArg (fun e => (α_ M _ Δ[1]).inv ≫ e ▷ Δ[1] ≫ adj.unit) ?_
    exact (uncurry_linearPostcomposition hGl hG).symm.trans
      (MonoidalClosed.uncurry_natural_left _ _)
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hτ', whiskerLeft_postcompositionFamily]
    refine (congrArg (fun z => (α_ M _ Δ[1]).inv ≫ MonoidalClosed.uncurry _ ▷ Δ[1] ≫ z)
      hτ₀).trans ?_
    refine Eq.trans ?_ (uncurry_comp_linearPostcomposition hGl hG ε).symm
    rw [hε, Category.assoc, Category.assoc]
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hτ', whiskerLeft_postcompositionFamily]
    refine (congrArg (fun z => (α_ M _ Δ[1]).inv ≫ MonoidalClosed.uncurry _ ▷ Δ[1] ≫ z)
      hτ₁).trans ?_
    refine Eq.trans ?_ (uncurry_comp_linearPostcomposition hGl hG (fst _ _)).symm
    rw [MonoidalClosed.uncurry_natural_left, Category.assoc]
    exact fst_postcompositionFamily _ _

end FurtherTheorems.PerfectTransforms
