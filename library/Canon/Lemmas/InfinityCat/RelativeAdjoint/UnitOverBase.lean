import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LeftAdjunctionOver
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalBaseChange

/-!
# Adjunctions with unit over the base

An adjunction `F ⊣ G` between inner fibrations over an infinity-category whose unit lies over
identities is an adjunction over the base: the components of the unit are initial among all arrows
out of their sources into values of `G`, hence among the vertical ones, so that the counit and the
triangles can be chosen over the base.  It follows that `F` carries coCartesian edges to
coCartesian edges and is left adjoint to `G` on every fibre (Lurie, *Higher algebra*,
Propositions 7.3.2.5 and 7.3.2.6).

## Main results

* `InfinityCat.exists_adjunction_isOver_of_unit`: the adjunction over the base.
* `InfinityCat.IsRelativeLeftAdjoint.isCoCartesianEdge_map`: coCartesian edges are preserved.
* `InfinityCat.IsRelativeLeftAdjoint.nonempty_adjunction_fibre`: the adjunctions of the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (component)

variable {C D : SSet.QCat.{u}}

namespace vertArrows

/-- A vertex whose arrow is a component of the unit of an adjunction is initial among all the
arrows out of its source into values of the right adjoint. -/
theorem isInitialOver_π₀_of_unit {P : SSet.{u}} {q : C.obj ⟶ P} (hP : ∀ {T : SSet.{u}}
    (a b : T ⟶ P), a = b) {F : C ⟶ D} {G : D ⟶ C} (adj : InfinityCat.Adjunction F G)
    (c : C.obj _⦋0⦌) (z : (vertArrows q (𝟙 C.obj) G.hom) _⦋0⦌)
    (hz : (π₁ q (𝟙 C.obj) G.hom).app _ z = F.hom.app _ c)
    (hza : cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) =
      (component adj.unit adj.ι₀_unit adj.ι₁_unit c).edge) :
    IsInitialOver (π₀ q (𝟙 C.obj) G.hom) z := by
  have := C.property
  have := D.property
  intro k σ τ hστ hσz
  let swap : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (∂Δ[k + 1] : SSet.{u}) :=
    lift (snd _ _) (fst _ _)
  let swap' : Δ[1] ⊗ (Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  let g : (∂Δ[k + 1] : SSet.{u}) ⟶ D.obj := σ ≫ π₁ q (𝟙 C.obj) G.hom
  let e : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ C.obj := swap ≫ arrow σ
  have hswap₀ : (ι₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) ≫ swap = endIncl 0 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hswap₁ : (ι₁ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) ≫ swap = endIncl 1 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hswap' : ∀ (ε : Fin 2), endIncl ε (Δ[k + 1] : SSet.{u}) ≫ swap' =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
  have e₀ : ι₀ ≫ e = ∂Δ[k + 1].ι ≫ τ := by
    rw [reassoc_of% hswap₀, endIncl_zero_arrow, Category.comp_id, hστ]
  have e₁ : ι₁ ≫ e = g ≫ G.hom := by
    rw [reassoc_of% hswap₁, endIncl_one_arrow, Category.assoc]
  have hvert : ∀ b : (Δ[k + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[k + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (k + 1) (Nat.succ_pos k)]
    exact Set.mem_univ _
  obtain ⟨σ', hσ₂, hσ₀, hσ₁⟩ := adj.left_triangle
  have a₀ : ι₀ ≫ adj.unit ≫ F.hom = F.hom := by
    rw [← Category.assoc, adj.ι₀_unit, Category.id_comp]
  have a₁ : ι₁ ≫ adj.unit ≫ F.hom = (F.hom ≫ G.hom) ≫ F.hom := by
    rw [← Category.assoc, adj.ι₁_unit]
  have b₀ : ι₀ ≫ F.hom ▷ Δ[1] ≫ adj.counit = (F.hom ≫ G.hom) ≫ F.hom := by
    rw [ι₀_comp_assoc, adj.ι₀_counit, Category.assoc]
  have b₁ : ι₁ ≫ F.hom ▷ Δ[1] ≫ adj.counit = F.hom := by
    rw [ι₁_comp_assoc, adj.ι₁_counit, Category.comp_id]
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := by rw [ι₀_fst_assoc]) (c₁ := by rw [ι₁_fst_assoc]) hσ₂ hσ₀ hσ₁ c
  have hiso : IsIso (Truncated.HomotopyCategory.homMk
      (component (adj.unit ≫ F.hom) a₀ a₁ c).toTruncated ≫
        Truncated.HomotopyCategory.homMk
          (component (F.hom ▷ Δ[1] ≫ adj.counit) b₀ b₁ c).toTruncated) := by
    rw [Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated, MapEdge.component_fst]
    erw [Truncated.HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨g', h', hg', hh', h₀, h₁⟩ := exists_arrow_extension_unit adj.unit adj.counit
    adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit adj.ι₁_counit adj.right_triangle
    ∂Δ[k + 1] hvert g τ e e₀ e₁ fun m b _ hb => by
      refine isIso_homMk_comp_congr ?_ ?_ hiso
      · change SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ adj.unit ≫ F.hom) =
          SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ e ≫ F.hom)
        rw [map_const_first_boundary hb (hvert _), ← Category.assoc, ← Category.assoc,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        refine congrArg (F.hom.app _) (hza.symm.trans ?_)
        rw [← hσz, ← cylinderEdge_whiskerLeft_app, ← yonedaEquiv_swap_eq_cylinderEdge]
        rfl
      · change SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ F.hom ▷ Δ[1] ≫ adj.counit) =
          SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ adj.counit)
        rw [map_const_first_boundary hb (hvert _), lift_whiskerRight_assoc, lift_whiskerRight_assoc,
          const_comp, const_comp]
        refine congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ adj.counit))
          (hz.symm.trans ?_)
        rw [← hσz]
        rfl
  obtain ⟨l, hl₀, hl₁, hla⟩ := exists_lift (q := q) (f₀ := 𝟙 C.obj) (f₁ := G.hom)
    τ g' (swap' ≫ h')
    (by
      rw [reassoc_of% hswap' 0]
      change ι₀ ≫ h' = _
      rw [h₀, Category.comp_id])
    (by
      rw [reassoc_of% hswap' 1]
      change ι₁ ≫ h' = _
      rw [h₁])
    (hP _ _)
  refine ⟨l, hom_ext ?_ ?_ ?_, hl₀⟩
  · rw [Category.assoc, hl₀, hστ]
  · rw [Category.assoc, hl₁, hg']
  · rw [arrow_comp, hla]
    have hsq : (Δ[1] : SSet.{u}) ◁ ∂Δ[k + 1].ι ≫ swap' =
        lift (snd (Δ[1] : SSet.{u}) _) (fst _ _) ≫ ∂Δ[k + 1].ι ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
    rw [reassoc_of% hsq, hh']
    have : lift (snd (Δ[1] : SSet.{u}) (∂Δ[k + 1] : SSet.{u})) (fst _ _) ≫ swap = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
    rw [reassoc_of% this]

end vertArrows

/-- **An adjunction with unit over the base is an adjunction over the base**, and its left adjoint
carries coCartesian edges to coCartesian edges. -/
theorem exists_adjunction_isOver_of_unit {S : SSet.{u}} [Quasicategory S] {p : C.obj ⟶ S}
    [InnerFibration p] {F : C ⟶ D} {G : D ⟶ C} [InnerFibration (G.hom ≫ p)]
    (hF : F.hom ≫ G.hom ≫ p = p) (adj : InfinityCat.Adjunction F G)
    (hη : adj.unit ≫ p = fst _ _ ≫ p) :
    ∃ adj' : InfinityCat.Adjunction F G, adj'.unit = adj.unit ∧ adj'.IsOver p (G.hom ≫ p) ∧
      ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (G.hom ≫ p) (F.hom.app _ e) := by
  let swap : (Δ[1] : SSet.{u}) ⊗ C.obj ⟶ C.obj ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hswap₀ : endIncl 0 C.obj ≫ swap = ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hswap₁ : endIncl 1 C.obj ≫ swap = ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  obtain ⟨s, hs₀, hs₁, hsa⟩ := vertArrows.exists_lift (q := p) (f₀ := 𝟙 C.obj) (f₁ := G.hom)
    (𝟙 C.obj) F.hom (swap ≫ adj.unit)
    (by rw [reassoc_of% hswap₀, adj.ι₀_unit, Category.comp_id])
    (by rw [reassoc_of% hswap₁, adj.ι₁_unit])
    (by rw [Category.assoc, hη, lift_fst_assoc, Category.id_comp, Category.id_comp])
  let ρ : S ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from S
  have hinit : ∀ c, IsInitialOver (vertArrows.π₀ p (𝟙 C.obj) G.hom) (s.app _ c) := fun c => by
    refine vertArrows.isInitialOver_of_toBase ρ (vertArrows.isInitialOver_π₀_of_unit
      (SSet.stdSimplex.isTerminalObj₀.hom_ext · ·) adj c _ ?_ ?_)
    · rw [← NatTrans.comp_app_apply, vertArrows.toBase_π₁, ← NatTrans.comp_app_apply, hs₁]
    · have h : SSet.const (X := Δ[0]) ((vertArrows.toBase ρ).app _ (s.app _ c)) =
          (SSet.const c ≫ s) ≫ vertArrows.toBase ρ := by
        rw [SSet.const_comp, SSet.const_comp]
      rw [h, vertArrows.arrow_toBase, vertArrows.arrow_comp, hsa]
      refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ adj.unit) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap, SSet.comp_const]
  obtain ⟨ε, ε₀, ε₁, εq, ⟨σ, σq, σ₂, σ₀, σ₁⟩, τ, τq, τ₂, τ₀, τ₁⟩ :=
    vertArrows.exists_counit_of_isInitialOver s hs₀ hinit
  have hunit : vertArrows.unit s = adj.unit := by
    rw [vertArrows.unit, hsa, ← Category.assoc]
    refine (congrArg (· ≫ adj.unit) ?_).trans (Category.id_comp _)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap, intervalSwap]
  rw [hs₁] at σ₂ σ₀ σ₁
  rw [hunit] at σ₂
  rw [hunit] at τ₂
  rw [hs₁] at ε₀
  refine ⟨{ adj with
      counit := ε
      ι₀_counit := ε₀
      ι₁_counit := ε₁
      left_triangle := ⟨σ, σ₂, σ₀, σ₁⟩
      right_triangle := ⟨τ, τ₂, τ₀, τ₁⟩ }, rfl,
    ⟨hF, rfl, hη, εq, ⟨σ, σq, σ₂, σ₀, σ₁⟩, τ, τq, τ₂, τ₀, τ₁⟩, fun e he => ?_⟩
  have h := vertArrows.isCoCartesianEdge_target s hs₀ hinit he
  rwa [hs₁] at h

namespace IsRelativeLeftAdjoint

variable {S : SSet.{u}} [Quasicategory S] {p : C.obj ⟶ S} {q : D.obj ⟶ S} {G : D ⟶ C}
  {F : C ⟶ D}

/-- **A left adjoint relative to the base preserves coCartesian edges.** -/
theorem isCoCartesianEdge_map [InnerFibration p] [InnerFibration q]
    (h : IsRelativeLeftAdjoint p q G F) {e : C.obj _⦋1⦌} (he : IsCoCartesianEdge p e) :
    IsCoCartesianEdge q (F.hom.app _ e) := by
  obtain ⟨rfl, hF, adj, hη⟩ := h
  obtain ⟨-, -, -, h⟩ := exists_adjunction_isOver_of_unit hF adj hη
  exact h e he

/-- **A left adjoint relative to the base is a left adjoint on every fibre.** -/
theorem nonempty_adjunction_fibre [InnerFibration p] [InnerFibration q]
    (h : IsRelativeLeftAdjoint p q G F) (s : S _⦋0⦌)
    [hC : Quasicategory (fibre p s : SSet.{u})] [hD : Quasicategory (fibre q s : SSet.{u})] :
    Nonempty (InfinityCat.Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩)
      (ObjectProperty.homMk (fibreMap F.hom h.2.1 s))
      (ObjectProperty.homMk (fibreMap G.hom h.1 s))) := by
  obtain ⟨rfl, hF, adj, hη⟩ := h
  obtain ⟨adj', -, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, -⟩ := exists_adjunction_isOver_of_unit hF adj hη
  exact nonempty_adjunction_fibreMap h₁ h₂ adj' h₃ h₄ h₅ h₆ s

end IsRelativeLeftAdjoint

end InfinityCat
