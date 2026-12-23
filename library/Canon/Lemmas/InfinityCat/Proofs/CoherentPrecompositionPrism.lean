import Canon.Bridge.Proofs.InfinityCat.KanExtensions.MappingUnit
import Canon.Lemmas.InfinityCat.VerticalPrecompositionFibre

/-!
# The triangle of a composite in a coherent nerve

For families `e` of maps from `o` to `f` and `x` of maps from `f` to `n` of a simplicial category
there is a family of triangles of the coherent nerve whose edges are the families of edges of
`e`, of `x` and of their composites.

## Main results

* `CoherentNerve.BottomAction.exists_prism`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet
open InfinityCat.KanExtensions (isConstantAtZero_const)

noncomputable section

namespace CoherentNerve.BottomAction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : SSet.{max u v}} {o f n : C}

/-- The family of edges of a family of maps. -/
abbrev edges (x : K ⟶ liftedHom f n) : K ⊗ Δ[1] ⟶ SimplicialNerve C :=
  nerveMap (fst K Δ[1] ≫ x) (isConstantAtZero_const n (snd K Δ[1]))

/-- Precomposing a family marked `0` everywhere gives the constant family. -/
theorem nerveMap_eq_const {L : SSet.{max u v}} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}
    {m' m : C} (e : L ⟶ liftedHom m' m)
    (H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => h) τ)
    (hτ : τ = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    nerveMap e H = SSet.const (vertexOf m') := by
  subst hτ
  ext d y
  exact nerveMap_app_of_zero e H y fun _ => rfl

/-- Precomposing a family marked `1` everywhere changes nothing. -/
theorem nerveMap_eq_self {L : SSet.{max u v}} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}
    {m' m : C} (e : L ⟶ liftedHom m' m)
    (H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => h) τ)
    (hτ : τ = SSet.const (stdSimplex.obj₀Equiv.symm 1)) : nerveMap e H = h := by
  subst hτ
  ext d y
  exact nerveMap_app_of_one e H y fun _ => rfl

/-- **The triangle of a composite.** -/
theorem exists_prism (e : K ⟶ liftedHom o f) (x : K ⟶ liftedHom f n) (ex : K ⟶ liftedHom o n)
    (hex : ∀ (d : SimplexCategoryᵒᵖ) (y : K.obj d),
      (ex.app d y).down = sComp (e.app d y).down (x.app d y).down) :
    ∃ P : K ⊗ Δ[2] ⟶ SimplicialNerve C, (K ◁ stdSimplex.δ 2) ≫ P = edges e ∧
      (K ◁ stdSimplex.δ 0) ≫ P = edges x ∧ (K ◁ stdSimplex.δ 1) ≫ P = edges ex := by
  let τ₀ : K ⊗ Δ[2] ⟶ Δ[1] := snd _ _ ≫ stdSimplex.σ 0
  let τ₁ : K ⊗ Δ[2] ⟶ Δ[1] := snd _ _ ≫ stdSimplex.σ 1
  let h := nerveMap (fst K Δ[2] ≫ x) (isConstantAtZero_const n τ₀)
  have hH : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => f) ⟨⟩ (fun _ => h) τ₁ := by
    refine ⟨fun _ d y hy => nerveMap_app_of_zero _ _ y fun a => ?_, fun _ _ _ _ => rfl⟩
    have h₁ := hy a
    change (stdSimplex.objEquiv ((stdSimplex.σ 1 : (Δ[2] : SSet.{max u v}) ⟶ Δ[1]).app d y.2)
      ).toOrderHom a.down = 0 at h₁
    change (stdSimplex.objEquiv ((stdSimplex.σ 0 : (Δ[2] : SSet.{max u v}) ⟶ Δ[1]).app d y.2)
      ).toOrderHom a.down = 0
    change (1 : Fin 2).predAbove ((stdSimplex.objEquiv y.2).toOrderHom a.down) = 0 at h₁
    change (0 : Fin 2).predAbove ((stdSimplex.objEquiv y.2).toOrderHom a.down) = 0
    revert h₁
    generalize (stdSimplex.objEquiv y.2).toOrderHom a.down = i
    fin_cases i <;> decide
  obtain ⟨h₀, h₁, h₂⟩ := InfinityCat.stdSimplex_δ_σ_zero.{max u v}
  obtain ⟨g₂, g₁, g₀⟩ := InfinityCat.stdSimplex_δ_σ_one.{max u v}
  refine ⟨nerveMap (fst K Δ[2] ≫ e) hH, ?_, ?_, ?_⟩
  · rw [comp_nerveMap]
    refine nerveMap_congr _ _ _ (whiskerLeft_fst_assoc _ _ _) ?_ ?_
    · rw [comp_nerveMap]
      refine nerveMap_eq_const _ _ ?_
      rw [whiskerLeft_snd_assoc, h₂, SSet.comp_const]
    · rw [whiskerLeft_snd_assoc, g₂, Category.comp_id]
  · rw [comp_nerveMap]
    refine (nerveMap_eq_self _ _ ?_).trans ?_
    · rw [whiskerLeft_snd_assoc, g₀, SSet.comp_const]
    · rw [comp_nerveMap]
      refine nerveMap_congr _ _ _ (whiskerLeft_fst_assoc _ _ _) (SSet.comp_const _ _) ?_
      rw [whiskerLeft_snd_assoc, h₀, Category.comp_id]
  · rw [comp_nerveMap]
    have hτ : (K ◁ stdSimplex.δ 1) ≫ τ₁ = snd K Δ[1] := by
      rw [whiskerLeft_snd_assoc, g₁, Category.comp_id]
    refine (nerveMap_congr _ _ (h' := edges x) (τ' := snd K Δ[1]) ?_ (whiskerLeft_fst_assoc _ _ _)
      ?_ hτ).trans (nerveMap_nerveMap (fst K Δ[1] ≫ x) _ (fst K Δ[1] ≫ e) (fst K Δ[1] ≫ ex)
        (fun d y => hex d y.1) ?_)
    · exact ⟨fun _ d y hy => nerveMap_app_of_zero _ _ y hy, fun _ _ _ _ => rfl⟩
    · rw [comp_nerveMap]
      refine nerveMap_congr _ _ _ (whiskerLeft_fst_assoc _ _ _) (SSet.comp_const _ _) ?_
      rw [whiskerLeft_snd_assoc, h₁, Category.comp_id]
    · exact ⟨fun _ d y hy => nerveMap_app_of_zero _ _ y hy, fun _ _ _ _ => rfl⟩

end CoherentNerve.BottomAction
