/-
The map of a foam that is moved by a family of bijections of the plane.
-/
import Canon.Lemmas.FoamCategories.Lasagna.FoamMapMoved
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap

/-!
# Maps of moving foams

If bijections of the plane, one at each height, are `π₀` below the slab and `π₁` above it, a foam
moved by them corresponds to the foam under the renamings by `π₀` and `π₁`.

* `FloerLinks.SmallMove.heightMap`: the bijection of space of a family.
* `FloerLinks.SmallMove.foamMap_comp_renameEquiv_of_moving`: the statement.
-/

noncomputable section

open GlFoam GlFoam.Triangulation

namespace FloerLinks.SmallMove

/-- The family of bijections of the plane applied height by height. -/
def heightMap (Q : ℝ → ℝ × ℝ ≃ ℝ × ℝ) : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ where
  toFun v := (Q v.2 v.1, v.2)
  invFun v := ((Q v.2).symm v.1, v.2)
  left_inv v := Prod.ext ((Q v.2).symm_apply_apply _) rfl
  right_inv v := Prod.ext ((Q v.2).apply_symm_apply _) rfl

/-- The map moves each plane by its bijection. -/
@[simp]
theorem heightMap_apply (Q : ℝ → ℝ × ℝ ≃ ℝ × ℝ) (v : (ℝ × ℝ) × ℝ) :
    heightMap Q v = (Q v.2 v.1, v.2) := rfl

/-- A foam is relabelled into the foam with its vertices moved. -/
def moveRelabelling (X : DecoratedFoam ((ℝ × ℝ) × ℝ)) (φ : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ) :
    X.toFoam.Relabelling (X.mapVertices φ.injective).toFoam where
  tri := Equiv.refl _
  point := φ
  shift := fun _ => 0
  injOn := φ.injective.injOn
  vertex_eq := fun t k => by rw [add_zero]; rfl
  next_eq := fun s => by simp only [add_zero]; rfl
  thickness_eq := fun _ => rfl

/-- The products of decorations are kept. -/
theorem numerator_moveRelabelling {N : ℕ} (X : DecoratedFoam ((ℝ × ℝ) × ℝ))
    (φ : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ) (c : Colouring N X.toFoam) :
    (X.mapVertices φ.injective).numerator ((moveRelabelling X φ).colouringEquiv N c) =
      X.numerator c := by
  refine (moveRelabelling X φ).numerator_colouringEquiv (fun f => ?_) c
  induction f using Quot.inductionOn with
  | h t => exact (MvPolynomial.rename_id_apply (X.decoration (X.toFoam.facet t)).1).symm

variable {N : ℕ} {π₀ π₁ : ℝ × ℝ ≃ ℝ × ℝ} {Γ₀ Γ₁ Δ₀ Δ₁ : PlaneWeb}

/-- **Moving foams.**  A foam relabelled by a family that is `π₀` below the slab and `π₁` above
it, with the same products of decorations, corresponds to the foam under the renamings. -/
theorem foamMap_comp_renameEquiv_of_moving (Q : ℝ → ℝ × ℝ ≃ ℝ × ℝ)
    (hlow : ∀ z ≤ 0, ∀ x, Q z x = π₀ x) (hhigh : ∀ z, 1 ≤ z → ∀ x, Q z x = π₁ x)
    (hΓ₀ : IsDualWeb N Γ₀) (hΔ₀ : IsDualWeb N Δ₀) (hΓ₁ : IsDualWeb N Γ₁) (hΔ₁ : IsDualWeb N Δ₁)
    (h₀ : PlaneWeb.IsRenaming π₀ Γ₀ Δ₀) (h₁ : PlaneWeb.IsRenaming π₁ Γ₁ Δ₁)
    (W₀ : FoamBetween Γ₀ Γ₁) (W : FoamBetween Δ₀ Δ₁) (e : W₀.toFoam.Relabelling W.toFoam)
    (he : ∀ t k, e.point (W₀.vertex t k) = heightMap Q (W₀.vertex t k))
    (hnum : ∀ c, W.numerator (e.colouringEquiv N c) = W₀.numerator c) :
    (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ₀ hΔ₀ h₀).toLinearMap =
      (renameEquiv hΓ₁ hΔ₁ h₁).toLinearMap.comp (StateSpace.foamMap N ℤ W₀) := by
  refine StateSpace.linearMap_ext fun F => ?_
  rw [← sub_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  rw [map_sub, sub_eq_zero]
  show StateSpace.pairingWith N ℤ G (StateSpace.foamMap N ℤ W
      (renameMap hΓ₀ hΔ₀ h₀ (StateSpace.foamClass N ℤ F))) =
    StateSpace.pairingWith N ℤ G (renameMap hΓ₁ hΔ₁ h₁
      (StateSpace.foamMap N ℤ W₀ (StateSpace.foamClass N ℤ F)))
  rw [StateSpace.pairingWith_foamMap, StateSpace.foamMap_foamClass,
    pairingWith_renameMap_foamClass, pairingWith_renameMap_foamClass,
    integralValue_renameInto h₁, SlabFoam.toSlab_stack, SlabFoam.toSlab_stack,
    SlabFoam.integralValue_stack_assoc _ _ N (SlabFoam.isClosed_of_empty _)]
  set Φ := heightMap fun z => Q (2 * z - 1)
  let down : F.toSlab.toFoam.Relabelling (renameInto h₀ F).toFoam :=
    moveRelabelling F.toSlab.toDecoratedFoam (planeMap π₀)
  have hlo : ∀ t k, Φ (lowerHalf (F.toSlab.vertex t k)) =
      lowerHalf (down.point (F.toSlab.vertex t k)) := fun t k =>
    Prod.ext
      (hlow _ (show 2 * ((F.vertex t k).2 / 2) - 1 ≤ 0 by linarith [(F.toSlab.height_mem t k).2]) _)
      rfl
  have hmid : ∀ t k, Φ (upperHalf (W₀.toSlab.vertex t k)) =
      upperHalf (e.point (W₀.vertex t k)) := fun t k => by
    rw [he]
    refine Prod.ext ?_ rfl
    show Q (2 * (((W₀.vertex t k).2 + 1) / 2) - 1) _ = _
    rw [show 2 * (((W₀.vertex t k).2 + 1) / 2) - 1 = (W₀.vertex t k).2 by ring]
    rfl
  let e₁ := FoamCat.stackRelabelling (F := F.toSlab) (G := W₀.toSlab) (F' := renameInto h₀ F)
    (G' := W.toSlab) down e Φ.injective hlo hmid
  have hn₁ := FoamCat.numerator_stackRelabelling (F := F.toSlab) (G := W₀.toSlab)
    (F' := renameInto h₀ F) (G' := W.toSlab) down e Φ.injective hlo hmid
    (N := N) (numerator_moveRelabelling _ _) hnum
  set Ψ := heightMap fun z => Q (4 * z - 1)
  let up : (renameOut h₁ G).toFoam.Relabelling G.toSlab.toFoam :=
    { tri := Equiv.refl _, point := planeMap π₁, shift := fun _ => 0
      injOn := (planeMap π₁).injective.injOn
      vertex_eq := fun t k => by
        rw [add_zero]
        exact ((planeMap π₁).apply_symm_apply _).symm
      next_eq := fun s => by simp only [add_zero]; rfl
      thickness_eq := fun _ => rfl }
  have hup : ∀ c, G.toSlab.numerator (up.colouringEquiv N c) = (renameOut h₁ G).numerator c :=
    fun c => up.numerator_colouringEquiv (fun f => by
      induction f using Quot.inductionOn with
      | h t =>
        exact (MvPolynomial.rename_id_apply
          (G.toSlab.decoration (G.toSlab.toFoam.facet t)).1).symm) c
  have hl : ∀ t k, Ψ (lowerHalf ((F.toSlab.stack W₀.toSlab).vertex t k)) =
      lowerHalf (e₁.point ((F.toSlab.stack W₀.toSlab).vertex t k)) := fun t k => by
    refine Prod.ext ?_ rfl
    show Q (4 * (((F.toSlab.stack W₀.toSlab).vertex t k).2 / 2) - 1) _ = Q _ _
    rw [show ∀ w : ℝ, 4 * (w / 2) - 1 = 2 * w - 1 from fun w => by ring]
    rfl
  have hu : ∀ t k, Ψ (upperHalf ((renameOut h₁ G).vertex t k)) =
      upperHalf (up.point ((renameOut h₁ G).vertex t k)) := fun t k => by
    refine Prod.ext ?_ rfl
    exact hhigh _ (show 1 ≤ 4 * ((((renameOut h₁ G).vertex t k).2 + 1) / 2) - 1 by
      linarith [((renameOut h₁ G).height_mem t k).1]) _
  let e₂ := FoamCat.stackRelabelling (F := F.toSlab.stack W₀.toSlab) (G := renameOut h₁ G)
    (F' := (renameInto h₀ F).stack W.toSlab) (G' := G.toSlab) e₁ up Ψ.injective hl hu
  refine DecoratedFoam.integralValue_eq _ N (SlabFoam.isClosed_of_empty _) _
    ((DecoratedFoam.algebraMap_integralValue _ N (SlabFoam.isClosed_of_empty _)).trans ?_)
  exact (e₂.evaluation_eq_of_numerator N fun c =>
    FoamCat.numerator_stackRelabelling e₁ up Ψ.injective hl hu hn₁ hup c).symm

end FloerLinks.SmallMove
