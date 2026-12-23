import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory

/-!
# Transformations into an opposite, turned round

A homotopy of maps from `M` to `B` is, turned round, a homotopy of maps from the opposite of `M`
to the opposite of `B` in the other direction, and a composite of homotopies becomes a composite
taken the other way.

## Main definitions and results

* `InfinityCat.flipCylinder`, `InfinityCat.unflipCylinder`: turning round, and back.
* `InfinityCat.cls_comp_cls_flipCylinder`: composites are taken the other way.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite

noncomputable section

namespace InfinityCat

variable {M B : SSet.{u}} {n : ℕ}

/-- Turning round commutes with products. -/
def tensorOpposite (X Y : SSet.{u}) : X.op ⊗ Y.op ⟶ (X ⊗ Y).op where
  app _ := ↾fun z => z
  naturality _ _ _ := rfl

/-- A family of simplices turned round. -/
def flipCylinder (h : M ⊗ Δ[n] ⟶ B) : M.op ⊗ Δ[n] ⟶ B.op :=
  (M.op ◁ (stdSimplex.opIso ⦋n⦌).inv) ≫ tensorOpposite M Δ[n] ≫ opFunctor.map h

/-- A family of simplices of the opposite turned round. -/
def unflipCylinder (g : M.op ⊗ Δ[n] ⟶ B.op) : M ⊗ Δ[n] ⟶ B :=
  (opFunctorCompOpFunctorIso.inv.app M ⊗ₘ (opFunctorCompOpFunctorIso.inv.app Δ[n] ≫
      opFunctor.map (stdSimplex.opIso ⦋n⦌).hom)) ≫
    tensorOpposite M.op Δ[n] ≫ opFunctor.map g ≫ opFunctorCompOpFunctorIso.hom.app B

/-- Turning round twice. -/
theorem unflipCylinder_flipCylinder (h : M ⊗ Δ[n] ⟶ B) :
    unflipCylinder (flipCylinder h) = h := by
  ext m ⟨x, t⟩
  have e : (stdSimplex.opIso ⦋n⦌).inv.app m
      ((stdSimplex.opIso ⦋n⦌).hom.app m ((opObjEquiv (X := Δ[n])).symm t)) =
        (opObjEquiv (X := Δ[n])).symm t :=
    ((stdSimplex.opIso ⦋n⦌).app m).hom_inv_id_apply _
  exact congrArg (fun s => h.app m (x, opObjEquiv (X := Δ[n]) s)) e

/-- Turning round twice, from the opposite. -/
theorem flipCylinder_unflipCylinder (g : M.op ⊗ Δ[n] ⟶ B.op) :
    flipCylinder (unflipCylinder g) = g := by
  ext m ⟨x, t⟩
  have e : (stdSimplex.opIso.{u} ⦋n⦌).hom.app m ((stdSimplex.opIso ⦋n⦌).inv.app m t) = t := by
    simp
  exact congrArg (fun s => g.app m (x, s)) e

/-- Faces are taken in the other order. -/
theorem whiskerLeft_δ_flipCylinder (σ : M ⊗ Δ[n + 1] ⟶ B) (i : Fin (n + 2)) :
    (M.op ◁ stdSimplex.δ i) ≫ flipCylinder σ = flipCylinder ((M ◁ stdSimplex.δ i.rev) ≫ σ) := by
  ext ⟨⟨d⟩⟩ ⟨x, t⟩
  refine congrArg (fun s => opObjEquiv.symm (σ.app (op ⦋d⦌) (opObjEquiv x, s))) ?_
  refine SSet.stdSimplex.ext _ _ fun j => ?_
  change ((i.succAbove (t _))).rev = i.rev.succAbove ((t _)).rev
  exact Fin.rev_succAbove _ _

/-- An edge turned round gives the cylinder of the edge turned round. -/
theorem flipCylinder_snd (e : B _⦋1⦌) :
    flipCylinder (snd M Δ[1] ≫ SSet.yonedaEquiv.symm e) =
      snd M.op Δ[1] ≫ SSet.yonedaEquiv.symm (opObjEquiv.symm e) := by
  ext m ⟨x, t⟩
  refine congrArg opObjEquiv.symm (congrArg (fun f => B.map f e) ?_)
  refine congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
  rfl

/-- The start of a family turned round is its end. -/
theorem ι₀_flipCylinder {h : M ⊗ Δ[1] ⟶ B} {y : B _⦋0⦌} (h₁ : ι₁ ≫ h = SSet.const y) :
    ι₀ ≫ flipCylinder h = SSet.const (opObjEquiv.symm y) := by
  ext m x
  refine (congrArg opObjEquiv.symm ((congrArg (h.app m) (Prod.ext rfl ?_)).trans
    (congrArg (fun φ : M ⟶ B => φ.app m (opObjEquiv x)) h₁))).trans ?_
  · exact SSet.stdSimplex.ext _ _ fun j => rfl
  · exact congrArg (fun f => opObjEquiv.symm (B.map f y))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The end of a family turned round is its start. -/
theorem ι₁_flipCylinder {h : M ⊗ Δ[1] ⟶ B} {y : B _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const y) :
    ι₁ ≫ flipCylinder h = SSet.const (opObjEquiv.symm y) := by
  ext m x
  refine (congrArg opObjEquiv.symm ((congrArg (h.app m) (Prod.ext rfl ?_)).trans
    (congrArg (fun φ : M ⟶ B => φ.app m (opObjEquiv x)) h₀))).trans ?_
  · exact SSet.stdSimplex.ext _ _ fun j => rfl
  · exact congrArg (fun f => opObjEquiv.symm (B.map f y))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The start of a family of the opposite turned round is its end. -/
theorem ι₀_unflipCylinder {g : M.op ⊗ Δ[1] ⟶ B.op} {y : B _⦋0⦌}
    (g₁ : ι₁ ≫ g = SSet.const (opObjEquiv.symm y)) :
    ι₀ ≫ unflipCylinder g = SSet.const y := by
  ext m x
  refine (congrArg opObjEquiv ((congrArg (g.app m) (Prod.ext rfl ?_)).trans
    (congrArg (fun φ : M.op ⟶ B.op => φ.app m (opObjEquiv.symm x)) g₁))).trans ?_
  · exact SSet.stdSimplex.ext _ _ fun j => rfl
  · exact congrArg (fun f => B.map f y)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The end of a family of the opposite turned round is its start. -/
theorem ι₁_unflipCylinder {g : M.op ⊗ Δ[1] ⟶ B.op} {y : B _⦋0⦌}
    (g₀ : ι₀ ≫ g = SSet.const (opObjEquiv.symm y)) :
    ι₁ ≫ unflipCylinder g = SSet.const y := by
  ext m x
  refine (congrArg opObjEquiv ((congrArg (g.app m) (Prod.ext rfl ?_)).trans
    (congrArg (fun φ : M.op ⟶ B.op => φ.app m (opObjEquiv.symm x)) g₀))).trans ?_
  · exact SSet.stdSimplex.ext _ _ fun j => rfl
  · exact congrArg (fun f => B.map f y)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

variable [Quasicategory B] [Quasicategory B.op]

/-- The class of a family of arrows between constant maps, turned round. -/
theorem cls_comp_cls_flipCylinder {x y z : B _⦋0⦌} (a b c : M ⊗ Δ[1] ⟶ B)
    (a₀ : ι₀ ≫ a = SSet.const x) (a₁ : ι₁ ≫ a = SSet.const y)
    (b₀ : ι₀ ≫ b = SSet.const y) (b₁ : ι₁ ≫ b = SSet.const z)
    (c₀ : ι₀ ≫ c = SSet.const x) (c₁ : ι₁ ≫ c = SSet.const z) :
    MapEdge.cls (flipCylinder b) (ι₀_flipCylinder b₁) (ι₁_flipCylinder b₀) ≫
        MapEdge.cls (flipCylinder a) (ι₀_flipCylinder a₁) (ι₁_flipCylinder a₀) =
      MapEdge.cls (flipCylinder c) (ι₀_flipCylinder c₁) (ι₁_flipCylinder c₀) ↔
    MapEdge.cls a a₀ a₁ ≫ MapEdge.cls b b₀ b₁ = MapEdge.cls c c₀ c₁ := by
  rw [MapEdge.cls_comp_cls_iff, MapEdge.cls_comp_cls_iff]
  constructor
  · rintro ⟨σ, h₂, h₀, h₁⟩
    rw [← flipCylinder_unflipCylinder σ, whiskerLeft_δ_flipCylinder] at h₂ h₀ h₁
    refine ⟨unflipCylinder σ, ?_, ?_, ?_⟩
    · simpa only [unflipCylinder_flipCylinder, show (0 : Fin 3).rev = 2 from rfl]
        using congrArg unflipCylinder h₀
    · simpa only [unflipCylinder_flipCylinder, show (2 : Fin 3).rev = 0 from rfl]
        using congrArg unflipCylinder h₂
    · simpa only [unflipCylinder_flipCylinder, show (1 : Fin 3).rev = 1 from rfl]
        using congrArg unflipCylinder h₁
  · rintro ⟨σ, h₂, h₀, h₁⟩
    refine ⟨flipCylinder σ, ?_, ?_, ?_⟩ <;> rw [whiskerLeft_δ_flipCylinder]
    · exact congrArg flipCylinder h₀
    · exact congrArg flipCylinder h₂
    · exact congrArg flipCylinder h₁

end InfinityCat

end
