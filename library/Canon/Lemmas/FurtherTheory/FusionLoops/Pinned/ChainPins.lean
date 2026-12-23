import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Pinned

/-!
# Pinned simplices from pinned vertices

* `pinned_hom_ext`: maps into a level of the pinned space agree when their images and their pinned
  vertices agree.
* `exists_pinned_lift`: a map into a level of the given space and pins of its vertices give a map
  into the level of the pinned space.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The map taking a vertex of the simplices of a level. -/
abbrev vertexApp (Y : SimplicialObject (SimplicialObject SSet.{u})) (a b : SimplexCategoryᵒᵖ)
    (v : Fin (a.unop.len + 1)) : (Y.obj a).obj b ⟶ (Y _⦋0⦌).obj b :=
  (Y.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app b

/-- Forgetting pins commutes with taking a vertex. -/
theorem pinnedι_vertexApp (a b : SimplexCategoryᵒᵖ) (v : Fin (a.unop.len + 1)) :
    vertexApp (pinned Y) a b v ≫ ((pinnedι Y).app (op ⦋0⦌)).app b =
      ((pinnedι Y).app a).app b ≫ vertexApp Y a b v :=
  congrArg (fun t => t.app b) ((pinnedι Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op)

variable {T : SSet.{u}} {a b : SimplexCategoryᵒᵖ}

/-- The marks of the vertices of a pinned simplex. -/
noncomputable abbrev marksApp (a b : SimplexCategoryᵒᵖ) :
    ((pinned Y).obj a).obj b ⟶ (vertexPower.obj a).obj ((discreteSpace (levelPoint Y 0)).obj b) :=
  hoPullback.snd (((vertexLeg Y).app a).app b) (((markLeg Y).app a).app b)

/-- The paths to the marks of the vertices of a pinned simplex. -/
noncomputable abbrev pinsApp (a b : SimplexCategoryᵒᵖ) :
    ((pinned Y).obj a).obj b ⟶ pathSpace ((vertexPower.obj a).obj ((Y _⦋0⦌).obj b)) :=
  hoPullback.path (((vertexLeg Y).app a).app b) (((markLeg Y).app a).app b)

/-- Maps into a level of the pinned space are given by their three components. -/
theorem pinned_hom_ext_components {φ ψ : T ⟶ ((pinned Y).obj a).obj b}
    (h₁ : φ ≫ ((pinnedι Y).app a).app b = ψ ≫ ((pinnedι Y).app a).app b)
    (h₂ : φ ≫ marksApp a b = ψ ≫ marksApp a b) (h₃ : φ ≫ pinsApp a b = ψ ≫ pinsApp a b) : φ = ψ :=
  hoPullback.hom_ext h₁ h₂ h₃

/-- The pins start at the vertices. -/
@[reassoc]
theorem pinsApp_ev_zero : pinsApp a b ≫ pathSpace.ev _ 0 =
    ((pinnedι Y).app a).app b ≫ ((vertexLeg Y).app a).app b :=
  (hoPullback.condition₀ _ _).symm

/-- The pins end at the marks. -/
@[reassoc]
theorem pinsApp_ev_one : pinsApp a b ≫ pathSpace.ev _ 1 =
    marksApp a b ≫ ((markLeg Y).app a).app b :=
  (hoPullback.condition₁ _ _).symm

/-- The mark of a vertex of a pinned simplex. -/
@[reassoc]
theorem vertexApp_marksApp (v : Fin (a.unop.len + 1)) :
    vertexApp (pinned Y) a b v ≫ marksApp (op ⦋0⦌) b ≫
        vertexPower.π (op ⦋0⦌) ((discreteSpace (levelPoint Y 0)).obj b) (0 : Fin 1) =
      marksApp a b ≫ vertexPower.π a _ v :=
  hoPullback.map_snd_assoc _ _ _ (congrArg (fun t => t.app b)
      ((vertexLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm)
    (congrArg (fun t => t.app b)
      ((markLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm) _

/-- The pin of a vertex of a pinned simplex. -/
@[reassoc]
theorem vertexApp_pinsApp (v : Fin (a.unop.len + 1)) :
    vertexApp (pinned Y) a b v ≫ pinsApp (op ⦋0⦌) b ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌).obj b) (0 : Fin 1)) =
      pinsApp a b ≫ (ihom Δ[1]).map (vertexPower.π a _ v) :=
  (hoPullback.map_path_assoc _ _ _ (congrArg (fun t => t.app b)
      ((vertexLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm)
    (congrArg (fun t => t.app b)
      ((markLeg Y).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm) _).trans
    (congrArg (pinsApp a b ≫ ·) ((ihom Δ[1]).map_comp _ _).symm)

/-- Paths of families agree when their paths at every vertex agree. -/
theorem pathSpace_power_hom_ext {K B : SSet.{u}} {φ ψ : K ⟶ pathSpace ((vertexPower.obj a).obj B)}
    (h : ∀ v, φ ≫ (ihom Δ[1]).map (vertexPower.π a B v) =
      ψ ≫ (ihom Δ[1]).map (vertexPower.π a B v)) : φ = ψ := by
  have e := congrArg (· ≫ vertexPower.toPathSpace a B)
    (vertexPower.hom_ext (φ := φ ≫ vertexPower.ofPathSpace a B)
      (ψ := ψ ≫ vertexPower.ofPathSpace a B) h)
  simpa only [Category.assoc, vertexPower.ofPathSpace_toPathSpace, Category.comp_id] using e

/-- Maps into a level of the pinned space agree when their images and their pinned vertices
agree. -/
theorem pinned_hom_ext {φ ψ : T ⟶ ((pinned Y).obj a).obj b}
    (h : φ ≫ ((pinnedι Y).app a).app b = ψ ≫ ((pinnedι Y).app a).app b)
    (hv : ∀ v, φ ≫ vertexApp (pinned Y) a b v = ψ ≫ vertexApp (pinned Y) a b v) : φ = ψ := by
  refine pinned_hom_ext_components h (vertexPower.hom_ext fun v => ?_)
    (pathSpace_power_hom_ext fun v => ?_)
  · rw [Category.assoc, Category.assoc, ← vertexApp_marksApp, ← Category.assoc, hv v,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, ← vertexApp_pinsApp, ← Category.assoc, hv v,
      Category.assoc]

/-- A map into a level of the given space and pins of its vertices give a map into the level of
the pinned space. -/
theorem exists_pinned_lift (f : T ⟶ (Y.obj a).obj b)
    (g : Fin (a.unop.len + 1) → (T ⟶ ((pinned Y) _⦋0⦌).obj b))
    (h : ∀ v, g v ≫ ((pinnedι Y).app (op ⦋0⦌)).app b = f ≫ vertexApp Y a b v) :
    ∃ φ : T ⟶ ((pinned Y).obj a).obj b, φ ≫ ((pinnedι Y).app a).app b = f ∧
      ∀ v, φ ≫ vertexApp (pinned Y) a b v = g v := by
  let B := (Y _⦋0⦌).obj b
  let D := (discreteSpace (levelPoint Y 0)).obj b
  let m : T ⟶ (vertexPower.obj a).obj D :=
    vertexPower.lift a fun v => g v ≫ marksApp (op ⦋0⦌) b ≫ vertexPower.π (op ⦋0⦌) D (0 : Fin 1)
  let p : T ⟶ pathSpace ((vertexPower.obj a).obj B) :=
    (vertexPower.lift a fun v => g v ≫ pinsApp (op ⦋0⦌) b ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) B (0 : Fin 1))) ≫ vertexPower.toPathSpace a B
  have hp : ∀ v, p ≫ (ihom Δ[1]).map (vertexPower.π a B v) = g v ≫ pinsApp (op ⦋0⦌) b ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) B (0 : Fin 1)) := fun v =>
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.toPathSpace_map_π B v)).trans (vertexPower.lift_π _ v))
  have hleg : ((vertexLeg Y).app (op ⦋0⦌)).app b ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1) = 𝟙 B := by
    change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  have hev : ∀ v i, p ≫ pathSpace.ev _ i ≫ vertexPower.π a B v =
      g v ≫ pinsApp (op ⦋0⦌) b ≫ pathSpace.ev _ i ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1) :=
    fun v i => by
      rw [← pathSpace.map_ev, ← Category.assoc, hp v, Category.assoc, Category.assoc,
        pathSpace.map_ev]
  have h₀ : f ≫ ((vertexLeg Y).app a).app b = p ≫ pathSpace.ev _ 0 := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc p, hev]
    exact (h v).symm.trans (congrArg (g v ≫ ·) ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) hleg.symm).trans (pinsApp_ev_zero_assoc _).symm)))
  have h₁ : m ≫ ((markLeg Y).app a).app b = p ≫ pathSpace.ev _ 1 := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc p, hev]
    refine Eq.trans ?_ (congrArg (g v ≫ ·) (pinsApp_ev_one_assoc _).symm)
    change (g v ≫ marksApp (op ⦋0⦌) b ≫ vertexPower.π (op ⦋0⦌) D (0 : Fin 1)) ≫
      (pointsMap (Y _⦋0⦌)).app b = g v ≫ marksApp (op ⦋0⦌) b ≫
        ((vertexPower.obj (op ⦋0⦌)).map ((pointsMap (Y _⦋0⦌)).app b)) ≫ _
    rw [vertexPower.map_π, Category.assoc, Category.assoc]
  let φ : T ⟶ ((pinned Y).obj a).obj b := hoPullback.mk f m p h₀ h₁
  have φ₁ : φ ≫ marksApp a b = m := hoPullback.mk_snd _ _ _ _ _
  have φ₂ : φ ≫ pinsApp a b = p := hoPullback.mk_path _ _ _ _ _
  refine ⟨φ, hoPullback.mk_fst _ _ _ _ _, fun v => pinned_hom_ext_components ?_
    (vertexPower.hom_ext fun w => ?_) (pathSpace_power_hom_ext fun w => ?_)⟩
  · rw [Category.assoc, pinnedι_vertexApp, ← Category.assoc, h v]
    exact congrArg (· ≫ vertexApp Y a b v) (hoPullback.mk_fst _ _ _ _ _)
  · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc, vertexApp_marksApp, ← Category.assoc, φ₁]
    exact vertexPower.lift_π _ v
  · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc, vertexApp_pinsApp, ← Category.assoc, φ₂, hp,
      Category.assoc]

end HigherCat.Bridge

end FurtherTheory.FusionLoops
