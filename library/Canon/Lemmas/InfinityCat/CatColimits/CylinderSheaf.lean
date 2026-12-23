import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheaf
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Maps out of cylinders are glued on simplices

For fixed `W`, `V` and `D` the maps `(X ⊗ W) ⊗ V ⟶ D`, with `X` read in a larger universe, form a
sheaf on simplices in `X`: such a map is the compatible family of its restrictions to the
simplices of `X`.

## Main results

* `SSet.isSheafOnSimplices_cylinderMaps`.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

/-- The maps out of cylinders on a varying simplicial set. -/
noncomputable abbrev cylinderMaps (W V D : SSet.{max u v}) : SSet.{u}ᵒᵖ ⥤ Type max u v :=
  (SSet.uliftFunctor.{v, u} ⋙ tensorRight W ⋙ tensorRight V).op ⋙ yoneda.obj D

variable {W V D : SSet.{max u v}}

/-- The point of a cylinder with given coordinates. -/
abbrev cylinderPoint {X : SSet.{u}} {d : SimplexCategoryᵒᵖ} (s : X.obj d) (w : W.obj d)
    (v : V.obj d) : ((SSet.uliftFunctor.{v, u}.obj X ⊗ W) ⊗ V).obj d :=
  ((⟨s⟩, w), v)

variable {L : SSet.{u}}
  (x : ∀ (n : ℕ), (Δ[n] ⟶ L) → (cylinderMaps.{v, u} W V D).obj (op Δ[n]))

/-- The value of a family of maps out of cylinders on simplices. -/
noncomputable def cylinderValue (d : SimplexCategoryᵒᵖ) (s : L.obj d) (w : W.obj d)
    (v : V.obj d) : D.obj d :=
  (show (SSet.uliftFunctor.{v, u}.obj Δ[d.unop.len] ⊗ W) ⊗ V ⟶ D from
    x d.unop.len (yonedaEquiv.symm s)).app d (cylinderPoint.{v, u} (yonedaEquiv (𝟙 _)) w v)

theorem app_top {d : SimplexCategoryᵒᵖ} (s : L.obj d) :
    (yonedaEquiv.symm s : (Δ[d.unop.len] : SSet.{u}) ⟶ L).app d
      (yonedaEquiv (𝟙 (Δ[d.unop.len] : SSet.{u}))) = s :=
  (yonedaEquiv_comp _ _).symm.trans
    ((congrArg yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ s))

variable (hx : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ L),
  (cylinderMaps.{v, u} W V D).map θ.op (x n t) = x m (θ ≫ t))

include hx in
/-- The value is that of every member of the family through which the point passes. -/
theorem cylinderValue_app {n : ℕ} (t : Δ[n] ⟶ L) {d : SimplexCategoryᵒᵖ}
    (s : (Δ[n] : SSet.{u}).obj d) (w : W.obj d) (v : V.obj d) :
    cylinderValue x d (t.app d s) w v =
      (show (SSet.uliftFunctor.{v, u}.obj Δ[n] ⊗ W) ⊗ V ⟶ D from x n t).app d
        (cylinderPoint.{v, u} s w v) := by
  let u' : (Δ[d.unop.len] : SSet.{u}) ⟶ Δ[n] := yonedaEquiv.symm s
  have hu : u' ≫ t = yonedaEquiv.symm (t.app d s) :=
    yonedaEquiv.injective ((yonedaEquiv_comp u' t).trans
      ((congrArg (t.app d) (Equiv.apply_symm_apply _ s)).trans
        (Equiv.apply_symm_apply _ _).symm))
  unfold cylinderValue
  rw [← hu, ← hx _ n u' t]
  exact congrArg (fun r => (show (SSet.uliftFunctor.{v, u}.obj Δ[n] ⊗ W) ⊗ V ⟶ D from x n t).app d
    (cylinderPoint.{v, u} r w v)) (app_top s)

include hx in
theorem cylinderValue_map {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (s : L.obj d) (w : W.obj d)
    (v : V.obj d) :
    cylinderValue x d' (L.map φ s) (W.map φ w) (V.map φ v) =
      D.map φ (cylinderValue x d s w v) := by
  have h : L.map φ s = (yonedaEquiv.symm s : (Δ[d.unop.len] : SSet.{u}) ⟶ L).app d'
      ((Δ[d.unop.len] : SSet.{u}).map φ (yonedaEquiv (𝟙 _))) :=
    ((NatTrans.naturality_apply _ φ _).trans (congrArg (L.map φ) (app_top s))).symm
  rw [h, cylinderValue_app x hx]
  exact NatTrans.naturality_apply
    (show (SSet.uliftFunctor.{v, u}.obj Δ[d.unop.len] ⊗ W) ⊗ V ⟶ D from
      x d.unop.len (yonedaEquiv.symm s)) φ (cylinderPoint.{v, u} (W := W) (V := V) (yonedaEquiv (𝟙 _)) w v)

/-- The map out of the cylinder that a compatible family gives. -/
noncomputable def cylinderGlue : (SSet.uliftFunctor.{v, u}.obj L ⊗ W) ⊗ V ⟶ D where
  app d := ↾fun z => cylinderValue x d z.1.1.down z.1.2 z.2
  naturality _ _ φ :=
    ConcreteCategory.hom_ext _ _ fun z => cylinderValue_map x hx φ z.1.1.down z.1.2 z.2

variable (W V D)

/-- Maps out of cylinders are a sheaf on simplices. -/
theorem isSheafOnSimplices_cylinderMaps :
    IsSheafOnSimplices (cylinderMaps.{v, u} W V D) := fun L x hx => by
  refine ⟨cylinderGlue x hx, fun n t => ?_, fun a ha => ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact cylinderValue_app x hx t z.1.1.down z.1.2 z.2
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact (congrArg (fun r => a.app d (cylinderPoint.{v, u} r z.1.2 z.2)) (app_top z.1.1.down).symm).trans
      (congrArg (fun g : (SSet.uliftFunctor.{v, u}.obj Δ[d.unop.len] ⊗ W) ⊗ V ⟶ D =>
        g.app d (cylinderPoint.{v, u} (yonedaEquiv (𝟙 _)) z.1.2 z.2))
        (ha _ (yonedaEquiv.symm z.1.1.down)))

/-- Compatible maps out of the cylinders on the simplices of a simplicial set come from a unique
map out of its cylinder. -/
theorem existsUnique_cylinder {L : SSet.{u}} {W V D : SSet.{max u v}}
    (G : ∀ (n : ℕ), (Δ[n] ⟶ L) → ((SSet.uliftFunctor.{v, u}.obj Δ[n] ⊗ W) ⊗ V ⟶ D))
    (hG : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ L),
      (SSet.uliftFunctor.{v, u}.map θ ▷ W) ▷ V ≫ G n t = G m (θ ≫ t)) :
    ∃! H : (SSet.uliftFunctor.{v, u}.obj L ⊗ W) ⊗ V ⟶ D, ∀ (n : ℕ) (t : Δ[n] ⟶ L),
      (SSet.uliftFunctor.{v, u}.map t ▷ W) ▷ V ≫ H = G n t :=
  isSheafOnSimplices_cylinderMaps W V D L G hG

end SSet
