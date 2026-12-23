import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.ScalarDiagram
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Scaling

/-!
# Diagrams of multiples of an object

Let the simplices of a family over pointed finite sets have multiples by scalars.  A functor from a
category to the scalars gives a diagram whose objects are one object at a single position, and whose
arrows are the multiples of its identity.  Scalars `e n` with `e j * e i = e i` for `i < j` give a
cocone of this kind under the natural numbers.

## Main definitions and results

* `SatakeTheory.Scaling.multiplesDiagram`: the diagram of multiples of an object.
* `SatakeTheory.Scaling.multiplesCocone`: the cocone of a sequence of scalars.
* `SatakeTheory.Scaling.leg_multiplesCocone`: its legs.
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry.FurtherTheory (Steps stepsMultiplier stepsWeight leg)

noncomputable section

namespace SatakeTheory

/-- Scalars, as maps with scalars of the pointed set with one element. -/
def scalarsOfOne (K : Type v) [CommMonoid K] : SingleObj K ⥤ ScaledSet.{w} K where
  obj _ := ⟨FinPtd.of 1⟩
  map c := ⟨𝟙 _, fun _ => c⟩
  map_id _ := rfl
  map_comp f g := ScaledSet.Hom.ext (Category.comp_id _).symm
    (funext fun i => (mul_comm g f).trans (congrArg (fun c : Fin 1 → K => c i * g)
      (pushScalars_some fun _ : Fin 1 => (f : K))).symm)

namespace Scaling

variable {K : Type v} [CommMonoid K] {F : SSet.{w}} {P : F ⟶ nerve FinPtd.{w}} (S : Scaling K P)
  {x : F _⦋0⦌} (hx : P.app _ x = NFin.pt 1) {A : Type w} [Category.{w} A] (W : A ⥤ SingleObj K)

include hx in
/-- The scalars of a chain belong to an object at a single position. -/
theorem comp_scalarsOfOne_forget {d : SimplexCategoryᵒᵖ} (y : ComposableArrows A d.unop.len) :
    (y ⋙ W ⋙ scalarsOfOne.{v, w} K) ⋙ ScaledSet.forget K =
      P.app d ((SSet.const x : nerve A ⟶ F).app d y) := by
  have h : P.app d ((SSet.const x : nerve A ⟶ F).app d y) =
      (SSet.const (NFin.pt 1) : nerve A ⟶ nerve FinPtd.{w}).app d y := by
    rw [← hx, ← SSet.const_comp]
    rfl
  rw [h]
  rfl

/-- **The multiples of the identity of an object** by the scalars of the arrows of a category. -/
def multiplesDiagram : nerve A ⟶ F where
  app d := ↾fun y => S.scale ((SSet.const x : nerve A ⟶ F).app d y) (y ⋙ W ⋙ scalarsOfOne K)
    (comp_scalarsOfOne_forget hx W y)
  naturality d d' θ := by
    ext y
    refine Eq.trans ?_ (S.map_scale θ ((SSet.const x : nerve A ⟶ F).app d y)
      (y ⋙ W ⋙ scalarsOfOne K) (comp_scalarsOfOne_forget hx W y)).symm
    exact S.scale_congr _ (NatTrans.naturality_apply (SSet.const x : nerve A ⟶ F) θ y) rfl

/-- Where all scalars are one, the diagram is constant. -/
theorem multiplesDiagram_app_of_forall {d : SimplexCategoryᵒᵖ} (y : ComposableArrows A d.unop.len)
    (h : ∀ {i j : Fin (d.unop.len + 1)} (f : i ⟶ j), (W.map (y.map f) : K) = 1) :
    (S.multiplesDiagram hx W).app d y = (SSet.const x : nerve A ⟶ F).app d y :=
  S.scale_eq_self _ _ _ fun {_ _} _ => funext fun _ => h _

/-- The edges of the diagram are the multiples of the identity. -/
theorem multiplesDiagram_app_edge {a b : A} (f : a ⟶ b) :
    (S.multiplesDiagram hx W).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (S.scaleEdge (Edge.id x) (extendScalars fun _ : Fin 1 => (W.map f : K))).edge := by
  refine S.scale_congr _ (SSet.const_app_edge x _) ?_
  have key : ∀ G : ComposableArrows FinPtd.{w} 1, G = (nerve FinPtd.{w}).σ 0 (NFin.pt 1) →
      ComposableArrows.mk₁ f ⋙ W ⋙ scalarsOfOne K =
        edgeScalars G (extendScalars fun _ : Fin 1 => (W.map f : K)) := by
    rintro _ rfl
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact ScaledSet.Hom.ext rfl (funext fun i => (extendScalars_val _ i).symm)
  exact key _ ((σ_naturality_apply P 0 x).trans (congrArg ((nerve FinPtd.{w}).σ 0) hx))

end Scaling

/-- The cylinder on a chain of steps, as chains of steps and ends. -/
def stepsCylinder : nerve Steps.{u} ⊗ Δ[1] ⟶ (nerve (Fin 2 × Steps.{u}) : SSet.{u + 1}) where
  app _ := ↾fun z => (SimplexCategory.toCat.map (stdSimplex.objEquiv z.2)).toFunctor.prod' z.1
  naturality _ _ _ := rfl

namespace Scaling

variable {k : Type u} [CommRing k] {F : SSet.{u + 1}} {P : F ⟶ nerve FinPtd.{u + 1}}
  (S : Scaling k P) {x : F _⦋0⦌} (hx : P.app _ x = NFin.pt 1) {e : ℕ → k}
  (he : ∀ i j, i < j → e j * e i = e i)

/-- **The cocone of multiples**: its apex and values are one object, its legs the multiples of the
identity by the scalars. -/
def multiplesCocone : nerve Steps.{u} ⊗ Δ[1] ⟶ F :=
  stepsCylinder ≫ S.multiplesDiagram hx (stepsWeight e he)

/-- Where all scalars are one, the cocone is constant. -/
theorem comp_multiplesCocone {Z : SSet.{u + 1}} (b : Z ⟶ nerve Steps.{u} ⊗ Δ[1])
    (hb : ∀ d (w : Z.obj d) (i j : Fin (d.unop.len + 1)),
      stdSimplex.asOrderHom (b.app d w).2 i = 1 ∨
        ((stdSimplex.asOrderHom (b.app d w).2 i = stdSimplex.asOrderHom (b.app d w).2 j) ∧
          (b.app d w).1.obj i = (b.app d w).1.obj j)) :
    b ≫ S.multiplesCocone hx he = SSet.const x := by
  ext d w
  refine (S.multiplesDiagram_app_of_forall hx _ _ fun {i j} _ =>
    if_pos ((hb d w i j).imp_right fun h => Prod.ext h.1 h.2)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (comp_const (b ≫ stepsCylinder) x) d) w

/-- The apex of the cocone is the object. -/
theorem ι₁_multiplesCocone : ι₁ ≫ S.multiplesCocone hx he = SSet.const x :=
  S.comp_multiplesCocone hx he ι₁ fun _ _ _ _ => Or.inl rfl

/-- The values of the cocone are the object. -/
theorem ι₀_multiplesCocone (i : Steps.{u}) :
    (ι₀ ≫ S.multiplesCocone hx he).app (op ⦋0⦌) (nerveEquiv.symm i) = x := by
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv (S.comp_multiplesCocone hx he
    (SSet.const (nerveEquiv.symm i) ≫ ι₀ : Δ[0] ⟶ _) fun d w a b => Or.inr ⟨rfl, rfl⟩)).trans
      (SSet.yonedaEquiv_const x))
  exact (SSet.yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv
    ((SSet.const_comp _ _).symm.trans (Category.assoc _ _ _).symm))

/-- **The legs of the cocone** are the multiples of the identity. -/
theorem leg_multiplesCocone (i : Steps.{u}) :
    leg (S.multiplesCocone hx he) (nerveEquiv.symm i) =
      (S.scaleEdge (Edge.id x) (extendScalars fun _ : Fin 1 => e i.down)).edge := by
  let f : ((0, i) : Fin 2 × Steps.{u}) ⟶ (1, i) := Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 i)
  have h : stepsCylinder.app (op ⦋1⦌)
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm i)) (𝟙 Δ[1]))) =
        ComposableArrows.mk₁ f :=
    ComposableArrows.ext₁ rfl rfl (Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  refine (SSet.yonedaEquiv_comp _ (S.multiplesCocone hx he)).trans ?_
  refine (congrArg ((S.multiplesDiagram hx (stepsWeight e he)).app (op ⦋1⦌)) h).trans
    ((S.multiplesDiagram_app_edge hx _ f).trans ?_)
  exact congrArg (fun c : k => (S.scaleEdge (Edge.id x) (extendScalars fun _ : Fin 1 => c)).edge)
    (show stepsMultiplier e ((0 : Fin 2), i) ((1 : Fin 2), i) = e i.down from if_neg (by simp))

end Scaling

end SatakeTheory

end
