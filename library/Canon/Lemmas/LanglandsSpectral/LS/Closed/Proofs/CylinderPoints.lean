import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DeformationPaths
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ChangeOfAlgebra

/-!
# Families over a cylinder at a vertex, as squares

A family over the cylinder at a vertex is a square of points: the first direction is that of the
augmentations, at whose end it is the path of the base, the second the step, at whose ends it is
the paths of the deformations there.

## Main definitions and results

* `LanglandsSpectral.squareOfPoint`, with `exists_squareOfPoint_eq`;
* `LanglandsSpectral.squareOfPoint_side`: its sides at the ends of the step;
* `LanglandsSpectral.stepTo_deformationsToRelative`: the deformations at the ends.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The path of the value of a family of deformations at a vertex. -/
theorem deformationPath_evalTo {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}
    {T : SSet.{u + 1}} {e : T ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {M : SimplicialObject (ModuleCat.{u} K)} {t : T _⦋0⦌} (ht : e.app _ t = moduleVertex M)
    (x : (mapOver e (deformationsOver K Y σ).hom) _⦋0⦌) :
    deformationPath ((mapOver.evalTo (deformationsOver K Y σ).hom ht).app _ x) =
      lift (lift (𝟙 _) (SSet.const t)) (SSet.const x) ≫ deformationFamilyEdges e Y σ := by
  have hz : SSet.const (X := Δ[0]) ((mapOver.evalTo (deformationsOver K Y σ).hom ht).app _ x) ≫
      pullback.fst _ _ = lift (SSet.const t) (SSet.const x) ≫ mapOver.ev e _ := by
    rw [← SSet.const_comp, Category.assoc, mapOver.evalTo_fst, ← Category.assoc,
      comp_lift, SSet.comp_const, Category.comp_id]
  have hz' := congrArg (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ ·) hz
  simp only [← Category.assoc, comp_lift, SSet.comp_const] at hz'
  rw [deformationPath, deformationEdges, deformationFamilyEdges,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, hz']
  simp only [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, Category.assoc]

section Vertices

variable {B A A' X W : SSet.{u + 1}} {p : A ⟶ B} {p' : A' ⟶ B} {q : X ⟶ B}

/-- The values of a classifying map at a vertex. -/
theorem lift_const_curry_ev {Z : SSet.{u + 1}} (Φ : A ⊗ Z ⟶ X) (hΦ : Φ ≫ q = fst A Z ≫ p)
    (z : Z _⦋0⦌) (f : W ⟶ A) :
    lift f (SSet.const ((mapOver.curry p q Φ hΦ).app _ z)) ≫ mapOver.ev p q =
      lift f (SSet.const z) ≫ Φ := by
  rw [← SSet.const_comp, ← lift_whiskerLeft, Category.assoc, mapOver.whiskerLeft_curry_ev]

/-- The values of a restriction at a vertex. -/
theorem lift_const_precomp_ev (i : A' ⟶ A) (hi : i ≫ p = p') (x : (mapOver p q) _⦋0⦌)
    (f : W ⟶ A') :
    lift f (SSet.const ((mapOver.precomp i hi q).app _ x)) ≫ mapOver.ev p' q =
      lift (f ≫ i) (SSet.const x) ≫ mapOver.ev p q := by
  rw [← SSet.const_comp, ← lift_whiskerLeft, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    lift_whiskerRight_assoc]

/-- The restriction of a classifying map. -/
theorem curry_precomp_eq {Z : SSet.{u + 1}} (i : A' ⟶ A) (hi : i ≫ p = p') (Φ : A ⊗ Z ⟶ X)
    (hΦ : Φ ≫ q = fst A Z ≫ p) {Ψ : A' ⊗ Z ⟶ X} (hΨ : Ψ ≫ q = fst A' Z ≫ p')
    (h : i ▷ Z ≫ Φ = Ψ) :
    mapOver.curry p q Φ hΦ ≫ mapOver.precomp i hi q = mapOver.curry p' q Ψ hΨ := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_curry_ev, h]

end Vertices

variable {S : SSet.{u + 1}} (p : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k)
  (H : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ S) ⟶ animatedAlgebras k)
  (hend : (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 S ≫ H = fst _ _ ≫ p)
  (Z : Under (Over.mk p : Over (animatedAlgebras k : SSet.{u + 1}))) {v : S _⦋0⦌}

/-- The square of a family over the cylinder at a vertex. -/
def squareOfPoint
    (w : (((relativeSpaces (stepEnd p H hend) (stepEndToPath S p)).obj Z).obj
      (op (Over.mk (SSet.const (X := Δ[0]) v)))) _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z.right.left :=
  lift (lift (snd _ _) (lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)))
      (SSet.const ((relativeSpaces.fst (stepEnd p H hend) (stepEndToPath S p) Z _).app _ w)) ≫
    mapOver.ev _ _

/-- The square lies over the cylinder. -/
theorem squareOfPoint_proj
    (w : (((relativeSpaces (stepEnd p H hend) (stepEndToPath S p)).obj Z).obj
      (op (Over.mk (SSet.const (X := Δ[0]) v)))) _⦋0⦌) :
    squareOfPoint p H hend Z w ≫ Z.right.hom =
      lift (snd _ _) (lift (fst _ _) (SSet.const v)) ≫ H := by
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (mapOver.ev_comp _ _))).trans ?_
  refine (lift_fst_assoc _ _ _).trans ?_
  change _ ≫ (Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ SSet.const v) ≫ H = _
  rw [← Category.assoc]
  refine congrArg (· ≫ H) ?_
  ext n x <;> rfl

/-- At the end of the augmentations the square is the path. -/
theorem squareOfPoint_end
    (w : (((relativeSpaces (stepEnd p H hend) (stepEndToPath S p)).obj Z).obj
      (op (Over.mk (SSet.const (X := Δ[0]) v)))) _⦋0⦌) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
      squareOfPoint p H hend Z w = Z.hom.left := by
  let j : Over S := Over.mk (SSet.const (X := Δ[0]) v)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (mapsOver.obj Z.right).map ((stepEnd p H hend).app j).op)
    (g := overPoint ((stepEndToPath S p).app j ≫ Z.hom))) (op ⦋0⦌)) w
  refine Eq.trans ?_ ((lift_const_precomp_ev ((stepEnd p H hend).app j).left
    (Over.w ((stepEnd p H hend).app j))
    ((relativeSpaces.fst (stepEnd p H hend) (stepEndToPath S p) Z (op j)).app _ w)
    (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.stdSimplex.isTerminalObj₀.from _))).symm.trans
      ((congrArg (fun z => lift _ (SSet.const z) ≫ mapOver.ev _ _) h).trans
        ((lift_const_curry_ev _ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Over.w ((stepEndToPath S p).app j ≫ Z.hom)))) _ _).trans ?_)))
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mapOver.ev _ _) ?_)
    ext n x <;> rfl
  · refine (lift_fst_assoc _ _ _).trans ?_
    rfl

/-- **A square over the cylinder that ends at the path is one of a family.** -/
theorem exists_squareOfPoint_eq (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z.right.left)
    (hP : P ≫ Z.right.hom = lift (snd _ _) (lift (fst _ _) (SSet.const v)) ≫ H)
    (hPend : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ P =
      Z.hom.left) :
    ∃ w, squareOfPoint p H hend Z (v := v) w = P := by
  let j : Over S := Over.mk (SSet.const (X := Δ[0]) v)
  let Φ : ((stepShapes H).obj j).left ⊗ Δ[0] ⟶ Z.right.left :=
    fst _ _ ≫ lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ P
  have hΦ : Φ ≫ Z.right.hom = fst _ _ ≫ ((stepShapes H).obj j).hom := by
    simp only [Φ, Category.assoc, hP]
    refine congrArg (fst _ _ ≫ ·) ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext n x <;> rfl
  let l : Δ[0] ⟶ ((relativeSpaces (stepEnd p H hend) (stepEndToPath S p)).obj Z).obj (op j) :=
    pullback.lift (mapOver.curry _ _ Φ hΦ) (𝟙 _) (by
      refine (curry_precomp_eq ((stepEnd p H hend).app j).left
        (Over.w ((stepEnd p H hend).app j)) Φ hΦ _ ?_).trans (Category.id_comp _).symm
      refine Eq.trans ?_ (congrArg (fun m => fst _ _ ≫ fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ m) hPend)
      ext n x; rfl)
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  have hl : (relativeSpaces.fst (stepEnd p H hend) (stepEndToPath S p) Z (op j)).app _
      (SSet.yonedaEquiv l) = (mapOver.curry _ _ Φ hΦ).app _ (SSet.yonedaEquiv (𝟙 Δ[0])) := by
    refine (SSet.yonedaEquiv_comp l _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp (𝟙 _) _))
    exact congrArg SSet.yonedaEquiv ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
  refine (congrArg (fun z => lift _ (SSet.const z) ≫ mapOver.ev _ _) hl).trans
    ((lift_const_curry_ev _ _ _ _).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ P) ?_).trans (Category.id_comp P))
  ext n x <;> rfl

variable {L : CommAlgCat.{u} k} {i : Fin 2}
  (hp : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm i) ≫ p =
    SSet.const (constantPoint L))
  {e : S ⟶ (nerve (SimplicialObject (ModuleCat.{u} L)) : SSet.{u + 1})}
  (hH : intervalEnd i ((Δ[1] : SSet.{u + 1}) ⊗ S) ≫ H = augmentationFamily e)
  {Y : Prestack k} (εY : Over.mk p ⟶ Y.obj) {σ : Y.points _⦋0⦌}
  (hσ : Y.proj.app _ σ = pointVertex L) (hm : (pathPoint p hp ≫ εY).left = SSet.const σ)

/-- An end of the step in the square. -/
theorem lift_const_lift_snd_fst (i : Fin 2) (t : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        lift (snd _ _) (lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const t) ≫ intervalEnd i _ := by
  simp only [intervalEnd, comp_lift, lift_snd, lift_fst, SSet.comp_const,
    Category.comp_id]
  exact congrArg (fun a => lift _ (lift _ a)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **At an end of the step the square is the path of the deformation there.** -/
theorem squareOfPoint_side
    (w : (((relativeSpaces (stepEnd p H hend) (stepEndToPath S p)).obj (Under.mk εY)).obj
      (op (Over.mk (SSet.const (X := Δ[0]) v)))) _⦋0⦌)
    (x : (mapOver ((Over.mk (SSet.const (X := Δ[0]) v)).hom ≫ e)
      (deformationsOver L Y σ).hom) _⦋0⦌)
    (hx : (deformationsToRelative e hσ hm (op (Over.mk (SSet.const (X := Δ[0]) v)))).app _ x =
      (((relativeSpacesMap (stepEnd p H hend) (stepEndToPath S p) (augmentedToStep H hH)
        (endsToStep p hp) (pathPoint p hp) (shapeEnd_augmentedToStep p H hend hp hH)
        (endsToStep_stepEndToPath p hp)).app (Under.mk εY)).app _).app _ w)
    {M : SimplicialObject (ModuleCat.{u} L)} {t : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (ht : ((Over.mk (SSet.const (X := Δ[0]) v)).hom ≫ e).app _ t = moduleVertex M) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        squareOfPoint p H hend (Under.mk εY) w =
      deformationPath ((mapOver.evalTo (deformationsOver L Y σ).hom ht).app _ x) := by
  let j : Over S := Over.mk (SSet.const (X := Δ[0]) v)
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (deformationsToRelative_fst e hσ hm (op j)) (op ⦋0⦌)) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativeSpacesApp_fst (stepEnd p H hend) (stepEndToPath S p) (augmentedToStep H hH)
      (endsToStep p hp) (pathPoint p hp) (shapeEnd_augmentedToStep p H hend hp hH)
      (endsToStep_stepEndToPath p hp) (Under.mk εY) (op j)) (op ⦋0⦌)) w
  have h := (h₁.symm.trans ((congrArg ((relativeFamily e _ (op j)).app _) hx).trans h₂))
  have h' := (lift_const_curry_ev _ _ x
    (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const t))).symm.trans
      ((congrArg (fun z => lift _ (SSet.const z) ≫ mapOver.ev _ _) h).trans
        (lift_const_precomp_ev ((augmentedToStep H hH).app j).left
          (Over.w ((augmentedToStep H hH).app j))
          ((relativeSpaces.fst (stepEnd p H hend) (stepEndToPath S p) (Under.mk εY) (op j)).app _ w)
          _))
  refine Eq.trans ?_ (h'.symm.trans (deformationPath_evalTo ht x).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mapOver.ev _ _) ?_)
  refine (comp_lift _ _ _).trans
    (congrArg₂ (fun a b => lift a b) (lift_const_lift_snd_fst i t) (SSet.comp_const _ _))

section StepTo

variable
  {e₀ : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶
    (nerve (SimplicialObject (ModuleCat.{u} L)) : SSet.{u + 1})}
  (G : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗
    (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1})) ⟶ animatedAlgebras k)
  (hGend : (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 _ ≫ G = fst _ _ ≫ p)
  (hG : intervalEnd i _ ≫ G = augmentationFamily e₀)
  {Y X U W : Prestack k} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g) (ε : Over.mk p ⟶ Y.obj)
  {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  (ha : a.left.app _ σY = σX) (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσY : Y.proj.app _ σY = pointVertex L)
  (hσX : X.proj.app _ σX = pointVertex L) (hσU : U.proj.app _ σU = pointVertex L)
  (hσW : W.proj.app _ σW = pointVertex L)
  (hε : ε.left.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = σY)

/-- **The deformations at an end, in the relative spaces.** -/
theorem stepTo_deformationsToRelative (v : WithInitial WalkingCospan)
    (j : (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ)
    (w : (((stepSquare p G hGend h ε).obj v).obj j) _⦋0⦌) :
    (((deformationsSquareToRelative (mY := pathPoint p hp ≫ ε) (mX := pathPoint p hp ≫ ε ≫ a)
        (mU := pathPoint p hp ≫ ε ≫ c) (mW := pathPoint p hp ≫ ε ≫ a ≫ f) h ha hc hf hg hσY hσX
        hσU hσW (pathPoint_comp_left p hp ε hε) (pathPoint_comp_left_left p hp ε ha hε)
        (pathPoint_comp_left_left p hp ε hc hε) (pathPoint_comp_left_overlap p hp ε ha hf hε)
        (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ e₀).app v).app j).app _
      ((((stepTo p hp G hGend hG h ε ha hc hf hg hσY hσX hσU hσW hε).app v).app j).app _ w) =
        (((stepToRelative p hp G hGend hG h ε).app v).app j).app _ w := by
  have := isIso_deformationsSquareToRelative (mY := pathPoint p hp ≫ ε)
    (mX := pathPoint p hp ≫ ε ≫ a) (mU := pathPoint p hp ≫ ε ≫ c)
    (mW := pathPoint p hp ≫ ε ≫ a ≫ f) h ha hc hf hg hσY hσX hσU hσW
    (pathPoint_comp_left p hp ε hε) (pathPoint_comp_left_left p hp ε ha hε)
    (pathPoint_comp_left_left p hp ε hc hε) (pathPoint_comp_left_overlap p hp ε ha hf hε)
    (Category.assoc _ _ _) (Category.assoc _ _ _) (by simp) (by simp [h]) e₀
  have e := congrArg (fun τ => ((τ.app v).app j).app (op ⦋0⦌))
    ((Category.assoc _ _ _).trans ((congrArg (stepToRelative p hp G hGend hG h ε ≫ ·)
      (IsIso.inv_hom_id (deformationsSquareToRelative (mY := pathPoint p hp ≫ ε)
        (mX := pathPoint p hp ≫ ε ≫ a) (mU := pathPoint p hp ≫ ε ≫ c)
        (mW := pathPoint p hp ≫ ε ≫ a ≫ f) h ha hc hf hg hσY hσX hσU hσW
        (pathPoint_comp_left p hp ε hε) (pathPoint_comp_left_left p hp ε ha hε)
        (pathPoint_comp_left_left p hp ε hc hε) (pathPoint_comp_left_overlap p hp ε ha hf hε)
        (Category.assoc _ _ _) (Category.assoc _ _ _) _ _
        e₀))).trans (Category.comp_id _)))
  exact ConcreteCategory.congr_hom e w

end StepTo

end LanglandsSpectral

end
