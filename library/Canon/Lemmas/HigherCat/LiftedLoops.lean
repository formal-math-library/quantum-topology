import Canon.HigherCat.LoopGamma

/-!
# Loops of a small space in a larger universe

A map from the lift of a small multiple simplicial space `X` to a space `Y` of a larger universe
carries the spaces of arrows of `X`, among them the loops, to those of `Y`.

## Main definitions

* `HigherCat.hoPullback.ofLift`: a lifted homotopy fibre product maps to that of a cospan under the
  lifted one.
* `HigherCat.NUpleSimplicialSpace.homSpaceOfLift φ hx hy`: the map of spaces of arrows.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherCat

section Fibres

variable {K X Y Z X' Y' Z' : SSet.{0}} {A B C A' B' C' : SSet.{u}}

/-- A small map out of a cylinder, in a larger universe. -/
def liftCylinder (g : Δ[1] ⊗ K ⟶ Z) :
    (Δ[1] : SSet.{u}) ⊗ SSet.uliftFunctor.{u}.obj K ⟶ SSet.uliftFunctor.{u}.obj Z where
  app q := ↾fun p => ULift.up (g.app q
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.1), ULift.down p.2))
  naturality _ _ θ := by
    ext p
    exact congrArg ULift.up (NatTrans.naturality_apply g θ
      ((SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.1), ULift.down p.2) :
        (Δ[1] ⊗ K : SSet.{0}).obj _))

/-- The paths of a small simplicial set go to those of a target of its lift. -/
def pathSpace.ofLift (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) :
    SSet.uliftFunctor.{u}.obj (pathSpace Z) ⟶ pathSpace C :=
  MonoidalClosed.curry (liftCylinder ((ihom.ev Δ[1]).app Z) ≫ γ)

theorem pathSpace.uncurry_map_comp_ofLift (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C)
    (g : K ⟶ pathSpace Z) :
    MonoidalClosed.uncurry (SSet.uliftFunctor.{u}.map g ≫ ofLift γ) =
      liftCylinder (MonoidalClosed.uncurry g) ≫ γ := by
  rw [MonoidalClosed.uncurry_natural_left, ofLift, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq]
  rfl

theorem pathSpace.ofLift_ev (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) (i : Fin 2) :
    ofLift γ ≫ ev C i = SSet.uliftFunctor.{u}.map (ev Z i) ≫ γ := by
  rw [pathSpace.comp_ev, ofLift, MonoidalClosed.uncurry_curry]
  rfl

/-- The lift of paths is natural. -/
theorem pathSpace.map_ofLift {γ : SSet.uliftFunctor.{u}.obj Z ⟶ C}
    {γ' : SSet.uliftFunctor.{u}.obj Z' ⟶ C'} {c : Z ⟶ Z'} {c' : C ⟶ C'}
    (h : SSet.uliftFunctor.{u}.map c ≫ γ' = γ ≫ c') :
    SSet.uliftFunctor.{u}.map ((ihom Δ[1]).map c) ≫ ofLift γ' = ofLift γ ≫ (ihom Δ[1]).map c' := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_map_comp_ofLift, MonoidalClosed.uncurry_natural_right, ofLift,
    MonoidalClosed.uncurry_curry, Category.assoc, ← h, MonoidalClosed.uncurry_eq,
    ihom.ev_naturality]
  rfl

/-- Lifted constant paths are constant. -/
theorem pathSpace.const_ofLift (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) :
    SSet.uliftFunctor.{u}.map (const Z) ≫ ofLift γ = γ ≫ const C := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_map_comp_ofLift, const, const, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rfl

/-- The homotopy fibre product of a small cospan goes to that of a target of the lifted cospan. -/
def hoPullback.ofLift {f : X ⟶ Z} {g : Y ⟶ Z} {p : A ⟶ C} {q : B ⟶ C}
    (α : SSet.uliftFunctor.{u}.obj X ⟶ A) (β : SSet.uliftFunctor.{u}.obj Y ⟶ B)
    (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) (hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p)
    (hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q) :
    SSet.uliftFunctor.{u}.obj (hoPullback f g) ⟶ hoPullback p q :=
  hoPullback.mk (SSet.uliftFunctor.{u}.map (fst f g) ≫ α) (SSet.uliftFunctor.{u}.map (snd f g) ≫ β)
    (SSet.uliftFunctor.{u}.map (path f g) ≫ pathSpace.ofLift γ)
    (by rw [Category.assoc, Category.assoc, pathSpace.ofLift_ev, ← hf, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, condition₀])
    (by rw [Category.assoc, Category.assoc, pathSpace.ofLift_ev, ← hg, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, condition₁])

/-- The maps out of lifted homotopy fibre products are natural. -/
theorem hoPullback.map_ofLift {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {p : A ⟶ C}
    {q : B ⟶ C} {p' : A' ⟶ C'} {q' : B' ⟶ C'}
    {α : SSet.uliftFunctor.{u}.obj X ⟶ A} {β : SSet.uliftFunctor.{u}.obj Y ⟶ B}
    {γ : SSet.uliftFunctor.{u}.obj Z ⟶ C} {hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p}
    {hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q} {α' : SSet.uliftFunctor.{u}.obj X' ⟶ A'}
    {β' : SSet.uliftFunctor.{u}.obj Y' ⟶ B'} {γ' : SSet.uliftFunctor.{u}.obj Z' ⟶ C'}
    {hf' : SSet.uliftFunctor.{u}.map f' ≫ γ' = α' ≫ p'}
    {hg' : SSet.uliftFunctor.{u}.map g' ≫ γ' = β' ≫ q'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {ha : f ≫ c = a ≫ f'} {hb : g ≫ c = b ≫ g'}
    {a' : A ⟶ A'} {b' : B ⟶ B'} {c' : C ⟶ C'} {ha' : p ≫ c' = a' ≫ p'} {hb' : q ≫ c' = b' ≫ q'}
    (e₁ : SSet.uliftFunctor.{u}.map a ≫ α' = α ≫ a')
    (e₂ : SSet.uliftFunctor.{u}.map b ≫ β' = β ≫ b')
    (e₃ : SSet.uliftFunctor.{u}.map c ≫ γ' = γ ≫ c') :
    SSet.uliftFunctor.{u}.map (hoPullback.map a b c ha hb) ≫ ofLift α' β' γ' hf' hg' =
      ofLift α β γ hf hg ≫ hoPullback.map a' b' c' ha' hb' := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [ofLift, Category.assoc, hoPullback.mk_fst, hoPullback.map_fst,
      hoPullback.mk_fst_assoc, ← Functor.map_comp_assoc, ← e₁]
  · simp only [ofLift, Category.assoc, hoPullback.mk_snd, hoPullback.map_snd,
      hoPullback.mk_snd_assoc, ← Functor.map_comp_assoc, ← e₂]
  · simp only [ofLift, Category.assoc, hoPullback.mk_path, hoPullback.map_path,
      hoPullback.mk_path_assoc, ← Functor.map_comp_assoc, ← pathSpace.map_ofLift e₃]

/-- Constant paths are carried to constant paths. -/
theorem hoPullback.lift_ofLift {f : X ⟶ Z} {g : Y ⟶ Z} {p : A ⟶ C} {q : B ⟶ C}
    {α : SSet.uliftFunctor.{u}.obj X ⟶ A} {β : SSet.uliftFunctor.{u}.obj Y ⟶ B}
    {γ : SSet.uliftFunctor.{u}.obj Z ⟶ C} {hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p}
    {hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q} {W : SSet.{u}}
    (ι : W ⟶ SSet.uliftFunctor.{u}.obj K) {a : K ⟶ X} {b : K ⟶ Y} (w : a ≫ f = b ≫ g)
    {a' : W ⟶ A} {b' : W ⟶ B} (w' : a' ≫ p = b' ≫ q)
    (ha : ι ≫ SSet.uliftFunctor.{u}.map a ≫ α = a')
    (hb : ι ≫ SSet.uliftFunctor.{u}.map b ≫ β = b') :
    ι ≫ SSet.uliftFunctor.{u}.map (hoPullback.lift w) ≫ ofLift α β γ hf hg =
      hoPullback.lift w' := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [ofLift, Category.assoc, hoPullback.mk_fst, hoPullback.lift_fst,
      ← Functor.map_comp_assoc, ha]
  · simp only [ofLift, Category.assoc, hoPullback.mk_snd, hoPullback.lift_snd,
      ← Functor.map_comp_assoc, hb]
  · rw [Category.assoc, Category.assoc, ofLift, hoPullback.mk_path, ← Functor.map_comp_assoc,
      hoPullback.lift_path, hoPullback.lift_path, ← ha]
    simp only [Functor.map_comp, Category.assoc, pathSpace.const_ofLift, reassoc_of% hf]

/-- The point, as a map to its lift. -/
def liftPoint : (Δ[0] : SSet.{u}) ⟶ SSet.uliftFunctor.{u}.obj (Δ[0] : SSet.{0}) :=
  SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))))

/-- The image of a lifted vertex. -/
theorem app_up_yonedaEquiv (σ : Δ[0] ⟶ K) (F : SSet.uliftFunctor.{u}.obj K ⟶ C) :
    F.app (op ⦋0⦌) (ULift.up (SSet.yonedaEquiv σ)) =
      SSet.yonedaEquiv (liftPoint ≫ SSet.uliftFunctor.{u}.map σ ≫ F) :=
  have e : SSet.yonedaEquiv liftPoint.{u} = ULift.up (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :=
    SSet.yonedaEquiv.apply_symm_apply _
  congrArg ((SSet.uliftFunctor.{u}.map σ ≫ F).app (op ⦋0⦌)) e.symm

end Fibres

namespace NUpleSimplicialSpace

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {Y : NUpleSimplicialSpace.{u} (n + 1)}
  (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y)

/-- The degenerate images of an object are carried to those of its image. -/
private theorem map_objPoint_comp {x : X.Obj} {x' : Y.Obj} (hx : objMap φ (ULift.up x) = x')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.uliftFunctor.{u}.map ((X.objPoint x).app K) ≫
        φ.app (op ((consFunctor n).obj (⦋0⦌, K.unop))) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (Y.objPoint x').app K := by
  subst hx
  change SSet.const (ULift.up ((X.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌)
    x)) ≫ φ.app (op ((consFunctor n).obj (⦋0⦌, K.unop))) = _
  refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans (SSet.comp_const _ _).symm)
  exact congrArg (fun t => t.app (op ⦋0⦌) (ULift.up x))
    (φ.naturality (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op)

/-- The lifted space of arrows between two objects maps to the space of arrows between their
images, which are given names. -/
def homSpaceOfLift {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap φ (ULift.up x) = x')
    (hy : objMap φ (ULift.up y) = y') :
    X.homSpace x y ⋙ SSet.uliftFunctor.{u} ⟶ Y.homSpace x' y' where
  app K := hoPullback.ofLift (φ.app (op ((consFunctor n).obj (⦋1⦌, K.unop))))
    (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (SSet.uliftFunctor.{u}.map (fst _ _) ≫ φ.app _)
      (SSet.uliftFunctor.{u}.map (snd _ _) ≫ φ.app _))
    (hom_ext _ _ (φ.naturality _) (φ.naturality _))
    (hom_ext _ _ (map_objPoint_comp φ hx K) (map_objPoint_comp φ hy K))
  naturality _ _ θ := hoPullback.map_ofLift (ha := (NatTrans.naturality _ θ).symm)
    (hb := (NatTrans.naturality _ θ).symm) (ha' := (NatTrans.naturality _ θ).symm)
    (hb' := (NatTrans.naturality _ θ).symm) (φ.naturality _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (hom_ext _ _
      (congrArg (SSet.uliftFunctor.{u}.map (fst _ _) ≫ ·) (φ.naturality _))
      (congrArg (SSet.uliftFunctor.{u}.map (snd _ _) ≫ ·) (φ.naturality _)))

/-- The identity arrow goes to the identity arrow. -/
theorem objMap_homSpaceOfLift_idHom {x : X.Obj} {x' : Y.Obj} (h : objMap φ (ULift.up x) = x') :
    objMap (homSpaceOfLift φ h h) (ULift.up (X.idHom x)) = Y.idHom x' := by
  refine (app_up_yonedaEquiv _ _).trans (congrArg SSet.yonedaEquiv
    (hoPullback.lift_ofLift (hf := hom_ext _ _ (φ.naturality _) (φ.naturality _))
      (hg := hom_ext _ _ (map_objPoint_comp φ h _) (map_objPoint_comp φ h _)) liftPoint _ _ ?_
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  refine (congrArg (liftPoint ≫ ·) ((SSet.uliftFunctor.{u}.map_comp_assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (φ.naturality _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (map_objPoint_comp φ h (op (zeroIndex n)))).trans
        (Category.assoc _ _ _)))))).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
    (Category.id_comp _)

end Arrows

end NUpleSimplicialSpace

end HigherCat
