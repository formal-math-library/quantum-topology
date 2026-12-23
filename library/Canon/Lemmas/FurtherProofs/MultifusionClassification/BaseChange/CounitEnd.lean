/-
Central endomorphisms represented along strict functors of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Counit
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.RightAdjoint
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Summand

/-!
# Central endomorphisms from counits

Let `b` be a central endomorphism of the target of a strict functor `Φ` of linear Gray categories.
If there are central counits to the components of `b`, their sources form a central endomorphism of
the source of `Φ`: the half-braidings of `b` factor through the counits. It is universal among the
central endomorphisms of the source with 2-morphisms to `b` that respect the half-braidings.

## Main definitions

* `FurtherProofs.MultifusionClassification.counitEnd`: the central endomorphism.
* `FurtherProofs.MultifusionClassification.RespectsBraiding`: 2-morphisms from values that respect
  the half-braidings.

## Main results

* `FurtherProofs.MultifusionClassification.exists_hom_of_respectsBraiding`: it is universal.
-/

universe w u

open CategoryTheory HigherFusion Bicategory ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {C D : LinearGrayCat.{w, u} k ι} {Φ : C ⟶ D} {i j l : ι}

/-- The half-braiding of a central endomorphism after 2-morphisms from values. -/
def braidedValue {R : ∀ j, C.EndUnit j} (b : D.CentralEnd)
    (u : ∀ j, (LinearGrayCat.Functor.endMap Φ j).obj (R j) ⟶ b.app j) (x : C.hom i j) :
    ((Φ.fn i j).map x x).obj ((C.actRight x).obj (R i)) ⟶ (D.actLeft (Φ.obj i j x)).obj (b.app j) :=
  eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) (R i)) ≫
    (D.actRight (Φ.obj i j x)).map (u i) ≫ (b.halfBraiding (Φ.obj i j x)).hom

section

variable {R : ∀ j, C.EndUnit j} {b : D.CentralEnd}
  {u : ∀ j, (LinearGrayCat.Functor.endMap Φ j).obj (R j) ⟶ b.app j}
  (hu : ∀ j, IsActCounit Φ (u j))

/-- The half-braiding of the central counits to a central endomorphism. -/
noncomputable def counitBraiding (x : C.hom i j) :
    (C.actRight x).obj (R i) ⟶ (C.actLeft x).obj (R j) :=
  ((hu j x).bijective _).2 (braidedValue b u x) |>.choose

/-- It is carried to the half-braiding of the central endomorphism. -/
theorem map_counitBraiding_comp (x : C.hom i j) :
    ((Φ.fn i j).map x x).map (counitBraiding hu x) ≫ actCounit Φ (u j) x = braidedValue b u x :=
  (((hu j x).bijective _).2 (braidedValue b u x)).choose_spec

/-- It is natural. -/
theorem counitBraiding_natural {x y : C.hom i j} (f : x ⟶ y) :
    counitBraiding hu x ▷ f ≫ (C.swapLeft (R j) f).hom =
      (C.swapRight (R i) f).hom ≫ f ◁ counitBraiding hu y := by
  refine (hu j y _ f).1 ?_
  let F := ((Φ.fn i j).map x y).obj f
  have h₁ : _ ≫ _ = _ ≫ _ := legsComm_swapLeft D (u j) F
  have h₂ : _ ≫ _ = _ ≫ _ := legsComm_swapRight D (u i) F
  have h₃ := b.natural F
  have hx := congrArg (· ▷ F ≫ (D.swapLeft (b.app j) F).hom) (map_counitBraiding_comp hu x)
  have hy := congrArg (F ◁ ·) (map_counitBraiding_comp hu y)
  simp only [braidedValue, actCounit, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hx hy
  rw [h₁, h₃, reassoc_of% h₂] at hx
  replace hx := congrArg cell hx
  replace hy := congrArg cell hy
  simp [F] at hx hy
  apply eq_of_cell
  simp [counitMap, actCounit, LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight, hx, hy]

/-- It is compatible with the tensor product. -/
theorem counitBraiding_tensor (x : C.hom i j) (y : C.hom j l) : counitBraiding hu (C.tensor x y) =
    eqToHom (C.actRight_tensor x y _) ≫ ((C.right y).map x x).map (counitBraiding hu x) ≫
      eqToHom (C.act_middle x y _) ≫ ((C.left x).map y y).map (counitBraiding hu y) ≫
        eqToHom (C.actLeft_tensor x y _).symm := by
  refine ((hu l (C.tensor x y)).bijective _).1 ((map_counitBraiding_comp hu _).trans ?_)
  have hx := congrArg (fun t => ((D.right (Φ.obj j l y)).map _ _).map t ≫
    eqToHom (D.act_middle (Φ.obj i j x) (Φ.obj j l y) (b.app j)) ≫
      ((D.left (Φ.obj i j x)).map _ _).map (b.halfBraiding (Φ.obj j l y)).hom)
    (map_counitBraiding_comp hu x)
  have hy := congrArg (fun t => ((D.left (Φ.obj i j x)).map _ _).map t)
    (map_counitBraiding_comp hu y)
  simp only [braidedValue, actCounit, Functor.map_comp, Category.assoc] at hx hy
  replace hx := congrArg cell hx
  replace hy := congrArg cell hy
  have ht := (congrArg (fun t => cell (b.halfBraiding t).hom) (Φ.obj_tensor x y)).trans
    (CentralEnd.cell_halfBraiding_tensor b (Φ.obj i j x) (Φ.obj j l y))
  simp [eqToHom_map, leftCell_rightCell] at hx hy
  apply eq_of_cell
  simp [braidedValue, actCounit, ht, Φ.obj_tensor, eqToHom_map, hx, hy]

/-- The half-braiding past a unit is invertible. -/
theorem isIso_counitBraiding_unit (i : ι) : IsIso (counitBraiding hu (C.unit i)) := by
  have h : counitBraiding hu (C.unit i) = eqToHom (eq_of_arr (by simp)) := by
    refine ((hu i (C.unit i)).bijective _).1 ((map_counitBraiding_comp hu _).trans ?_)
    apply eq_of_cell
    have ht := (congrArg (fun t => cell (b.halfBraiding t).hom) (Φ.obj_unit i)).trans
      (CentralEnd.cell_halfBraiding_unit b i)
    simp [braidedValue, actCounit, eqToHom_map, Φ.obj_unit, ht]
  rw [h]
  infer_instance

/-- The sources of the central counits to a central endomorphism form a central endomorphism. -/
noncomputable def counitEnd (hd : C.HasDuals) : C.CentralEnd where
  app := R
  halfBraiding x := @asIso _ _ _ _ (counitBraiding hu x)
    (isIso_halfBraiding (counitBraiding hu) (counitBraiding_natural hu) (counitBraiding_tensor hu)
      (isIso_counitBraiding_unit hu) hd x)
  natural := counitBraiding_natural hu
  tensor := counitBraiding_tensor hu

end

/-- A family of 2-morphisms from the values of a central endomorphism to another that respects the
half-braidings past values. -/
def RespectsBraiding (z : C.CentralEnd) (b : D.CentralEnd)
    (m : ∀ j, (LinearGrayCat.Functor.endMap Φ j).obj (z.app j) ⟶ b.app j) : Prop :=
  ∀ ⦃i j : ι⦄ (x : C.hom i j), ((Φ.fn i j).map x x).map (z.halfBraiding x).hom ≫
    actCounit Φ (m j) x = braidedValue b m x

/-- 2-morphisms that respect half-braidings may be composed with morphisms. -/
theorem RespectsBraiding.comp {z z' : C.CentralEnd} {b : D.CentralEnd}
    {m : ∀ j, (LinearGrayCat.Functor.endMap Φ j).obj (z'.app j) ⟶ b.app j}
    (hm : RespectsBraiding z' b m) (f : z ⟶ z') :
    RespectsBraiding z b fun j => (LinearGrayCat.Functor.endMap Φ j).map (f.app j) ≫ m j := by
  intro i j x
  have h₁ := congrArg cell (hm x)
  have h₂ := congrArg (fun t => cell (((Φ.fn i j).map x x).map t ≫ actCounit Φ (m j) x)) (f.comm x)
  apply eq_of_cell
  simp [actCounit, braidedValue] at h₁ h₂ ⊢
  rw [← h₂, h₁]

/-- 2-morphisms from values that respect half-braidings factor through central counits. -/
theorem exists_hom_of_respectsBraiding {z R : C.CentralEnd} {b : D.CentralEnd}
    {u : ∀ j, (LinearGrayCat.Functor.endMap Φ j).obj (R.app j) ⟶ b.app j}
    (hu : ∀ j, IsActCounit Φ (u j)) (hR : RespectsBraiding R b u)
    {m : ∀ j, (LinearGrayCat.Functor.endMap Φ j).obj (z.app j) ⟶ b.app j}
    (hm : RespectsBraiding z b m) :
    ∃ ξ : z ⟶ R, ∀ j, (LinearGrayCat.Functor.endMap Φ j).map (ξ.app j) ≫ u j = m j := by
  choose ξ hξ using fun j => ((hu j).bijective (z.app j)).2 (m j)
  have hξ (j : ι) : (LinearGrayCat.Functor.endMap Φ j).map (ξ j) ≫ u j = m j := hξ j
  refine ⟨{ app := ξ, comm := fun {i j} x => ((hu j x).bijective _).1 ?_ }, hξ⟩
  have h₁ := congrArg (fun t => eqToHom (Functor.congr_obj (Φ.actRight_comp_fn x) (z.app i)) ≫
    (D.actRight (Φ.obj i j x)).map t ≫ (b.halfBraiding (Φ.obj i j x)).hom) (hξ i)
  have h₂ := congrArg (fun t => ((Φ.fn i j).map x x).map (z.halfBraiding x).hom ≫
    eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) (z.app j)) ≫
      (D.actLeft (Φ.obj i j x)).map t) (hξ j)
  have h₃ := congrArg (((Φ.fn i j).map x x).map ((C.actRight x).map (ξ i)) ≫ ·) (hR x)
  have h₄ := hm x
  simp only [actCounit, braidedValue, Functor.map_comp, Category.assoc] at h₁ h₂ h₃ h₄
  replace h₁ := congrArg cell h₁
  replace h₂ := congrArg cell h₂
  replace h₃ := congrArg cell h₃
  replace h₄ := congrArg cell h₄
  simp at h₁ h₂ h₃ h₄
  apply eq_of_cell
  simp [actCounit, h₁, h₂, h₃, h₄]

end FurtherProofs.MultifusionClassification
