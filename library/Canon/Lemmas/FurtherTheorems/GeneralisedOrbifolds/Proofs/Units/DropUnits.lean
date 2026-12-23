/-
Products of lists of objects without their units.
-/
import Canon.Lemmas.DefectTQFT.RT.IsoGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.UnitFilling
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Mathlib.Data.List.ReduceOption

/-!
# Products of lists without their units

In a list of objects some may be missing.  If they count as units, then the product is that of the
objects that are there.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.dropUnits`: the isomorphism.
* `FurtherTheorems.GeneralisedOrbifolds.IsFilled`: a coupon with the missing colours drawn as the unit.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_dropUnits_eq`: in a strict category the isomorphism is
  an equality.
* `FurtherTheorems.GeneralisedOrbifolds.IsUnitFilling.isFilled`: the coupons dual to tetrahedra.
* `FurtherTheorems.GeneralisedOrbifolds.mapArrow_fst_eq_of_isFilled`: in a strict model missing colours
  make no difference.
-/

open CategoryTheory DefectTQFT.SpecialOrbifoldDatum MonoidalCategory RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict arrow_mk_comp_congr)

universe v u v' u'

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a list of objects, of which some may be missing and then count as `𝟙`, is that of
those that are there. -/
def dropUnits : ∀ x : List (Option C),
    tensorList (x.map (·.getD (𝟙_ C))) ≅ tensorList x.reduceOption
  | [] => Iso.refl _
  | none :: x => tensorListCons _ _ ≪≫ λ_ _ ≪≫ dropUnits x
  | some X :: x =>
    tensorListCons _ _ ≪≫ whiskerLeftIso X (dropUnits x) ≪≫ (tensorListCons _ _).symm

/-- In a strict category nothing happens. -/
theorem exists_dropUnits_eq [IsStrict C] (x : List (Option C)) : ∃ h, dropUnits x = eqToIso h := by
  have hs {X Y : C} {e : X ≅ Y} : (∃ h, e = eqToIso h) → ∃ h, e.symm = eqToIso h := by
    rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  have ht {X Y Z : C} {e : X ≅ Y} {f : Y ≅ Z} : (∃ h, e = eqToIso h) → (∃ h, f = eqToIso h) →
      ∃ h, e ≪≫ f = eqToIso h := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, Iso.trans_refl _⟩
  have hc (X : C) (L : List C) : ∃ h, tensorListCons X L = eqToIso h := by
    cases L with
    | nil => exact hs (IsStrict.exists_rightUnitor_eq X)
    | cons => exact ⟨rfl, rfl⟩
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons a x ih =>
    cases a with
    | none => exact ht (hc _ _) (ht (IsStrict.exists_leftUnitor_eq _) ih)
    | some X =>
      refine ht (hc _ _) (ht ?_ (hs (hc _ _)))
      obtain ⟨h, e⟩ := ih
      refine ⟨congrArg (X ⊗ ·) h, Iso.ext ?_⟩
      rw [whiskerLeftIso_hom, e, eqToIso.hom, eqToIso.hom, whiskerLeft_eqToHom]

section Functors

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] {G : B ⥤ C}

/-- A functor that carries products and unitors carries the isomorphisms. -/
theorem arrow_map_dropUnits (h₁ : G.obj (𝟙_ B) = 𝟙_ C)
    (h₂ : ∀ X Y, G.obj (X ⊗ Y) = G.obj X ⊗ G.obj Y)
    (hl : ∀ X, Arrow.mk (G.map (λ_ X).hom) = Arrow.mk (λ_ (G.obj X)).hom)
    (hr : ∀ X, Arrow.mk (G.map (ρ_ X).inv) = Arrow.mk (ρ_ (G.obj X)).inv)
    (hr' : ∀ X, Arrow.mk (G.map (ρ_ X).hom) = Arrow.mk (ρ_ (G.obj X)).hom)
    (hw : ∀ X {Y Z} (f : Y ⟶ Z), Arrow.mk (G.map (X ◁ f)) = Arrow.mk (G.obj X ◁ G.map f))
    (x : List (Option B)) : Arrow.mk (G.map (dropUnits x).hom) =
      Arrow.mk (dropUnits (x.map (Option.map G.obj))).hom := by
  have ho (L : List B) : G.obj (tensorList L) = tensorList (L.map G.obj) := by
    induction L with
    | nil => exact h₁
    | cons X L ih =>
      cases L with
      | nil => rfl
      | cons Y L => exact (h₂ _ _).trans (congrArg _ ih)
  have hc (X : B) (L : List B) {L' : List C} (hL : L.map G.obj = L') :
      Arrow.mk (G.map (tensorListCons X L).hom) = Arrow.mk (tensorListCons (G.obj X) L').hom ∧
        Arrow.mk (G.map (tensorListCons X L).inv) = Arrow.mk (tensorListCons (G.obj X) L').inv := by
    subst hL
    cases L with
    | nil => exact ⟨hr X, hr' X⟩
    | cons Y L =>
      have h : Arrow.mk (G.map (𝟙 (tensorList (X :: Y :: L)))) =
          Arrow.mk (𝟙 (tensorList ((X :: Y :: L).map G.obj))) := by
        rw [G.map_id, ho]
      exact ⟨h, h⟩
  have hg : ∀ x : List (Option B), (x.map (·.getD (𝟙_ B))).map G.obj =
      (x.map (Option.map G.obj)).map (·.getD (𝟙_ C)) := fun x => by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    cases a
    exacts [h₁, rfl]
  have hd (x : List (Option B)) : x.reduceOption.map G.obj =
      (x.map (Option.map G.obj)).reduceOption := List.reduceOption_map.symm
  induction x with
  | nil => exact congrArg (fun Y => Arrow.mk (𝟙 Y)) h₁ ▸ congrArg Arrow.mk (G.map_id _)
  | cons a x ih =>
    cases a with
    | none =>
      refine (congrArg Arrow.mk ((G.map_comp _ _).trans (congrArg _ (G.map_comp _ _)))).trans
        (arrow_mk_comp_congr ((hc _ _ (hg x)).1.trans (congrArg
          (fun Y => Arrow.mk (tensorListCons Y _).hom) h₁)) (arrow_mk_comp_congr ((hl _).trans
            (congrArg (fun Y => Arrow.mk (λ_ Y).hom) ((ho _).trans (congrArg _ (hg x))))) ih))
    | some X =>
      refine (congrArg Arrow.mk ((G.map_comp _ _).trans (congrArg _ (G.map_comp _ _)))).trans
        (arrow_mk_comp_congr (hc _ _ (hg x)).1 (arrow_mk_comp_congr ((hw _ _).trans
          (congrArg (fun a : Arrow C => Arrow.mk (G.obj X ◁ a.hom)) ih)) (hc _ _ (hd x)).2))

end Functors

/-- The coupon `f` is the coupon `g` with the missing colours of `x` and `y` drawn as the unit. -/
def IsFilled (x y : List (Option C)) (f g : Arrow C) : Prop :=
  ∃ f₀ : tensorList (x.map (·.getD (𝟙_ C))) ⟶ tensorList (y.map (·.getD (𝟙_ C))),
    g = Arrow.mk f₀ ∧ f = Arrow.mk ((dropUnits x).inv ≫ f₀ ≫ (dropUnits y).hom)

/-- For two legs the unit is left out by the unitors. -/
theorem arrow_dropUnits_pair (a b : Option C) :
    Arrow.mk (dropUnits [a, b]).hom = Arrow.mk (mergeUnits a b).hom := by
  cases a with
  | none =>
    cases b with
    | none =>
      have h : 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ≫
          𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).hom := by simp [unitors_equal]
      exact congrArg Arrow.mk h
    | some Y =>
      have h : 𝟙 (𝟙_ C ⊗ Y) ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ 𝟙 (𝟙_ C) ≫ (ρ_ Y).hom =
          (λ_ Y).hom := by simp
      exact congrArg Arrow.mk h
  | some X =>
    cases b with
    | none =>
      have h : 𝟙 (X ⊗ 𝟙_ C) ≫ X ◁ ((ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)) ≫
          (ρ_ X).hom = (ρ_ X).hom := by simp [unitors_equal]
      exact congrArg Arrow.mk h
    | some Y =>
      have h : 𝟙 (X ⊗ Y) ≫ X ◁ ((ρ_ Y).inv ≫ Y ◁ 𝟙 (𝟙_ C) ≫ (ρ_ Y).hom) ≫ 𝟙 (X ⊗ Y) =
          𝟙 (X ⊗ Y) := by simp
      exact congrArg Arrow.mk h

omit [MonoidalCategory C] in
/-- If two isomorphisms are the same, then so are their inverses. -/
theorem arrow_inv_eq {X Y X' Y' : C} {e : X ≅ Y} {e' : X' ≅ Y'}
    (h : Arrow.mk e.hom = Arrow.mk e'.hom) : Arrow.mk e.inv = Arrow.mk e'.inv := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  obtain rfl : e = e' := Iso.ext (by simpa using h)
  rfl

/-- The coupons with missing legs at the points dual to a triangulation. -/
theorem IsUnitFilling.isFilled {ε : ℤˣ} {x : Fin 4 → Option C} {f g : Arrow C}
    (h : IsUnitFilling ε x f g) :
    IsFilled ((legFaces ε false).map x) ((legFaces ε true).map x) f g := by
  have key : ∀ {i j i' j' : Fin 4}, (∃ f₀ : (x i).getD (𝟙_ C) ⊗ (x j).getD (𝟙_ C) ⟶
      (x i').getD (𝟙_ C) ⊗ (x j').getD (𝟙_ C), g = Arrow.mk f₀ ∧
        f = Arrow.mk ((mergeUnits (x i) (x j)).inv ≫ f₀ ≫ (mergeUnits (x i') (x j')).hom)) →
      IsFilled [x i, x j] [x i', x j'] f g := by
    rintro i j i' j' ⟨f₀, rfl, rfl⟩
    exact ⟨f₀, rfl, (arrow_mk_comp_congr (arrow_inv_eq (arrow_dropUnits_pair _ _))
      (arrow_mk_comp_congr rfl (arrow_dropUnits_pair _ _))).symm⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  exacts [key h, key h]

section Triples

open DefectTQFT (IsoGraph)

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] {F : V ⥤ C} [F.Monoidal]

/-- The isomorphisms of triples are those of their second objects. -/
theorem arrow_snd_dropUnits (x : List (Option (IsoGraph F))) :
    Arrow.mk (IsoGraph.snd.map (dropUnits x).hom) =
      Arrow.mk (dropUnits (x.map (Option.map IsoGraph.snd.obj))).hom := by
  have hr (X : IsoGraph F) : Arrow.mk (IsoGraph.snd.map (ρ_ X).hom) =
      Arrow.mk (ρ_ (IsoGraph.snd.obj X)).hom := congrArg Arrow.mk (IsoGraph.snd_map_rightUnitor X)
  refine arrow_map_dropUnits rfl (fun _ _ => rfl)
    (fun X => congrArg Arrow.mk (IsoGraph.snd_map_leftUnitor X))
    (fun X => arrow_inv_eq (e := IsoGraph.snd.mapIso (ρ_ X)) (hr X)) hr (fun X {Y Z} f => ?_) x
  have h : IsoGraph.snd.map (𝟙 X ⊗ₘ f) = IsoGraph.snd.map (𝟙 X) ⊗ₘ IsoGraph.snd.map f :=
    IsoGraph.snd_map_tensorHom _ _
  rw [id_tensorHom, IsoGraph.snd.map_id, id_tensorHom] at h
  exact congrArg Arrow.mk h

/-- In a strict category the first objects do not change. -/
theorem arrow_fst_dropUnits [IsStrict V] (x : List (Option (IsoGraph F))) :
    Arrow.mk (IsoGraph.fst.map (dropUnits x).hom) = Arrow.mk (𝟙 (IsoGraph.fst.obj
      (tensorList (x.map (·.getD (𝟙_ _)))))) := by
  have key : ∀ {X Y X' Y' : V} {f : X ⟶ Y} (h : X' = Y'), Arrow.mk f = Arrow.mk (eqToHom h) →
      Arrow.mk f = Arrow.mk (𝟙 X) := by
    rintro X Y X' _ f rfl h
    obtain ⟨rfl, -, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    exact h
  obtain ⟨h, e⟩ := exists_dropUnits_eq (x.map (Option.map IsoGraph.fst.obj))
  exact key h ((arrow_map_dropUnits (G := IsoGraph.fst) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ {_ _} _ => rfl) x).trans
      (congrArg (fun e => Arrow.mk e.hom) e))

/-- **In a strict category missing legs make no difference.** -/
theorem mapArrow_fst_eq_of_isFilled [IsStrict V] [F.Faithful] {x y : List (Option (IsoGraph F))}
    {f g : Arrow (IsoGraph F)} (hf : f.left = tensorList x.reduceOption)
    (hf' : f.right = tensorList y.reduceOption) (hg : g.left = tensorList (x.map (·.getD (𝟙_ _))))
    (hg' : g.right = tensorList (y.map (·.getD (𝟙_ _))))
    (h : IsFilled (x.map (Option.map IsoGraph.snd.obj)) (y.map (Option.map IsoGraph.snd.obj))
      (IsoGraph.snd.mapArrow.obj f) (IsoGraph.snd.mapArrow.obj g)) :
    IsoGraph.fst.mapArrow.obj f = IsoGraph.fst.mapArrow.obj g := by
  obtain ⟨_, _, f⟩ := f
  obtain ⟨_, _, g⟩ := g
  subst hf hf' hg hg'
  obtain ⟨f₀, hg, hf⟩ := h
  have e : IsoGraph.snd.map f =
      IsoGraph.snd.map ((dropUnits x).inv ≫ g ≫ (dropUnits y).hom) := by
    refine (Arrow.mk_inj _ _).1 (hf.trans (Eq.symm ?_))
    rw [IsoGraph.snd.map_comp, IsoGraph.snd.map_comp]
    exact arrow_mk_comp_congr (arrow_inv_eq (e := IsoGraph.snd.mapIso (dropUnits x))
      (arrow_snd_dropUnits x)) (arrow_mk_comp_congr hg (arrow_snd_dropUnits y))
  change Arrow.mk (IsoGraph.fst.map f) = Arrow.mk (IsoGraph.fst.map g)
  rw [IsoGraph.snd.map_injective e, IsoGraph.fst.map_comp, IsoGraph.fst.map_comp]
  refine (arrow_mk_comp_congr (arrow_inv_eq (e := IsoGraph.fst.mapIso (dropUnits x))
    (e' := Iso.refl _) (arrow_fst_dropUnits x)) (arrow_mk_comp_congr rfl
      (arrow_fst_dropUnits y))).trans (congrArg Arrow.mk ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

end Triples

end FurtherTheorems.GeneralisedOrbifolds

end
