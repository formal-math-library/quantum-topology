/-
Central endomorphisms along base changes.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extended
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Coefficients

/-!
# Central endomorphisms along base changes

Let `Φ : X ⟶ Y` be a base change of linear Gray categories along a braided functor `t : E ⥤ E'`.
The central endomorphisms of `X` have images in `Y`, as the values of the central functor of `Y` are
transparent.  If `t a ⟶ s` is a universal arrow, then the morphisms from a central endomorphism of
`X` to the value of the central functor at `a` are the morphisms from its image to the value at `s`.

* `FurtherProofs.MultifusionClassification.IsBaseChange.hasImage`: the images.
* `FurtherProofs.MultifusionClassification.IsBaseChange.comm_iff`: 2-morphisms to a value of the
  central functor commute with the half-braidings if and only if their images do.
* `FurtherProofs.MultifusionClassification.IsBaseChange.bijective_lift_map`,
  `FurtherProofs.MultifusionClassification.IsBaseChange.exists_hom_obj`: the central endomorphisms
  of `X`, if the central functor of `Y` is an equivalence to its central endomorphisms.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion

namespace FurtherProofs

namespace Cells

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}

/-- The interchange with a central endomorphism is an inverse interchange. -/
theorem cross_app (p : D.CentralEnd) (z : D.EndUnit i) :
    cross D z (p.app i) = crossInv D (p.app i) z := by
  have h : crossInv D z (p.app i) * crossInv D (p.app i) z = 1 := by
    rw [← cell_braiding, ← cell_braiding]
    exact (cell_comp _ _).symm.trans
      ((congrArg cell (p.mugerCenter_app i z trivial)).trans (cell_id _))
  rw [← mul_one (cross D z _), ← h, ← mul_assoc, cross_mul_crossInv, one_mul]

/-- Half-braidings past an object commute with the actions of central endomorphisms on it. -/
theorem legsComm_actRight (p : D.CentralEnd) {x : D.hom i j} {z : D.EndUnit i} {z' : D.EndUnit j}
    (γ : (D.actRight x).obj z ⟶ (D.actLeft x).obj z') :
    Bicategory.LegsComm (D.swapRight z ((D.actRight x).obj (p.app i)))
      (D.swapLeft z' ((D.actRight x).obj (p.app i))) γ γ := by
  rw [CentralExtension.legsComm_iff, cell_swapLeft, cell_swapRight, crossInv_actRight_left,
    cross_actRight_right, cross_app]
  have h := crossInv_natural_right D (p.app i) γ
  have h' (y : D.hom i j) (e : y = x) (q : y ⟶ y) :
      right ((LinearTwoCat.castEnd e).obj q) = right q ∧
        left ((LinearTwoCat.castEnd e).obj q) = left q := by
    subst e; exact ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := h' _ (D.unit_tensor x) (((D.right x).map _ _).obj (p.app i))
  rw [tensorLeft_unit, crossInv_actRight, crossInv_actLeft, crossInv_middle, ← h₁, ← h₂] at h
  exact h

end Cells

namespace MultifusionClassification

open Cells (mapFun tensorLeft tensorRight)
open ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'} [t.Braided]
  [t.Additive] [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}

/-- All central endomorphisms have images along base changes. -/
theorem IsBaseChange.hasImage {Φ : X ⟶ restricted t Y} (h : IsBaseChange Φ)
    (w : X.toGrayCat.CentralEnd) : CentralEnd.HasImage Φ.functor w where
  generates := h.generates
  natural {i j x y} c := by
    let D := Y.toGrayCat
    obtain ⟨f, s, ⟨r⟩⟩ := h.exists_retract c
    refine CentralExtension.legsComm_of_sum (fun f => D.swapRight _ f) (fun f => D.swapLeft _ f)
      (squareComm_swapRight _) (swapLeft_laws D _).1 (N := 1) (s := fun _ => r.i)
      (r := fun _ => r.r) ((Fin.sum_univ_one _).trans r.retract) fun _ => ?_
    rw [← pasteNat_swapRight, ← (swapLeft_laws D _).2]
    exact Bicategory.LegsComm.pasteNat (CentralEnd.legsComm_imageBraiding Φ.functor w f)
      (Cells.legsComm_actRight (Y.central.obj s) _)

variable (Φ : X ⟶ restricted t Y) {i j : ι} {a : E} {s : E'} (ε : t.obj a ⟶ s)

/-- The morphism from the image of a value of the central functor. -/
def valueHom (i : ι) : (Φ.functor.endMap i).obj ((X.central.fn i).obj a) ⟶
    (Y.central.fn i).obj s :=
  (Φ.compat.iso i).hom.app a ≫ (Y.central.fn i).map ε

/-- The word of the morphism from the image of a value. -/
theorem cell_valueHom : Cells.cell (valueHom Φ ε i) =
    Cells.cell (Cells.compatIso Φ i a).hom * Cells.cell ((Y.central.fn i).map ε) :=
  Cells.cell_comp _ _

/-- The morphism from the image of a value commutes with the half-braidings. -/
theorem halfBraiding_valueHom (x : X.toGrayCat.hom i j) :
    mapFun (Φ.functor.fn i j) (Cells.cell (X.central.halfBraiding a x).hom) *
        tensorLeft Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε j)) =
      tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε i)) *
        Cells.cell (Y.central.halfBraiding s (Φ.functor.obj i j x)).hom := by
  rw [cell_valueHom, cell_valueHom, map_mul, map_mul]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (Cells.compatIso_half Φ a x)).trans
    ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((Cells.centralCore Y.central).half_hom ε
      (Φ.functor.obj i j x)).symm).trans (mul_assoc _ _ _).symm)))

/-- The images of morphisms to values of the central functor. -/
theorem map_valueHom {e : E} (g : e ⟶ a) (i : ι) :
    (Φ.functor.endMap i).map ((X.central.fn i).map g) ≫ valueHom Φ ε i =
      ((Φ.compat.iso i).app e).hom ≫ (Y.central.fn i).map (t.map g ≫ ε) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Φ.compat.iso i).hom.naturality g)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) ((Y.central.fn i).map_comp _ _).symm

variable {Φ ε}

/-- The word of the map on 2-morphisms with coefficients, at a multiple of the identity. -/
theorem cell_coefficientMap_leftUnitor {x : X.toGrayCat.hom i j} {f : x ⟶ x}
    (u : f ⟶ (centralAct X x).obj a) :
    Cells.cell (coefficientMap Φ ε (u ≫ (Bicategory.leftUnitor _).inv)) =
      mapFun (Φ.functor.fn i j) (Cells.cell u) *
        tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε i)) := by
  have h₁ : Cells.cell ((centralActIso Φ x).hom.app a) =
      tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (Cells.compatIso Φ i a).hom) :=
    (congrArg Cells.cell (centralActIso_hom_app Φ x a)).trans ((Cells.cell_comp _ _).trans
      ((congrArg₂ (· * ·) (Cells.cell_eqToHom _) (Cells.cell_actRight _ _ _)).trans (one_mul _)))
  have h₂ : Cells.cell ((centralAct Y (Φ.functor.obj i j x)).map ε) =
      tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell ((Y.central.fn i).map ε)) :=
    Cells.cell_actRight _ _ _
  have h₃ {y : Y.toGrayCat.hom i j} {p q r : y ⟶ y} (e : p = 𝟙 y) (θ : q ⟶ r) :
      Cells.cell (Bicategory.whiskerLeft p θ) = Cells.cell θ := by
    subst e
    rw [← Cells.left_cell, Cells.left_id_cell]
  rw [coefficientMap, Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom, one_mul,
    h₃ ((Φ.functor.fn i j).map_id x), cell_valueHom, map_mul, ← h₁, ← h₂]
  refine congrArg₂ (· * ·) ?_ (Cells.cell_comp _ _)
  rw [← Cells.mapFun_cell, Cells.cell_comp, Cells.cell_leftUnitor_inv, mul_one]

/-- 2-morphisms to left actions of values of the central functor agree if their images do. -/
theorem IsBaseChange.eq_of_mapFun (h : IsBaseChange Φ) (hε : IsUniversalArrow t ε)
    {x : X.toGrayCat.hom i j} {f : x ⟶ x}
    {u v : f ⟶ (X.toGrayCat.actLeft x).obj ((X.central.fn j).obj a)}
    (huv : mapFun (Φ.functor.fn i j) (Cells.cell u) *
        tensorLeft Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε j)) =
      mapFun (Φ.functor.fn i j) (Cells.cell v) *
        tensorLeft Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε j))) : u = v := by
  let e := X.central.halfBraiding a x
  let e' := Y.central.halfBraiding s (Φ.functor.obj i j x)
  have h₁ : mapFun (Φ.functor.fn i j) (Cells.cell e.inv) *
      tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε i)) =
        tensorLeft Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε j)) *
          Cells.cell e'.inv := by
    have h₂ : Cells.cell e'.hom * Cells.cell e'.inv = 1 := by
      rw [← Cells.cell_comp, Iso.hom_inv_id, Cells.cell_id]
    have h₃ : mapFun (Φ.functor.fn i j) (Cells.cell e.inv) *
        mapFun (Φ.functor.fn i j) (Cells.cell e.hom) = 1 := by
      rw [← map_mul, ← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id, map_one]
    rw [← mul_one (tensorRight _ _ _), ← h₂, ← mul_assoc (tensorRight _ _ _),
      ← halfBraiding_valueHom, ← mul_assoc, ← mul_assoc, h₃, one_mul]
  have h₄ (u : f ⟶ (X.toGrayCat.actLeft x).obj ((X.central.fn j).obj a)) :
      Cells.cell (coefficientMap Φ ε ((u ≫ e.inv) ≫ (Bicategory.leftUnitor _).inv)) =
        mapFun (Φ.functor.fn i j) (Cells.cell u) * tensorLeft Y.toGrayCat (Φ.functor.obj i j x)
          (Cells.cell (valueHom Φ ε j)) * Cells.cell e'.inv := by
    refine (cell_coefficientMap_leftUnitor (u ≫ e.inv)).trans ?_
    rw [mul_assoc, ← h₁, ← mul_assoc, ← map_mul]
    exact congrArg (fun t => mapFun _ t * _) (Cells.cell_comp u e.inv)
  refine (cancel_mono e.inv).1 ((cancel_mono (Bicategory.leftUnitor _).inv).1
    ((h.bijective f (𝟙 x) ε hε).1 (Cells.cell_injective ((h₄ u).trans (Eq.trans ?_ (h₄ v).symm)))))
  rw [huv]

/-- 2-morphisms to values of the central functor commute with half-braidings past an object if and
only if their images do. -/
theorem IsBaseChange.comm_iff (h : IsBaseChange Φ) (hε : IsUniversalArrow t ε)
    {z : X.toGrayCat.CentralEnd} {z' : Y.toGrayCat.CentralEnd}
    {q : ∀ i, (Φ.functor.endMap i).obj (z.app i) ≅ z'.app i}
    (hq : CentralEnd.IsImage Φ.functor z z' q) {η : ∀ i, z.app i ⟶ (X.central.obj a).app i}
    {θ : ∀ i, z'.app i ⟶ (Y.central.obj s).app i}
    (hη : ∀ i, (Φ.functor.endMap i).map (η i) ≫ valueHom Φ ε i = (q i).hom ≫ θ i)
    (x : X.toGrayCat.hom i j) :
    (X.toGrayCat.actRight x).map (η i) ≫ ((X.central.obj a).halfBraiding x).hom =
        (z.halfBraiding x).hom ≫ (X.toGrayCat.actLeft x).map (η j) ↔
      (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map (θ i) ≫
          ((Y.central.obj s).halfBraiding (Φ.functor.obj i j x)).hom =
        (z'.halfBraiding (Φ.functor.obj i j x)).hom ≫
          (Y.toGrayCat.actLeft (Φ.functor.obj i j x)).map (θ j) := by
  have h₁ (i : ι) : mapFun (Φ.functor.fn i i) (Cells.cell (η i)) * Cells.cell (valueHom Φ ε i) =
      Cells.cell (q i).hom * Cells.cell (θ i) :=
    (congrArg (· * _) (Cells.cell_endMap Φ.functor (η i))).symm.trans
      ((Cells.cell_comp _ _).symm.trans ((congrArg Cells.cell (hη i)).trans (Cells.cell_comp _ _)))
  have h₂ := congrArg Cells.cell (hq x)
  simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, Cells.cell_actLeft,
    Cells.cell_actRight, ← Cells.mapFun_cell] at h₂
  let u := (X.toGrayCat.actRight x).map (η i) ≫ ((X.central.obj a).halfBraiding x).hom
  let v := (z.halfBraiding x).hom ≫ (X.toGrayCat.actLeft x).map (η j)
  let u' := (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map (θ i) ≫
    ((Y.central.obj s).halfBraiding (Φ.functor.obj i j x)).hom
  let v' := (z'.halfBraiding (Φ.functor.obj i j x)).hom ≫
    (Y.toGrayCat.actLeft (Φ.functor.obj i j x)).map (θ j)
  have h₃ : mapFun (Φ.functor.fn i j) (Cells.cell u) *
      tensorLeft Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε j)) =
        tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (q i).hom) * Cells.cell u' := by
    rw [Cells.cell_comp, Cells.cell_comp, map_mul, mul_assoc]
    refine (congrArg (_ * ·) (halfBraiding_valueHom Φ ε x)).trans ?_
    rw [Cells.cell_actRight, Cells.cell_actRight, Cells.mapFun_tensorRight, ← mul_assoc, ← map_mul,
      h₁, map_mul, mul_assoc]
    rfl
  have h₄ : mapFun (Φ.functor.fn i j) (Cells.cell v) *
      tensorLeft Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (valueHom Φ ε j)) =
        tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (q i).hom) * Cells.cell v' := by
    rw [Cells.cell_comp, Cells.cell_comp, map_mul, Cells.cell_actLeft, Cells.cell_actLeft,
      Cells.mapFun_tensorLeft, mul_assoc, ← map_mul, h₁, map_mul, ← mul_assoc, h₂, mul_assoc]
  have h₅ : Cells.cell (q i).inv * Cells.cell (q i).hom = 1 := by
    rw [← Cells.cell_comp, Iso.inv_hom_id, Cells.cell_id]
  refine ⟨fun e => Cells.cell_injective ?_, fun e => h.eq_of_mapFun hε ?_⟩
  · have h₆ := h₃.symm.trans ((congrArg (fun t => mapFun (Φ.functor.fn i j) (Cells.cell t) * _)
      e).trans h₄)
    have h₇ := congrArg (tensorRight Y.toGrayCat (Φ.functor.obj i j x) (Cells.cell (q i).inv) * ·)
      h₆
    simpa only [← mul_assoc, ← map_mul, h₅, map_one, one_mul] using h₇
  · exact h₃.trans ((congrArg (fun t => _ * Cells.cell t) e).trans h₄.symm)

/-- The functor to the central endomorphisms is bijective on morphisms to universal objects. -/
theorem IsBaseChange.bijective_lift_map (h : IsBaseChange Φ) (hY : Y.central.lift.IsEquivalence)
    (hε : IsUniversalArrow t ε) (e : E) :
    Function.Bijective (X.central.lift.map : (e ⟶ a) → (X.central.lift.obj e ⟶ _)) := by
  let q (i : ι) := (Φ.compat.iso i).app e
  have hq : CentralEnd.IsImage Φ.functor (X.central.obj e) (Y.central.obj (t.obj e)) q :=
    fun {_ _} x => Φ.compat.halfBraiding e x
  refine ⟨fun g g' hg => (hε e).1 (Y.central.lift.map_injective (CentralEnd.hom_ext fun i => ?_)),
    fun m => ?_⟩
  · refine (cancel_epi (q i).hom).1 ((map_valueHom Φ ε g i).symm.trans (Eq.trans ?_
      (map_valueHom Φ ε g' i)))
    exact congrArg (fun m : X.central.lift.obj e ⟶ X.central.lift.obj a =>
      (Φ.functor.endMap i).map (m.app i) ≫ valueHom Φ ε i) hg
  · let θ (i : ι) : (Y.central.obj (t.obj e)).app i ⟶ (Y.central.obj s).app i :=
      (q i).inv ≫ (Φ.functor.endMap i).map (m.app i) ≫ valueHom Φ ε i
    have hθ (i : ι) : (Φ.functor.endMap i).map (m.app i) ≫ valueHom Φ ε i = (q i).hom ≫ θ i :=
      ((q i).hom_inv_id_assoc _).symm
    let n : Y.central.obj (t.obj e) ⟶ Y.central.obj s :=
      { app := θ
        comm := fun {i j} => CentralEnd.comm_of_generates θ (h.generates i j) fun x =>
          (h.comm_iff hε hq hθ x).1 (m.comm x) }
    obtain ⟨g, hg⟩ := (hε e).2 (Y.central.lift.preimage n)
    refine ⟨g, CentralEnd.hom_ext fun i => (h.bijective_unit ε hε _).1 ?_⟩
    refine (map_valueHom Φ ε g i).trans (Eq.trans ?_ (hθ i).symm)
    have h' := congrArg (fun m : Y.central.lift.obj (t.obj e) ⟶ Y.central.lift.obj s => m.app i)
      (Y.central.lift.map_preimage n)
    exact congrArg ((q i).hom ≫ ·) ((congrArg (Y.central.fn i).map hg).trans h')

/-- Every central endomorphism has a morphism to a value of the central functor whose image is
invertible. -/
theorem IsBaseChange.exists_hom_obj (h : IsBaseChange Φ) (hY : Y.central.lift.IsEquivalence)
    (z : X.toGrayCat.CentralEnd) : ∃ s : E', ∀ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε →
      ∃ m : z ⟶ X.central.lift.obj a,
        ∀ i, IsIso ((Φ.functor.endMap i).map (m.app i) ≫ valueHom Φ ε i) := by
  let z' := CentralEnd.push (h.hasImage z)
  let r : Y.central.obj (Y.central.lift.objPreimage z') ≅ z' := Y.central.lift.objObjPreimageIso z'
  refine ⟨Y.central.lift.objPreimage z', fun a ε hε => ?_⟩
  choose η hη using fun i => (h.bijective_unit ε hε (z.app i)).2 (r.inv.app i)
  let m : z ⟶ X.central.obj a :=
    { app := η
      comm := fun {i j} x => (h.comm_iff hε (CentralEnd.isImage_push (h.hasImage z))
        (θ := fun i => r.inv.app i) (fun i => (hη i).trans (Category.id_comp _).symm) x).2
          (r.inv.comm _) }
  refine ⟨m, fun i => (congrArg IsIso (hη i)).mpr ?_⟩
  exact inferInstanceAs (IsIso ((LinearGrayCat.CentralEnd.eval i).map r.inv))

end MultifusionClassification

end FurtherProofs
