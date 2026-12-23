/-
Foams with vanishing parameter between shifted ladder webs.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FoamCategories.Foamation.OneSum
import Canon.Lemmas.FoamCategories.Sl2.StateSpace

/-!
# Morphisms between shifted webs

A combination of foams of degree `t - t'` between the ladders `u` and `v` is a morphism from
`u{t}` to `v{t'}` in the 2-category of foams with vanishing parameter, every morphism is one, and
two are equal when their difference vanishes with the parameter.  The composite of two webs is the
concatenated web with the sum of the shifts, and whiskering writes rungs beside the foams.

## Main definitions

* `FoamCat.Sl2.webHom`: the morphism of a combination of foams.
* `FoamCat.Sl2.webCompIso`: the composite of two webs.

## Main results

* `FoamCat.Sl2.exists_webHom`, `FoamCat.Sl2.webHom_eq_iff`: the morphisms between webs.
* `FoamCat.Sl2.webHom_whiskerRight`, `FoamCat.Sl2.whiskerLeft_webHom`: whiskering.
-/

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

/-- An entry of a composite through two sums with one summand. -/
theorem sandwich_apply {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : FormalSums (Shifted B)} {F H : a ⟶ b} {g g' : a.as ⟶ b.as}
    (α : F ⟶ Shifted.oneSum g) (η : Shifted.oneSum g ⟶ Shifted.oneSum g')
    (β : Shifted.oneSum g' ⟶ H) (p : F.ι) (q : H.ι) :
    ((α ≫ η ≫ β) p q).1 =
      (α p PUnit.unit).1 ≫ (η PUnit.unit PUnit.unit).1 ≫ (β PUnit.unit q).1 := by
  rw [comp_apply_oneSum α (η ≫ β) p q, comp_apply_oneSum η β PUnit.unit q]

variable {m : ℕ} {x y z : Option (Labels m)} {u v w : List (Rung m)} {t t' t'' : ℤ}
  {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y}
  {hw : wordAct Rung.act w x = y} {c d : Cell m}

/-- The class of a combination of foams between two ladders. -/
def webCell (hc : c ∈ foamCells x u v) :
    (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y) ⟶ homMk v hv :=
  cell _ _ c hc

/-- Its degree is that of the combination. -/
theorem webCell_mem (hc : c ∈ foamCells x u v) {n : ℤ} (h : c ∈ degreePart n) :
    webCell (hu := hu) (hv := hv) hc ∈ Grading.deg
      (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y) (homMk v hv) n :=
  mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)
    _ h

/-- Classes are equal exactly when the difference vanishes with the parameter. -/
theorem webCell_eq_iff {hc : c ∈ foamCells x u v} {hd : d ∈ foamCells x u v} :
    (webCell hc : (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y) ⟶
      homMk v hv) = webCell hd ↔ c - d ∈ zeroIdeal x u v :=
  cell_eq_cell_iff

/-- The class of a sum. -/
theorem webCell_add (hc : c ∈ foamCells x u v) (hd : d ∈ foamCells x u v) :
    (webCell (add_mem hc hd) : (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶
      .mk y) ⟶ homMk v hv) = webCell hc + webCell hd :=
  cell_add (f := (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y))
    (g := homMk v hv) hc hd

/-- The morphism between webs of a combination of foams of the degree of their shifts. -/
def webHom (hc : c ∈ cellsDeg x u v (t - t')) :
    FoamZero.web u t hu ⟶ FoamZero.web v t' hv :=
  fun _ _ => ⟨webCell hc.1, webCell_mem hc.1 hc.2⟩

/-- Two combinations give the same morphism exactly when their difference vanishes with the
parameter. -/
theorem webHom_eq_iff {hc : c ∈ cellsDeg x u v (t - t')} {hd : d ∈ cellsDeg x u v (t - t')} :
    (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) = webHom hd ↔
      c - d ∈ zeroIdeal x u v :=
  ⟨fun h => webCell_eq_iff.1 (congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit)),
    fun h => funext fun _ => funext fun _ => Subtype.ext (webCell_eq_iff.2 h)⟩

/-- Every morphism between webs is that of a combination of foams. -/
theorem exists_webHom (η : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) :
    ∃ (c : Cell m) (hc : c ∈ cellsDeg x u v (t - t')), η = webHom hc := by
  obtain ⟨c, hc, hdeg, e⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)).1 (η PUnit.unit PUnit.unit).2
  exact ⟨c, ⟨hc, hdeg⟩, funext fun _ => funext fun _ => Subtype.ext e.symm⟩

/-- Composition multiplies the combinations. -/
theorem webHom_comp {hc : c ∈ cellsDeg x u v (t - t')} {hd : d ∈ cellsDeg x v w (t' - t'')}
    (h : c * d ∈ cellsDeg x u w (t - t'') :=
      cellsDeg_of_eq (mul_mem_cellsDeg hc hd) (by omega)) :
    (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) ≫
        (webHom hd : _ ⟶ FoamZero.web w t'' hw) = webHom h :=
  funext fun p => funext fun q =>
    Subtype.ext (comp_apply_oneSum (webHom hc) (webHom hd) p q)

/-- The morphism of zero is zero. -/
theorem webHom_zero :
    (webHom (zero_mem (cellsDeg x u v (t - t'))) :
      FoamZero.web u t hu ⟶ FoamZero.web v t' hv) = 0 :=
  funext fun _ => funext fun _ => Subtype.ext (cell_zero _ _)

/-- The morphism of a sum is the sum. -/
theorem webHom_add (hc : c ∈ cellsDeg x u v (t - t')) (hd : d ∈ cellsDeg x u v (t - t')) :
    (webHom (add_mem hc hd) : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) =
      webHom hc + webHom hd :=
  funext fun _ => funext fun _ => Subtype.ext (webCell_add hc.1 hd.1)

section Composite

variable {u' v' : List (Rung m)} {s s' : ℤ} {hu' : wordAct Rung.act u' y = z}
  {hv' : wordAct Rung.act v' y = z}

/-- A ladder above another is one ladder. -/
theorem wordAct_append_eq (hu : wordAct Rung.act u x = y) (hu' : wordAct Rung.act u' y = z) :
    wordAct Rung.act (u' ++ u) x = z := by
  rw [wordAct_append, hu, hu']

/-- The composite of two webs is the web of both, the second one on top. -/
def webCompIso (hu : wordAct Rung.act u x = y) (t : ℤ) (hu' : wordAct Rung.act u' y = z)
    (s : ℤ) : FoamZero.web u t hu ≫ FoamZero.web u' s hu' ≅
      FoamZero.web (u' ++ u) (t + s) (wordAct_append_eq hu hu') where
  hom := fun _ _ => 𝟙 (Shifted.shift (homMk (u' ++ u) (wordAct_append_eq hu hu') :
    (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk z) (t + s))
  inv := fun _ _ => 𝟙 (Shifted.shift (homMk (u' ++ u) (wordAct_append_eq hu hu') :
    (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk z) (t + s))
  hom_inv_id := by
    funext i j
    refine Subtype.ext ((comp_apply_oneSum (g := Shifted.shift (homMk (u' ++ u)
      (wordAct_append_eq hu hu') : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk z)
        (t + s)) _ _ i j).trans ?_)
    obtain ⟨⟨⟩, ⟨⟩⟩ := i
    obtain ⟨⟨⟩, ⟨⟩⟩ := j
    exact (Category.id_comp _).trans (congrArg Subtype.val (Mat_.id_apply_self
      (FoamZero.web u t hu ≫ FoamZero.web u' s hu' :) (PUnit.unit, PUnit.unit))).symm
  inv_hom_id := by
    funext i j
    refine Subtype.ext ((comp_apply_oneSum_comp _ _ i j).trans ?_)
    exact (Category.id_comp _).trans (oneSum_id_apply _ i j).symm

/-- Whiskering a class above writes rungs above. -/
theorem webCell_whiskerRight (hc : c ∈ foamCells x u v) :
    (webCell hc : (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y) ⟶
        homMk v hv) ▷ (homMk u' hu' : _ ⟶ PresentedBicategory.mk z) =
      webCell (hu := wordAct_append_eq hu hu') (hv := wordAct_append_eq hv hu')
        (whisk_left_mem_cells u' hc) :=
  cell_whiskerRight (f := (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y))
    (g := homMk v hv) _ hc

/-- Whiskering a class below writes rungs below. -/
theorem whiskerLeft_webCell (hu : wordAct Rung.act u x = y) (hc : c ∈ foamCells y u' v') :
    (homMk u hu : (PresentedBicategory.mk x : FoamZeroDiagrams m) ⟶ .mk y) ◁
        (webCell hc : (homMk u' hu' : _ ⟶ PresentedBicategory.mk z) ⟶ homMk v' hv') =
      webCell (hu := wordAct_append_eq hu hu') (hv := wordAct_append_eq hu hv')
        (whisk_right_mem_cells u hu hc) :=
  whiskerLeft_cell (g := (homMk u' hu' : (PresentedBicategory.mk y : FoamZeroDiagrams m) ⟶ .mk z))
    (h := homMk v' hv') _ hc

/-- Rungs above keep the degree. -/
theorem whisk_above_mem (hc : c ∈ cellsDeg x u v (t - t')) :
    whisk ℤ u' [] c ∈ cellsDeg x (u' ++ u) (u' ++ v) (t + s - (t' + s)) :=
  cellsDeg_of_eq ⟨whisk_left_mem_cells u' hc.1, whisk_mem_homogeneousPart u' [] hc.2⟩ (by omega)

/-- Rungs below keep the degree. -/
theorem whisk_below_mem (hu : wordAct Rung.act u x = y)
    (hc : c ∈ cellsDeg y u' v' (s - s')) :
    whisk ℤ [] u c ∈ cellsDeg x (u' ++ u) (v' ++ u) (t + s - (t + s')) :=
  cellsDeg_of_eq ⟨whisk_right_mem_cells u hu hc.1, whisk_mem_homogeneousPart [] u hc.2⟩ (by omega)

/-- Whiskering above writes rungs above the foams. -/
theorem webHom_whiskerRight (hc : c ∈ cellsDeg x u v (t - t')) :
    (webHom hc : FoamZero.web u t hu ⟶ FoamZero.web v t' hv) ▷ FoamZero.web u' s hu' =
      (webCompIso hu t hu' s).hom ≫ webHom (whisk_above_mem hc) ≫
        (webCompIso hv t' hu' s).inv := by
  funext i j
  refine Subtype.ext ((whiskerRight_apply_oneSum _ _ i j).trans ?_)
  refine Eq.trans ?_ (sandwich_apply (webCompIso hu t hu' s).hom
    (webHom (whisk_above_mem hc)) (webCompIso hv t' hu' s).inv i j).symm
  exact (webCell_whiskerRight (hu' := hu') hc.1).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Whiskering below writes rungs below the foams. -/
theorem whiskerLeft_webHom (hc : c ∈ cellsDeg y u' v' (s - s')) :
    FoamZero.web u t hu ◁ (webHom hc : FoamZero.web u' s hu' ⟶ FoamZero.web v' s' hv') =
      (webCompIso hu t hu' s).hom ≫ webHom (whisk_below_mem hu hc) ≫
        (webCompIso hu t hv' s').inv := by
  funext i j
  refine Subtype.ext ((whiskerLeft_apply_oneSum _ _ i j).trans ?_)
  refine Eq.trans ?_ (sandwich_apply (webCompIso hu t hu' s).hom
    (webHom (whisk_below_mem hu hc)) (webCompIso hu t hv' s').inv i j).symm
  exact (whiskerLeft_webCell hu hc.1).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end Composite

end FoamCat.Sl2
