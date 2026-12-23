/-
Transformations between words of free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleWords

/-!
# Transformations between words of free left modules

The words of free left modules depend on the object in the middle by transformations.

## Main definitions

* `Algebroid.wordTrans hA g h f`: the transformation of words of a 1-morphism `f`.
* `Algebroid.wordMap hA g h α`: the modification of a 2-morphism `α`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (tensorLeft tensorRight mapFun)

section

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  {a b b' c : B} {p : a ⟶ b} {q : b ⟶ c} {p' : a ⟶ b'} {q' : b' ⟶ c}

/-- The image of a square under a strict 2-functor. -/
def mapSquare (e : p ≫ q ≅ p' ≫ q') : (Φ.map a b).obj p ≫ (Φ.map b c).obj q ≅
    (Φ.map a b').obj p' ≫ (Φ.map b' c).obj q' :=
  eqToIso (Φ.map_comp p q).symm ≪≫ (Φ.map a c).mapIso e ≪≫ eqToIso (Φ.map_comp p' q')

/-- The image of a square under a strict 2-functor, in words. -/
theorem cell_mapSquare (e : p ≫ q ≅ p' ≫ q') :
    Cells.cell (mapSquare Φ e).hom = mapFun Φ (Cells.cell e.hom) := by
  rw [mapSquare, Iso.trans_hom, Iso.trans_hom, Cells.cell_comp, Cells.cell_comp, eqToIso.hom,
    eqToIso.hom, Cells.cell_eqToHom, Cells.cell_eqToHom, one_mul, mul_one, Functor.mapIso_hom,
    Cells.mapFun_cell]

end

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

section

variable {G : Type u} {A : Algebroid D G} (g : G) {a b s t : D.hom 0 0}

/-- Free left modules of a 1-morphism depend only on the 1-morphism with its ends. -/
theorem freeHom_heq {a' b' : D.hom 0 0} {u : a ⟶ b} {v : a' ⟶ b'} (h : arr u = arr v) :
    A.freeHom g u ≍ A.freeHom g v := by
  cases h
  rfl

/-- Free left modules commute with products on the right, on 1-morphisms. -/
theorem act_freeHom (s : D.hom 0 0) (u : a ⟶ b) :
    act s (A.freeHom g u) = A.freeHom g (((D.right s).map a b).obj u) :=
  ModuleHom.ext' (fun g' => eq_of_arr ((arr_actApp s (A.freeHom g u) g').trans
    (leftArr_rightArr D _ _ (arr u)).symm)) fun g' h' => (cell_actNat s (A.freeHom g u) g' h').trans
      ((congrArg (tensorRight D s) (A.cell_freeNat g u g' h')).trans
        ((Cells.tensorRight_cross D s _ u).trans (A.cell_freeNat g _ g' h').symm))

variable (hA : A.IsCoherent)

/-- Free left modules commute with products on the right. -/
theorem actFun_freeFun (s : D.hom 0 0) (x : Cells (D.hom 0 0)) :
    mapFun (actFun hA s) (mapFun (freeFun g hA) x) = mapFun (freeFun g hA) (tensorRight D s x) := by
  refine DFunLike.congr_fun (f := (mapFun (actFun hA s)).comp (mapFun (freeFun g hA)))
    (g := (mapFun (freeFun g hA)).comp (tensorRight D s)) (Cells.hom_ext fun {a b u v} α => ?_) x
  refine ModuleHom.cell_congr (hA := hA) rfl rfl (heq_of_eq (act_freeHom g s u))
    (heq_of_eq (act_freeHom g s v)) fun g' => ?_
  exact (cell_actMap s (freeMap g α) g').trans
    (Cells.tensorLeft_tensorRight D _ _ (Cells.cell α)).symm

/-- Free left modules preserve the naturality of products on the right. -/
theorem cell_actSwap_freeHom (φ : s ⟶ t) (u : a ⟶ b) :
    Cells.cell (actSwap hA φ (X := (g, a)) (Y := (g, b)) (A.freeHom g u)).hom =
      mapFun (freeFun g hA) (Cells.cross D u φ) := by
  refine ModuleHom.cell_congr (hA := hA) rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) fun g' => ?_
  · exact (congrArg (ModuleHom.comp · _) (act_freeHom g s u)).trans (freeHom_comp g _ _).symm
  · exact (congrArg (ModuleHom.comp _) (act_freeHom g t u)).trans (freeHom_comp g _ _).symm
  · exact (cell_actSwap hA φ _ g').trans (Cells.tensorLeft_cross D _ u φ).symm

end

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  {i j : ι} (g : G i) (h : G j) {r r' : D.hom 0 0} (f : r ⟶ r')

section

variable {X Y : modules (hA j)} (p : X ⟶ Y)

/-- The commutation of a transformation of words. -/
def wordNat : (A i).freeHom g (((D.right ((A j).value X h)).map r r').obj f) ≫
      ((wordFun (hA j) (hA i) g r' h).map X Y).obj p ≅
    ((wordFun (hA j) (hA i) g r h).map X Y).obj p ≫
      (A i).freeHom g (((D.right ((A j).value Y h)).map r r').obj f) :=
  mapSquare (freeFun g (hA i)) (D.interchange f (ModuleHom.app p h))

/-- The commutation of a transformation of words, in words. -/
theorem cell_wordNat_hom : Cells.cell (wordNat hA g h f p).hom =
    mapFun (freeFun g (hA i)) (Cells.cross D f (ModuleHom.app p h)) :=
  cell_mapSquare _ _

/-- The values of the commutation of a transformation of words. -/
theorem cell_wordNat (g' : G i) : Cells.cell (component (wordNat hA g h f p).hom g') =
    tensorLeft D ((A i).obj g' g) (Cells.cross D f (ModuleHom.app p h)) :=
  congrArg (mapFun (valueFun (hA i) g')) (cell_wordNat_hom hA g h f p)

end

/-- The transformation of words of a 1-morphism. -/
def wordTrans : ActedFamily.Trans (word hA g r h) (word hA g r' h) where
  app X := (A i).freeHom g (((D.right ((A j).value X h)).map r r').obj f)
  nat p := wordNat hA g h f p
  natural {X Y p q} θ := Cells.cell_injective (by
    refine (Cells.cell_comp _ _).trans (Eq.trans ?_ ((congrArg (mapFun (freeFun g (hA i)))
      (Cells.cross_natural_right D f (component θ h))).trans (Eq.trans ?_
        (Cells.cell_comp _ _).symm)))
    · exact (congrArg₂ (· * ·) ((Cells.left_cell _ _).symm.trans (Cells.mapFun_left _ _ _).symm)
        (cell_wordNat_hom hA g h f q)).trans (map_mul _ _ _).symm
    · exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (cell_wordNat_hom hA g h f p).symm
        ((Cells.mapFun_right _ _ _).trans (Cells.right_cell _ _))))
  nat_id X := (cell_wordNat_hom hA g h f (𝟙 X)).trans ((congrArg (mapFun _)
    (Cells.cross_id_right D f _)).trans (map_one _))
  nat_comp p q := by
    refine (cell_wordNat_hom hA g h f (p ≫ q)).trans ((congrArg (mapFun _)
      (Cells.cross_comp_right D f (ModuleHom.app p h) (ModuleHom.app q h))).trans
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)))
    · exact (Cells.mapFun_right _ _ _).trans (congrArg _ (cell_wordNat_hom hA g h f p).symm)
    · exact (Cells.mapFun_left _ _ _).trans (congrArg _ (cell_wordNat_hom hA g h f q).symm)
  app_act s X := (freeHom_heq g ((congrArg (rightArr D · (arr f)) (D.tensor_assoc _ _ s).symm).trans
    (rightArr_rightArr D _ s (arr f)).symm)).trans (heq_of_eq (act_freeHom g s _).symm)
  nat_act s X Y p := (cell_wordNat_hom hA g h f _).trans ((congrArg (mapFun (freeFun g (hA i)))
    ((cross_of_arr f (arr_actApp s p h)).trans (Cells.tensorRight_cross D s f _).symm)).trans
      ((actFun_freeFun g (hA i) s _).symm.trans
        (congrArg (mapFun (actFun (hA i) s)) (cell_wordNat_hom hA g h f p).symm)))
  nat_edge φ X := (cell_wordNat_hom hA g h f _).trans ((congrArg (mapFun (freeFun g (hA i)))
    ((cross_of_arr f (arr_actEdge (hA j) φ X h)).trans (Cells.cross_middle D _ f φ).symm)).trans
      (cell_actSwap_freeHom g (hA i) φ _).symm)

end Algebroid

end FurtherProofs.MultifusionClassification
