/-
Sections of the evaluations of free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordEvaluations

/-!
# Free sections of evaluations

The evaluation of a free left module over a coherent algebroid at its own element has a section up
to isomorphism: the free left module of a unit of the algebroid.

## Main results

* `Algebroid.arr_evaluation`: evaluations commute with products on the right.
* `Algebroid.exists_free_section`: evaluations have free sections up to isomorphism.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (tensorRight)

/-- Sections up to isomorphism do not depend on the names of the ends. -/
theorem nonempty_section_of_arr {B : Type*} [Bicategory B] {a b a' b' : B} {f : a ⟶ b} {s : b ⟶ a}
    {f' : a' ⟶ b'} {s' : b' ⟶ a'} (hs : arr s = arr s') (hf : arr f = arr f')
    (h : Nonempty (s ≫ f ≅ 𝟙 b)) : Nonempty (s' ≫ f' ≅ 𝟙 b') := by
  cases hs
  obtain rfl := eq_of_arr hf
  exact h

/-- Strict 2-functors preserve sections up to isomorphism. -/
theorem nonempty_section_map {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C}
    (Φ : LinearTwoFun B C F) {a b : B} {f : a ⟶ b} {s : b ⟶ a} (h : Nonempty (s ≫ f ≅ 𝟙 b)) :
    Nonempty ((Φ.map b a).obj s ≫ (Φ.map a b).obj f ≅ 𝟙 (F b)) := by
  obtain ⟨e⟩ := h
  exact ⟨eqToIso (Φ.map_comp s f).symm ≪≫ (Φ.map b b).mapIso e ≪≫ eqToIso (Φ.map_id b)⟩

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  {B : Algebroid D G} (hB : B.IsCoherent)

/-- The evaluation of the free left module on the unit has a section up to isomorphism. -/
theorem exists_free_section_unit (l : G) : ∃ u : D.unit 0 ⟶ B.value (l, D.unit 0) l,
    Nonempty ((B.freeHom l u).comp (evaluation hB (l, D.unit 0) l) ≅
      ModuleHom.id (l, D.unit 0)) := by
  obtain ⟨η, ρ, hρ, hρ', -⟩ := hB.exists_unit l
  have hη : arr η = arr (castArr η rfl (D.tensor_unit (B.obj l l)).symm) := (arr_castArr _ _ _).symm
  have hact (g h : G) : arr (B.action (l, D.unit 0) g h) = B.mul g h l :=
    (B.arr_action _ g h).trans ((rightArr_unit D _).trans (arr_castArr _ _ _))
  have hs (g : G) : leftArr D (B.obj g l) (arr η) = arr ((B.freeHom l
      (castArr η rfl (D.tensor_unit (B.obj l l)).symm)).app g) := congrArg (leftArr D _) hη
  have (g : G) := (hρ g).2.2
  let e (g : G) : ((B.freeHom l (castArr η rfl (D.tensor_unit (B.obj l l)).symm)).comp
      (evaluation hB (l, D.unit 0) l)).app g ≅ (ModuleHom.id (l, D.unit 0)).app g :=
    castIso (asIso (ρ g).hom) ((hρ g).1.trans ((congrArg₂ hcomp (hs g) (hact g l).symm).trans
      (arr_comp_eq _ _).symm)) ((hρ g).2.1.trans (congrArg idArr (D.tensor_unit _).symm))
  have he (g : G) : Cells.cell (e g).hom = Cells.cell (ρ g).hom :=
    cell_of_cell (cell_castIso_hom _ _ _)
  refine ⟨_, ⟨isoMk e fun g h => ?_⟩⟩
  rw [he, he, cell_id_nat, mul_one]
  refine Eq.trans ?_ (congrArg (· * _) ((B.freeHom l _).cell_compNat
    (evaluation hB (l, D.unit 0) l) g h)).symm
  have e' := congrArg (Cells.right (B.mul g l l).hom (Cells.cross D (B.mul g h l).hom η) * ·)
    (hρ' g h)
  rw [← mul_assoc, ← mul_assoc, ← map_mul, Cells.cross_mul_crossInv, map_one, one_mul] at e'
  refine Eq.trans (DFunLike.congr_fun (left_of_arr (hact g h)) _) (e'.symm.trans
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_))
  · refine (congrArg _ ?_).trans (DFunLike.congr_fun (right_of_arr (hact g l)).symm _)
    exact (cross_of_arr_left (arr_castArr _ _ _).symm η).trans ((cross_of_arr _ hη).trans
      (B.cell_freeNat l _ g h).symm)
  · refine (congrArg _ ?_).trans (DFunLike.congr_fun (left_of_arr ?_) _)
    · exact ((cell_evaluation_nat hB (l, D.unit 0) l g h).trans (Cells.tensorRight_unit D _)).symm
    · exact congrArg (leftArr D (B.obj g h)) (hs h)
  · exact DFunLike.congr_fun (right_of_arr (hact g h)).symm _

/-- Evaluations commute with products on the right. -/
theorem arr_evaluation (l g : G) (s : D.hom 0 0) :
    arr (B := modules hB) (evaluation hB (l, s) g) =
      mapArr (actFun hB s) (arr (B := modules hB) (evaluation hB (l, D.unit 0) g)) := by
  have e : ((l, s) : modules hB) = actObj hB s (l, D.unit 0) :=
    congrArg (Prod.mk l) (D.unit_tensor s).symm
  refine (congrArg (fun X : modules hB => arr (B := modules hB) (evaluation hB X g)) e).trans
    ((arr_evalApp hB g rfl _).symm.trans ((arr_evalApp_act hB g rfl s _).trans
      (congrArg (mapArr (actFun hB s)) (arr_evalApp hB g rfl _))))

/-- Free left modules of 1-morphisms commute with products on the right. -/
theorem arr_freeHom_act (l : G) (r : D.hom 0 0) {a b a' b' : D.hom 0 0} {u : a ⟶ b} {v : a' ⟶ b'}
    (h : arr v = rightArr D r (arr u)) : arr (B := modules hB) (B.freeHom l v) =
      mapArr (actFun hB r) (arr (B := modules hB) (B.freeHom l u)) := by
  have e : a' = D.tensor a r := congrArg Quiver.Total.left h
  have e' : b' = D.tensor b r := congrArg Quiver.Total.right h
  refine arr_eq_of_heq (B := modules hB) (congrArg (Prod.mk l) e) (congrArg (Prod.mk l) e')
    (ModuleHom.heq_of_arr (congrArg (Prod.mk l) e) (congrArg (Prod.mk l) e') (fun g => ?_)
      fun g h' => ?_)
  · exact (congrArg (leftArr D _) h).trans ((leftArr_rightArr D _ _ _).trans
      (arr_actApp r (B.freeHom l u) g).symm)
  · exact (B.cell_freeNat l v g h').trans ((cross_of_arr _ h).trans
      ((Cells.tensorRight_cross D r _ u).symm.trans ((congrArg (tensorRight D r)
        (B.cell_freeNat l u g h').symm).trans (cell_actNat r (B.freeHom l u) g h').symm)))

/-- **Evaluations have free sections** up to isomorphism. -/
theorem exists_free_section (X : G × D.hom 0 0) : ∃ u : X.2 ⟶ B.value X X.1,
    Nonempty ((B.freeHom X.1 u).comp (evaluation hB X X.1) ≅ ModuleHom.id X) := by
  obtain ⟨u, e⟩ := exists_free_section_unit hB X.1
  refine ⟨castArr (((D.right X.2).map _ _).obj u) (D.unit_tensor _)
    (congrArg (D.tensor · X.2) (D.tensor_unit _)), ?_⟩
  exact nonempty_section_of_arr (B := modules hB)
    (arr_freeHom_act hB X.1 X.2 (arr_castArr _ _ _)).symm (arr_evaluation hB X.1 X.1 X.2).symm
      (nonempty_section_map (actFun hB X.2) e)

end Algebroid

end FurtherProofs.MultifusionClassification
