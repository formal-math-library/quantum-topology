import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CodiscreteDiagrams
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.OneWay

/-!
# Central multifusion categories are 1-morphisms of the Morita 4-category

The free linear Gray category on a central multifusion category is a diagram of the shape `0 ≤ 1` in
the Morita 4-category.

## Main results

* `FurtherNotions.MugerFibre.isMoritaDiagram_oneWay`: it is such a diagram.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat
open FurtherProofs FurtherProofs.Cells FurtherProofs.GrayWords
open FurtherProofs.MultifusionClassification (arr castArr arr_castArr arr_comp_eq eq_of_arr)
open ShortProofs.HigherFusion.WittVertices

namespace FurtherNotions.MugerFibre

section General

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- The unit is its own dual. -/
theorem isDualPair_unit (i : ι) : D.IsDualPair (D.unit i) (D.unit i) :=
  ArrowClasses.isDualPair_iff.2 ⟨eqToHom (D.unit_tensor _), eqToHom (D.unit_tensor _).symm, by
    simp only [ArrowClasses.IsDual, ArrowClasses.cls_eqToHom, map_one, mul_one, and_self]⟩

/-- Composites with the unit on the left are relative tensor products. -/
theorem isRelativeProduct_unit_left (y : D.hom i j) : IsRelativeProduct D (D.unit i) y where
  exists_retract h := by
    refine ⟨𝟙 _, castArr h (D.unit_tensor y) (D.unit_tensor y), ⟨Retract.ofIso (eqToIso ?_)⟩⟩
    rw [(D.right y).map_id, Bicategory.Strict.id_comp]
    exact eq_of_arr (by simp)
  bijective {R} A c d := by
    have h₁ : arr (R.obj d) = arr ((D.actLeft (D.unit i)).obj (R.obj d)) := by simp
    have h₂ : arr ((D.actRight y).obj c) = arr (((D.right y).map _ _).obj c) := by simp
    have h₃ : arr d = arr (((D.left (D.unit i)).map _ _).obj d) := by simp
    have hcell (φ : c ⟶ (D.actLeft (D.unit i)).obj (R.obj d)) (φ₀ : c ⟶ R.obj d)
        (hφ : cell φ₀ = cell φ) : cell (((D.right y).map _ _).map φ ≫
          eqToHom (D.act_middle (D.unit i) y (R.obj d)) ≫
            ((D.left (D.unit i)).map y y).map (A.counit.app d)) =
              cell ((A.homEquiv c d).symm φ₀) := by
      rw [A.homEquiv_counit, cell_comp, cell_comp, cell_comp, cell_eqToHom, one_mul, cell_actRight,
        hφ]
      exact congrArg (tensorRight D y (cell φ) * ·) (tensorLeft_unit D (cell (A.counit.app d)))
    refine ⟨fun φ φ' H => ?_, fun Y => ?_⟩
    · obtain ⟨φ₀, h₀⟩ := exists_cell_of_arr rfl h₁.symm φ
      obtain ⟨φ₀', h₀'⟩ := exists_cell_of_arr rfl h₁.symm φ'
      have := (A.homEquiv c d).symm.injective (cell_injective
        ((hcell φ φ₀ h₀).symm.trans ((congrArg cell H).trans (hcell φ' φ₀' h₀'))))
      exact cell_injective (by rw [← h₀, ← h₀', this])
    · obtain ⟨ψ, hψ⟩ := exists_cell_of_arr h₂.symm h₃.symm Y
      obtain ⟨φ, hφ⟩ := exists_cell_of_arr rfl h₁ (A.homEquiv c d ψ)
      exact ⟨φ, cell_injective ((hcell φ _ hφ.symm).trans (by rw [Equiv.symm_apply_apply, hψ]))⟩

end General

/-- An object generates when there is no other. -/
theorem generates_of_subsingleton {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}
    [Subsingleton B] (x : B) : B.Generates fun _ : PUnit.{1} => x := fun y => by
  obtain rfl := Subsingleton.elim x y
  exact ⟨1, fun _ => ⟨⟩, fun _ => 𝟙 x, fun _ => 𝟙 x, fun _ => (λ_ (𝟙 x)).inv,
    fun _ => (λ_ (𝟙 x)).hom, (Fin.sum_univ_one _).trans (λ_ (𝟙 x)).inv_hom_id⟩

variable {k : Type w} [Field k]
  {B₀ : Type u} [Category.{u} B₀] [Preadditive B₀] [Linear k B₀] [MonoidalCategory B₀]
  [RightRigidCategory B₀] [IsMultifusion k B₀] [BraidedCategory B₀]
  {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsMultifusion k C]
  {B₁ : Type u} [Category.{u} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [RightRigidCategory B₁] [IsMultifusion k B₁] [BraidedCategory B₁]
  {x : positiveTwoCat C k} (J₀ : B₀ ⥤ DrinfeldCenter (x ⟶ x)) [J₀.Monoidal]
  [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
  [(J₀ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
  (J₁ : B₁ ⥤ DrinfeldCenter (x ⟶ x)) [J₁.Braided]
  [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Additive]
  [(J₁ ⋙ DrinfeldCenter.forget (x ⟶ x)).Linear k]
  (hJ₀ : ∀ a b : B₀, Functor.LaxMonoidal.μ J₀ a b ≫ J₀.map (β_ b a).inv =
    (β_ (J₀.obj a) (J₀.obj b)).hom ≫ Functor.LaxMonoidal.μ J₀ b a)
  (hJ : ∀ a b, Centralize (J₁.obj a) (J₀.obj b))

/-- The free linear Gray category on a central multifusion category is a 1-morphism of the Morita
4-category. -/
theorem isMoritaDiagram_oneWay :
    IsMoritaDiagram (fun i j : Fin 2 => i ≤ j) (oneWay J₀ J₁ hJ₀ hJ) where
  nonempty_iff
    | 0, 0 => iff_of_true ⟨(⟨⟩ : PositiveDeloop B₀)⟩ (by decide)
    | 0, 1 => iff_of_true ⟨(⟨⟩ : PositiveDeloop C)⟩ (by decide)
    | 1, 0 => iff_of_false not_nonempty_emptyTwoCat (by decide)
    | 1, 1 => iff_of_true ⟨(⟨⟩ : PositiveDeloop B₁)⟩ (by decide)
  generates {i j} x :=
    have : Subsingleton ((oneWay J₀ J₁ hJ₀ hJ).hom i j) :=
      inferInstanceAs (Subsingleton (oneWayHom k B₀ C B₁ i j))
    generates_of_subsingleton x
  isFiniteSemisimple {i j} x y := match i, j with
    | 0, 0 => isFiniteSemisimple_positiveWord B₀ k
    | 0, 1 => isFiniteSemisimple_positiveWord C k
    | 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1 => isFiniteSemisimple_positiveWord B₁ k
  hasAdjoints {i j x y} f := match i, j with
    | 0, 0 => hasAdjoints_positiveTwoCat B₀ k f
    | 0, 1 => hasAdjoints_positiveTwoCat C k f
    | 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1 => hasAdjoints_positiveTwoCat B₁ k f
  hasDuals {i j} h x := match i, j with
    | 0, 0 => ⟨⟨_, isDualPair_unit _ 0⟩, _, isDualPair_unit _ 0⟩
    | 0, 1 => absurd h (by decide)
    | 1, 0 => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1 => ⟨⟨_, isDualPair_unit _ 1⟩, _, isDualPair_unit _ 1⟩
  isRelativeProduct {i j l} x y := match i, j, l with
    | 0, 0, _ => isRelativeProduct_unit_left _ y
    | 0, 1, 1 => isRelativeProduct_of_dual (isDualPair_unit _ 1)
      (fun f => hasAdjoints_positiveTwoCat B₁ k f)
      ⟨𝟙 _, 𝟙 _, (λ_ (𝟙 _)).inv, (λ_ (𝟙 _)).hom, (λ_ (𝟙 _)).inv_hom_id⟩ x
    | 0, 1, 0 => (not_nonempty_emptyTwoCat ⟨y⟩).elim
    | 1, 0, _ => (not_nonempty_emptyTwoCat ⟨x⟩).elim
    | 1, 1, _ => isRelativeProduct_unit_left _ y

end FurtherNotions.MugerFibre
