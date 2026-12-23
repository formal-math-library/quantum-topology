/-
Two chords joined into a closed one, each on the left once.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.DoublingLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Square

/-!
# A closed chord joined in turned order

A winding around the algebra multiplied through the antipode is the inverse antipode with two
ribbon morphisms, and the winding by right multiplication removes these.  The integral form of a
product lets the antipode move to the other factor, so both joinings close to the same form.

## Main results

* `RibbonData.antipode_mul_lam`: the antipode moves to the other factor under the integral form.
* `RibbonData.merge_close_turn`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X]

namespace RibbonData

variable (K : RibbonData X)

/-- The antipode moves to the other factor under the integral form. -/
theorem antipode_mul_lam : X ◁ 𝒮[X] ≫ μ[X] ≫ K.lam = 𝒮[X] ▷ X ≫ μ[X] ≫ K.lam := by
  have h : μ[X] ≫ K.lam = (β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] ≫ K.lam := by
    rw [← BraidedCategory.braiding_naturality_assoc, ← reassoc_of% (HopfObj.mul_antipode X),
      K.antipode_lam]
  have e : X ◁ (𝒮[X] ≫ 𝒮[X]) ≫ μ[X] ≫ K.lam = (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] ≫ K.lam := by
    rw [← cancel_epi (β_ X X).hom, ← h, MonoidalCategory.whiskerLeft_comp_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc]
    conv_rhs => rw [K.mul_lam]
    simp [rightAct]
  have h' := congrArg (X ◁ K.antiInv ≫ ·) e
  rwa [← MonoidalCategory.whiskerLeft_comp_assoc, K.antiInv_antipode_assoc,
    ← id_tensorHom X K.antiInv, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    K.antiInv_antipode, tensorHom_id] at h'

/-- The copairing acting on the algebra and multiplied through the antipode. -/
theorem w_antipode_right : coact K.w μ[X] ≫ X ◁ 𝒮[X] ≫ μ[X] =
    K.antiInv ≫ K.ribbon.hom ≫ K.ribbon.hom := by
  set T := coact K.w μ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]
  have hv : ∀ g : X ⟶ X, X ◁ (g ≫ K.ribbon.inv ≫ K.ribbon.inv) ≫ μ[X] =
      X ◁ g ≫ μ[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := fun g => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [K.mul_ribbonInv, reassoc_of% K.mul_ribbonInv]
  have h : Δ[X] ≫ (β_ X X).inv ≫ X ◁ T ≫ μ[X] =
      ε[X] ≫ η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
    rw [← wind_mul_right, reassoc_of% K.comul_braidingInv_wind, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, K.ribbon_antipode,
      ← Category.id_comp K.ribbon.hom, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      Category.id_comp, K.tensor_ribbon_mul, HopfObj.antipode_right_assoc, Iso.inv_comp_eq,
      reassoc_of% K.ribbon_counit]
  have h' := congrArg (𝒮[X] ≫ ·) h
  simp only [HopfObj.antipode_counit_assoc] at h'
  rw [reassoc_of% (HopfObj.antipode_comul X), BraidedCategory.braiding_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc] at h'
  have g : 𝒮[X] ≫ T ≫ K.ribbon.inv ≫ K.ribbon.inv = 𝟙 X := by
    refine (left_inv_eq_right_inv (M := Conv X X) (a := 𝒮[X]) ?_ ?_).symm
    · change Δ[X] ≫ 𝟙 X ▷ X ≫ X ◁ 𝒮[X] ≫ μ[X] = ε[X] ≫ η[X]
      simp
    · change Δ[X] ≫ 𝒮[X] ▷ X ≫ X ◁ (𝒮[X] ≫ T ≫ K.ribbon.inv ≫ K.ribbon.inv) ≫ μ[X] =
        ε[X] ≫ η[X]
      rw [← Category.assoc 𝒮[X] T, hv, reassoc_of% h']
      simp
  calc T = K.antiInv ≫ (𝒮[X] ≫ T ≫ K.ribbon.inv ≫ K.ribbon.inv) ≫ K.ribbon.hom ≫ K.ribbon.hom :=
      by simp
    _ = _ := by rw [g, Category.id_comp]

/-- A winding by right multiplication, multiplied through the inverse antipode. -/
theorem wind_rightAct_antiInv : wind K.w (rightAct X) ≫ X ◁ K.antiInv ≫ μ[X] =
    X ◁ K.antiInv ≫ μ[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  have hc : coact K.w (rightAct X) ≫ X ◁ K.antiInv ≫ μ[X] =
      K.antiInv ≫ K.ribbon.inv ≫ K.ribbon.inv := by
    have hr : rightAct X ≫ K.antiInv = X ◁ K.antiInv ≫ μ[X] := by
      rw [rightAct, Category.assoc, Category.assoc, K.toIntegrals.mul_antiInv,
        BraidedCategory.braiding_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
        ← tensorHom_id, tensorHom_comp_tensorHom_assoc, K.antipode_antiInv, Category.id_comp,
        id_tensorHom]
    have hq : (λ_ X).inv ≫ (K.w ≫ μ[X]) ▷ X ≫ μ[X] = K.ribbon.inv ≫ K.ribbon.inv := by
      rw [K.w_mul]
      refine one_endo_mul _ ?_
      rw [comp_whiskerRight, Category.assoc, K.ribbonInv_mul, reassoc_of% K.ribbonInv_mul]
    rw [coact]
    calc _ = 𝟙 _ ⊗≫ K.w ▷ X ⊗≫ X ◁ (rightAct X ≫ K.antiInv) ≫ μ[X] := by monoidal
      _ = 𝟙 _ ⊗≫ (K.w ▷ X ≫ (X ⊗ X) ◁ K.antiInv) ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
          rw [hr]
          monoidal
      _ = K.antiInv ⊗≫ (K.w ≫ μ[X]) ▷ X ≫ μ[X] := by
          rw [← whisker_exchange, show X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] by simp]
          monoidal
      _ = _ := by
          rw [← hq]
          monoidal
  simp only [wind, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ X ◁ coact K.w (rightAct X) ⊗≫ (μ[X] ▷ X ≫ X ◁ K.antiInv) ⊗≫ μ[X] := by
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ coact K.w (rightAct X) ⊗≫ X ◁ (X ◁ K.antiInv) ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = X ◁ (coact K.w (rightAct X) ≫ X ◁ K.antiInv ≫ μ[X]) ≫ μ[X] := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = _ := by
        rw [hc, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, K.mul_ribbonInv, reassoc_of% K.mul_ribbonInv]

/-- Two chords joined into a closed one, each on the left once. -/
theorem merge_close_turn {i j : ℕ} {a b : Chord} (hab : IsPair a b) (hij : i + 2 ≤ j)
    (ha : Has a i) (hb : Has b (i + 1)) (hb' : Has b j) (ha' : Has a (j + 1)) :
    K.mergeMap i a b ≫ K.lam = K.exch a b ≫ K.mergeMap j b a ≫ K.lam := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, -⟩ := hab
  simp only [Has] at ha hb ha' hb' la lb
  obtain rfl : a₁ = i := by omega
  obtain rfl : a₂ = j + 1 := by omega
  obtain rfl : b₁ = a₁ + 1 := by omega
  obtain rfl : b₂ = j := by omega
  rw [K.exch_of_lt (by simp), prefixAct_both (by simp only; omega) (by simp)]
  simp only [mergeMap, if_true, show ¬ b₂ + 1 < b₂ by omega, show ¬ a₁ + 1 = b₂ by omega,
    show ¬ a₁ = b₂ + 1 by omega, show ¬ a₁ + 1 < a₁ by omega, if_false, rightAct,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [adjointAct, K.wind_compAct, Category.assoc, reassoc_of% (wind_mul_right K.w 𝒮[X]),
    K.w_antipode_right, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% K.mul_ribbon,
    reassoc_of% K.mul_ribbon, reassoc_of% K.wind_rightAct_antiInv, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc, BraidedCategory.braiding_naturality_right_assoc]
  -- both are now a product of two factors closed
  conv_rhs => rw [K.mul_lam]
  simp only [rightAct, Category.assoc]
  rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, K.antipode_mul_lam,
    ← comp_whiskerRight_assoc, K.antiInv_antipode, id_whiskerRight, Category.id_comp,
    K.antipode_mul_lam]

end RibbonData

end HandleCalculus.FreeBP
