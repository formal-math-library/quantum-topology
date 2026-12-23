/-
The identities of doubled and erased chords of a BP Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Exchange
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Doubling
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws

/-!
# Doubling and erasing past joins

The copies of a doubled chord are joined like the chord itself.  For two
joined chords whose joining turns the order of the factors, the four copies are read in the opposite
order: the half twist of four factors carries the exchange of the middle copies to its turn.

## Main results

* `RibbonData.mergeMap_comul`: doubling passes a joining.
* `RibbonData.mergeMap_counit`: erasing passes a joining.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The half twist of four factors turns a morphism of the middle two. -/
theorem middleMap_halfTwist (E : X ⊗ X ⟶ X ⊗ X) :
    middleMap E ≫ ((β_ X X).hom ⊗ₘ (β_ X X).hom) ≫ (β_ (X ⊗ X) (X ⊗ X)).hom =
      ((β_ X X).hom ⊗ₘ (β_ X X).hom) ≫ (β_ (X ⊗ X) (X ⊗ X)).hom ≫
        middleMap ((β_ X X).inv ≫ E ≫ (β_ X X).hom) := by
  let W : (X ⊗ X) ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
    𝟙 _ ⊗≫ (β_ X (X ⊗ X)).hom ▷ X ⊗≫ (X ⊗ X) ◁ (β_ X X).hom ⊗≫
      (β_ (X ⊗ X) X).hom ▷ X ⊗≫ 𝟙 _
  have hW : ∀ f : X ⊗ X ⟶ X ⊗ X, middleMap f ≫ W = W ≫ middleMap f := fun f => by
    have n₁ : X ◁ f ≫ (β_ X (X ⊗ X)).hom = (β_ X (X ⊗ X)).hom ≫ f ▷ X :=
      BraidedCategory.braiding_naturality_right X f
    have n₂ : f ▷ X ≫ (β_ (X ⊗ X) X).hom = (β_ (X ⊗ X) X).hom ≫ X ◁ f :=
      BraidedCategory.braiding_naturality_left f X
    calc _ = 𝟙 _ ⊗≫ (X ◁ f ≫ (β_ X (X ⊗ X)).hom) ▷ X ⊗≫ (X ⊗ X) ◁ (β_ X X).hom ⊗≫
          (β_ (X ⊗ X) X).hom ▷ X ⊗≫ 𝟙 _ := by
          simp only [W, middleMap, frontTwo]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ X (X ⊗ X)).hom ▷ X ⊗≫
          (f ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).hom) ⊗≫
          (β_ (X ⊗ X) X).hom ▷ X ⊗≫ 𝟙 _ := by
          rw [n₁]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ X (X ⊗ X)).hom ▷ X ⊗≫ (X ⊗ X) ◁ (β_ X X).hom ⊗≫
          (f ▷ X ≫ (β_ (X ⊗ X) X).hom) ▷ X ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [n₂]
          simp only [W, middleMap, frontTwo]
          monoidal
  have hT : ((β_ X X).hom ⊗ₘ (β_ X X).hom) ≫ (β_ (X ⊗ X) (X ⊗ X)).hom =
      W ≫ middleMap (β_ X X).hom := by
    have yb := BraidedCategory.braiding_naturality_right X (β_ X X).hom
    rw [BraidedCategory.braiding_tensor_right_hom] at yb
    calc _ = 𝟙 _ ⊗≫ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
          X ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ⊗≫
          ((β_ X X).hom ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).hom) ⊗≫
          X ◁ (β_ X X).hom ▷ X ⊗≫ 𝟙 _ := by
          simp only [BraidedCategory.braiding_tensor_left_hom,
            BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
          X ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ (β_ X X).hom) ⊗≫
          (β_ X X).hom ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
          X ◁ (X ◁ (β_ X X).hom ≫ ((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
            X ◁ (β_ X X).hom ≫ (α_ X X X).inv)) ⊗≫
          (β_ X X).hom ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [yb]
          simp only [W, middleMap, frontTwo, BraidedCategory.braiding_tensor_left_hom,
            BraidedCategory.braiding_tensor_right_hom]
          monoidal
  have hm : ∀ f g : X ⊗ X ⟶ X ⊗ X, middleMap f ≫ middleMap g = middleMap (f ≫ g) := fun f g => by
    simp only [middleMap, frontTwo]
    monoidal
  rw [hT, reassoc_of% (hW E), hm, ← Category.assoc _ _ (middleMap ((β_ X X).inv ≫ _)), hT,
    Category.assoc, hm, Iso.hom_inv_id_assoc]

section

variable [MonObj X]

/-- Joining two pairs in turned order, turned back. -/
theorem middleMap_turnedMul (E : X ⊗ X ⟶ X ⊗ X) :
    ((β_ X X).inv ⊗ₘ (β_ X X).inv) ≫ middleMap E ≫
        (((β_ X X).hom ≫ μ[X]) ⊗ₘ ((β_ X X).hom ≫ μ[X])) ≫ (β_ X X).hom =
      (β_ (X ⊗ X) (X ⊗ X)).hom ≫ middleMap ((β_ X X).inv ≫ E ≫ (β_ X X).hom) ≫
        (μ[X] ⊗ₘ μ[X]) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, BraidedCategory.braiding_naturality,
    ← Category.assoc (_ ⊗ₘ _) (β_ (X ⊗ X) (X ⊗ X)).hom, ← Category.assoc (middleMap E),
    middleMap_halfTwist]
  simp

/-- An inverse crossing past the algebra between two pairs multiplies by its element. -/
theorem middleMap_wind (u : 𝟙_ C ⟶ X ⊗ X) :
    middleMap (monodromy u ≫ (β_ X X).hom) ≫ (μ[X] ⊗ₘ μ[X]) =
      ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ≫ μ[X ⊗ X]) ▷ (X ⊗ X) ≫ μ[X ⊗ X] := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ X ◁ (insertCopairing u ≫ ((μ[X] ⊗ₘ μ[X]) ≫ (β_ X X).hom)) ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        simp only [middleMap, frontTwo, monodromy, tensorHom_def μ[X] μ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
        X ◁ ((X ⊗ X) ◁ (β_ X X).hom ≫ (β_ X X).hom ▷ (X ⊗ X)) ▷ X ⊗≫
        (X ⊗ X) ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        (X ◁ (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) ▷ X) ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        rw [BraidedCategory.braiding_naturality, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom, tensorHom_def μ[X] μ[X]]
        simp only [insertCopairing]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
        X ◁ ((X ⊗ X) ◁ (β_ X X).hom ≫ (β_ X X).hom ▷ (X ⊗ X)) ▷ X ⊗≫
        (X ⊗ X) ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] ▷ (X ⊗ X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ (μ[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
        X ◁ ((X ⊗ X) ◁ (β_ X X).hom ≫ (β_ X X).hom ▷ (X ⊗ X)) ▷ X ⊗≫
        (X ⊗ X) ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        ((X ◁ μ[X] ≫ μ[X]) ▷ (X ⊗ X ⊗ X)) ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) := by
        rw [whisker_exchange μ[X] (μ[X] ▷ X)]
        monoidal
    _ = _ := by
        rw [whisker_exchange (β_ X X).hom (β_ X X).hom, m]
        symm
        calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).hom ▷ X ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X ⊗ (X ⊗ X)) ⊗≫
              X ◁ (μ[X] ▷ (X ⊗ X) ≫ X ◁ (𝟙 (X ⊗ X))) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              (μ[X] ⊗ₘ μ[X]) := by
              simp only [MonObj.tensorObj.mul_def, tensorμ, tensorHom_def μ[X] μ[X]]
              monoidal
          _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).hom ▷ X ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X ⊗ (X ⊗ X)) ⊗≫
              X ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ μ[X]) ▷ X ⊗≫
              (μ[X] ⊗ₘ μ[X]) := by
              have n := BraidedCategory.braiding_naturality_left μ[X] X
              rw [BraidedCategory.braiding_tensor_left_hom] at n
              calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
                    X ◁ (β_ X X).hom ▷ X ▷ (X ⊗ X) ⊗≫ μ[X] ▷ (X ⊗ X ⊗ (X ⊗ X)) ⊗≫
                    X ◁ (μ[X] ▷ X ≫ (β_ X X).hom) ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by monoidal
                _ = _ := by
                    rw [n]
                    monoidal
          _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
              X ◁ (β_ X X).hom ▷ X ▷ (X ⊗ X) ⊗≫
              (X ⊗ X) ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ▷ X ⊗≫
              (μ[X] ▷ ((X ⊗ X ⊗ X) ⊗ X) ≫ X ◁ ((X ◁ μ[X]) ▷ X)) ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
              calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
                    X ◁ (β_ X X).hom ▷ X ▷ (X ⊗ X) ⊗≫
                    (μ[X] ▷ ((X ⊗ X ⊗ X) ⊗ X) ≫
                      X ◁ (X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ▷ X) ⊗≫
                    X ◁ (X ◁ μ[X]) ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by monoidal
                _ = _ := by
                    rw [← whisker_exchange μ[X] ((X ◁ (β_ X X).hom ⊗≫ (β_ X X).hom ▷ X) ▷ X),
                      tensorHom_def μ[X] μ[X]]
                    monoidal
          _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (u ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫
              X ◁ ((β_ X X).hom ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).hom) ▷ X ⊗≫
              (X ⊗ X) ◁ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
              μ[X] ▷ (X ⊗ X ⊗ X ⊗ X) ⊗≫
              ((X ⊗ X) ◁ (μ[X] ▷ X) ≫ μ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by monoidal
          _ = _ := by
              rw [whisker_exchange]
              monoidal

end

variable [HopfObj X]

/-- Opposite comultiplicativity. -/
theorem mul_comul_braidingInv :
    μ[X] ≫ Δ[X] ≫ (β_ X X).inv =
      ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ (Δ[X] ≫ (β_ X X).inv)) ≫ middleMap (β_ X X).inv ≫
        (μ[X] ⊗ₘ μ[X]) := by
  rw [reassoc_of% (BimonObj.mul_comul (M := X)), BraidedCategory.braiding_inv_naturality,
    ← tensorHom_comp_tensorHom, BraidedCategory.braiding_tensor_left_inv,
    BraidedCategory.braiding_tensor_right_inv]
  simp only [Category.assoc]
  congr 1
  calc _ = 𝟙 _ ⊗≫ X ◁ ((β_ X X).hom ≫ (β_ X X).inv) ▷ X ⊗≫
        ((β_ X X).inv ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).inv) ⊗≫
        X ◁ (β_ X X).inv ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        simp only [tensorμ]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, tensorHom_def (β_ X X).inv]
        simp only [middleMap, frontTwo]
        monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The exchange of a chord with one starting later. -/
theorem exch_of_lt {a b : Chord} (h : a.1 < b.1) :
    K.exch a b = wind K.w (prefixAct X a.2 b) ≫ (β_ X X).inv := by
  simp [exch, K.swap_of_gt h, cross]

/-- The exchange of a chord with one starting earlier. -/
theorem exch_of_gt {a b : Chord} (hab : IsPair a b) (h : b.1 < a.1) :
    K.exch a b = (β_ X X).hom ≫ wind K.wInv (prefixAct X b.2 a) := by
  simp [exch, K.swap_of_lt hab.symm h, crossInv]

/-- The copies joined at their left ends. -/
theorem comul_mergeMap_left (p q : ℕ) :
    (Δ[X] ≫ (β_ X X).inv) ≫ K.mergeMap p (p, q + 2) (p + 1, q + 1) = ε[X] ≫ η[X] := by
  rw [mergeMap, if_pos rfl, if_pos rfl, if_neg (by simp), Category.assoc,
    ← BraidedCategory.braiding_inv_naturality_left_assoc, Iso.inv_hom_id_assoc,
    HopfObj.antipode_left]

/-- The copies joined at their right ends. -/
theorem comul_mergeMap_right {p q : ℕ} (h : p < q) :
    (Δ[X] ≫ (β_ X X).inv) ≫ K.exch (p, q + 2) (p + 1, q + 1) ≫
      K.mergeMap (q + 1) (p + 1, q + 1) (p, q + 2) = ε[X] ≫ η[X] := by
  rw [K.exch_of_lt (by simp), prefixAct_both (by simp; omega) (by simp), mergeMap,
    if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp), ← Category.assoc,
    K.comul_braidingInv_twist, Category.assoc, rightAct, Iso.inv_hom_id_assoc,
    HopfObj.antipode_right]

/-- Erasing passes a joining, whatever the shape. -/
theorem mergeMap_counit (i : ℕ) (a b : Chord) :
    K.mergeMap i a b ≫ ε[X] = ε[X] ▷ X ≫ (λ_ X).hom ≫ ε[X] := by
  have hμ : μ[X] ≫ ε[X] = ε[X] ▷ X ≫ (λ_ X).hom ≫ ε[X] := by
    rw [Bimon.mul_counit, tensorHom_def]
    simp
  have hb : (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] := by
    rw [Bimon.mul_counit, ← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
    simp [unitors_equal]
  have hl : K.antiInv ▷ X ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] := by
    rw [Bimon.mul_counit, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      K.antiInv_counit]
  have hr : ∀ f : X ⟶ X, f ≫ ε[X] = ε[X] → X ◁ f ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] := fun f hf => by
    rw [Bimon.mul_counit, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hf]
  unfold mergeMap rightAct
  split_ifs <;> first
    | exact hμ
    | (simp only [Category.assoc, K.ribbon_counit, hb, hl, hr _ K.antiInv_counit,
        hr _ (HopfObj.antipode_counit X)]
       exact hμ)

/-- The doubled joining of two chords in turned order, the one at `i` starting later. -/
theorem mergeMap_comul_turned {i : ℕ} {a b : Chord} (hab : IsPair a b) (g : a.1 = i)
    (g' : b.2 = i + 1) :
    K.mergeMap i a b ≫ Δ[X] ≫ (β_ X X).inv =
      ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ (Δ[X] ≫ (β_ X X).inv)) ≫ middleMap (K.exch a b) ≫
        (K.mergeMap i a b ⊗ₘ K.mergeMap i a b) := by
  obtain ⟨hla, hlb, h₁, h₂, h₃, h₄⟩ := id hab
  have hm : K.mergeMap i a b = (β_ X X).hom ≫ μ[X] ≫ K.ribbon.hom := by
    rw [mergeMap, if_pos g, if_neg (by omega)]
  have he : (β_ X X).inv ≫ K.exch a b ≫ (β_ X X).hom = monodromy K.wInv ≫ (β_ X X).hom := by
    rw [K.exch_of_gt hab (by omega), prefixAct_left (by omega) (by omega), wind_mul_eq]
    simp
  have e : K.ribbon.hom ≫ Δ[X] = Δ[X] ≫ rightMul (K.wInv ≫ (β_ X X).hom) ≫
      (K.ribbon.hom ⊗ₘ K.ribbon.hom) := by
    have h := comul_mul_pairElem _ _ K.mul_ribbon K.mul_ribbonInv (X := X)
    rw [← K.wInv_braiding, tensorHom_def] at h
    have h' : Δ[X] ≫ rightMul (K.wInv ≫ (β_ X X).hom) =
        K.ribbon.hom ≫ Δ[X] ≫ (K.ribbon.inv ⊗ₘ K.ribbon.inv) := by
      rw [← h, rightMul]
      simp
    rw [reassoc_of% h', tensorHom_comp_tensorHom, Iso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.comp_id]
  have hc : μ[X] ≫ Δ[X] ≫ rightMul (K.wInv ≫ (β_ X X).hom) =
      (Δ[X] ⊗ₘ Δ[X]) ≫ middleMap (monodromy K.wInv ≫ (β_ X X).hom) ≫ (μ[X] ⊗ₘ μ[X]) := by
    rw [middleMap_wind]
    calc _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ⊗≫ (μ[X ⊗ X] ▷ 𝟙_ C ≫
          (X ⊗ X) ◁ (K.wInv ≫ (β_ X X).hom)) ⊗≫ μ[X ⊗ X] := by
          rw [reassoc_of% (BimonObj.mul_comul (M := X))]
          simp only [rightMul, MonObj.tensorObj.mul_def]
          monoidal
      _ = 𝟙 _ ⊗≫ ((Δ[X] ⊗ₘ Δ[X]) ≫ ((X ⊗ X) ◁ ((ρ_ (X ⊗ X)).inv ≫
          (X ⊗ X) ◁ (K.wInv ≫ (β_ X X).hom) ≫ μ[X ⊗ X]) ≫ μ[X ⊗ X])) := by
          rw [← whisker_exchange]
          calc _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ⊗≫
                ((X ⊗ X) ⊗ (X ⊗ X)) ◁ (K.wInv ≫ (β_ X X).hom) ⊗≫
                (μ[X ⊗ X] ▷ (X ⊗ X) ≫ μ[X ⊗ X]) := by monoidal
            _ = _ := by
                rw [MonObj.mul_assoc]
                monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ (X ⊗ X) ◁ ((ρ_ X).inv ≫
          (Δ[X] ⊗ₘ (K.wInv ≫ (β_ X X).hom)) ≫ μ[X ⊗ X]) ≫ μ[X ⊗ X] := by
          rw [tensorHom_def Δ[X] Δ[X], tensorHom_def Δ[X] (K.wInv ≫ _)]
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ ((X ⊗ X) ◁ ((λ_ X).inv ≫
          (K.wInv ≫ (β_ X X).hom) ▷ X ≫ (X ⊗ X) ◁ Δ[X])) ⊗≫
          ((X ⊗ X) ◁ μ[X ⊗ X] ≫ μ[X ⊗ X]) := by
          rw [K.wInv_braiding_commute, tensorHom_def _ Δ[X]]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ⊗ₘ Δ[X]) ⊗≫
          ((X ⊗ X) ◁ (K.wInv ≫ (β_ X X).hom)) ▷ (X ⊗ X) ⊗≫
          (μ[X ⊗ X] ▷ (X ⊗ X) ≫ μ[X ⊗ X]) := by
          rw [show (X ⊗ X) ◁ μ[X ⊗ X] ≫ μ[X ⊗ X] =
            (α_ _ _ _).inv ≫ μ[X ⊗ X] ▷ (X ⊗ X) ≫ μ[X ⊗ X] by
              rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc],
            ← whisker_exchange _ Δ[X], tensorHom_def' Δ[X] Δ[X]]
          calc _ = 𝟙 _ ⊗≫ (Δ[X] ▷ X ≫ (X ⊗ X) ◁ Δ[X]) ⊗≫
                ((X ⊗ X) ◁ (K.wInv ≫ (β_ X X).hom)) ▷ (X ⊗ X) ⊗≫
                (μ[X ⊗ X] ▷ (X ⊗ X) ≫ μ[X ⊗ X]) := by monoidal
            _ = _ := by
                rw [← whisker_exchange]
      _ = _ := by monoidal
  rw [hm, ← cancel_mono (β_ X X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e, reassoc_of% hc, ← BraidedCategory.braiding_naturality_assoc, ← he,
    ← tensorHom_comp_tensorHom, ← Category.assoc (β_ X X).hom μ[X],
    ← tensorHom_comp_tensorHom ((β_ X X).hom ≫ μ[X]) _ K.ribbon.hom]
  simp only [Category.assoc, BraidedCategory.braiding_naturality]
  rw [reassoc_of% (middleMap_turnedMul (K.exch a b))]

/-- A crossing past the adjoint module between two pairs winds the first pair. -/
theorem middleMap_cross_adjoint :
    middleMap (K.cross (adjointAct X)) ≫ (μ[X] ⊗ₘ μ[X]) =
      wind K.w (adjointAct X) ▷ (X ⊗ X) ≫ middleMap (β_ X X).hom ≫ (μ[X] ⊗ₘ μ[X]) := by
  rw [← K.lift_braiding]
  simp only [lift, wind, middleMap, frontTwo, tensorHom_def μ[X] μ[X]]
  generalize coact K.w (adjointAct X) = c
  symm
  calc _ = 𝟙 _ ⊗≫ X ◁ c ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ ((X ⊗ X) ⊗ X) ≫ X ◁ ((β_ X X).hom ▷ X)) ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ c ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (β_ X X).hom ▷ X ⊗≫
        (μ[X] ▷ X ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

/-- The doubled joining of two nested chords in turned order. -/
theorem nested_comul :
    (X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X]) ≫ Δ[X] ≫ (β_ X X).inv =
      ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ (Δ[X] ≫ (β_ X X).inv)) ≫
        middleMap (wind K.w (adjointAct X) ≫ (β_ X X).inv) ≫
        ((X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X]) ⊗ₘ (X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X])) := by
  set E : X ⊗ X ⟶ X ⊗ X := wind K.w (adjointAct X) ≫ (β_ X X).inv
  have hS : middleMap E ≫ (X ◁ 𝒮[X] ⊗ₘ X ◁ 𝒮[X]) =
      (X ⊗ X) ◁ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ middleMap E := by
    have n : E ≫ 𝒮[X] ▷ X = X ◁ 𝒮[X] ≫ E := by
      rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_right,
        reassoc_of% (wind_natural K.comul_linear.antipode K.w)]
    simp only [middleMap, frontTwo, tensorHom_def (X ◁ 𝒮[X]) (X ◁ 𝒮[X]),
      tensorHom_def 𝒮[X] 𝒮[X]]
    calc _ = 𝟙 _ ⊗≫ X ◁ (E ≫ 𝒮[X] ▷ X) ▷ X ⊗≫ (X ⊗ X ⊗ X) ◁ 𝒮[X] ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (𝒮[X] ▷ X) ⊗≫
          X ◁ (E ▷ X ≫ (X ⊗ X) ◁ 𝒮[X]) ⊗≫ 𝟙 _ := by
          rw [n]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have hP : ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ Δ[X]) ≫ middleMap (K.cross (adjointAct X)) ≫
      (μ[X] ⊗ₘ μ[X]) = μ[X] ≫ Δ[X] := by
    have e : (Δ[X] ≫ (β_ X X).inv) ≫ wind K.w (adjointAct X) = Δ[X] := by
      rw [Category.assoc]
      exact K.comul_cross_adjoint
    rw [K.middleMap_cross_adjoint, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, e, BimonObj.mul_comul]
    simp only [middleMap, frontTwo, tensorμ]
    monoidal
  have e₂ : (Δ[X] ≫ (β_ X X).inv) ≫ (𝒮[X] ⊗ₘ 𝒮[X]) =
      𝒮[X] ≫ Δ[X] ≫ (β_ X X).inv ≫ (β_ X X).inv := by
    rw [reassoc_of% (HopfObj.antipode_comul X),
      BraidedCategory.braiding_inv_naturality_assoc, Iso.hom_inv_id_assoc,
      BraidedCategory.braiding_inv_naturality, Category.assoc]
  have hG : (β_ X X).hom ≫ μ[X] ≫ Δ[X] ≫ (β_ X X).inv =
      ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ (Δ[X] ≫ (β_ X X).inv ≫ (β_ X X).inv)) ≫ middleMap E ≫
        (((β_ X X).hom ≫ μ[X]) ⊗ₘ ((β_ X X).hom ≫ μ[X])) := by
    have he : (β_ X X).inv ≫ E ≫ (β_ X X).hom = K.cross (adjointAct X) := by
      simp [E, cross]
    rw [← cancel_mono (β_ X X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (Δ[X]) (β_ X X).inv (β_ X X).inv, ← tensorHom_comp_tensorHom,
      Category.assoc, middleMap_turnedMul, he, BraidedCategory.braiding_naturality_assoc, hP]
  rw [← tensorHom_comp_tensorHom (X ◁ 𝒮[X]) (X ◁ 𝒮[X]) ((β_ X X).hom ≫ μ[X]),
    reassoc_of% hS, Category.assoc, Category.assoc, hG,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, e₂]

/-- The doubled joining of two separate chords or two chords joined in turned order. -/
theorem mergeMap_comul {i : ℕ} {a b : Chord} (hab : IsPair a b) (hb : Has b (i + 1))
    (h : a.1 = i ∧ (b.2 = i + 1 ∨ b.2 < a.2) ∨ a.2 = i ∧ b.1 = i + 1) :
    K.mergeMap i a b ≫ Δ[X] ≫ (β_ X X).inv =
      ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ (Δ[X] ≫ (β_ X X).inv)) ≫ middleMap (K.exch a b) ≫
        (K.mergeMap i a b ⊗ₘ K.mergeMap i a b) := by
  obtain ⟨hla, hlb, h₁, h₂, h₃, h₄⟩ := id hab
  rcases h with ⟨g, g' | g'⟩ | ⟨g, g'⟩
  · exact K.mergeMap_comul_turned hab g g'
  · by_cases g'' : b.2 = i + 1
    · exact K.mergeMap_comul_turned hab g g''
    have gb : b.1 = i + 1 := hb.resolve_right g''
    have hm : K.mergeMap i a b = X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X] := by
      rw [mergeMap, if_pos g, if_pos gb, if_neg (by omega)]
    rw [hm, K.exch_of_lt (by omega), prefixAct_both (by omega) (by omega)]
    exact K.nested_comul
  · -- separate
    have hm : K.mergeMap i a b = μ[X] := by
      rw [mergeMap, if_neg (by omega), if_pos g']
    rw [hm, mul_comul_braidingInv, K.exch_of_lt (by omega), prefixAct_none (by omega)]
    congr 3
    have := K.cross_trivial (Y := X)
    rw [cross, ← cancel_epi (β_ X X).hom, Iso.hom_inv_id_assoc, Iso.hom_inv_id] at this
    rw [this, Category.id_comp]

end RibbonData

end HandleCalculus.FreeBP
