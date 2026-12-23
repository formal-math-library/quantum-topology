/-
Flips of one chord and the crossings of two chords with neighbouring ends.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Sinking

/-!
# Flips and squares

A flip commutes with the exchange of a chord that does not separate the ends flipped.  When it
does, the antipode in the flip turns a winding into an action of the inverse copairing on both
factors, and two crossings in a row let the copairing act, so the flip passes.  Two chords with two
pairs of neighbouring ends cross at both, as the two crossings past the algebra and the adjoint
module commute.

## Main results

* `RibbonData.flipMap_exch`, `RibbonData.flipMap_braid`, `RibbonData.exch_square`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z : C}

/-- Elements acting in a row multiply. -/
theorem elemAct_elemAct {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) (hb : IsModule b)
    (u v : 𝟙_ C ⟶ X ⊗ X) :
    elemAct u a b ≫ elemAct v a b = elemAct ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ u) ≫ μ[X ⊗ X]) a b := by
  simp only [elemAct]
  calc _ = 𝟙 _ ⊗≫ u ▷ (Y ⊗ Z) ⊗≫ (𝟙_ C ◁ pairAct a b ≫ v ▷ (Y ⊗ Z)) ⊗≫ pairAct a b := by
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (Y ⊗ Z) ⊗≫ v ▷ ((X ⊗ X) ⊗ (Y ⊗ Z)) ⊗≫
        ((X ⊗ X) ◁ pairAct a b ≫ pairAct a b) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (Y ⊗ Z) ⊗≫ v ▷ ((X ⊗ X) ⊗ (Y ⊗ Z)) ⊗≫
        (μ[X ⊗ X] ▷ (Y ⊗ Z) ≫ pairAct a b) := by
        rw [mul_pair_act ha hb]
        monoidal
    _ = _ := by
        rw [tensorHom_def' v u]
        monoidal

/-- The unit of `X ⊗ X` acts trivially. -/
theorem elemAct_one {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) (hb : IsModule b) :
    elemAct (η[X] ≫ Δ[X]) a b = 𝟙 _ := by
  rw [elemAct, BimonObj.one_comul, MonObj.tensorObj.one_def, comp_whiskerRight, Category.assoc,
    whisker_pairAct, ha.one_act, hb.one_act, pairAct, ← tensor_left_unitality]
  simp

/-- The antipode turns an action on two factors into a winding. -/
theorem elemAct_antipode (u : 𝟙_ C ⟶ X ⊗ X) :
    elemAct u μ[X] μ[X] ≫ 𝒮[X] ▷ X = 𝒮[X] ▷ X ≫ wind (u ≫ 𝒮[X] ▷ X) μ[X] := by
  have n : u ▷ X ≫ (β_ (X ⊗ X) X).hom = (β_ (𝟙_ C) X).hom ≫ X ◁ u :=
    BraidedCategory.braiding_naturality_left u X
  rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at n
  simp only [elemAct, pairAct, tensorμ]
  calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (X ⊗ X) ◁ μ[X] ⊗≫
        (μ[X] ≫ 𝒮[X]) ▷ X := by
        rw [tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
          (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫ (X ⊗ X) ◁ μ[X] ⊗≫
        ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) ▷ X := by
        rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc]
        calc _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              ((X ⊗ X) ◁ μ[X] ≫ (β_ X X).hom ▷ X) ⊗≫ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) ▷ X := by monoidal
          _ = _ := by
              rw [whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ ((X ⊗ X) ◁ μ[X] ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ▷ X) ⊗≫ μ[X] ▷ X := by
        rw [n]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ 𝒮[X] ▷ X ▷ (X ⊗ X) ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) ⊗≫
        μ[X] ▷ X := by
        rw [whisker_exchange, tensorHom_def 𝒮[X] 𝒮[X]]
        monoidal
    _ = _ := by
        simp only [wind, coact]
        symm
        calc _ = 𝟙 _ ⊗≫ (𝒮[X] ▷ 𝟙_ C ≫ X ◁ u) ▷ X ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) ⊗≫
              μ[X] ▷ X := by monoidal
          _ = _ := by
              rw [← whisker_exchange 𝒮[X] u]
              monoidal

/-- The antipode turns right multiplication into a winding. -/
theorem rightMul_antipode (u : 𝟙_ C ⟶ X ⊗ X) :
    rightMul u ≫ X ◁ 𝒮[X] = X ◁ 𝒮[X] ≫ wind (u ≫ X ◁ 𝒮[X]) μ[X] := by
  have n : X ◁ u ≫ (β_ X (X ⊗ X)).hom = (β_ X (𝟙_ C)).hom ≫ u ▷ X :=
    BraidedCategory.braiding_naturality_right X u
  rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at n
  simp only [rightMul, MonObj.tensorObj.mul_def, tensorμ]
  calc _ = 𝟙 _ ⊗≫ X ◁ (X ◁ u) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        X ◁ (μ[X] ≫ 𝒮[X]) := by
        rw [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (X ◁ u ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
          X ◁ (β_ X X).hom ≫ (α_ X X X).inv) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫
        X ◁ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) := by
        rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc]
        calc _ = 𝟙 _ ⊗≫ X ◁ (X ◁ u) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ (β_ X X).hom) ⊗≫ X ◁ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X]) := by
              monoidal
          _ = _ := by
              rw [← whisker_exchange]
              monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ (𝒮[X] ⊗ₘ 𝒮[X])) ⊗≫ X ◁ μ[X] := by
        rw [n]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ▷ X ⊗≫ (X ⊗ X) ◁ (𝒮[X] ▷ X ≫ X ◁ 𝒮[X]) ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        rw [← whisker_exchange, tensorHom_def 𝒮[X] 𝒮[X]]
        monoidal
    _ = _ := by
        rw [← whisker_exchange 𝒮[X] 𝒮[X], ← whisker_exchange μ[X] μ[X]]
        simp only [wind, coact]
        symm
        calc _ = 𝟙 _ ⊗≫ X ◁ (𝟙_ C ◁ 𝒮[X] ≫ u ▷ X) ⊗≫ X ◁ X ◁ (𝒮[X] ▷ X) ⊗≫
              X ◁ X ◁ μ[X] ⊗≫ μ[X] ▷ X := by monoidal
          _ = _ := by
              rw [whisker_exchange]
              monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The inverse ribbon morphism commutes with a winding on the free factor. -/
theorem ribbonInv_wind (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) :
    K.ribbon.inv ▷ Y ≫ wind u a = wind u a ≫ K.ribbon.inv ▷ Y := by
  simp only [wind, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    K.ribbonInv_mul, comp_whiskerRight]

/-- The inverse ribbon morphism commutes with a winding around the algebra. -/
theorem wind_ribbonInv (u : 𝟙_ C ⟶ X ⊗ X) :
    X ◁ K.ribbon.inv ≫ wind u μ[X] = wind u μ[X] ≫ X ◁ K.ribbon.inv :=
  (wind_natural K.mul_ribbonInv u).symm

/-- The copairing through the inverse antipode is its inverse, turned. -/
theorem w_antiInv : K.w ≫ K.antiInv ▷ X = K.wInv ≫ (β_ X X).hom := by
  conv_lhs => rw [← K.w_reversal]
  rw [Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_right,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, K.antipode_antiInv,
    tensorHom_id, K.wInv_eq, Category.assoc]

/-- A flip is linear for the adjoint action. -/
theorem flipMap_linear (o : Bool) : IsLinear (adjointAct X) (adjointAct X) (K.flipMap o) := by
  have hv := K.ribbon_linear.inverse K.ribbon.hom_inv_id K.ribbon.inv_hom_id
  cases o
  · exact K.ribbon_linear.comp K.antiInv_linear
  · exact K.antipode_linear.comp hv

/-- A flip commutes with the exchange of a chord not between its ends. -/
theorem flipMap_exch {o : Bool} {a b : Chord} (hab : IsPair a b) (h : a.2 = a.1 + 1) :
    K.exch a b ≫ X ◁ K.flipMap o = K.flipMap o ▷ X ≫ K.exch a b := by
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := hab
  have e : ∀ S : X ⊗ X ⟶ X ⊗ X, X ◁ K.flipMap o ≫ S = S ≫ K.flipMap o ▷ X →
      ((β_ X X).hom ≫ S ≫ (β_ X X).inv) ≫ X ◁ K.flipMap o =
        K.flipMap o ▷ X ≫ (β_ X X).hom ≫ S ≫ (β_ X X).inv := fun S hS => by
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_inv_naturality_left, ← reassoc_of% hS,
      BraidedCategory.braiding_naturality_left_assoc]
  refine e _ ?_
  rcases Nat.lt_or_gt_of_ne d₁ with g | g
  · rw [K.swap_of_gt g, prefixAct_none (by omega), K.cross_trivial,
      BraidedCategory.braiding_inv_naturality_right]
  · rw [K.swap_of_lt ⟨lb, la, d₁.symm, d₃.symm, d₂.symm, d₄.symm⟩ g]
    refine K.crossInv_natural ?_
    rcases Nat.lt_or_ge b.2 a.1 with g' | g'
    · rw [prefixAct_none g']
      exact trivialAct_linear _
    · rw [prefixAct_both g' (by omega)]
      exact K.flipMap_linear o

/-- Two crossings past the algebra and a flip undo the crossing past the adjoint module. -/
theorem cross_flip_wind : K.crossInv (adjointAct X) ≫ K.flipMap true ▷ X =
    K.cross μ[X] ≫ K.flipMap true ▷ X ≫ wind K.w μ[X] := by
  have hf : K.wInv ≫ (β_ X X).hom ≫ 𝒮[X] ▷ X = K.w := by
    rw [← Category.assoc, ← K.w_antiInv, Category.assoc, ← comp_whiskerRight, K.antiInv_antipode,
      id_whiskerRight, Category.comp_id]
  have h : K.flipMap true ▷ X ≫ wind K.w μ[X] =
      elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] ≫ K.flipMap true ▷ X := by
    simp only [flipMap, cond_true, comp_whiskerRight, Category.assoc]
    rw [K.ribbonInv_wind, reassoc_of% (elemAct_antipode (K.wInv ≫ (β_ X X).hom)), hf]
  have h' : K.cross (adjointAct X) ≫ K.cross μ[X] ≫
      elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X] = 𝟙 _ := by
    rw [reassoc_of% K.cross_adjoint_cross, elemAct_elemAct IsModule.mul IsModule.mul,
      K.wInv_braiding_mul_w, elemAct_one IsModule.mul IsModule.mul]
  rw [h]
  calc _ = K.crossInv (adjointAct X) ≫ (K.cross (adjointAct X) ≫ K.cross μ[X] ≫
        elemAct (K.wInv ≫ (β_ X X).hom) μ[X] μ[X]) ≫ K.flipMap true ▷ X := by
        rw [h', Category.id_comp]
    _ = _ := by simp [reassoc_of% (K.crossInv_cross (IsModule.adjoint (X := X)))]

/-- The other flip between two crossings. -/
theorem crossInv_cross_flip : K.crossInv μ[X] ≫ K.cross (adjointAct X) ≫
    X ◁ K.flipMap true ≫ K.crossInv μ[X] = X ◁ K.flipMap true ≫ (β_ X X).hom := by
  have h : X ◁ K.flipMap true ≫ wind K.wInv μ[X] = rightMul K.w ≫ X ◁ K.flipMap true := by
    simp only [flipMap, cond_true, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [K.wind_ribbonInv, reassoc_of% (rightMul_antipode K.w), wInv]
  rw [K.cross_adjoint, K.rightMul_cross]
  simp only [Category.assoc]
  rw [reassoc_of% (K.crossInv_cross IsModule.mul), crossInv, reassoc_of% h,
    reassoc_of% K.rightMul_inv_w]

/-- A chord flips past a chord between its ends. -/
theorem flipMap_braid {i : ℕ} {b : Chord} (hab : IsPair (i, i + 2) b) (hb : Has b (i + 1)) :
    K.exch (relabel i (i, i + 2)) (relabel i b) ≫ X ◁ K.flipMap true =
      K.exch (i, i + 2) b ≫ K.exch (relabel (i + 1) b) (relabel (i + 1) (i, i + 2)) ≫
        K.flipMap true ▷ X ≫ K.exch (i, i + 2) b := by
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := hab
  simp only [Has] at *
  rcases hb with rfl | rfl
  · have r₁ : relabel i (i, i + 2) = (i + 1, i + 2) := by
      simp [relabel, Equiv.swap_apply_of_ne_of_ne]
    have r₂ : relabel i (i + 1, b₂) = (i, b₂) := by
      simp [relabel, Equiv.swap_apply_of_ne_of_ne, show b₂ ≠ i + 1 by omega, Ne.symm d₂]
    have r₃ : relabel (i + 1) (i, i + 2) = (i, i + 1) := by
      simp [relabel, Equiv.swap_apply_def]
      omega
    have r₄ : relabel (i + 1) (i + 1, b₂) = (i + 2, b₂) := by
      simp [relabel, Equiv.swap_apply_of_ne_of_ne, show b₂ ≠ i + 1 by omega, Ne.symm d₄]
    rw [r₁, r₂, r₃, r₄]
    simp only [exch]
    rw [K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega) (show i < i + 1 by omega),
      K.swap_of_gt (show i < i + 1 by omega),
      K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega)
        (show i < i + 2 by omega),
      prefixAct_both (p := b₂) (by simp only; omega) (by simp only; omega),
      prefixAct_left (p := i + 2) (by simp) (by simp only; omega),
      prefixAct_none (p := i + 1) (by simp), K.crossInv_trivial]
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_inv_naturality_left, reassoc_of% K.cross_flip_wind]
    simp [cross]
  · have r₁ : relabel i (i, i + 2) = (i + 1, i + 2) := by
      simp [relabel, Equiv.swap_apply_of_ne_of_ne]
    have r₂ : relabel i (b₁, i + 1) = (b₁, i) := by
      simp [relabel, Equiv.swap_apply_of_ne_of_ne, show b₁ ≠ i + 1 by omega, Ne.symm d₁]
    have r₃ : relabel (i + 1) (i, i + 2) = (i, i + 1) := by
      simp [relabel, Equiv.swap_apply_def]
      omega
    have r₄ : relabel (i + 1) (b₁, i + 1) = (b₁, i + 2) := by
      simp [relabel, Equiv.swap_apply_of_ne_of_ne, show b₁ ≠ i + 1 by omega, Ne.symm d₃]
    rw [r₁, r₂, r₃, r₄]
    simp only [exch]
    rw [K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega) (show b₁ < i + 1 by omega),
      K.swap_of_lt ⟨lb, la, d₁.symm, d₃.symm, d₂.symm, d₄.symm⟩ (show b₁ < i by omega),
      K.swap_of_gt (show b₁ < i by omega),
      prefixAct_none (p := i) (by simp), K.crossInv_trivial,
      prefixAct_left (p := i + 1) (by simp) (by simp),
      prefixAct_both (p := i + 2) (by simp) (by simp)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc, Iso.inv_hom_id_assoc,
      reassoc_of% K.crossInv_cross_flip]
    simp

/-- Two chords crossing at both of their pairs of neighbouring ends. -/
theorem exch_square {a b : Chord} {i j : ℕ} (hab : IsPair a b) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    (ha : Has a i) (hb : Has b (i + 1)) (hb' : Has b j) (ha' : Has a (j + 1)) :
    K.exch (relabel i a) (relabel i b) = K.exch a b ≫ K.exch (relabel j b) (relabel j a) ≫
      K.exch (relabel i (relabel j a)) (relabel i (relabel j b)) := by
  have h₁ := K.cross_crossInv (IsModule.mul (X := X))
  have h₂ := K.cross_crossInv (IsModule.adjoint (X := X))
  have h₃ := K.crossInv_cross (IsModule.adjoint (X := X))
  have comm : K.crossInv μ[X] ≫ K.cross (adjointAct X) =
      K.cross (adjointAct X) ≫ K.crossInv μ[X] := by
    rw [K.cross_adjoint, Category.assoc, h₁, K.rightMul_cross,
      reassoc_of% (K.crossInv_cross IsModule.mul)]
    simp
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := hab
  simp only [Has] at *
  rcases hij with hij | hij
  · obtain rfl : a₁ = i := by omega
    obtain rfl : b₁ = a₁ + 1 := by omega
    obtain rfl : b₂ = j := by omega
    obtain rfl : a₂ = b₂ + 1 := by omega
    have r : relabel a₁ (a₁, b₂ + 1) = (a₁ + 1, b₂ + 1) ∧
        relabel a₁ (a₁ + 1, b₂) = (a₁, b₂) ∧ relabel b₂ (a₁ + 1, b₂) = (a₁ + 1, b₂ + 1) ∧
        relabel b₂ (a₁, b₂ + 1) = (a₁, b₂) ∧ relabel a₁ (a₁, b₂) = (a₁ + 1, b₂) ∧
        relabel a₁ (a₁ + 1, b₂ + 1) = (a₁, b₂ + 1) := by
      simp only [relabel, Equiv.swap_apply_def, Prod.mk.injEq]
      (repeat' constructor) <;> split_ifs <;> omega
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := r
    simp only [r₁, r₂, r₃, r₄, r₅, r₆, exch]
    rw [K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega)
        (show a₁ < a₁ + 1 by omega),
      K.swap_of_gt (show a₁ < a₁ + 1 by omega),
      K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega)
        (show a₁ < a₁ + 1 by omega),
      prefixAct_left (p := b₂) (by simp only; omega) (by simp),
      prefixAct_both (p := b₂ + 1) (by simp only; omega) (by simp)]
    simp [reassoc_of% comm.symm, reassoc_of% h₂]
  · obtain rfl : a₂ = i := by omega
    obtain rfl : b₂ = a₂ + 1 := by omega
    obtain rfl : b₁ = j := by omega
    obtain rfl : a₁ = b₁ + 1 := by omega
    have r : relabel a₂ (b₁ + 1, a₂) = (b₁ + 1, a₂ + 1) ∧
        relabel a₂ (b₁, a₂ + 1) = (b₁, a₂) ∧ relabel b₁ (b₁, a₂ + 1) = (b₁ + 1, a₂ + 1) ∧
        relabel b₁ (b₁ + 1, a₂) = (b₁, a₂) ∧ relabel a₂ (b₁, a₂) = (b₁, a₂ + 1) ∧
        relabel a₂ (b₁ + 1, a₂ + 1) = (b₁ + 1, a₂) := by
      simp only [relabel, Equiv.swap_apply_def, Prod.mk.injEq]
      (repeat' constructor) <;> split_ifs <;> omega
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := r
    simp only [r₁, r₂, r₃, r₄, r₅, r₆, exch]
    rw [K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega)
        (show b₁ < b₁ + 1 by omega),
      K.swap_of_lt (by constructor <;> simp [ChordApart] <;> omega)
        (show b₁ < b₁ + 1 by omega),
      K.swap_of_gt (show b₁ < b₁ + 1 by omega),
      prefixAct_left (p := a₂) (by simp only; omega) (by simp),
      prefixAct_both (p := a₂ + 1) (by simp only; omega) (by simp)]
    simp [reassoc_of% comm, reassoc_of% h₃]

end RibbonData

end HandleCalculus.FreeBP
