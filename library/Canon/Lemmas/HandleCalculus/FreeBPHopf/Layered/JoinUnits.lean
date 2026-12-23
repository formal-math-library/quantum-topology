/-
Joinings and exchanges of chords on units.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Generators
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.OfBP
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinNormal
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.NeutralLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Square

/-!
# Joined and exchanged units

An exchange of two units gives the unit pair, the copairing or its inverse; their products are
powers of the ribbon morphism applied to the unit.  A unit beside a factor turns a joining into a
map of that factor.

## Main results

* `RibbonData.merge_linear_of_ne`: the joining is linear at every gap but the one between its ends.
* `RibbonData.wInv_mul`, `w_turn_twice`: products of the legs of the copairing and of its inverse.
* `RibbonData.one_swap_*`: exchanged units.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y : C}

/-- The inverse braiding of the unit before a factor. -/
@[reassoc]
theorem unitNext_braidingInv : unitNext X X ≫ (β_ X X).inv = nextUnit X X := by
  simp only [unitNext, nextUnit, Category.assoc]
  rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
  simp

/-- The inverse braiding of the unit after a factor. -/
@[reassoc]
theorem nextUnit_braidingInv : nextUnit X X ≫ (β_ X X).inv = unitNext X X := by
  simp only [unitNext, nextUnit, Category.assoc]
  rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
  simp

/-- The braiding of the unit before a factor. -/
theorem unitNext_braiding : unitNext X X ≫ (β_ X X).hom = nextUnit X X := by
  rw [← cancel_mono (β_ X X).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    nextUnit_braidingInv]

/-- The unit multiplied from the left. -/
@[reassoc]
theorem unitNext_product : unitNext X X ≫ μ[X] = 𝟙 X := by
  rw [unitNext, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]

/-- The unit multiplied from the right. -/
@[reassoc]
theorem nextUnit_product : nextUnit X X ≫ μ[X] = 𝟙 X := by
  rw [nextUnit, Category.assoc, MonObj.mul_one, Iso.inv_hom_id]

/-- A map after the unit before a factor. -/
@[reassoc]
theorem nextUnit_whiskerRight (f : X ⟶ X) : nextUnit X X ≫ f ▷ X = f ≫ nextUnit X X := by
  simp only [nextUnit, Category.assoc]
  rw [whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- A map of the first of two units. -/
theorem one_unitNext_whiskerRight (f : X ⟶ X) :
    η[X] ≫ unitNext X X ≫ f ▷ X = η[X] ≫ f ≫ nextUnit X X := by
  simp only [unitNext, nextUnit]
  calc _ = 𝟙 _ ⊗≫ (η[X] ▷ 𝟙_ C ≫ X ◁ η[X]) ≫ f ▷ X := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (η[X] ≫ f) ▷ 𝟙_ C ⊗≫ X ◁ η[X] := by
        rw [Category.assoc, whisker_exchange]
        monoidal
    _ = _ := by monoidal

/-- A map fixing the unit before a factor. -/
theorem unitNext_whiskerRight {f : X ⟶ X} (hf : η[X] ≫ f = η[X]) :
    unitNext X X ≫ f ▷ X = unitNext X X := by
  simp only [unitNext, Category.assoc]
  rw [← comp_whiskerRight, hf]

/-- A map fixing the unit after a factor. -/
theorem nextUnit_whiskerLeft {f : X ⟶ X} (hf : η[X] ≫ f = η[X]) :
    nextUnit X X ≫ X ◁ f = nextUnit X X := by
  simp only [nextUnit, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, hf]

/-- Three units: a map of the first two before the unit. -/
theorem units_frontTwo (σ : X ⊗ X ⟶ X ⊗ X) :
    η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) ≫ frontTwo σ =
      η[X] ≫ unitNext X X ≫ σ ≫ X ◁ nextUnit X X := by
  have u : η[X] ≫ unitNext X X ≫ unitNext X (X ⊗ X) =
      η[X] ≫ unitNext X X ≫ X ◁ nextUnit X X := by
    rw [unitNext_natural, reassoc_of% (one_nextUnit (X := X))]
  have n : X ◁ nextUnit X X ≫ frontTwo σ = σ ≫ X ◁ nextUnit X X := by
    simp only [nextUnit, frontTwo]
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ η[X] ≫ σ ▷ X) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  rw [reassoc_of% u, n]

/-- The coaction on the algebra, at the unit. -/
theorem one_coact (u : 𝟙_ C ⟶ X ⊗ X) : η[X] ≫ coact u μ[X] = u := by
  simp only [coact]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η[X] ≫ u ▷ X) ⊗≫ X ◁ μ[X] := by monoidal
    _ = u ⊗≫ X ◁ (X ◁ η[X] ≫ μ[X]) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The joining of two chords, lower first, is linear at every gap but the one between the joined
ends. -/
theorem merge_linear_of_ne {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) {p : ℕ} (h : p ≠ i) :
    IsLinear (tensorAct (prefixAct X p b) (prefixAct X p a)) (prefixAct X p (joinChord i a b))
      ((β_ X X).inv ≫ K.mergeMap i a b) := by
  by_cases h' : p = i + 1
  swap
  · exact K.merge_linear hab ha hb h h'
  subst h'
  let g : ℕ → ℕ := fun x => if x ≤ i + 1 then x else x + 1
  have gm : ∀ x y, g x < g y ↔ x < y := fun x y => by simp only [g]; split_ifs <;> omega
  have gi : ∀ x, g x = i ↔ x = i := fun x => by simp only [g]; split_ifs <;> omega
  have gi' : ∀ x, g x = i + 1 ↔ x = i + 1 := fun x => by simp only [g]; split_ifs <;> omega
  have gp : ∀ x, i + 2 < g x ↔ i + 1 < x := fun x => by simp only [g]; split_ifs <;> omega
  have gle : ∀ x y, g x ≤ g y ↔ x ≤ y := fun x y => by simp only [← not_lt, gm]
  have gne : ∀ x y, g x ≠ g y ↔ x ≠ y := fun x y => by have := gm x y; have := gm y x; omega
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨la, lb, d₁, d₂, d₃, d₄⟩ := hab
  simp only [Has] at ha hb
  have hp : IsPair (reChord g (a₁, a₂)) (reChord g (b₁, b₂)) := by
    constructor <;> simp only [reChord, ChordApart, gm, gne] <;> omega
  have e := K.merge_linear (p := i + 2) hp (by simp only [reChord, Has, gi]; omega)
    (by simp only [reChord, Has, gi']; omega) (i := i) (by omega) (by omega)
  have em : K.mergeMap i (reChord g (a₁, a₂)) (reChord g (b₁, b₂)) =
      K.mergeMap i (a₁, a₂) (b₁, b₂) := by
    refine K.mergeMap_congr hp ⟨la, lb, d₁, d₂, d₃, d₄⟩ ?_ ?_ ?_ <;>
      simp only [reChord, SameConfig, gm, gi, gi', and_self, iff_self]
  have ec : ∀ u : Chord, prefixAct X (i + 2) (reChord g u) = prefixAct X (i + 1) u := fun u => by
    refine prefixAct_congr ?_ ?_ <;> simp only [reChord, gp]
  have ej : joinChord i (reChord g (a₁, a₂)) (reChord g (b₁, b₂)) =
      reChord g (joinChord i (a₁, a₂) (b₁, b₂)) := by
    simp only [joinChord, farEnd, reChord, gi, gi', min_def, max_def, Prod.mk.injEq]
    split_ifs <;> simp_all
  rwa [em, ej, ec, ec, ec] at e

/-- The product of the legs of the inverse copairing. -/
theorem wInv_mul : K.wInv ≫ μ[X] = η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
  rw [K.wInv_eq, K.w_eq]
  simp only [Category.assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, K.ribbon_antipode, Category.comp_id,
    show (𝒮[X] ≫ K.ribbon.hom ⊗ₘ K.ribbon.hom) =
      𝒮[X] ▷ X ≫ (K.ribbon.hom ⊗ₘ K.ribbon.hom) by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
    Category.assoc, K.tensor_ribbon_mul, HopfObj.antipode_left_assoc]
  have e : K.ribbon.inv ≫ ε[X] = ε[X] := by rw [Iso.inv_comp_eq, K.ribbon_counit]
  rw [reassoc_of% e, reassoc_of% BimonObj.one_counit]

/-- The product of the legs of the copairing, through the inverse copairing. -/
theorem w_mul_eq : K.w ≫ μ[X] = (K.wInv ≫ (β_ X X).hom) ≫ X ◁ 𝒮[X] ≫ μ[X] := by
  conv_lhs => rw [← K.w_reversal]
  rw [wInv]
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_left_assoc, tensorHom_def', Category.assoc]

/-- The legs of the reversed copairing, the first one turned twice, multiplied. -/
theorem w_turn_twice : K.w ≫ (β_ X X).inv ≫ K.antiInv ▷ X ≫ K.ribbon.hom ▷ X ≫
    K.antiInv ▷ X ≫ μ[X] ≫ K.ribbon.hom = η[X] := by
  have hb : K.w ≫ (β_ X X).inv = K.w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) := by
    conv_lhs => rw [← K.w_reversal]
    simp
  have hc : K.w ≫ K.antiInv ▷ X ≫ X ◁ 𝒮[X] ≫ μ[X] = K.w ≫ μ[X] := by
    rw [K.w_mul_eq, ← K.w_antiInv, Category.assoc]
  rw [← comp_whiskerRight_assoc K.ribbon.hom, K.ribbon_antiInv, comp_whiskerRight, Category.assoc,
    reassoc_of% K.ribbon_mul, reassoc_of% hb, tensorHom_def', Category.assoc,
    ← comp_whiskerRight_assoc 𝒮[X] K.antiInv, K.antipode_antiInv, id_whiskerRight,
    Category.id_comp, whisker_exchange_assoc, reassoc_of% hc, reassoc_of% K.w_mul]
  simp

/-- The legs of the copairing multiplied through the antipode on the left one. -/
theorem w_antipode_mul : K.w ≫ 𝒮[X] ▷ X ≫ μ[X] = η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
  rw [← Category.assoc, ← K.wInv_eq, K.wInv_mul]

/-- The legs of the copairing multiplied through the antipode on the right one. -/
theorem w_mul_antipode : K.w ≫ X ◁ 𝒮[X] ≫ μ[X] = η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
  rw [← K.wInv_mul, wInv, Category.assoc]

/-- The legs of the inverse copairing multiplied through the inverse antipode on the right one. -/
theorem wInv_antiInv_mul : K.wInv ≫ X ◁ K.antiInv ≫ μ[X] = η[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  rw [← K.w_mul, wInv, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    K.antipode_antiInv]
  simp

/-- The legs of the inverse copairing multiplied through the inverse antipode on the left one. -/
theorem wInv_antiInv_mul' :
    K.wInv ≫ K.antiInv ▷ X ≫ μ[X] = η[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  rw [← K.w_mul, K.wInv_eq, Category.assoc, ← comp_whiskerRight_assoc, K.antipode_antiInv]
  simp

/-- Exchanged units of two chords, the one starting later having both ends or no end inside the
other. -/
theorem one_swap_of_not_linked {e b : Chord} (h : IsPair e b)
    (h' : e.1 < b.1 ∧ (e.2 < b.1 ∨ b.2 < e.2) ∨ b.1 < e.1 ∧ (b.2 < e.1 ∨ e.2 < b.2)) :
    η[X] ≫ unitNext X X ≫ K.swap e b = η[X] ≫ unitNext X X := by
  obtain ⟨le, lb, -, -, -, -⟩ := id h
  have na : η[X] ≫ unitNext X X ≫ K.cross (adjointAct X) = η[X] ≫ unitNext X X := by
    rw [K.unitNext_cross_adjoint, one_nextUnit]
  rcases h' with ⟨g, g'⟩ | ⟨g, g'⟩
  · rw [K.swap_of_lt h g]
    rcases g' with g' | g'
    · rw [prefixAct_none g', K.crossInv_trivial, unitNext_braiding, one_nextUnit]
    · rw [prefixAct_both (by omega) g'.le]
      have := congrArg (· ≫ K.crossInv (adjointAct X)) na
      simpa [K.cross_crossInv IsModule.adjoint] using this.symm
  · rw [K.swap_of_gt g]
    rcases g' with g' | g'
    · rw [prefixAct_none g', K.cross_trivial, unitNext_braidingInv, one_nextUnit]
    · rw [prefixAct_both (by omega) g'.le, na]

/-- Exchanged units of linked chords, the lower one starting first. -/
theorem one_swap_of_linked_lt {e b : Chord} (h : IsPair e b) (h₁ : e.1 < b.1) (h₂ : b.1 < e.2)
    (h₃ : e.2 < b.2) : η[X] ≫ unitNext X X ≫ K.swap e b = K.wInv ≫ (β_ X X).hom := by
  rw [K.swap_of_lt h h₁, prefixAct_left h₂.le h₃, crossInv,
    reassoc_of% (unitNext_wind (X := X) (Y := X) K.wInv μ[X]), reassoc_of% (one_coact K.wInv)]

/-- Exchanged units of linked chords, the lower one starting last. -/
theorem one_swap_of_linked_gt {e b : Chord} (h₁ : b.1 < e.1) (h₂ : e.1 < b.2)
    (h₃ : b.2 < e.2) : η[X] ≫ unitNext X X ≫ K.swap e b = K.w := by
  rw [K.swap_of_gt h₁, prefixAct_left h₂.le h₃, ← reassoc_of% (one_nextUnit (X := X)),
    K.nextUnit_cross, one_coact]

end RibbonData

end HandleCalculus.FreeBP
