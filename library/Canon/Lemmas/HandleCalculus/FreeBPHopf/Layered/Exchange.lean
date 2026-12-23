/-
The exchange of the heights of two chords of a BP Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Linearity
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Chord

/-!
# Exchanges of two chords

The ends of a chord among the positions up to a given one fix an action on its factor: the trivial
one, the regular one or the adjoint one.  A chord below another one rises past it by the crossing
of the action at the right end of the other, the inverse copairing being inserted by the action at
the left end.  In all six relative positions this is a crossing or an inverse crossing.

## Main definitions

* `HandleCalculus.FreeBP.prefixAct`: the action at a position.
* `RibbonData.pass`, `RibbonData.swap`: a lower chord rises past a higher one.
* `RibbonData.exch`, `RibbonData.flipMap`: the exchange, higher chord first, and the flip.
* `RibbonData.mergeMap`: the joining of two chords.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z W : C}

/-- The action on the factor of the chord `a` of an element at the positions up to `p`. -/
def prefixAct (X : C) [HopfObj X] (p : ℕ) (a : Chord) : X ⊗ X ⟶ X :=
  if p < a.1 then trivialAct X X else if p < a.2 then μ[X] else adjointAct X

/-- Before its left end a chord is acted on trivially. -/
theorem prefixAct_none {p : ℕ} {a : Chord} (h : p < a.1) :
    prefixAct X p a = trivialAct X X := by
  rw [prefixAct, if_pos h]

/-- Between its ends a chord is acted on by multiplication. -/
theorem prefixAct_left {p : ℕ} {a : Chord} (h : a.1 ≤ p) (h' : p < a.2) :
    prefixAct X p a = μ[X] := by
  rw [prefixAct, if_neg (by omega), if_pos h']

/-- After both ends a chord is acted on by the adjoint action. -/
theorem prefixAct_both {p : ℕ} {a : Chord} (h : a.1 ≤ p) (h' : a.2 ≤ p) :
    prefixAct X p a = adjointAct X := by
  rw [prefixAct, if_neg (by omega), if_neg (by omega)]

/-- The action at a position is a module. -/
theorem IsModule.prefix (p : ℕ) (a : Chord) : IsModule (prefixAct X p a) := by
  unfold prefixAct
  split_ifs
  exacts [IsModule.trivial, IsModule.mul, IsModule.adjoint]

/-- The action depends on the comparisons with the two ends only. -/
theorem prefixAct_congr {p p' : ℕ} {a a' : Chord} (h : p < a.1 ↔ p' < a'.1)
    (h' : p < a.2 ↔ p' < a'.2) : prefixAct X p a = prefixAct X p' a' := by
  simp only [prefixAct, h, h']

/-- An insertion by a trivial action does nothing. -/
theorem lift_trivial {u : 𝟙_ C ⟶ X ⊗ X} (hu : u ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X])
    (F : Y ⊗ W ⟶ X ⊗ Z) : lift u (trivialAct X Y) F = F := by
  have h : coact u (trivialAct X Y) = unitNext X Y := by
    simp only [coact, trivialAct, unitNext, ← hu]
    monoidal
  simp only [lift, h, unitNext]
  calc _ = 𝟙 _ ⊗≫ (η[X] ▷ (Y ⊗ W) ≫ X ◁ F) ⊗≫ μ[X] ▷ Z := by monoidal
    _ = F ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Z := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The inverse copairing has the counit on its right leg. -/
theorem wInv_counit_right : K.wInv ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X] := by
  rw [wInv, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, HopfObj.antipode_counit,
    K.w_counit_right]

/-- A free factor rises past a module with the actions at the two ends of the chord passed. -/
def pass (a₁ a₂ : X ⊗ Y ⟶ Y) : Y ⊗ X ⟶ X ⊗ Y :=
  lift K.wInv a₁ (K.cross a₂)

/-- The lower chord `a`, with the first factor, rises past the chord `b`. -/
def swap (a b : Chord) : X ⊗ X ⟶ X ⊗ X :=
  K.pass (prefixAct X b.1 a) (prefixAct X b.2 a)

/-- The higher chord `a`, with the first factor, descends below the chord `b`. -/
def exch (a b : Chord) : X ⊗ X ⟶ X ⊗ X :=
  (β_ X X).hom ≫ K.swap b a ≫ (β_ X X).inv

/-- The crossing, or the inverse crossing, of the two ends of one chord. -/
def flipMap (o : Bool) : X ⟶ X :=
  bif o then 𝒮[X] ≫ K.ribbon.inv else K.ribbon.hom ≫ K.antiInv

/-- The joining of the chords `a` at `i` and `b` at `i + 1`, `a` having the first factor. -/
def mergeMap (i : ℕ) (a b : Chord) : X ⊗ X ⟶ X :=
  if a.1 = i then
    if b.1 = i + 1 then
      if a.2 < b.2 then K.antiInv ▷ X ≫ μ[X] ≫ K.ribbon.hom
      else X ◁ 𝒮[X] ≫ (β_ X X).hom ≫ μ[X]
    else (β_ X X).hom ≫ μ[X] ≫ K.ribbon.hom
  else
    if b.1 = i + 1 then μ[X]
    else
      if a.1 < b.1 then X ◁ K.antiInv ≫ μ[X] ≫ K.ribbon.hom
      else rightAct X

/-- A chord whose left end comes second rises by a crossing. -/
theorem swap_of_gt {a b : Chord} (h : b.1 < a.1) : K.swap a b = K.cross (prefixAct X b.2 a) := by
  rw [swap, pass, prefixAct_none h, lift_trivial K.wInv_counit_right]

/-- A chord whose left end comes first rises by an inverse crossing. -/
theorem swap_of_lt {a b : Chord} (hab : IsPair a b) (h : a.1 < b.1) :
    K.swap a b = K.crossInv (prefixAct X a.2 b) := by
  obtain ⟨ha, hb, h₁, h₂, h₃, h₄⟩ := hab
  have cancel : ∀ (q : X ⊗ X ⟶ X) (F : X ⊗ X ⟶ X ⊗ X), IsModule q →
      lift K.wInv q (lift K.w q F) = F := fun q F hq => by
    rw [lift_lift hq, K.wInv_w, lift_one hq]
  rw [swap, pass]
  rcases Nat.lt_or_ge a.2 b.1 with g | g
  · rw [prefixAct_none g, K.crossInv_trivial, prefixAct_both h.le g.le,
      prefixAct_both (by omega) (by omega), ← K.lift_braiding, cancel _ _ IsModule.adjoint]
  rcases Nat.lt_or_ge a.2 b.2 with g' | g'
  · rw [prefixAct_left g g', prefixAct_left h.le (by omega),
      prefixAct_both (by omega) g'.le, ← K.lift_crossInv_mul, cancel _ _ IsModule.mul]
  · rw [prefixAct_both g g', prefixAct_left h.le (by omega), prefixAct_left (by omega) (by omega),
      ← K.lift_crossInv_adjoint, cancel _ _ IsModule.mul]

/-- Exchanging twice does nothing. -/
theorem swap_swap {a b : Chord} (hab : IsPair a b) : K.swap a b ≫ K.swap b a = 𝟙 (X ⊗ X) := by
  rcases Nat.lt_or_gt_of_ne hab.apart.1 with h | h
  · rw [K.swap_of_lt hab h, K.swap_of_gt h, K.crossInv_cross (IsModule.prefix _ _)]
  · rw [K.swap_of_gt h, K.swap_of_lt hab.symm h, K.cross_crossInv (IsModule.prefix _ _)]

/-- The exchange depends on the relative position only. -/
theorem swap_congr {a b a' b' : Chord} (h : SameConfig a b a' b') :
    K.swap a b = K.swap a' b' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [swap, swap, prefixAct_congr h₁ h₂, prefixAct_congr h₃ h₄]

/-- Exchanging twice does nothing, higher chord first. -/
theorem exch_exch {a b : Chord} (hab : IsPair a b) : K.exch a b ≫ K.exch b a = 𝟙 (X ⊗ X) := by
  simp [exch, reassoc_of% (K.swap_swap hab.symm)]

/-- The exchange, higher chord first, depends on the relative position only. -/
theorem exch_congr {a b a' b' : Chord} (hab : IsPair a b) (hab' : IsPair a' b')
    (h : SameConfig a b a' b') : K.exch a b = K.exch a' b' := by
  have h' : SameConfig b a b' a' := by
    obtain ⟨ha, hb, h₁, h₂, h₃, h₄⟩ := hab
    obtain ⟨ha', hb', h₁', h₂', h₃', h₄'⟩ := hab'
    unfold SameConfig at h ⊢
    omega
  rw [exch, exch, K.swap_congr h']

/-- The two flips are inverse. -/
theorem flipMap_not (o : Bool) : K.flipMap o ≫ K.flipMap (!o) = 𝟙 X := by
  cases o <;> simp [flipMap]

end RibbonData

end HandleCalculus.FreeBP
