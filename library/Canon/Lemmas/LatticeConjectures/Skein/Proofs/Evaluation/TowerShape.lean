/-
Two coupons joined by three ribbons.
-/
import Canon.Bridge.Proofs.CGP.Exists.Loose
import Canon.RibbonDiagram.Figure

/-!
# Two coupons joined by three ribbons

The data of a tower: a lower coupon with three legs on its top base, an upper coupon with three
legs on its bottom base, and three ribbons between them, with any signed colours.

## Main definitions

* `LatticeConjectures.Skein.threeRow`: a row of three signed colours.
* `LatticeConjectures.Skein.towerShape`: the data of a tower.

## Main results

* `LatticeConjectures.Skein.towerShape_isLoose`: when such data are loose.
* `LatticeConjectures.Skein.arrow_towerColouring`: the colours of its coupons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u}

/-- The row of three signed colours, bracketed to the right. -/
abbrev threeRow (col : Fin 3 → C) (up : Fin 3 → Bool) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (col 0, up 0)).tensor
    ((FreeMonoidalCategory.of (col 1, up 1)).tensor (FreeMonoidalCategory.of (col 2, up 2)))

/-- The graph of a tower: the starts of the three ribbons lie on the top base of the lower coupon
and their ends on the bottom base of the upper one. -/
abbrev towerGraph (up : Fin 3 → Bool) : RibbonGraphB where
  ribbons := 3
  coupons := 2
  dir := up
  annular _ := false
  legs c top :=
    if (c = 0 ∧ top = true) ∨ (c = 1 ∧ top = false) then
      [((0 : Fin 3), !top), (1, !top), (2, !top)]
    else []
  legs_nodup := by decide
  legs_disjoint := by
    simp only [List.disjoint_left]
    decide
  annular_not_leg _ _ _ _ h := by simp at h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The three ribbons give each base the objects of their signed colours. -/
theorem map_legColour_tower (col : Fin 3 → C) (up : Fin 3 → Bool) (top : Bool) :
    [((0 : Fin 3), !top), (1, !top), (2, !top)].map ((towerGraph up).legColour col !top) =
      endObjs (threeRow col up) := by
  have h : ∀ i : Fin 3, (towerGraph up).legColour col (!top) (i, !top) =
      signedObj (col i, up i) := fun i => by
    rw [legColour, RibbonGraphB.upward]
    generalize hb : (towerGraph up).dir i = b
    obtain rfl : up i = b := hb
    cases top <;> cases up i <;> rfl
  simp only [endObjs, List.map_cons, List.map_nil, h]
  rfl

variable {col : Fin 3 → C} {up : Fin 3 → Bool}
  (e : 𝟙_ C ⟶ tensorList (endObjs (threeRow col up)))
  (g : tensorList (endObjs (threeRow col up)) ⟶ 𝟙_ C)

/-- The colouring of a tower by two morphisms. -/
abbrev towerColouring : (towerGraph up).Colouring C where
  ribbon := col
  coupon :=
    Fin.cons (α := fun c => (towerGraph up).baseColour col c false ⟶
        (towerGraph up).baseColour col c true)
      (e ≫ eqToHom (congrArg tensorList (map_legColour_tower col up true).symm))
      (Fin.cons (eqToHom (congrArg tensorList (map_legColour_tower col up false)) ≫ g) finZeroElim)

/-- The data of a tower with the given curves, framings and squares. -/
abbrev towerShape (γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ) (κ : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ) : Shape C :=
  Shape.mk (towerGraph up) (towerColouring e g) γ ν κ

/-- The arrows of the two coupons. -/
theorem arrow_towerColouring (c : Fin 2) :
    Arrow.mk ((towerColouring e g).coupon c) = ![Arrow.mk e, Arrow.mk g] c := by
  fin_cases c
  · exact Arrow.arrow_mk_comp_eqToHom _ _
  · exact Arrow.arrow_mk_eqToHom_comp _ _

variable {e g} {γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ} {κ : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The data of a tower are loose** when its curves and squares are embedded, meet only where
they are attached, and the three attachments follow each other on each base. -/
theorem towerShape_isLoose (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hν : ∀ i, ContDiff ℝ ∞ (ν i))
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (hind : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ i) s, ν i s])
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ i s = γ j s' → i = j ∧ s = s')
    (hκinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    (hmeet : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      (γ i s = κ 0 q → s = 0 ∧ q.2 = 1) ∧ (γ i s = κ 1 q → s = 1 ∧ q.2 = 0))
    (x : Fin 3 → ℝ) (hx : StrictMono x) (hx' : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hleg : ∀ i, IsLegAt (γ i) (ν i) (κ 0) false true (x i) ∧
      IsLegAt (γ i) (ν i) (κ 1) true false (x i)) :
    (towerShape e g γ ν κ).IsLoose where
  closed b := by
    obtain ⟨i, b⟩ := b
    rintro ⟨-, h⟩
    refine h (if b then 1 else 0) (!b) ?_
    cases b <;> fin_cases i <;> simp
  strand_contDiff := hγ
  framing_contDiff := hν
  plaque_contDiff := hκ
  framing_independent := hind
  plaque_immersion := himm
  annular_periodic _ h := by simp at h
  strand_injective i j s hs s' hs' h :=
    ⟨(hinj i j s hs s' hs' h).1, Or.inl (hinj i j s hs s' hs' h).2⟩
  plaque_injective := hκinj
  strand_plaque i c s hs q hq h := by
    fin_cases c
    · obtain ⟨h1, h2⟩ := (hmeet i s hs q hq).1 h
      exact ⟨false, true, by fin_cases i <;> simp, by simp [level, h1], by simp [level, h2]⟩
    · obtain ⟨h1, h2⟩ := (hmeet i s hs q hq).2 h
      exact ⟨true, false, by fin_cases i <;> simp, by simp [level, h1], by simp [level, h2]⟩
  legs_attached c top := by
    have hsort : [x 0, x 1, x 2].SortedLT := by
      have h1 := hx (show (0 : Fin 3) < 1 by decide)
      have h2 := hx (show (1 : Fin 3) < 2 by decide)
      simp [List.sortedLT_iff_pairwise, h1, h2, h1.trans h2]
    have hmem : ∀ y ∈ [x 0, x 1, x 2], y ∈ Ioo (0 : ℝ) 1 := fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact hx' _
    fin_cases c <;> cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · exact ⟨_, hsort, hmem, .cons (hleg 0).1 (.cons (hleg 1).1 (.cons (hleg 2).1 .nil))⟩
    · exact ⟨_, hsort, hmem, .cons (hleg 0).2 (.cons (hleg 1).2 (.cons (hleg 2).2 .nil))⟩
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩

end LatticeConjectures.Skein
