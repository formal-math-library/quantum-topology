/-
Rows of coupons with nested arches on one side.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CurvesDiagram
import Canon.Lemmas.FurtherNotions.KirbyCable.Fold
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitBox

/-!
# Rows with nested arches

Points on the middle line on the left, and their mirror images on the right, are joined by nested
arches.  Between them and a face of the cube lies a row of two coupons.  In a folded box the arches
and the vertical lines of the row form vertical lines of the long box.

## Main definitions

* `FurtherNotions.KirbyCable.rowPoints`: the points.
* `FurtherNotions.KirbyCable.IsFold.curves`: the arches.

## Main results

* `FurtherNotions.KirbyCable.exists_twoCoupons`: the row, whose value is an identity.
* `FurtherNotions.KirbyCable.exists_folded`: the row and the arches together.
* `FurtherNotions.KirbyCable.IsFold.map_row`, `FurtherNotions.KirbyCable.IsFold.map_curves`: the lines of
  the long box.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyStack (part)
open FurtherNotions.KirbyValue
open LatticeConjectures.Skein (CurvesData)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyCable

section

variable {C : Type u} {ι : Type*}

/-- There are boundaries with points at given places of the middle line. -/
theorem exists_row [Finite ι] {y : ι → ℝ} (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hinj : Function.Injective y) (X : C) (b : ι → Bool) :
    ∃ P : Boundary C, P.pts = range fun i => ((1 / 2, y i), (1, 0), X, b i) :=
  ⟨{ pts := range fun i => ((1 / 2, y i), (1, 0), X, b i)
     finite := finite_range _
     mem_openSquare := by
       rintro _ ⟨i, rfl⟩
       exact ⟨⟨by norm_num, by norm_num⟩, hy i⟩
     framing_ne_zero := by
       rintro _ ⟨i, rfl⟩ h
       exact one_ne_zero (congrArg Prod.fst h)
     position_injective := by
       rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
       rw [show i = j from hinj (congrArg Prod.snd h)] }, rfl⟩

variable {P : Boundary C} {y : ι → ℝ} {X : C} {b : ι → Bool}

/-- A boundary whose points lie on the middle line with framings towards the viewer is centred. -/
theorem isCentred_row (h : P.pts = range fun i => ((1 / 2, y i), (1, 0), X, b i)) :
    P.IsCentred := fun a ha => by
  obtain ⟨i, rfl⟩ := h.le ha
  exact ⟨rfl, rfl⟩

/-- If two boundaries are centred, so is the one that is chosen by `c`. -/
theorem isCentred_ite {P Q : Boundary C} (hP : P.IsCentred) (hQ : Q.IsCentred) (c : Bool) :
    (if c then P else Q).IsCentred := by
  cases c
  exacts [hQ, hP]

variable [Category.{v} C]

/-- The cylinder over a boundary consists of the vertical lines over its points. -/
theorem cylinder_eq (P : Boundary C) : P.cylinder = verticalFigure (P.pts ×ˢ Icc 0 1) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨a, ha, t, ht, h⟩
    exact ⟨(a, t), ⟨ha, ht⟩, h⟩
  · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, h⟩
    exact ⟨a, ha, t, ht, h⟩

/-- A vertical line runs upwards with speed one. -/
theorem deriv_line (y z : ℝ) : deriv (fun z : ℝ => ((1 / 2 : ℝ), y, z)) z = (0, 0, 1) :=
  ((hasDerivAt_const z (1 / 2 : ℝ)).prodMk
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv

/-- The vertical ribbons over the points of a boundary. -/
theorem verticalFigure_row (h : P.pts = range fun i => ((1 / 2, y i), (1, 0), X, b i))
    (J : Set ℝ) : verticalFigure (P.pts ×ˢ J) = ⨆ i, lineFigure (y i) X (b i) J := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion, h]
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨i, rfl⟩, ht⟩, x, hx, y, hy, w, rfl⟩
      refine ⟨i, t, ht, x, hx, y, hy, w, ?_⟩
      rw [deriv_line]
      simp
    · rintro ⟨i, t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨(_, t), ⟨⟨i, rfl⟩, ht⟩, x, hx, y, hy, w, ?_⟩
      rw [deriv_line]
      simp
  · rw [Prod.snd_iSup]
    exact (iSup_eq_bot.2 fun _ => rfl).symm

end

/-- Points of the colour `X` at the places `y` on the left, with the directions `b`, and at their
mirror images on the right, with the opposite directions. -/
def rowPoints {C : Type*} {n : ℕ} (y : Fin n → ℝ) (X : C) (b : Fin n → Bool) :
    Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  range fun k : Bool × Fin n => ((1 / 2, side k.1 (y k.2)), (1, 0), X, b k.2 ^^ k.1)

/-- A place is determined by its position on either side. -/
theorem side_injective (c : Bool) : Function.Injective (side c) := fun y y' e => by
  cases c
  exacts [e, sub_right_injective e]

/-- There are boundaries with such points. -/
theorem exists_rowPoints {C : Type*} {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (hinj : Function.Injective y) (X : C)
    (b : Fin n → Bool) : ∃ P : Boundary C, P.pts = rowPoints y X b := by
  refine exists_row (fun k : Bool × Fin n => ?_) (fun k k' e => ?_) X fun k => b k.2 ^^ k.1
  · obtain ⟨c, i⟩ := k
    cases c <;> simp only [side] <;> constructor <;> norm_num <;> linarith [(hy i).1, (hy i).2]
  · obtain ⟨c, i⟩ := k
    obtain ⟨c', j⟩ := k'
    obtain rfl : c = c' := by
      cases c <;> cases c' <;> norm_num [side] at e ⊢ <;>
        linarith [(hy i).1, (hy i).2, (hy j).1, (hy j).2]
    exact Prod.ext rfl (hinj (side_injective c e))

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A row of coupons when all vertical ribbons end at them. -/
theorem splitFigure_row {P Q : Boundary V} {L : List (ℝ × ℝ)} (hP : ∀ a ∈ P.pts, IsOver L a.1.2)
    (hQ : ∀ a ∈ Q.pts, IsOver L a.1.2) {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t) :
    splitFigure P Q L s t = verticalFigure (P.pts ×ˢ Icc 0 s) ⊔ verticalFigure (Q.pts ×ˢ Icc t 1) ⊔
      (∅, (splitFigure P Q L s t).2) := by
  refine Prod.ext (Set.ext fun z => ?_) ((congrArg (· ∪ _) (empty_union ∅)).trans
    (empty_union _)).symm
  constructor
  · rintro ⟨top, a, ha, h, hh, h'⟩
    cases top
    · exact Or.inl (Or.inl ⟨(a, h), ⟨ha, hh.1.1, hh.2 (hP a ha)⟩, h'⟩)
    · exact Or.inl (Or.inr ⟨(a, h), ⟨ha, hh.2 (hQ a ha), hh.1.2⟩, h'⟩)
  · rintro ((⟨⟨a, h⟩, ⟨ha, hh⟩, h'⟩ | ⟨⟨a, h⟩, ⟨ha, hh⟩, h'⟩) | h)
    · exact ⟨false, a, ha, h, ⟨⟨hh.1, hh.2.trans hs⟩, fun _ => hh.2⟩, h'⟩
    · exact ⟨true, a, ha, h, ⟨⟨ht.trans hh.1, hh.2⟩, fun _ => hh.1⟩, h'⟩
    · exact absurd h (notMem_empty _)

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **A row between a face and a diagram with ends on one side.**  If the value of the row is an
identity, the two together have the value of the diagram. -/
theorem exists_folded (hθ : TensorCat.IsRibbon θ) (top : Bool) {P Q : Boundary V} (hP : P.IsCentred)
    (hQ : Q.IsCentred) (R : Diagram (if top then Q else P) (if top then P else Q))
    (hR : ∃ h, R.presentedVal hθ (isCentred_ite hQ hP top) (isCentred_ite hP hQ top) = eqToHom h)
    (D : Diagram (if top then Boundary.empty else Q) (if top then Q else Boundary.empty)) :
    ∃ E : Diagram (if top then Boundary.empty else P) (if top then P else Boundary.empty),
      Arrow.mk (E.presentedVal hθ (isCentred_ite Boundary.isCentred_empty hP top)
          (isCentred_ite hP Boundary.isCentred_empty top)) =
        Arrow.mk (D.presentedVal hθ (isCentred_ite Boundary.isCentred_empty hQ top)
          (isCentred_ite hQ Boundary.isCentred_empty top)) ∧
      E.figure = R.figure.map (RibbonGraphB.squeeze top) ⊔
        D.figure.map (RibbonGraphB.squeeze !top) := by
  obtain ⟨h, hR⟩ := hR
  cases top
  · obtain ⟨E, hE⟩ := Diagram.exists_isStack (A := P) (B := Q) (D := Boundary.empty) R D
    refine ⟨E, ?_, Prod.ext hE.1 hE.2⟩
    refine (congrArg Arrow.mk (hE.presentedVal_eq hθ hP hQ Boundary.isCentred_empty)).trans ?_
    refine (congrArg (fun f => Arrow.mk (f ≫ _)) hR).trans (by simp)
  · obtain ⟨E, hE⟩ := Diagram.exists_isStack (A := Boundary.empty) (B := Q) (D := P) D R
    refine ⟨E, ?_, (Prod.ext hE.1 hE.2).trans (sup_comm _ _)⟩
    refine (congrArg Arrow.mk (hE.presentedVal_eq hθ Boundary.isCentred_empty hQ hP)).trans ?_
    refine (congrArg (fun f => Arrow.mk (_ ≫ f)) hR).trans (by simp)

section

variable {top : Bool} {x : ℝ × ℝ} {u : Bool → ℝ × ℝ} {Λ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {H : Bool → ℝ → ℝ} {γ : ℝ → ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ → ℝ} (h : IsFold top x u Λ H γ ψ)

/-- A function that grows outwards at the upper end is strictly increasing. -/
theorem strictMono_of_outward {ρ : ℝ → ℝ} (hpos : ∀ r, 0 < outward true * deriv ρ r) :
    StrictMono ρ :=
  strictMono_of_deriv_pos fun t => by simpa [outward] using hpos t

/-- A function that grows outwards at the lower end is strictly decreasing. -/
theorem strictAnti_of_outward {ρ : ℝ → ℝ} (hpos : ∀ r, 0 < outward false * deriv ρ r) :
    StrictAnti ρ :=
  strictAnti_of_deriv_neg fun t => by simpa [outward] using hpos t

/-- A function that always grows outwards is injective. -/
theorem injective_of_outward {ρ : ℝ → ℝ} {e : Bool} (hpos : ∀ r, 0 < outward e * deriv ρ r) :
    Function.Injective ρ := by
  cases e
  exacts [(strictAnti_of_outward hpos).injective, (strictMono_of_outward hpos).injective]

include h

/-- The folding is differentiable on each half of the cube. -/
theorem IsFold.differentiable_comp (top' : Bool) :
    Differentiable ℝ (Λ ∘ RibbonGraphB.squeeze top') :=
  (h.contDiff.differentiable (by simp)).comp ((contDiff_squeeze top').differentiable (by simp))

/-- The folding of each half of the cube keeps the depth. -/
theorem IsFold.keepsDepth_comp (top' : Bool) : KeepsDepth (Λ ∘ RibbonGraphB.squeeze top') :=
  h.depth.comp fun _ _ => rfl

/-- The lines of the two rectangles are lines of the long box. -/
theorem IsFold.map_lineFigure {C : Type*} [Category C] (c : Bool) {y : ℝ}
    (hy : y ∈ Icc (1 / 8 : ℝ) (3 / 8)) (X : C) (b : Bool) {s t : ℝ} (hst : s < t) (hs : 0 ≤ s)
    (ht : t ≤ 1) :
    (lineFigure (side c y) X (b ^^ c) (Icc s t)).map (Λ ∘ RibbonGraphB.squeeze top) =
      lineFigure (place x y) X b (H c '' Icc s t) := by
  rw [lineFigure, curveFigureOn_map_eq_lineFigure (h.differentiable_comp top)
    (h.keepsDepth_comp top) (by fun_prop) hst (h.differentiable_height c) (h.deriv_height c)
    fun r hr => h.strip c y hy r ⟨hs.trans hr.1, hr.2.trans ht⟩]
  cases b <;> cases c <;> rfl

/-- The arches are lines of the long box. -/
theorem IsFold.map_curveFigure {C : Type*} [Category C] {y : ℝ} (hy : y ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (X : C) (b : Bool) :
    (curveFigure (γ y) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (b ^^ top)) X).map
        (Λ ∘ RibbonGraphB.squeeze !top) =
      lineFigure (place x y) X b (ψ y '' Icc 0 1) := by
  rw [curveFigure, curveFigureOn_map_eq_lineFigure (h.differentiable_comp _)
    (h.keepsDepth_comp _) ((h.contDiff_arch y hy).differentiable (by simp)) one_pos
    (h.differentiable_along y hy) (h.deriv_along y hy) fun r hr => h.arch_eq y hy r hr]
  cases b <;> cases top <;> rfl

omit h in
/-- Different places of the row lie over different places of the strip. -/
theorem place_injective (hx : x.1 < x.2) : Function.Injective (place x) := fun y y' e => by
  have h1 := mul_right_cancel₀ (sub_pos.2 hx).ne' (add_left_cancel e)
  linarith

/-- The arches over some places. -/
def IsFold.curves {C : Type*} [Category C] (hx : x.1 < x.2) {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (hinj : Function.Injective y) (X : C)
    (b : Fin n → Bool) {Q : Boundary C}
    (hQ : Q.pts = rowPoints y X b) :
    CurvesData (if top then Boundary.empty else Q) (if top then Q else Boundary.empty) n where
  curve i := γ (y i)
  colour _ := X
  dir i := b i ^^ top
  contDiff i := h.contDiff_arch _ (hy i)
  independent i s hs := by
    have h1 := h.differentiable_comp !top
    have h2 := (h.contDiff_arch _ (hy i)).differentiable (by simp)
    have h3 : fderiv ℝ (Λ ∘ RibbonGraphB.squeeze !top) (γ (y i) s) (deriv (γ (y i)) s) =
        (0, 0, deriv (ψ (y i)) s) := by
      have h4 := (h.differentiable_along _ (hy i) s).hasDerivAt
      rw [← fderiv_comp_deriv s (h1 _) (h2 s)]
      refine (deriv_eq_of_eqOn_Icc one_pos ((h1.comp h2) s) (((hasDerivAt_const s _).prodMk
        ((hasDerivAt_const s _).prodMk h4)).differentiableAt) (fun t ht => h.arch_eq _ (hy i) t ht)
        hs).trans ?_
      exact ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk h4)).deriv
    rw [LinearIndependent.pair_iff]
    intro a c e
    have h4 := congrArg (fderiv ℝ (Λ ∘ RibbonGraphB.squeeze !top) (γ (y i) s)) e
    rw [map_add, map_smul, map_smul, h3, (h.keepsDepth_comp _).fderiv_eq h1, map_zero] at h4
    have h5 := congrArg Prod.fst h4
    have h6 := congrArg (fun q => q.2.2) h4
    have h7 : deriv (ψ (y i)) s ≠ 0 := fun h0 => by
      have := h.deriv_along _ (hy i) s
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    simp [h7] at h5 h6
    exact ⟨h6, h5⟩
  injective i j s hs s' hs' e := by
    have h1 := congrArg (Λ ∘ RibbonGraphB.squeeze !top) e
    simp only [Function.comp_apply] at h1
    rw [h.arch_eq _ (hy i) s hs, h.arch_eq _ (hy j) s' hs'] at h1
    obtain ⟨-, h2⟩ := Prod.mk.inj h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    obtain rfl := hinj (place_injective hx h2)
    exact ⟨rfl, injective_of_outward (h.deriv_along _ (hy i)) h3⟩
  mem_openCube i s hs := h.arch_mem _ (hy i) s hs
  free_end i e := by
    obtain ⟨h1, h2⟩ := h.arch_level _ (hy i) e
    refine ⟨top, (1 / 2, side e (y i)), h1, ?_, ?_⟩
    · filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with s hs
      exact ⟨h.arch_fst _ (hy i) s, hs⟩
    · have h3 : (if top then (if top then Q else Boundary.empty) else
          if top then Boundary.empty else Q) = Q := by cases top <;> rfl
      rw [h3, hQ]
      have h4 : (b i ^^ e) = ((e == (b i ^^ top)) == top) := by
        cases b i <;> cases e <;> cases top <;> rfl
      exact ⟨(e, i), congrArg (fun d => ((1 / 2, side e (y i)), (1, 0), X, d)) h4⟩
  covered top' a ha := by
    have h3 : top' = top ∧ a ∈ Q.pts := by
      cases top <;> cases top'
      exacts [⟨rfl, ha⟩, absurd ha (notMem_empty _), absurd ha (notMem_empty _), ⟨rfl, ha⟩]
    obtain ⟨rfl, h4⟩ := h3
    obtain ⟨⟨e, i⟩, rfl⟩ := hQ.le h4
    exact ⟨i, e, (h.arch_level _ (hy i) e).1⟩

/-- The diagram of the arches consists of lines of the long box. -/
theorem IsFold.map_curves {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (hx : x.1 < x.2) {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (hinj : Function.Injective y) (X : C) (b : Fin n → Bool) {Q : Boundary C}
    (hQ : Q.pts = rowPoints y X b) :
    (h.curves hx hy hinj X b hQ).diagram.figure.map (Λ ∘ RibbonGraphB.squeeze !top) =
      ⨆ i, lineFigure (place x (y i)) X (b i) (ψ (y i) '' Icc 0 1) := by
  rw [CurvesData.figure_diagram, Figure.map_iSup]
  exact iSup_congr fun i => h.map_curveFigure (hy i) X (b i)

/-- The vertical lines of a row are lines of the long box. -/
theorem IsFold.map_row {C : Type*} [Category C] {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8)) {X : C} {b : Fin n → Bool} {P : Boundary C}
    (hP : P.pts = rowPoints y X b)
    {s t : ℝ} (hst : s < t) (hs : 0 ≤ s) (ht : t ≤ 1) :
    (verticalFigure (P.pts ×ˢ Icc s t)).map (Λ ∘ RibbonGraphB.squeeze top) =
      ⨆ i, lineFigure (place x (y i)) X (b i) (H false '' Icc s t ∪ H true '' Icc s t) := by
  have h1 : ∀ k : Bool × Fin n, (lineFigure (side k.1 (y k.2)) X (b k.2 ^^ k.1) (Icc s t)).map
      (Λ ∘ RibbonGraphB.squeeze top) = lineFigure (place x (y k.2)) X (b k.2) (H k.1 '' Icc s t) :=
    fun k => h.map_lineFigure k.1 (Ioo_subset_Icc_self (hy k.2)) X (b k.2) hst hs ht
  rw [verticalFigure_row hP, Figure.map_iSup, iSup_congr h1, iSup_prod, iSup_bool_eq, sup_comm,
    ← iSup_sup_eq]
  exact iSup_congr fun i => (lineFigure_union _ _ _ _ _).symm

/-- The heights in the row between the face and the coupons. -/
def outer (top : Bool) : Set ℝ :=
  Icc (if top then 2 / 3 else 0) (if top then 1 else 1 / 3)

/-- The heights in the row between the coupons and the arches. -/
def inner (top : Bool) : Set ℝ :=
  Icc (if top then 0 else 2 / 3) (if top then 1 / 3 else 1)

/-- The row on the left runs upwards in the strip, the row on the right downwards. -/
theorem IsFold.image_height (c : Bool) {s t : ℝ} (hst : s ≤ t) :
    H c '' Icc s t = if c then Icc (H c t) (H c s) else Icc (H c s) (H c t) := by
  have h1 := (h.differentiable_height c).continuous.continuousOn (s := Icc s t)
  have h2 := h.deriv_height c
  cases c
  · exact h1.image_Icc_of_monotoneOn hst ((strictMono_of_outward h2).monotone.monotoneOn _)
  · exact h1.image_Icc_of_antitoneOn hst ((strictAnti_of_outward h2).antitone.antitoneOn _)

/-- The outer parts of the two rows fill the strip outside the two coupons. -/
theorem IsFold.image_outer : H false '' outer top ∪ H true '' outer top =
    Icc 0 (u top).1 ∪ Icc (u !top).2 1 := by
  have h1 := fun c => h.coupon c 0 ⟨le_rfl, zero_le_one⟩
  have h2 := fun c => h.coupon c 1 ⟨zero_le_one, le_rfl⟩
  have h3 := h.height_level
  cases top
  · rw [outer, h.image_height _ (by norm_num), h.image_height _ (by norm_num)]
    have e1 := h1 false
    have e2 := h1 true
    have e3 := h3 false
    have e4 := h3 true
    norm_num [level] at e1 e2 e3 e4
    norm_num [e1, e2, e3, e4]
  · rw [outer, h.image_height _ (by norm_num), h.image_height _ (by norm_num), union_comm]
    have e1 := h2 false
    have e2 := h2 true
    have e3 := h3 false
    have e4 := h3 true
    norm_num [level] at e1 e2 e3 e4
    norm_num [e1, e2, e3, e4]

/-- An arch fills the heights of the strip between the two rows. -/
theorem IsFold.image_along {y : ℝ} (hy : y ∈ Ioo (1 / 8 : ℝ) (3 / 8)) : ψ y '' Icc 0 1 =
    Icc (H top (level !top)) (H (!top) (level !top)) ∧
      H top (level !top) ≤ H (!top) (level !top) := by
  have h1 := (h.differentiable_along y hy).continuous.continuousOn (s := Icc 0 1)
  have h2 := h.deriv_along y hy
  rw [← h.along_level y hy, ← h.along_level y hy]
  cases top
  · have h3 := (strictMono_of_outward h2).monotone
    exact ⟨h1.image_Icc_of_monotoneOn zero_le_one (h3.monotoneOn _), h3 zero_le_one⟩
  · have h3 := (strictAnti_of_outward h2).antitone
    exact ⟨h1.image_Icc_of_antitoneOn zero_le_one (h3.antitoneOn _), h3 zero_le_one⟩

omit h in
/-- Three intervals in a row are one interval. -/
theorem Icc_union_Icc_union_Icc {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Icc a b ∪ Icc c d ∪ Icc b c = Icc a d := by
  rw [union_right_comm, Icc_union_Icc_eq_Icc hab hbc, Icc_union_Icc_eq_Icc (hab.trans hbc) hcd]

/-- The inner parts of the two rows and an arch fill the heights between the two coupons. -/
theorem IsFold.image_inner {y : ℝ} (hy : y ∈ Ioo (1 / 8 : ℝ) (3 / 8)) :
    H false '' inner top ∪ H true '' inner top ∪ ψ y '' Icc 0 1 = Icc (u top).2 (u !top).1 := by
  have h1 := fun c => h.coupon c 0 ⟨le_rfl, zero_le_one⟩
  have h2 := fun c => h.coupon c 1 ⟨zero_le_one, le_rfl⟩
  have h3 := strictMono_of_outward (h.deriv_height false)
  have h4 := strictAnti_of_outward (h.deriv_height true)
  obtain ⟨h5, h6⟩ := h.image_along hy
  rw [h5]
  cases top
  · have e1 := h2 false
    have e2 := h2 true
    have e3 : H false (2 / 3) < H false 1 := h3 (by norm_num)
    have e4 : H true 1 < H true (2 / 3) := h4 (by norm_num)
    norm_num [level] at e1 e2 e3 e4 h6
    rw [e1] at e3
    rw [e2] at e4
    rw [inner, h.image_height _ (by norm_num), h.image_height _ (by norm_num)]
    norm_num [e1, e2, level]
    exact Icc_union_Icc_union_Icc e3.le h6 e4.le
  · have e1 := h1 false
    have e2 := h1 true
    have e3 : H false 0 < H false (1 / 3) := h3 (by norm_num)
    have e4 : H true (1 / 3) < H true 0 := h4 (by norm_num)
    norm_num [level] at e1 e2 e3 e4 h6
    rw [e1] at e3
    rw [e2] at e4
    rw [inner, h.image_height _ (by norm_num), h.image_height _ (by norm_num),
      union_comm (ite _ _ _)]
    norm_num [e1, e2, level]
    exact Icc_union_Icc_union_Icc e4.le h6 e3.le

/-- The two rows and an arch fill the whole height of the strip. -/
theorem IsFold.image_all {y : ℝ} (hy : y ∈ Ioo (1 / 8 : ℝ) (3 / 8)) :
    H false '' Icc 0 1 ∪ H true '' Icc 0 1 ∪ ψ y '' Icc 0 1 = Icc 0 1 := by
  have h1 := h.height_level
  have h3 := strictMono_of_outward (h.deriv_height false)
  have h4 := strictAnti_of_outward (h.deriv_height true)
  obtain ⟨h5, h6⟩ := h.image_along hy
  rw [h5, h.image_height _ zero_le_one, h.image_height _ zero_le_one]
  have e1 := h1 false
  have e2 := h1 true
  have e3 : H false 0 < H false 1 := h3 zero_lt_one
  have e4 : H true 1 < H true 0 := h4 zero_lt_one
  cases top
  · norm_num [level] at e1 e2 h6 ⊢
    rw [e1] at e3 ⊢
    rw [e2] at e4 ⊢
    exact Icc_union_Icc_union_Icc e3.le h6 e4.le
  · norm_num [level] at e1 e2 h6 ⊢
    rw [e1] at e3 ⊢
    rw [e2] at e4 ⊢
    rw [union_comm (Icc (H false 0) 1)]
    exact Icc_union_Icc_union_Icc e4.le h6 e3.le

end

/-- The places of the two coupons. -/
def couponStrip (c : Bool) : ℝ × ℝ :=
  if c then (5 / 8, 7 / 8) else (1 / 8, 3 / 8)

/-- The places of the left row lie in the left coupon, their mirror images in the right one. -/
theorem side_mem_strip_iff {y : ℝ} (hy : y ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (c c' : Bool) :
    side c y ∈ Ioo (couponStrip c').1 (couponStrip c').2 ↔ c = c' := by
  obtain ⟨h1, h2⟩ := hy
  cases c <;> cases c' <;> simp only [side, couponStrip, mem_Ioo] <;> norm_num
  · exact ⟨h1, h2⟩
  · intro
    linarith
  · intro
    linarith
  · constructor <;> linarith

section

variable {C : Type*} {n : ℕ} {y : Fin n → ℝ} {X : C} {b : Fin n → Bool} {P : Boundary C}

/-- The points of a row over one of the coupons. -/
theorem part_strip (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (hP : P.pts = rowPoints y X b)
    (c : Bool) : (part P (Ioo (couponStrip c).1 (couponStrip c).2)).pts =
      range fun i => ((1 / 2, side c (y i)), (1, 0), X, b i ^^ c) := by
  ext a
  constructor
  · rintro ⟨ha, hc⟩
    obtain ⟨⟨c', i⟩, rfl⟩ := hP.le ha
    obtain rfl := (side_mem_strip_iff (hy i) c' c).1 hc
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨hP.ge ⟨(c, i), rfl⟩, (side_mem_strip_iff (hy i) c c).2 rfl⟩

/-- Every point of the row lies over one of the two coupons. -/
theorem exists_mem_strip (hy : ∀ i, y i ∈ Ioo (1 / 8 : ℝ) (3 / 8))
    (hP : P.pts = rowPoints y X b)
    {a} (ha : a ∈ P.pts) : ∃ c, a.1.2 ∈ Ioo (couponStrip c).1 (couponStrip c).2 := by
  obtain ⟨k, rfl⟩ := hP.le ha
  exact ⟨k.1, (side_mem_strip_iff (hy k.2) _ _).2 rfl⟩

end

/-- **A row of two coupons** with identities as colours. -/
theorem exists_twoCoupons [IsStrict V] (hθ : TensorCat.IsRibbon θ) {P Q : Boundary V}
    (hP : P.IsCentred) (hQ : Q.IsCentred)
    (h : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, ∃ c,
      a.1.2 ∈ Ioo (couponStrip c).1 (couponStrip c).2)
    {X : V} (hX : ∀ (top c : Bool),
      (part (if top then Q else P) (Ioo (couponStrip c).1 (couponStrip c).2)).evalObj = X) :
    ∃ R : Diagram P Q, (∃ h, R.presentedVal hθ hP hQ = eqToHom h) ∧
      R.figure = verticalFigure (P.pts ×ˢ Icc 0 (1 / 3)) ⊔
        verticalFigure (Q.pts ×ˢ Icc (2 / 3) 1) ⊔ (∅, range fun c : Bool =>
          (unitSquare.domRestrict fun q => ((1 / 2 : ℝ),
            (couponStrip c).1 + q.1 * ((couponStrip c).2 - (couponStrip c).1),
              1 / 3 + q.2 * (2 / 3 - 1 / 3)), Arrow.mk (𝟙 X))) := by
  have hL : ∀ z, z ∈ [couponStrip false, couponStrip true] ↔ ∃ c, couponStrip c = z := fun z => by
    simp [eq_comm, or_comm]
  have hover : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts,
      ∃ z ∈ [couponStrip false, couponStrip true], a.1.2 ∈ Ioo z.1 z.2 := fun top a ha => by
    obtain ⟨c, hc⟩ := h top a ha
    exact ⟨_, (hL _).2 ⟨c, rfl⟩, hc⟩
  obtain ⟨R, e, hR, hR'⟩ := exists_splitRow hθ (s := 1 / 3) (t := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) [couponStrip false, couponStrip true] (by norm_num [couponStrip])
    (fun z hz => by
      obtain ⟨c, rfl⟩ := (hL z).1 hz
      cases c <;> norm_num [couponStrip]) hP hQ
    (fun a ha => iff_of_false (fun h' => by
      obtain ⟨z, hz, h1⟩ := hover false a h'
      exact ha z hz h1) fun h' => by
      obtain ⟨z, hz, h1⟩ := hover true a h'
      exact ha z hz h1)
    (fun top a ha z hz => by
      obtain ⟨c, rfl⟩ := (hL z).1 hz
      obtain ⟨c', h1, h2⟩ := h top a ha
      cases c <;> cases c' <;> norm_num [couponStrip] at h1 h2 ⊢ <;> constructor <;> intro e <;>
        linarith)
    fun z hz => by
      obtain ⟨c, rfl⟩ := (hL z).1 hz
      exact (hX false c).trans (hX true c).symm
  refine ⟨R, ⟨e, hR⟩, hR'.trans ((splitFigure_row (hover false) (hover true) (by norm_num)
    (by norm_num)).trans (congrArg _ (Prod.ext rfl ?_)))⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := (hL z).1 hz
    exact ⟨c, (congrArg (fun Y => (_, Arrow.mk (𝟙 Y))) (hX false c)).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨couponStrip c, (hL _).2 ⟨c, rfl⟩,
      (congrArg (fun Y => (_, Arrow.mk (𝟙 Y))) (hX false c)).symm⟩

end FurtherNotions.KirbyCable

end
