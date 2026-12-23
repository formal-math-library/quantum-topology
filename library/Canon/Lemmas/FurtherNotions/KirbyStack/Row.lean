/-
Rows of round coupons with their legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.Lemmas.FurtherNotions.KirbyStack.Column
import Canon.Lemmas.FieldTheoryResults.Orbifold.Book.RegionValue.Juxtaposed

/-!
# The value of a row of round coupons

Round coupons with their fans of legs stand side by side in a slab.  The value of this picture is
the row of their colours.

## Main definitions

* `FurtherNotions.KirbyStack.part A S`: the points of a boundary over a set.

## Main results

* `FurtherNotions.KirbyStack.exists_row`: the value of a row.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.RelativeHandlebody (spread ofUnitInterval ofUnitInterval_toUnitInterval)
open FurtherNotions.KirbyPlug (IsStrict arrowMonoid)
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace FurtherNotions.KirbyStack

variable {C : Type u}

/-- The points of a boundary whose second coordinates lie in `S`. -/
def part (A : Boundary C) (S : Set ℝ) : Boundary C where
  pts := {a | a ∈ A.pts ∧ a.1.2 ∈ S}
  finite := A.finite.subset fun _ h => h.1
  mem_openSquare a h := A.mem_openSquare a h.1
  framing_ne_zero a h := A.framing_ne_zero a h.1
  position_injective a h a' h' := A.position_injective a h.1 a' h'.1

/-- A part of a centred boundary is centred. -/
theorem isCentred_part {A : Boundary C} (hA : A.IsCentred) (S : Set ℝ) : (part A S).IsCentred :=
  fun a h => hA a h.1

/-- The part over `T` of the part over `S` is the part over the intersection. -/
theorem part_part (A : Boundary C) (S T : Set ℝ) : part (part A S) T = part A (S ∩ T) :=
  Boundary.eq_of_pts_eq (by
    ext a
    exact and_assoc)

namespace Column

variable (K : Column)

/-- The second coordinates of the points of the cube over the legs of a foot. -/
def strip : Set ℝ :=
  toUnitInterval '' Ioo (K.place - 3 / 8) (K.place + 3 / 8)

variable {K}

/-- A number lies in the strip of a foot exactly when it is in the open unit interval and its place
on the line is less than `3 / 8` away from the foot. -/
theorem mem_strip_iff {y : ℝ} :
    y ∈ K.strip ↔ y ∈ Ioo (0 : ℝ) 1 ∧ |ofUnitInterval y - K.place| < 3 / 8 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ofUnitInterval_toUnitInterval, abs_lt]
    exact ⟨toUnitInterval_mem x, by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨h, h'⟩
    rw [abs_lt] at h'
    exact ⟨_, ⟨by linarith, by linarith⟩, RelativeHandlebody.toUnitInterval_ofUnitInterval h⟩

/-- The strip of a foot is an interval. -/
theorem strip_eq_Ioo (K : Column) : K.strip =
    Ioo (toUnitInterval (K.place - 3 / 8)) (toUnitInterval (K.place + 3 / 8)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨strictMono_toUnitInterval hx.1, strictMono_toUnitInterval hx.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := range_toUnitInterval.ge
      ⟨(toUnitInterval_mem _).1.trans h1, h2.trans (toUnitInterval_mem _).2⟩
    exact ⟨x, ⟨strictMono_toUnitInterval.lt_iff_lt.1 h1, strictMono_toUnitInterval.lt_iff_lt.1 h2⟩,
      rfl⟩

/-- A leg lies over the strip of its foot. -/
theorem leg_mem_strip {top : Bool} {y t : ℝ} (hy : y ∈ K.strip)
    (ht : 0 < outward top * K.elevation t) : (K.leg top y t).2.1 ∈ K.strip := by
  have h3 := (mem_strip_iff.1 hy).2
  have h4 := RelativeHandlebody.spread_pos ht
  have h5 := RelativeHandlebody.spread_le_one (outward top * K.elevation t)
  refine ⟨_, ?_, rfl⟩
  have h6 : |(ofUnitInterval y - K.place) * spread (outward top * K.elevation t)| < 3 / 8 := by
    rw [abs_mul, abs_of_pos h4]
    nlinarith [abs_nonneg (ofUnitInterval y - K.place)]
  obtain ⟨h7, h8⟩ := abs_lt.1 h6
  constructor <;> linarith

/-- The legs of the picture of a foot end at the points of the two boundaries. -/
theorem mem_figure_fst_iff [Category.{v} C] {A B : Boundary C} {a : Arrow C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (K.figure A B a).1 ↔ ∃ top : Bool, ∃ p ∈ (if top then B else A).pts, z ∈ (curveFigureOn
      (K.legTimes top p.1.2) (K.leg top p.1.2) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward p.2.2.2) p.2.2.1).1 := by
  have h : (K.figure A B a).1 = (⋃ top : Bool, ⋃ j, (curveFigureOn
      (K.legTimes top ((if top then B else A).pointList.get j).1.2)
      (K.leg top ((if top then B else A).pointList.get j).1.2)
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward ((if top then B else A).pointList.get j).2.2.2)
      ((if top then B else A).pointList.get j).2.2.1).1) ∪ ∅ := by
    simp [figure, Prod.fst_iSup]
  rw [h, union_empty]
  simp only [mem_iUnion]
  refine exists_congr fun top => ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, Boundary.get_pointList_mem _ j, hj⟩
  · rintro ⟨p, hp, hz⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((Boundary.mem_pointList _).2 hp)
    exact ⟨j, hz⟩

/-- The figure of a round coupon with its legs has one coupon, the disc with its colour. -/
theorem figure_snd [Category.{v} C] (A B : Boundary C) (a : Arrow C) :
    (K.figure A B a).2 = {(unitSquare.domRestrict K.disc, a)} := by
  simp [figure, Prod.snd_iSup, curveFigureOn]

/-- The picture of a foot lies over its strip. -/
theorem mem_strip_of_mem_figure [Category.{v} C] {A B : Boundary C} {a : Arrow C}
    (hAB : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.2 ∈ K.strip) :
    (∀ z ∈ (K.figure A B a).1, z.1.2.1 ∈ K.strip) ∧
      ∀ w ∈ (K.figure A B a).2, ∀ q, (w.1 q).2.1 ∈ K.strip := by
  constructor
  · intro z hz
    obtain ⟨top, p, hp, t, ht, x, -, y, -, w, rfl⟩ := mem_figure_fst_iff.1 hz
    exact leg_mem_strip (hAB top p hp) ht.2.1
  · rw [figure_snd]
    rintro w rfl q
    refine ⟨_, ?_, rfl⟩
    have h3 := Real.neg_one_le_sin (angle q.1.1)
    have h4 := Real.sin_le_one (angle q.1.1)
    constructor <;> linarith

end Column

/-! ### Rows in a strict category -/

section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [IsStrict V]

/-- In a strict category the comparison of the products of two lists is an equality of objects. -/
theorem exists_tensorListAppend_eq (l m : List V) : ∃ h, tensorListAppend l m = eqToIso h := by
  have hc : ∀ (X : V) (l : List V), ∃ h, tensorListCons X l = eqToIso h := by
    rintro X (_ | ⟨Y, l⟩)
    · obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq X
      exact ⟨h.symm, congrArg Iso.symm e⟩
    · exact ⟨rfl, rfl⟩
  induction l with
  | nil => exact IsStrict.exists_leftUnitor_eq (tensorList m)
  | cons X l ih =>
    obtain ⟨h, e⟩ := ih
    obtain ⟨h₁, e₁⟩ := hc X l
    obtain ⟨h₂, e₂⟩ := hc X (l ++ m)
    obtain ⟨h₃, e₃⟩ := IsStrict.exists_associator_eq X (tensorList l) (tensorList m)
    refine ⟨(congrArg (· ⊗ tensorList m) h₁).trans (h₃.trans ((congrArg (X ⊗ ·) h).trans
      h₂.symm)), ?_⟩
    ext
    rw [tensorListAppend_cons_hom, e, e₁, e₂, e₃]
    simp [whiskerLeft_eqToHom, eqToHom_whiskerRight]

attribute [local instance] arrowMonoid

variable [RightRigidCategory V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **The value of a row of round coupons** with their legs is the row of their colours. -/
theorem exists_row (L : List (Column × Arrow V))
    (hL : L.Pairwise fun x y => x.1.place + 1 ≤ y.1.place) {A B : Boundary V}
    (hA : A.IsCentred) (hB : B.IsCentred)
    (hAB : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, ∃ x ∈ L, a.1.2 ∈ x.1.strip)
    (hu : ∀ x ∈ L, x.2.left = (part A x.1.strip).evalObj ∧
      x.2.right = (part B x.1.strip).evalObj) :
    ∃ D : Diagram A B, Arrow.mk (D.presentedVal hθ hA hB) = (L.map Prod.snd).prod ∧
      D.figure = ⨆ x ∈ L, x.1.figure (part A x.1.strip) (part B x.1.strip) x.2 := by
  induction L generalizing A B with
  | nil =>
    have h0 : ∀ top : Bool, (if top then B else A).pts = ∅ := fun top =>
      eq_empty_of_forall_notMem fun a ha => by simpa using hAB top a ha
    have hA0 : A.pts = ∅ := h0 false
    have hB0 : B.pts = ∅ := h0 true
    refine ⟨Diagram.void hA0 hB0, ?_, ?_⟩
    · have hl : ∀ {P : Boundary V}, P.pts = ∅ → P.pointList.map Boundary.ptObj = [] := fun {P} h =>
        by rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
           intro a ha
           simpa [h] using P.mem_pointList.1 ha
      have key : ∀ {l m : List V} (h : l = m), l = [] →
          Arrow.mk (eqToHom (congrArg tensorList h)) = (1 : Arrow V) := by
        rintro _ _ rfl rfl
        rfl
      have hm : (Diagram.void hA0 hB0).IsMonotone := fun r => r.elim0
      rw [Diagram.presentedVal_eq_val hθ hA hB fun r => r.elim0,
        hm.val_eq hθ rfl hA hB ((hl hA0).trans (hl hB0).symm)]
      exact key ((hl hA0).trans (hl hB0).symm) (hl hA0)
    · rw [Diagram.void_figure]
      simp
      rfl
  | cons x L ih =>
    obtain ⟨K, u⟩ := x
    rw [List.pairwise_cons] at hL
    have hd : ∀ y ∈ L, Disjoint K.strip y.1.strip := fun y hy => disjoint_left.2 fun p hp hp' => by
      have h1 := (K.strip_eq_Ioo.le hp).2
      have h2 := (y.1.strip_eq_Ioo.le hp').1
      have h3 := hL.1 y hy
      have h4 := strictMono_toUnitInterval
        (show K.place + 3 / 8 < y.1.place - 3 / 8 by linarith)
      linarith
    have hpart : ∀ (P : Boundary V), ∀ y ∈ L, part (part P K.stripᶜ) y.1.strip =
        part P y.1.strip := fun P y hy => by
      rw [part_part, inter_eq_self_of_subset_right]
      exact (hd y hy).subset_compl_left
    obtain ⟨hl, hr⟩ := hu _ List.mem_cons_self
    obtain ⟨f, rfl⟩ : ∃ f : (part A K.strip).evalObj ⟶ (part B K.strip).evalObj, Arrow.mk f = u :=
      ⟨eqToHom hl.symm ≫ u.hom ≫ eqToHom hr, by simp⟩
    have hs : ∀ (P Q : Boundary V) (S : Set ℝ) (top : Bool),
        ∀ a ∈ (if top then part Q S else part P S).pts, a.1.2 ∈ S := by
      rintro P Q S (_ | _) a ha <;> exact ha.2
    obtain ⟨D₀, hD₀, hD₀f⟩ := K.exists_diagram hθ (isCentred_part hA K.strip)
      (isCentred_part hB K.strip) (Column.toUnitInterval_mem (K.place - 3 / 8)).1
      (strictMono_toUnitInterval (show K.place - 3 / 8 < K.place + 3 / 8 by linarith))
      (Column.toUnitInterval_mem (K.place + 3 / 8)).2
      (fun top a ha => ⟨K.strip_eq_Ioo.le (hs A B K.strip top a ha),
        (Column.mem_strip_iff.1 (hs A B K.strip top a ha)).2⟩) f
    have hrest : ∀ top : Bool, ∀ a ∈ (if top then part B K.stripᶜ else part A K.stripᶜ).pts,
        ∃ y ∈ L, a.1.2 ∈ y.1.strip := fun top a ha => by
      have h1 : a ∈ (if top then B else A).pts ∧ a.1.2 ∉ K.strip := by
        cases top <;> exact ha
      obtain ⟨y, hy, h2⟩ := hAB top a h1.1
      obtain rfl | hy := List.mem_cons.1 hy
      · exact absurd h2 h1.2
      · exact ⟨y, hy, h2⟩
    obtain ⟨D₁, hD₁, hD₁f⟩ := ih hL.2 (isCentred_part hA K.stripᶜ) (isCentred_part hB K.stripᶜ)
      hrest fun y hy => by
        rw [hpart A y hy, hpart B y hy]
        exact hu y (List.mem_cons_of_mem _ hy)
    have hunion : ∀ P : Boundary V, P.pts = (part P K.strip).pts ∪ (part P K.stripᶜ).pts :=
      fun P => by
        ext a
        by_cases h : a.1.2 ∈ K.strip <;> simp [part, h]
    have hc := Column.toUnitInterval_mem (K.place + 1 / 2)
    obtain ⟨H, hwA, hwB, hHf, hH⟩ := FieldTheoryResults.Orbifold.exists_juxtaposed hθ
      (isCentred_part hA K.strip) (isCentred_part hB K.strip) (isCentred_part hA K.stripᶜ)
      (isCentred_part hB K.stripᶜ) hA hB (hunion A) (hunion B) hc.1 hc.2 D₀ D₁ (fun p hp => by
        have h1 : p.2.1 ∈ K.strip := by
          obtain ⟨h2, h3⟩ := K.mem_strip_of_mem_figure (a := Arrow.mk f) (hs A B K.strip)
          rw [← hD₀f] at h2 h3
          obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := D₀.mem_support_iff_figure.1 hp
          exacts [h2 z hz, h3 w hw q]
        exact (K.strip_eq_Ioo.le h1).2.trans (strictMono_toUnitInterval (by linarith)))
      fun p hp => by
        obtain ⟨y, hy, h1⟩ : ∃ y ∈ L, p.2.1 ∈ y.1.strip := by
          have h2 := fun y : Column × Arrow V => y.1.mem_strip_of_mem_figure (a := y.2)
            (hs (part A K.stripᶜ) (part B K.stripᶜ) y.1.strip)
          obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := D₁.mem_support_iff_figure.1 hp
          · rw [hD₁f] at hz
            simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
            obtain ⟨y, hy, hz⟩ := hz
            exact ⟨y, hy, (h2 y).1 z hz⟩
          · rw [hD₁f] at hw
            simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
            obtain ⟨y, hy, hw⟩ := hw
            exact ⟨y, hy, (h2 y).2 w hw q⟩
        have h3 := hL.1 y hy
        exact (strictMono_toUnitInterval (by linarith)).trans (y.1.strip_eq_Ioo.le h1).1
    refine ⟨H, ?_, ?_⟩
    · obtain ⟨h1, e1⟩ := exists_tensorListAppend_eq ((part A K.strip).pointList.map Boundary.ptObj)
        ((part A K.stripᶜ).pointList.map Boundary.ptObj)
      obtain ⟨h2, e2⟩ := exists_tensorListAppend_eq ((part B K.strip).pointList.map Boundary.ptObj)
        ((part B K.stripᶜ).pointList.map Boundary.ptObj)
      rw [hH, e1, e2, List.map_cons, List.prod_cons, ← hD₁, hD₀]
      simp
      rfl
    · rw [hHf, hD₀f, hD₁f]
      simp only [List.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      refine congrArg _ (iSup_congr fun y => iSup_congr fun hy => ?_)
      rw [hpart A y hy, hpart B y hy]

end

end FurtherNotions.KirbyStack

end
