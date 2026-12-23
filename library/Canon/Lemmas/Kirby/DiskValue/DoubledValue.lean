/-
A closed component of a Kirby tangle is doubled.
-/
import Canon.Lemmas.Kirby.DiskValue.PairValue
import Canon.Lemmas.Kirby.DiskValue.TurnedSlide
import Canon.Lemmas.FurtherNotions.KirbyRoute.SameFigure

/-!
# The value of a Kirby tangle with a doubled component

In the box of a handle slide a closed component runs down on the left of another strand.  The
component gets the colour of two strands.  In the box the other strand and the second one of the two
strands turn back.  The value stays the same.

## Main definitions

* `Kirby.DiskValue.doubled`: a figure with a component of the colour of two strands.

## Main results

* `Kirby.DiskValue.exists_doubled`: a component is doubled.
-/

open CategoryTheory MonoidalCategory Set LatticeConjectures.Skein DefectTQFT.RT
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbyRoute FurtherNotions.CubeReplace Kirby.KirbyTangleCat TangleB

noncomputable section

namespace Kirby.DiskValue

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

open Classical in
/-- The figure `T` with the colour of two strands on the component `C`. -/
def doubled (C : Set (ℝ × ℝ × ℝ)) (T : Figure (KirbyFeet N)) : Figure (KirbyFeet N) :=
  ((fun z => (z.1, z.2.1, z.2.2.1, if z.1 ∈ C then strands 2 else z.2.2.2)) '' T.1, T.2)

section Doubled

variable {A B : Boundary (KirbyFeet N)} {D : Diagram A B} {C : Set (ℝ × ℝ × ℝ)}

/-- A closed component of a diagram without coupons gets the colour of two strands. -/
theorem IsLoop.exists_figure_eq_doubled (hC : IsLoop D.figure C) (h0 : D.graph.coupons = 0) :
    ∃ D' : Diagram A B, D'.figure = doubled C D.figure := by
  classical
  let κ : D.graph.Colouring (KirbyFeet N) := ⟨fun r => if D.strand r 0 ∈ C then strands 2 else
    D.colouring.ribbon r, fun c => (h0 ▸ c).elim0⟩
  have hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ C ↔ D.strand r 0 ∈ C := fun r s hs => by
    obtain h | h := hC.subset_or_disjoint
      (isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn)
      ((subset_iUnion (fun r => D.strand r '' Icc 0 1) r).trans D.image_fst_strandFigure.ge)
    · exact iff_of_true (h ⟨s, hs, rfl⟩) (h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    · exact iff_of_false (disjoint_left.1 h ⟨s, hs, rfl⟩)
        (disjoint_left.1 h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  refine ⟨recoloured D κ fun b hb => if_neg fun h => ?_, Prod.ext ?_ ?_⟩
  · obtain ⟨top, a, -, -, -, h1, -⟩ := D.free_end b hb
    have h2 := hC.height_mem _ ((hr b.1 _ (Diagram.level_mem b.2)).2 h)
    rw [h1] at h2
    cases top <;> simp [level] at h2
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (if_congr (hr r s hs) rfl rfl)))⟩
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (if_congr (hr r s hs) rfl rfl)))⟩
  · refine (eq_empty_of_forall_notMem ?_).trans
      ((Diagram.coupons_eq_zero_iff_figure D).1 h0).symm
    rintro _ ⟨c, -⟩
    exact (h0 ▸ c : Fin 0).elim0

end Doubled

section Window

variable {T : Figure (KirbyFeet N)} {C Δ : Set (ℝ × ℝ × ℝ)} {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X : Boundary (KirbyFeet N)}

open Classical in
/-- A window when a closed component gets the colour of two strands. -/
theorem IsWindow.exists_doubled (h : IsWindow T Δ Ω X) (hC : IsLoop T C) :
    ∃ X' : Boundary (KirbyFeet N), X'.pts = (fun a => (a.1, a.2.1,
      if Ω (1 / 2, a.1.2, 1 / 2) ∈ C then strands 2 else a.2.2.1, a.2.2.2)) '' X.pts ∧
      IsWindow (doubled C T) Δ Ω X' := by
  let X' : Boundary (KirbyFeet N) :=
    { pts := (fun a => (a.1, a.2.1,
        if Ω (1 / 2, a.1.2, 1 / 2) ∈ C then strands 2 else a.2.2.1, a.2.2.2)) '' X.pts
      finite := X.finite.image _
      mem_openSquare := by
        rintro _ ⟨a, ha, rfl⟩
        exact X.mem_openSquare a ha
      framing_ne_zero := by
        rintro _ ⟨a, ha, rfl⟩
        exact X.framing_ne_zero a ha
      position_injective := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
        rw [X.position_injective a ha b hb e] }
  refine ⟨X', rfl, h.of_meetsIn ?_ ⟨?_, ?_⟩ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact h.isCentred a ha
  · have hl : ∀ a ∈ X.pts, ∀ t ∈ Icc (0 : ℝ) 1,
        Ω (a.1.1, a.1.2, t) ∈ C ↔ Ω (1 / 2, a.1.2, 1 / 2) ∈ C := fun a ha t ht => by
      rw [(h.isCentred a ha).1]
      exact hC.line_mem_iff h ha ht (by norm_num)
    ext z
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
      obtain ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ := h.meetsIn.1.le ⟨hz, hz'⟩
      exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩, Prod.ext rfl (Prod.ext rfl
        (Prod.ext rfl (if_congr (hl a ha t ht).symm rfl rfl)))⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := h.meetsIn.1.ge ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      exact ⟨⟨_, h1, Prod.ext rfl (Prod.ext rfl
        (Prod.ext rfl (if_congr (hl a ha t ht) rfl rfl)))⟩, h2⟩
  · exact h.meetsIn.2.trans ((image_empty _).trans (image_empty _).symm)
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

end Window

section Slide

variable {M : ℕ} {A B : Boundary (KirbyFeet M)} (hA : A.IsCentred) (hB : B.IsCentred)
  {E E' : Diagram A B} {T : Figure (KirbyFeet M)} {C : Set (ℝ × ℝ × ℝ)}
  {ι : Type*} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X : ι → Boundary (KirbyFeet M)} {δ : ℝ} {g g' : ι → Arrow (KirbyFeet M)} {i₀ : ι}

/-- **A component is doubled**: it runs through a box on the left of another strand. -/
theorem presentedVal_eq_of_slide (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i))
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
    (hT : ∀ z ∈ T.1, z.2.2.2 = strands 1) (hE : E.figure = couponed T Ω δ g)
    (hE' : E'.figure = couponed (doubled C T) Ω δ g') (hC : IsLoop T C)
    {a b : (ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet M × Bool}
    (hab : (X i₀).pts = {a, b}) (hlt : a.1.2 < b.1.2) (ha : a.2.2.2 = false)
    (haC : Ω i₀ (1 / 2, a.1.2, 1 / 2) ∈ C) (hbC : Ω i₀ (1 / 2, b.1.2, 1 / 2) ∉ C) {j : Fin M}
    (hg₀ : g i₀ = Arrow.mk (used {j} (𝟙 (strand ⊗ strand)) :
      (strands 1 ⊗ strands 1 : KirbyFeet M) ⟶ strands 1 ⊗ strands 1))
    (hg₀' : g' i₀ = Arrow.mk (used {j} (strand ◁ (capOne ≫ cupOne)) :
      (strands 1 ⊗ (strands 1 ⊗ strands 1) : KirbyFeet M) ⟶
        strands 1 ⊗ (strands 1 ⊗ strands 1)))
    (hg : ∀ i ≠ i₀, ∃ n, g i = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n))
    (hg' : ∀ i ≠ i₀, ∃ n, g' i = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n)) :
    E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      E'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have hs : shape E.figure = shape E'.figure := by
    rw [hE, hE']
    refine Prod.ext (Set.ext fun z => ?_) ?_
    · constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨_, ⟨⟨z, hz, rfl⟩, hz'⟩, rfl⟩
      · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hz'⟩, rfl⟩
        exact ⟨z, ⟨hz, hz'⟩, rfl⟩
    · exact (range_comp _ _).symm.trans (range_comp Prod.fst
        fun i => (unitSquare.domRestrict (Ω i ∘ slot δ), g' i))
  obtain ⟨κ, hκ, hκE⟩ := exists_figure_eq_recoloured hs
  rw [Diagram.presentedVal_eq_of_figure_eq _ hA hB hκE]
  have hCi₀ : (C ∩ Ω i₀ '' Icc 0 1).Nonempty := by
    have h1 := (X i₀).mem_openSquare a (hab.ge (Or.inl rfl))
    refine ⟨_, haC, _, ⟨⟨?_, h1.2.1.le, ?_⟩, ?_, h1.2.2.le, ?_⟩, rfl⟩ <;> norm_num
  have hZ := (hC.isThreaded h hdisj hδ hXδ hE (S := {i | i ≠ i₀}) (by simp) hCi₀).subset_or_disjoint
  obtain ⟨c, v, hcv, hvc⟩ := exists_turned_slide j
  have hcol : ∀ r, E.colouring.ribbon r = strands 1 := fun r => by
    have h1 : (E.strand r 0, (1 * outward (E.graph.dir r)) • deriv (E.strand r) 0,
        (1 : ℝ) • E.framing r 0 + (0 : ℝ) • deriv (E.strand r) 0, E.colouring.ribbon r) ∈
          E.figure.1 := ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hE] at h1
    exact hT _ h1.1
  have hcol' : ∀ r, ∃ z ∈ T.1, z.1 = E.strand r 0 ∧
      κ.ribbon r = (open Classical in if z.1 ∈ C then strands 2 else z.2.2.2) := fun r => by
    have h1 : (E.strand r 0, (1 * outward (E.graph.dir r)) • deriv (E.strand r) 0,
        (1 : ℝ) • E.framing r 0 + (0 : ℝ) • deriv (E.strand r) 0, κ.ribbon r) ∈
          (recoloured E κ hκ).figure.1 :=
            ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [← hκE, hE'] at h1
    obtain ⟨⟨z, hz, e⟩, -⟩ := h1
    exact ⟨z, hz, congrArg Prod.fst e, (congrArg (fun z => z.2.2.2) e).symm⟩
  have hEg : ∀ d i, EqOn (E.plaque d) (Ω i ∘ slot δ) unitSquare →
      Arrow.mk (E.colouring.coupon d) = g i := fun d i hd =>
    arrow_mk_coupon_eq hdisj hδ (congrArg Prod.snd hE) hd
  have hκg : ∀ d i, EqOn (E.plaque d) (Ω i ∘ slot δ) unitSquare →
      Arrow.mk (κ.coupon d) = g' i := fun d i hd =>
    arrow_mk_coupon_eq (R := recoloured E κ hκ) hdisj hδ
      (congrArg Prod.snd (hκE.symm.trans hE')) hd
  refine presentedVal_eq_recoloured hA hB h hdisj hδ hXδ hE hC hCi₀ c hκ
    (fun r hr => ⟨hcol r, ?_⟩) (fun r hr => ⟨hcol r, ?_⟩)
    (fun d i hi hd => hEg d i hd ▸ hκg d i hd ▸ ⟨hg i hi, hg' i hi⟩) fun d hd ρ hρ => ?_
  · obtain ⟨z, hz, h1, h2⟩ := hcol' r
    exact h2.trans (if_pos (h1 ▸ hr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
  · obtain ⟨z, hz, h1, h2⟩ := hcol' r
    refine h2.trans ((if_neg fun h3 => ?_).trans (hT z hz))
    exact disjoint_left.1 ((hZ r).resolve_left hr) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (h1 ▸ h3)
  rw [hEg d i₀ hd, hκg d i₀ hd, hg₀, hg₀']
  -- the places of the two strands at the coupon
  have hw : 0 < 1 - δ - δ := by linarith [hδ.2]
  have hplace : ∀ a ∈ (X i₀).pts, ∃ x ∈ Ioo (0 : ℝ) 1, a.1.2 = δ + x * (1 - δ - δ) := by
    intro a ha
    have h1 := hXδ i₀ a ha
    refine ⟨(a.1.2 - δ) / (1 - δ - δ), ⟨div_pos (by linarith [h1.1]) hw, ?_⟩, by field_simp; ring⟩
    rw [div_lt_one hw]
    linarith [h1.2]
  obtain ⟨x, hx, hax⟩ := hplace a (hab.ge (Or.inl rfl))
  obtain ⟨y, hy, hby⟩ := hplace b (hab.ge (Or.inr rfl))
  have hxy : x < y := by
    rw [hax, hby] at hlt
    exact lt_of_mul_lt_mul_right (lt_of_add_lt_add_left hlt) hw.le
  have hleg : ∀ top, ∃ u u', E.graph.legs d top = [u, u'] ∧ E.IsBaseAt d top u x ∧
      E.IsBaseAt d top u' y := fun top => by
    have h1 := forall₂_isLegAt h hdisj hδ hE hd (xs := [x, y])
      (by simpa [List.sortedLT_iff_pairwise]) (by simp [hx.1, hx.2, hy.1, hy.2])
      (fun z _ => by
        rw [hab]
        constructor
        · intro hz
          rcases List.mem_pair.1 hz with rfl | rfl
          exacts [⟨a, Or.inl rfl, hax⟩, ⟨b, Or.inr rfl, hby⟩]
        · rintro ⟨_, rfl | rfl, h2⟩
          · exact List.mem_pair.2 <| Or.inl <|
              mul_right_cancel₀ hw.ne' (add_left_cancel (h2.symm.trans hax))
          · exact List.mem_pair.2 <| Or.inr <|
              mul_right_cancel₀ hw.ne' (add_left_cancel (h2.symm.trans hby))) top
    generalize E.graph.legs d top = l at h1
    cases h1 with
    | cons h2 h3 =>
      cases h3 with
      | cons h3 h4 =>
        cases h4
        exact ⟨_, _, rfl, h2, h3⟩
  choose u u' hu hux huy using hleg
  have hρu : ∀ c ∈ (X i₀).pts, ∀ x ∈ Ioo (0 : ℝ) 1, c.1.2 = δ + x * (1 - δ - δ) → ∀ top u,
      E.IsBaseAt d top u x → (u.1 ∈ ρ.arcs ↔ Ω i₀ (1 / 2, c.1.2, 1 / 2) ∈ C) := by
    intro c hc x hx hcx top u hu
    have e : slot δ (x, level top) = (1 / 2, c.1.2, 1 / 3 + level top * (2 / 3 - 1 / 3)) := by
      rw [hcx]
      rfl
    have h1 : E.strand u.1 (level u.2) ∈ C ↔ Ω i₀ (1 / 2, c.1.2, 1 / 2) ∈ C := by
      rw [hu.2.2, hd (Diagram.mem_unitSquare_level hx top), Function.comp_apply, e]
      exact hC.line_mem_iff (h i₀) hc (by cases top <;> norm_num [level]) (by norm_num)
    rw [hρ, ← h1]
    exact ⟨fun h => h ⟨_, Diagram.level_mem _, rfl⟩, fun h => (hZ u.1).resolve_right fun h' =>
      disjoint_left.1 h' ⟨_, Diagram.level_mem _, rfl⟩ h⟩
  have hu₀ := fun top => (hρu a (hab.ge (Or.inl rfl)) x hx hax top _ (hux top)).2 haC
  have hu₁ := fun top => mt (hρu b (hab.ge (Or.inr rfl)) y hy hby top _ (huy top)).1 hbC
  have hdir : ∀ top, (u top).2 = !xor top (E.graph.dir (u top).1) := fun top =>
    Bool.eq_not_of_ne fun h1 => by
      have h2 := (snd_eq_iff_of_isBaseAt h hδ hE hd (hab.ge (Or.inl rfl)) (hux top) hax).1 h1
      exact absurd (ha.symm.trans h2) (by simp)
  rw [← hcv, ← hvc]
  refine Route.isMoved_box_down (hu₀ false) (hu₀ true) (hu₁ false) (hu₁ true)
    ((hu false).trans ?_) ((hu true).trans ?_) v
  · exact congrArg (fun e => [((u false).1, e), u' false]) ((hdir false).trans (by simp))
  · exact congrArg (fun e => [((u true).1, e), u' true]) ((hdir true).trans (by simp))

end Slide

open Classical in
/-- **A component is doubled** by a slide: in a window `i₀` a closed component `C` runs down on the
left of another strand.  The component gets the colour of two strands, and in the window the second
one of them and the other strand turn back. -/
theorem exists_doubled {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
    {D R : Diagram A B} {C : Set (ℝ × ℝ × ℝ)} {ι : Type*} [Finite ι] {Δ : ι → Set (ℝ × ℝ × ℝ)}
    {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → Boundary (KirbyFeet N)} {δ : ℝ} {i₀ : ι}
    (h0 : D.graph.coupons = 0) (hD : KirbyValue.IsColoured (strands 1) D)
    (h : ∀ i, IsWindow D.figure (Δ i) (Ω i) (X i))
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
    (hR : R.figure = couponed D.figure Ω δ fun i => if i = i₀ then
      Arrow.mk (𝟙 (strands 1 ⊗ strands 1 : KirbyFeet N)) else
        Arrow.mk ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X i).evalObj))
    (hC : IsLoop D.figure C) {a b : (ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet N × Bool}
    (hab : (X i₀).pts = {a, b}) (hlt : a.1.2 < b.1.2) (ha : a.2.2.2 = false)
    (haC : Ω i₀ (1 / 2, a.1.2, 1 / 2) ∈ C) (hbC : Ω i₀ (1 / 2, b.1.2, 1 / 2) ∉ C) :
    ∃ (X' : ι → Boundary (KirbyFeet N)) (R' : Diagram A B),
      (∀ i, IsWindow (doubled C D.figure) (Δ i) (Ω i) (X' i)) ∧
      (∀ i, (X' i).pts = (fun a => (a.1, a.2.1,
        if Ω i (1 / 2, a.1.2, 1 / 2) ∈ C then strands 2 else a.2.2.1, a.2.2.2)) '' (X i).pts) ∧
      (R'.figure = couponed (doubled C D.figure) Ω δ fun i => if i = i₀ then
        Arrow.mk (incl (strand ◁ (capOne ≫ cupOne)) :
          (⟨strand ⊗ (strand ⊗ strand)⟩ : KirbyFeet N) ⟶ ⟨strand ⊗ (strand ⊗ strand)⟩) else
        Arrow.mk ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj)) ∧
      R'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        R.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  obtain ⟨D', hD'⟩ := hC.exists_figure_eq_doubled h0
  choose X' hX' hw' using fun i => (h i).exists_doubled hC
  have hδ' : ∀ i, ∀ a ∈ (X' i).pts, a.1.2 ∈ Ioo δ (1 - δ) := fun i a ha => by
    obtain ⟨b, hb, rfl⟩ := (hX' i).le ha
    exact hXδ i b hb
  have h0' : D'.figure.2 = ∅ :=
    (congrArg Prod.snd hD').trans ((Diagram.coupons_eq_zero_iff_figure D).1 h0)
  -- the row of strands in the window of the slide
  have hev : (X' i₀).evalObj = ⟨strand ⊗ (strand ⊗ strand)⟩ := by
    have h1 := (h i₀).colour_eq hD b (hab.ge (Or.inr rfl))
    rw [Boundary.evalObj, ← (X' i₀).eq_pointList (l := [(a.1, a.2.1, strands 2, false),
      (b.1, b.2.1, strands 1, b.2.2.2)]) (List.pairwise_pair.2 (Or.inl hlt)) fun c => by
        rw [hX' i₀, hab, image_pair, if_pos haC, if_neg hbC, ha, h1]
        simp]
    exact congrArg (fun P : KirbyFeet N => (strands 2 : KirbyFeet N) ⊗ (P ⊗ 𝟙_ (KirbyFeet N)))
      (ite_self _)
  obtain ⟨R', hR'⟩ := exists_couponed (D := D') (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (fun i => hD'.symm ▸ hw' i) h0' hdisj hδ hδ' hA hB fun i => if hi : i = i₀ then
      eqToHom (hi ▸ hev) ≫ (incl (strand ◁ (capOne ≫ cupOne)) :
        (⟨strand ⊗ (strand ⊗ strand)⟩ : KirbyFeet N) ⟶ ⟨strand ⊗ (strand ⊗ strand)⟩) ≫
          eqToHom (hi ▸ hev.symm) else
      (handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj
  have hR₂ : R'.figure = couponed (doubled C D.figure) Ω δ fun i => if i = i₀ then
      Arrow.mk (incl (strand ◁ (capOne ≫ cupOne)) :
        (⟨strand ⊗ (strand ⊗ strand)⟩ : KirbyFeet N) ⟶ ⟨strand ⊗ (strand ⊗ strand)⟩) else
      Arrow.mk ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj) := by
    rw [hR', hD']
    refine congrArg (couponed _ Ω δ) (funext fun i => ?_)
    by_cases hi : i = i₀
    · rw [dif_pos hi, if_pos hi]
      exact arrow_mk_eqToHom_comp _ _ _
    · rw [dif_neg hi, if_neg hi]
  refine ⟨X', R', hw', hX', hR₂, Eq.symm ?_⟩
  refine presentedVal_eq_of_used hA hB (f := 𝟙 (strand ⊗ strand))
    (f' := strand ◁ (capOne ≫ cupOne))
    ((congrArg Prod.snd hR).trans (couponed_snd_eq_insert (if_pos rfl)))
    ((congrArg Prod.snd hR₂).trans (couponed_snd_eq_insert (if_pos rfl)))
    (ne_of_mem_image_compl hdisj hδ _) (ne_of_mem_image_compl hdisj hδ _) fun E E' hE hE' => ?_
  rw [hR, eq_couponed] at hE
  rw [hR₂, eq_couponed] at hE'
  have hring : ∀ P : KirbyFeet N, ∃ n, (addHandle N).mapArrow.obj (Arrow.mk
      ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring P)) =
        Arrow.mk (ringHom n : (strands n : KirbyFeet (N + 1)) ⟶ strands n) := fun P =>
    ⟨P.base.ends, congrArg Arrow.mk (Map.functor_map_incl _ _)⟩
  have hE₁ := hE'.trans (couponed_congr
    (T' := doubled C (mapSpaceFigure (addHandle N) D.figure)) ?_)
  · refine presentedVal_eq_of_slide (isCentred_mapBoundary _ hA) (isCentred_mapBoundary _ hB)
      (fun i => (h i).mapSpaceFigure (addHandle N)) hdisj hδ ?_ ?_ hE hE₁ (hC.of_image_eq ?_)
      (a := mapPt (addHandle N) a) (b := mapPt (addHandle N) b) (i₀ := i₀) ?_ hlt ha haC hbC
      (if_pos rfl) (if_pos rfl) (fun i hi => ?_) fun i hi => ?_
    · rintro i _ ⟨a, ha, rfl⟩
      exact hXδ i a ha
    · rintro _ ⟨z, hz, rfl⟩
      exact congrArg (addHandle N).obj (hD z hz)
    · exact image_image ..
    · exact (congrArg (_ '' ·) hab).trans (image_pair ..)
    · rw [if_neg hi, if_neg hi]
      exact hring _
    · rw [if_neg hi, if_neg hi]
      exact hring _
  · ext z
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (apply_ite (addHandle N).obj _ _ _).symm))⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (apply_ite (addHandle N).obj _ _ _)))⟩

end Kirby.DiskValue

end
