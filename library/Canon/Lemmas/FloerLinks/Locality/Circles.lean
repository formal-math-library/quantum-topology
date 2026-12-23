/-
The parity of the circles of matched colourings differs by a constant of the contexts.
-/
import Canon.Lemmas.FloerLinks.Locality.Orders
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenPaths

/-!
# Circles in two contexts

A positive binding of a realised piece either has a side of the piece along its edge, and then
lies over the disc, or has walls alone, and then is upright over a vertex of the web off the disc.
The first ones are matched with their twins.  The others form upright paths from one level to the
other, which with the references form circles that depend on the coloured webs alone.

## Main definitions

* `FloerLinks.Locality.pathCircleCount`: the circles of the upright paths and the references.

## Main results

* `FloerLinks.Locality.exists_local_or_upright`: the two kinds of bindings.
* `FloerLinks.Locality.IsPlainContext.exists_circleShift`: **the parity shift**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine Set

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}
  {V : FoamBetween Δ Δ'} {i j : Fin N}

/-- Systems of arcs that do not meet have the circles of each. -/
theorem arcCircleCount_sum {X E₁ E₂ : Type*} [Finite E₁] [Finite E₂] {s₁ t₁ : E₁ → X}
    {s₂ t₂ : E₂ → X} (h : ∀ a b, t₁ a ≠ s₂ b ∧ t₂ b ≠ s₁ a) :
    arcCircleCount (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) =
      arcCircleCount s₁ t₁ + arcCircleCount s₂ t₂ := by
  rw [arcCircleCount, arcCircleCount, arcCircleCount, ← Nat.card_sum]
  refine Nat.card_congr
    { toFun := Quot.lift (Sum.map (Quot.mk _) (Quot.mk _)) ?_
      invFun := Sum.elim
        (Quot.lift (fun a => Quot.mk _ (Sum.inl a)) fun a b hab => Quot.sound hab)
        (Quot.lift (fun a => Quot.mk _ (Sum.inr a)) fun a b hab => Quot.sound hab)
      left_inv := ?_
      right_inv := ?_ }
  · rintro (a | a) (b | b) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
    exacts [congrArg Sum.inl (Quot.sound hab), absurd hab (h a b).1, absurd hab (h b a).2,
      congrArg Sum.inr (Quot.sound hab)]
  · intro q
    induction q using Quot.inductionOn with
    | h a => rcases a with a | a <;> rfl
  · rintro (q | q) <;> induction q using Quot.inductionOn <;> rfl

/-- An edge along a binding has a side of the piece, or is upright over a vertex off the disc. -/
theorem exists_local_or_upright (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) {x : W.toFoam.Side} (hb : IsBinding W.vertex x) :
    (∃ s, edge W.vertex s = edge W.vertex x ∧ IsLocal U W s.1) ∨
      ∃ p ∉ U, (tail W.vertex x).1 = p ∧ (head W.vertex x).1 = p := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  have he : edge W.vertex (W.prev x) = edge W.vertex x := Foam.edge_prev hb
  rcases eq_or_upright hW hU hΓ (FoamBetween.isColouring_bottomPigments W y) (P := y.pigments)
    (fun t e ho => pigments_of_isOver hW y ho) (h x rfl) (h _ he) he with hp | ⟨p, hp, h₁, h₂, -⟩
  · exact absurd hp (pigments_ne_of_binding y hb he (Foam.sidesAlong_of_binding hb).1)
  · exact ⟨p, hp, h₁, h₂⟩

/-- The ends of a binding are over the disc together, or upright off it. -/
theorem head_mem_iff_tail_mem (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (x : y.PositiveSides i j) :
    ((head W.vertex x.1).1 ∈ U ↔ (tail W.vertex x.1).1 ∈ U) ∧
      ((head W.vertex x.1).1 ∉ U → (head W.vertex x.1).1 = (tail W.vertex x.1).1) := by
  rcases exists_local_or_upright hW hU hΓ y x.2.1.1.1 with ⟨s, hs, hl⟩ | ⟨p, hp, h₁, h₂⟩
  · have hboth : (head W.vertex x.1).1 ∈ U ∧ (tail W.vertex x.1).1 ∈ U := by
      rcases Foam.ends_of_edge_eq hs.symm with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
        exact ⟨hl _, hl _⟩
    exact ⟨iff_of_true hboth.1 hboth.2, fun h => absurd hboth.1 h⟩
  · exact ⟨by rw [h₁, h₂], fun _ => h₂.trans h₁.symm⟩

/-- An inner point of an upright side in another with the same vertical line is no corner apart
from the ends. -/
theorem eq_or_eq_of_upright {x z : W.toFoam.Side} {p : ℝ × ℝ} (h₁ : (tail W.vertex x).1 = p)
    (h₂ : (head W.vertex x).1 = p) (h₃ : (tail W.vertex z).1 = p)
    (h₄ : (head W.vertex z).1 = p) {h : ℝ}
    (hl : min (tail W.vertex x).2 (head W.vertex x).2 < h)
    (hr : h < max (tail W.vertex x).2 (head W.vertex x).2)
    (hmem : (p, h) ∈ convexHull ℝ (range (W.vertex z.1))) :
    (tail W.vertex x = tail W.vertex z ∨ tail W.vertex x = head W.vertex z) ∧
      (head W.vertex x = tail W.vertex z ∨ head W.vertex x = head W.vertex z) := by
  obtain ⟨t, k⟩ := x
  set a := (W.vertex t k).2
  set b := (W.vertex t (k + 1)).2
  have ha : W.vertex t k = (p, a) := Prod.ext h₁ rfl
  have hb : W.vertex t (k + 1) = (p, b) := Prod.ext h₂ rfl
  have hne : b - a ≠ 0 := sub_ne_zero.2 fun e => by
    change min a b < h at hl
    change h < max a b at hr
    rw [e] at hl hr
    simp only [min_self, max_self] at hl hr
    linarith
  have hs : (h - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := by
    change min a b < h at hl
    change h < max a b at hr
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_right (by linarith)] at hl
      rw [max_eq_left (by linarith)] at hr
      exact ⟨div_pos_of_neg_of_neg (by linarith) hlt, by rw [div_lt_one_of_neg hlt]; linarith⟩
    · rw [min_eq_left (by linarith)] at hl
      rw [max_eq_right (by linarith)] at hr
      exact ⟨div_pos (by linarith) hlt, by rw [div_lt_one hlt]; linarith⟩
  have hp : (1 - (h - a) / (b - a)) • W.vertex t k + ((h - a) / (b - a)) • W.vertex t (k + 1) =
      (p, h) := by
    rw [ha, hb]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, sub_add_cancel, one_smul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_range_of_mem_side (W := W) (t := t) (t' := z.1) (i := k)
    (j := k + 1) (by omega) hs (hp ▸ hmem)
  have key : ∀ {m : Fin 3} {v : (ℝ × ℝ) × ℝ}, W.vertex z.1 m = v → v.1 = p →
      v = tail W.vertex z ∨ v = head W.vertex z := by
    intro m v hm hv
    rcases (show m = z.2 ∨ m = z.2 + 1 ∨ m = z.2 + 2 by omega) with rfl | rfl | rfl
    · exact Or.inl hm.symm
    · exact Or.inr hm.symm
    · exact absurd (hm ▸ hv) (third_fst_ne (i := z.2) (j := z.2 + 1) (l := z.2 + 2) (by omega)
        (by omega) (by omega) h₃ h₄)
  exact ⟨key hm h₁, key hn h₂⟩

/-- Two thick sides along one line that follow each other go the same way. -/
theorem same_direction {x z : W.toFoam.Side} (hx : IsThick W.vertex W.prev x)
    (hz : IsThick W.vertex W.prev z) {p : ℝ × ℝ} (h₁ : (tail W.vertex x).1 = p)
    (h₂ : (head W.vertex x).1 = p) (h₄ : (tail W.vertex z).1 = p)
    (hfollow : head W.vertex z = tail W.vertex x) :
    ((head W.vertex x).2 < (tail W.vertex x).2 ↔ (head W.vertex z).2 < (tail W.vertex z).2) := by
  have hzh : (head W.vertex z).1 = p := by rw [hfollow, h₁]
  have hb := congrArg Prod.snd hfollow
  have nx : (head W.vertex x).2 ≠ (tail W.vertex x).2 := fun e =>
    Foam.tail_ne_head x (Prod.ext (h₁.trans h₂.symm) e.symm)
  have nz : (head W.vertex z).2 ≠ (tail W.vertex z).2 := fun e =>
    Foam.tail_ne_head z (Prod.ext (h₄.trans hzh.symm) e.symm)
  have not_one : edge W.vertex z ≠ edge W.vertex x := fun he => by
    obtain ⟨d, -, hu⟩ := Foam.existsUnique_thick hx.1
    rw [(hu z ⟨hz, he⟩).trans (hu x ⟨hx, rfl⟩).symm] at hfollow
    exact Foam.tail_ne_head x hfollow.symm
  by_contra hne
  -- the sides leave the common end to one side
  have hover : (min (tail W.vertex x).2 (head W.vertex x).2 < (tail W.vertex z).2 ∧
        (tail W.vertex z).2 < max (tail W.vertex x).2 (head W.vertex x).2) ∨
      (min (tail W.vertex z).2 (head W.vertex z).2 < (head W.vertex x).2 ∧
        (head W.vertex x).2 < max (tail W.vertex z).2 (head W.vertex z).2) := by
    rcases lt_trichotomy (tail W.vertex z).2 (head W.vertex x).2 with h | h | h
    · rcases lt_or_gt_of_ne nx with hx' | hx' <;> rcases lt_or_gt_of_ne nz with hz' | hz' <;>
        first
          | (exact absurd (iff_of_true hx' hz') hne)
          | (exact absurd (iff_of_false hx'.not_gt hz'.not_gt) hne)
          | (left; constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith)
          | (right; constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith)
    · exfalso
      refine not_one ?_
      have e : tail W.vertex z = head W.vertex x := Prod.ext (h₄.trans h₂.symm) h
      rw [edge, edge, e, hfollow]
      exact Sym2.eq_swap
    · rcases lt_or_gt_of_ne nx with hx' | hx' <;> rcases lt_or_gt_of_ne nz with hz' | hz' <;>
        first
          | (exact absurd (iff_of_true hx' hz') hne)
          | (exact absurd (iff_of_false hx'.not_gt hz'.not_gt) hne)
          | (left; constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith)
          | (right; constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith)
  refine not_one ?_
  rcases hover with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨e₁, e₂⟩ := eq_or_eq_of_upright h₁ h₂ h₄ hzh a b (by
      rw [show (p, (tail W.vertex z).2) = tail W.vertex z from Prod.ext h₄.symm rfl]
      exact subset_convexHull ℝ _ (mem_range_self z.2))
    rcases e₂ with e₂ | e₂
    · rw [edge, edge, ← e₂, hfollow]
      exact Sym2.eq_swap
    · exact absurd (e₂.trans hfollow).symm (Foam.tail_ne_head x)
  · obtain ⟨e₁, e₂⟩ := eq_or_eq_of_upright h₄ hzh h₁ h₂ a b (by
      rw [show (p, (head W.vertex x).2) = head W.vertex x from Prod.ext h₂.symm rfl]
      exact subset_convexHull ℝ _ (mem_range_self (x.2 + 1)))
    rcases e₁ with e₁ | e₁
    · exact absurd (e₁.trans hfollow.symm) (Foam.tail_ne_head z)
    · rw [edge, edge, e₁, hfollow]
      exact Sym2.eq_swap

/-- The circles of upright paths, from the points of `A` up and from those of `B` down, and of
references. -/
def pathCircleCount (A B : Set (ℝ × ℝ)) (R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) : ℕ :=
  arcCircleCount
    (Sum.elim (Sum.elim (fun p : A => ((p : ℝ × ℝ), (0 : ℝ))) fun p : B => ((p : ℝ × ℝ), 1))
      (Sum.elim (fun r : ↥R₀ => (r.1.2, 0)) fun r : ↥R₁ => (r.1.1, 1)))
    (Sum.elim (Sum.elim (fun p : A => ((p : ℝ × ℝ), (1 : ℝ))) fun p : B => ((p : ℝ × ℝ), 0))
      (Sum.elim (fun r : ↥R₀ => (r.1.1, 0)) fun r : ↥R₁ => (r.1.2, 1)))

/-- The positive bindings over the disc. -/
abbrev InnerArcs (U : Set (ℝ × ℝ)) (y : Colouring N W.toFoam) (i j : Fin N) :=
  {x : y.PositiveSides i j // (head W.vertex x.1).1 ∈ U}

/-- The positive bindings off the disc. -/
abbrev OuterArcs (U : Set (ℝ × ℝ)) (y : Colouring N W.toFoam) (i j : Fin N) :=
  {x : y.PositiveSides i j // (head W.vertex x.1).1 ∉ U}

/-- The arcs off the disc as steps between points. -/
abbrev OuterStep (U : Set (ℝ × ℝ)) (y : Colouring N W.toFoam) (i j : Fin N) :=
  ArcStep (fun x : OuterArcs U y i j => head W.vertex x.1.1) fun x => tail W.vertex x.1.1

/-- **An upright path goes from one level to the other.** -/
theorem exists_path (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (y : Colouring N W.toFoam) (ho : y.IsOpenArcs i j) (x : OuterArcs U y i j) :
    ∃ (p : ℝ × ℝ) (z₀ z₁ : ℝ), p ∉ U ∧ (z₀ = 0 ∧ z₁ = 1 ∨ z₀ = 1 ∧ z₁ = 0) ∧
      p ∈ y.startsAt i j z₀ ∧ p ∈ y.endsAt i j z₁ ∧ (head W.vertex x.1.1).1 = p ∧
      Relation.EqvGen (OuterStep U y i j) (head W.vertex x.1.1) (p, z₀) ∧
      Relation.EqvGen (OuterStep U y i j) (p, z₀) (p, z₁) := by
  classical
  set p := (head W.vertex x.1.1).1 with hpdef
  have up : ∀ z : OuterArcs U y i j, (head W.vertex z.1.1).1 = (tail W.vertex z.1.1).1 := fun z =>
    (head_mem_iff_tail_mem hW hU hΓ y z.1).2 z.2
  -- one way of the line
  obtain ⟨ε, hε, hεx⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ε * (head W.vertex x.1.1).2 < ε * (tail W.vertex x.1.1).2 := by
    rcases lt_or_gt_of_ne (show (head W.vertex x.1.1).2 ≠ (tail W.vertex x.1.1).2 from fun e =>
      Foam.tail_ne_head x.1.1 (Prod.ext (up x).symm e.symm)) with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  let S := Finset.univ.filter fun z : OuterArcs U y i j =>
    (head W.vertex z.1.1).1 = p ∧ ε * (head W.vertex z.1.1).2 < ε * (tail W.vertex z.1.1).2 ∧
      Relation.EqvGen (OuterStep U y i j) (head W.vertex x.1.1) (head W.vertex z.1.1)
  have hxS : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hεx, .refl _⟩
  have step : ∀ z : OuterArcs U y i j,
      Relation.EqvGen (OuterStep U y i j) (head W.vertex z.1.1) (tail W.vertex z.1.1) := fun z =>
    .rel _ _ ⟨z, rfl, rfl⟩
  have dir : ∀ {a b : OuterArcs U y i j}, (head W.vertex a.1.1).1 = p →
      head W.vertex b.1.1 = tail W.vertex a.1.1 →
      (ε * (head W.vertex a.1.1).2 < ε * (tail W.vertex a.1.1).2 ↔
        ε * (head W.vertex b.1.1).2 < ε * (tail W.vertex b.1.1).2) := by
    intro a b hap hab
    have hb : (tail W.vertex b.1.1).1 = p := by rw [← up b, hab, ← up a, hap]
    have h := same_direction a.1.2.1.1 b.1.2.1.1 ((up a).symm.trans hap) hap hb hab
    have na : (head W.vertex a.1.1).2 ≠ (tail W.vertex a.1.1).2 := fun e =>
      Foam.tail_ne_head a.1.1 (Prod.ext (up a).symm e.symm)
    have nb : (head W.vertex b.1.1).2 ≠ (tail W.vertex b.1.1).2 := fun e =>
      Foam.tail_ne_head b.1.1 (Prod.ext (up b).symm e.symm)
    rcases hε with rfl | rfl
    · simpa using h
    · constructor <;> intro q <;> simp only [neg_mul, one_mul, neg_lt_neg_iff] at q ⊢
      · exact lt_of_le_of_ne (not_lt.1 fun c => q.not_gt (h.2 c)) nb.symm
      · exact lt_of_le_of_ne (not_lt.1 fun c => q.not_gt (h.1 c)) na.symm
  have hh : ∀ z : OuterArcs U y i j, (head W.vertex z.1.1).2 ∈ Icc (0 : ℝ) 1 ∧
      (tail W.vertex z.1.1).2 ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨W.toSlab.height_mem z.1.1.1 (z.1.1.2 + 1), W.toSlab.height_mem z.1.1.1 z.1.1.2⟩
  obtain ⟨a, haS, hamin⟩ := S.exists_min_image (fun z => ε * (head W.vertex z.1.1).2) ⟨x, hxS⟩
  obtain ⟨b, hbS, hbmax⟩ := S.exists_max_image (fun z => ε * (tail W.vertex z.1.1).2) ⟨x, hxS⟩
  obtain ⟨-, hap, had, hax⟩ := Finset.mem_filter.1 haS
  obtain ⟨-, hbp, hbd, hbx⟩ := Finset.mem_filter.1 hbS
  have e₀ : (head W.vertex a.1.1).2 = 0 ∨ (head W.vertex a.1.1).2 = 1 := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := ho.prev a.1
      ⟨lt_of_le_of_ne (hh a).1.1 h.1.symm, lt_of_le_of_ne (hh a).1.2 h.2⟩
    have hcp : (head W.vertex c.1).1 = p ∧ (head W.vertex c.1).1 ∉ U := by
      have h₁ : (tail W.vertex c.1).1 = p := by rw [hc, hap]
      have h₂ : (tail W.vertex c.1).1 ∉ U := h₁.trans hap.symm ▸ a.2
      obtain ⟨q₁, q₂⟩ := head_mem_iff_tail_mem hW hU hΓ y c
      exact ⟨(q₂ fun q => h₂ (q₁.1 q)).trans h₁, fun q => h₂ (q₁.1 q)⟩
    have hcd := (dir (a := ⟨c, hcp.2⟩) (b := a) hcp.1 hc.symm).2 had
    have := hamin ⟨c, hcp.2⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcp.1, hcd,
      hax.trans _ _ _ ((hc ▸ step ⟨c, hcp.2⟩ :
        Relation.EqvGen (OuterStep U y i j) (head W.vertex c.1) (head W.vertex a.1.1)).symm _ _)⟩)
    have hcd' : ε * (head W.vertex c.1).2 < ε * (head W.vertex a.1.1).2 := by
      rw [← congrArg Prod.snd hc]; exact hcd
    exact absurd this (not_le.2 hcd')
  have e₁ : (tail W.vertex b.1.1).2 = 0 ∨ (tail W.vertex b.1.1).2 = 1 := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := ho.next b.1
      ⟨lt_of_le_of_ne (hh b).2.1 h.1.symm, lt_of_le_of_ne (hh b).2.2 h.2⟩
    have hcp : (head W.vertex c.1).1 = p ∧ (head W.vertex c.1).1 ∉ U := by
      rw [hc, ← up b]
      exact ⟨hbp, b.2⟩
    have hcd := (dir (a := b) (b := ⟨c, hcp.2⟩) hbp hc).1 hbd
    have := hbmax ⟨c, hcp.2⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcp.1, hcd,
      hbx.trans _ _ _ (hc ▸ step b)⟩)
    have hcd' : ε * (tail W.vertex b.1.1).2 < ε * (tail W.vertex c.1).2 := by
      rw [← congrArg Prod.snd hc]; exact hcd
    exact absurd this (not_le.2 hcd')
  have hlt : ε * (head W.vertex a.1.1).2 < ε * (tail W.vertex b.1.1).2 :=
    (hamin x hxS).trans_lt (hεx.trans_le (hbmax x hxS))
  have ea : head W.vertex a.1.1 = (p, (head W.vertex a.1.1).2) := Prod.ext hap rfl
  have eb : tail W.vertex b.1.1 = (p, (tail W.vertex b.1.1).2) :=
    Prod.ext ((up b).symm.trans hbp) rfl
  refine ⟨p, _, _, hap ▸ a.2, ?_, ⟨a.1, ea⟩, ⟨b.1, eb⟩, rfl, ea ▸ hax,
    (ea ▸ hax.symm _ _ : Relation.EqvGen (OuterStep U y i j) (p, (head W.vertex a.1.1).2)
      (head W.vertex x.1.1)).trans _ _ _ (eb ▸ hbx.trans _ _ _ (step b))⟩
  rcases e₀ with e₀ | e₀ <;> rcases e₁ with e₁ | e₁
  · rw [e₀, e₁] at hlt; exact absurd hlt (lt_irrefl _)
  · exact Or.inl ⟨e₀, e₁⟩
  · exact Or.inr ⟨e₀, e₁⟩
  · rw [e₀, e₁] at hlt; exact absurd hlt (lt_irrefl _)

/-- A point through which positive arcs pass to a level is a vertex of the web. -/
theorem isVertex_of_crossings {a b : Fin Γ.numEdges → ℝ × ℝ} (hab : ∀ e, (a e = Γ.tail e ∧
    b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e)) {h : Bool}
    {γ : Fin Γ.numEdges → Finset (Fin N)} {p : ℝ × ℝ} (hp : p ∈ Γ.crossings a b h γ i j) :
    Γ.IsVertex p := by
  classical
  obtain ⟨x, u, w, hx, hu, hw, -, -, hturn⟩ := hp
  have hmem : ∀ e, a e = p ∨ b e = p → Γ.tail e = p ∨ Γ.head e = p := fun e he => by
    rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at he <;> tauto
  have hne : ∀ e, a e ≠ b e := fun e => by
    rcases hab e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exacts [Γ.tail_ne_head e, (Γ.tail_ne_head e).symm]
  have huw : u ≠ w := fun e => by
    subst e
    split at hturn <;> exact not_turnsLeft_self _ _ hturn
  have hxu : x ≠ u := fun e => hne x (e ▸ (hu.trans (e ▸ hx).symm))
  have hxw : x ≠ w := fun e => hne x (e ▸ (hw.trans (e ▸ hx).symm))
  have h3 : 3 ≤ (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card := by
    refine (Finset.card_eq_three.2 ⟨x, u, w, hxu, hxw, huw, rfl⟩).ge.trans
      (Finset.card_le_card fun e he => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem e ?_⟩
    rcases he with rfl | rfl | rfl
    exacts [Or.inr hx, Or.inl hu, Or.inl hw]
  have hdeg := Γ.degree p ((hmem x (Or.inr hx)).imp (fun h => ⟨x, h⟩) fun h => ⟨x, h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  rw [PlaneWeb.IsVertex]
  omega

/-- **The circles of an open foam are those over the disc and those of the paths.** -/
theorem openCircleCount_eq (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    (hv : ∀ p ∈ U, ¬ Γ.IsVertex p) (hv' : ∀ p ∈ U, ¬ Γ'.IsVertex p)
    {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} (y : Colouring N W.toFoam)
    (hb : W.bottomPigments y = γ) (ht : W.topPigments y = γ') (hγ : IsFillable γ)
    (hγ' : IsFillable γ') {L₀ L₁ : LevelData N} (h₀ : L₀.Fits γ) (h₁ : L₁.Fits γ') (hij : i < j) :
    y.openCircleCount i j (L₀.refs i j) (L₁.refs i j) =
      arcCircleCount (fun x : InnerArcs U y i j => head W.vertex x.1.1)
          (fun x => tail W.vertex x.1.1) +
        pathCircleCount (Γ.upCrossings γ i j) (Γ'.downCrossings γ' i j) (L₀.refs i j)
          (L₁.refs i j) := by
  classical
  subst hb ht
  have ho : y.IsOpenArcs i j := SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) hγ hγ'
  obtain ⟨s₀, t₀⟩ : y.startsAt i j 0 = Γ.upCrossings (W.bottomPigments y) i j ∧
      y.endsAt i j 0 = Γ.downCrossings (W.bottomPigments y) i j :=
    W.toSlab.startsAt_endsAt_bottom y
  obtain ⟨t₁, s₁⟩ : y.endsAt i j 1 = Γ'.upCrossings (W.topPigments y) i j ∧
      y.startsAt i j 1 = Γ'.downCrossings (W.topPigments y) i j :=
    W.toSlab.endsAt_startsAt_top y
  set R₀ := L₀.refs i j
  set R₁ := L₁.refs i j
  have r₀ : IsLevelReference R₀ (y.startsAt i j 0) (y.endsAt i j 0) := by
    rw [s₀, t₀]; exact h₀.refs i j hij
  have r₁ : IsLevelReference R₁ (y.endsAt i j 1) (y.startsAt i j 1) := by
    rw [s₁, t₁]; exact h₁.refs i j hij
  have hsys := W.toSlab.isArcSystem_open ho r₀ r₁
  have off₀ : ∀ p, p ∈ y.startsAt i j 0 ∨ p ∈ y.endsAt i j 0 → p ∉ U := fun p hp hpU => by
    rw [s₀, t₀] at hp
    exact hv p hpU (hp.elim (isVertex_of_crossings fun _ => Or.inl ⟨rfl, rfl⟩)
      (isVertex_of_crossings fun _ => Or.inr ⟨rfl, rfl⟩))
  have off₁ : ∀ p, p ∈ y.startsAt i j 1 ∨ p ∈ y.endsAt i j 1 → p ∉ U := fun p hp hpU => by
    rw [s₁, t₁] at hp
    exact hv' p hpU
      (hp.elim (isVertex_of_crossings fun _ => Or.inr ⟨rfl, rfl⟩)
        (isVertex_of_crossings fun _ => Or.inl ⟨rfl, rfl⟩))
  let sR : ↥R₀ ⊕ ↥R₁ → (ℝ × ℝ) × ℝ := Sum.elim (fun r => (r.1.2, 0)) fun r => (r.1.1, 1)
  let tR : ↥R₀ ⊕ ↥R₁ → (ℝ × ℝ) × ℝ := Sum.elim (fun r => (r.1.1, 0)) fun r => (r.1.2, 1)
  have hR : ∀ r, (sR r).1 ∉ U ∧ (tR r).1 ∉ U := by
    rintro (r | r)
    · exact ⟨off₀ _ (Or.inr ((r₀.mem_down _).2 ⟨r.1, r.2, rfl⟩)),
        off₀ _ (Or.inl ((r₀.mem_up _).2 ⟨r.1, r.2, rfl⟩))⟩
    · exact ⟨off₁ _ (Or.inr ((r₁.mem_up _).2 ⟨r.1, r.2, rfl⟩)),
        off₁ _ (Or.inl ((r₁.mem_down _).2 ⟨r.1, r.2, rfl⟩))⟩
  let φ : InnerArcs U y i j ⊕ (OuterArcs U y i j ⊕ (↥R₀ ⊕ ↥R₁)) ≃
      y.PositiveSides i j ⊕ (↥R₀ ⊕ ↥R₁) :=
    (Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCompl fun x : y.PositiveSides i j => (head W.vertex x.1).1 ∈ U).sumCongr
        (Equiv.refl _))
  let sI : OuterArcs U y i j → (ℝ × ℝ) × ℝ := fun x => head W.vertex x.1.1
  let tI : OuterArcs U y i j → (ℝ × ℝ) × ℝ := fun x => tail W.vertex x.1.1
  have hφ : ∀ e, y.arcStart i j R₀ R₁ (φ e) =
        Sum.elim (fun x : InnerArcs U y i j => head W.vertex x.1.1) (Sum.elim sI sR) e ∧
      y.arcEnd i j R₀ R₁ (φ e) =
        Sum.elim (fun x : InnerArcs U y i j => tail W.vertex x.1.1) (Sum.elim tI tR) e := by
    rintro (e | e | e | e) <;>
      simp [φ, sI, tI, sR, tR, Colouring.arcStart, Colouring.arcEnd]
  have apart : ∀ (a : InnerArcs U y i j) b,
      tail W.vertex a.1.1 ≠ Sum.elim sI sR b ∧ Sum.elim tI tR b ≠ head W.vertex a.1.1 := by
    intro a b
    have hin := (head_mem_iff_tail_mem hW hU hΓ y a.1).1.1 a.2
    rcases b with b | b
    · exact ⟨fun e => b.2 (show (head W.vertex b.1.1).1 ∈ U from
          (congrArg Prod.fst e) ▸ hin),
        fun e => b.2 ((head_mem_iff_tail_mem hW hU hΓ y b.1).1.2
          (show (tail W.vertex b.1.1).1 ∈ U from (congrArg Prod.fst e).symm ▸ a.2))⟩
    · exact ⟨fun e => (hR b).1 ((congrArg Prod.fst e) ▸ hin),
        fun e => (hR b).2 ((congrArg Prod.fst e).symm ▸ a.2)⟩
  have split : y.openCircleCount i j R₀ R₁ =
      arcCircleCount (fun x : InnerArcs U y i j => head W.vertex x.1.1)
        (fun x => tail W.vertex x.1.1) + arcCircleCount (Sum.elim sI sR) (Sum.elim tI tR) :=
    (arcCircleCount_congr φ Function.injective_id (fun e => (hφ e).1) fun e => (hφ e).2).trans
      (arcCircleCount_sum apart)
  rw [split]
  congr 1
  have fine : IsArcSystem (Sum.elim sI sR) (Sum.elim tI tR) := by
    refine ⟨fun a b e => ?_, fun a b e => ?_, fun a => ?_⟩
    · exact Sum.inr_injective (φ.injective (hsys.start_injective (a₁ := φ (.inr a))
        (a₂ := φ (.inr b)) (((hφ (.inr a)).1.trans e).trans (hφ (.inr b)).1.symm)))
    · exact Sum.inr_injective (φ.injective (hsys.end_injective (a₁ := φ (.inr a))
        (a₂ := φ (.inr b)) (((hφ (.inr a)).2.trans e).trans (hφ (.inr b)).2.symm)))
    · obtain ⟨c, hc⟩ := hsys.exists_next (φ (.inr a))
      obtain ⟨c, rfl⟩ := φ.surjective c
      rw [(hφ c).1, (hφ (.inr a)).2] at hc
      rcases c with c | c
      · exact absurd hc.symm (apart c a).2
      · exact ⟨c, hc⟩
  let A := Γ.upCrossings (W.bottomPigments y) i j
  let B := Γ'.downCrossings (W.topPigments y) i j
  let sP : A ⊕ B → (ℝ × ℝ) × ℝ :=
    Sum.elim (fun p => ((p : ℝ × ℝ), 0)) fun p => ((p : ℝ × ℝ), 1)
  let tP : A ⊕ B → (ℝ × ℝ) × ℝ :=
    Sum.elim (fun p => ((p : ℝ × ℝ), 1)) fun p => ((p : ℝ × ℝ), 0)
  have hS : ∀ q, (sP q).1 ∈ y.startsAt i j (sP q).2 ∧ ((sP q).2 = 0 ∨ (sP q).2 = 1) := by
    rintro (q | q)
    · exact ⟨show (q : ℝ × ℝ) ∈ y.startsAt i j 0 from s₀ ▸ q.2, Or.inl rfl⟩
    · exact ⟨show (q : ℝ × ℝ) ∈ y.startsAt i j 1 from s₁ ▸ q.2, Or.inr rfl⟩
  have hpath : ∀ q, Relation.EqvGen (ArcStep sI tI) (sP q) (tP q) ∧
      (tP q).1 ∈ y.endsAt i j (tP q).2 := by
    intro q
    obtain ⟨⟨x, hx⟩, hz⟩ := hS q
    have hoff : (head W.vertex x.1).1 ∉ U := by
      rw [hx]
      rcases hz with e | e
      · exact off₀ _ (Or.inl ⟨x, hx.trans (by rw [e])⟩)
      · exact off₁ _ (Or.inl ⟨x, hx.trans (by rw [e])⟩)
    obtain ⟨p, z₀, z₁, -, hzz, hst, hen, hp, hxp, hpp⟩ := exists_path hW hU hΓ y ho ⟨x, hoff⟩
    change (head W.vertex x.1).1 = p at hp
    have hp' : (sP q).1 = p := by rw [← hp, hx]
    -- the path through the start begins there
    have hz₀ : (sP q).2 = z₀ := by
      have e := eq_of_eqvGen_of_source (fine.start_injective.comp Sum.inl_injective)
        (fine.end_injective.comp Sum.inl_injective) (v := head W.vertex x.1) (w := (p, z₀)) hxp
        (fun a h => Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j hz)
          (show (sP q).1 ∈ y.startsAt i j (sP q).2 from ⟨x, hx⟩)
          ⟨a.1, show tail W.vertex a.1.1 = _ from h.trans hx⟩)
        fun a h => Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j
          (hzz.imp And.left And.left)) hst ⟨a.1, h⟩
      rw [hx] at e
      exact congrArg Prod.snd e
    have hw : tP q = (p, z₁) := by
      rcases q with q | q <;> rcases hzz with ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;>
        simp only [sP, tP, Sum.elim_inl, Sum.elim_inr] at hz₀ hp' ⊢
      all_goals first
        | (norm_num at hz₀; done)
        | rw [hp']
    rw [hw, show sP q = (p, z₀) from Prod.ext hp' hz₀]
    exact ⟨hpp, hen⟩
  have hP : IsArcSystem (Sum.elim sP sR) (Sum.elim tP tR) := by
    refine ⟨Function.Injective.sumElim ?_ (fine.start_injective.comp Sum.inr_injective) ?_,
      Function.Injective.sumElim ?_ (fine.end_injective.comp Sum.inr_injective) ?_, ?_⟩
    · rintro (a | a) (b | b) e <;> simp [sP] at e
      exacts [congrArg Sum.inl (Subtype.ext e), congrArg Sum.inr (Subtype.ext e)]
    · intro q r e
      obtain ⟨x, hx⟩ := (hS q).1
      obtain ⟨hm, -⟩ := hS q
      rw [show sP q = sR r from e] at hm
      rcases r with r | r
      · exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j (Or.inl rfl)) hm
          ((r₀.mem_down _).2 ⟨r.1, r.2, rfl⟩)
      · exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j (Or.inr rfl)) hm
          ((r₁.mem_up _).2 ⟨r.1, r.2, rfl⟩)
    · rintro (a | a) (b | b) e <;> simp [tP] at e
      exacts [congrArg Sum.inl (Subtype.ext e), congrArg Sum.inr (Subtype.ext e)]
    · intro q r e
      have hm := (hpath q).2
      rw [show tP q = tR r from e] at hm
      rcases r with r | r
      · exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j (Or.inl rfl))
          ((r₀.mem_up _).2 ⟨r.1, r.2, rfl⟩) hm
      · exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j (Or.inr rfl))
          ((r₁.mem_down _).2 ⟨r.1, r.2, rfl⟩) hm
    rintro (q | r | r)
    · rcases q with q | q
      · obtain ⟨r, hr, he⟩ := (r₁.mem_up _).1 (hpath (.inl q)).2
        exact ⟨.inr (.inr ⟨r, hr⟩), Prod.ext he rfl⟩
      · obtain ⟨r, hr, he⟩ := (r₀.mem_down _).1 (hpath (.inr q)).2
        exact ⟨.inr (.inl ⟨r, hr⟩), Prod.ext he rfl⟩
    · exact ⟨.inl (.inl ⟨r.1.1, (Set.ext_iff.1 s₀ _).1 ((r₀.mem_up _).2 ⟨r.1, r.2, rfl⟩)⟩), rfl⟩
    · exact ⟨.inl (.inr ⟨r.1.2, (Set.ext_iff.1 s₁ _).1 ((r₁.mem_down _).2 ⟨r.1, r.2, rfl⟩)⟩), rfl⟩
  have hfin : ∀ z : ℝ, (y.startsAt i j z).Finite := fun z =>
    (Set.finite_range fun x : y.PositiveSides i j => (head W.vertex x.1).1).subset
      fun p ⟨x, hx⟩ => ⟨x, congrArg Prod.fst hx⟩
  have : Finite A := (show A.Finite from by simp only [A, ← s₀]; exact hfin 0).to_subtype
  have : Finite B := (show B.Finite from by simp only [B, ← s₁]; exact hfin 1).to_subtype
  refine arcCircleCount_contract fine hP (fun q => (hpath q).1) (fun q a e => ?_) (fun q a e => ?_)
    (fun q e => ?_) fun a => ?_
  · exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j (hS q).2) (hS q).1 ⟨a.1, e⟩
  · exact Set.disjoint_left.1 (W.toSlab.disjoint_startsAt_endsAt y i j
      (show (tP q).2 = 0 ∨ (tP q).2 = 1 by rcases q with q | q <;> simp [tP])) ⟨a.1, e⟩ (hpath q).2
  · rcases q with q | q <;> norm_num [sP, tP] at e
  obtain ⟨p, z₀, z₁, -, hzz, hst, -, -, hap, -⟩ := exists_path hW hU hΓ y ho a
  rcases hzz with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨.inl ⟨p, s₀ ▸ hst⟩, hap⟩
  · exact ⟨.inr ⟨p, s₁ ▸ hst⟩, hap⟩

section Match

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {δ : Fin Δ.numEdges → Finset (Fin N)} {δ' : Fin Δ'.numEdges → Finset (Fin N)}

/-- A positive binding over the disc has one with the same ends in the other context. -/
theorem IsContext.exists_innerArc (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam}
    {y' : Colouring N V.toFoam} (hb : W.bottomPigments y = γ) (hb' : V.bottomPigments y' = δ)
    (htw : IsTwinColouring U y y') (x : InnerArcs U y i j) :
    ∃ x' : InnerArcs U y' i j, head V.vertex x'.1.1 = head W.vertex x.1.1 ∧
      tail V.vertex x'.1.1 = tail W.vertex x.1.1 := by
  classical
  have L := C.looksAlike hW hV
  obtain ⟨⟨d, ⟨⟨hbind, ht₁, ht₂⟩, hcases⟩, hpos⟩, hxU⟩ := x
  have hd : IsThick W.vertex W.prev d := ⟨hbind, ht₁, ht₂⟩
  obtain ⟨hl₀, hl₁, hl₂, hall⟩ := Foam.sidesAlong_of_binding (F := W.toFoam) hbind
  have ea : edge W.vertex (W.prev d) = edge W.vertex d := Foam.edge_prev hbind
  have eb : edge W.vertex (W.prev (W.prev d)) = edge W.vertex d :=
    (Foam.edge_prev (Foam.isBinding_prev hbind)).trans ea
  have cyc : W.prev (W.prev (W.prev d)) = d := (W.toFoam.prev_of_binding d hbind).2.2
  obtain ⟨s, hs, hsl⟩ : ∃ s, edge W.vertex s = edge W.vertex d ∧ IsLocal U W s.1 :=
    (exists_local_or_upright L.walls L.strict L.arcs y hbind).resolve_right
      fun ⟨p, hp, _, h₂⟩ => hp (h₂ ▸ hxU)
  obtain ⟨s', hs', -⟩ := L.exists_twin hsl
  have hsb : IsBinding W.vertex s := by
    change (sidesAlong W.vertex s).card = 3
    rw [Foam.sidesAlong_congr (F := W.toFoam) hs]
    exact hbind
  obtain ⟨hsb', ca, cb⟩ := C.corresponds_prev hW hV y hsl hs' hsb
  obtain ⟨hfwd, -, hone⟩ := L.exists_corresponds y hsl hs'
  have e₁ : edge V.vertex (V.prev s') = edge V.vertex s' := Foam.edge_prev hsb'
  have e₂ : edge V.vertex (V.prev (V.prev s')) = edge V.vertex s' :=
    (Foam.edge_prev (Foam.isBinding_prev hsb')).trans e₁
  have c₃ : V.prev (V.prev (V.prev s')) = s' := (V.toFoam.prev_of_binding s' hsb').2.2
  have cs : Corresponds U W V s s' := Or.inl ⟨hsl, hs'⟩
  -- the matching goes round with the edge
  obtain ⟨d', he', cd, cp, cpp⟩ : ∃ d', edge V.vertex d' = edge V.vertex s' ∧
      Corresponds U W V d d' ∧ Corresponds U W V (W.prev d) (V.prev d') ∧
      Corresponds U W V (W.prev (W.prev d)) (V.prev (V.prev d')) := by
    have hm : s ∈ ({d, W.prev d, W.prev (W.prev d)} : Finset W.toFoam.Side) :=
      hall ▸ Foam.mem_sidesAlong.2 hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨s', rfl, cs, ca, cb⟩
    · refine ⟨_, e₂, ?_, ?_, ?_⟩
      · rw [cyc] at cb; exact cb
      · rw [c₃]; exact cs
      · rw [c₃]; exact ca
    · refine ⟨_, e₁, ?_, ?_, ?_⟩
      · rw [cyc] at ca; exact ca
      · rw [cyc] at cb; exact cb
      · rw [c₃]; exact cs
  have hb'd : IsBinding V.vertex d' := by
    change (sidesAlong V.vertex d').card = 3
    rw [Foam.sidesAlong_congr (F := V.toFoam) he']
    exact hsb'
  have ea' : edge V.vertex (V.prev d') = edge V.vertex s' := (Foam.edge_prev hb'd).trans he'
  have eb' : edge V.vertex (V.prev (V.prev d')) = edge V.vertex s' :=
    (Foam.edge_prev (Foam.isBinding_prev hb'd)).trans ea'
  obtain ⟨n₀, n₁, n₂, -⟩ := Foam.sidesAlong_of_binding (F := V.toFoam) hb'd
  have th := fun {u : W.toFoam.Side} {u' : V.toFoam.Side} (h : edge W.vertex u = edge W.vertex d)
      (h' : edge V.vertex u' = edge V.vertex s') (hc : Corresponds U W V u u') =>
    (hone u u u' u' (h.trans hs.symm) (h.trans hs.symm) h' h' hc hc).2
  have hthick : IsThick V.vertex V.prev d' := by
    obtain ⟨dV, ⟨hdV, hde⟩, -⟩ := Foam.existsUnique_thick (F := V.toFoam) hb'd
    obtain ⟨rfl, -⟩ := eq_thick_of_sum (F := V.toFoam) hdV hde.symm
      (a := V.prev d') (b := V.prev (V.prev d')) (ea'.trans (he'.symm.trans hde.symm))
      (eb'.trans (he'.symm.trans hde.symm)) n₀.symm n₁.symm n₂.symm (by
        rw [th rfl he' cd, th ea ea' cp, th eb eb' cpp]
        exact W.toFoam.flow d hd)
    exact hdV
  have pig : ∀ {u : W.toFoam.Side} {u' : V.toFoam.Side}, edge W.vertex u = edge W.vertex d →
      edge V.vertex u' = edge V.vertex s' → Corresponds U W V u u' →
      y'.pigments u'.1 = y.pigments u.1 := fun {u u'} h h' hc =>
    eq_of_corresponds L (hb' ▸ FoamBetween.isColouring_bottomPigments V y') C.colours hb
      (fun a a' ha haa => htw a.1 a'.1 ha (exists_rotate_of_isTwin haa))
      (fun t e ho => by rw [pigments_of_isOver L.walls' y' ho, hb'])
      hsl hs' (h.trans hs.symm) h' hc
  have hends : tail V.vertex d' = tail W.vertex d ∧ head V.vertex d' = head W.vertex d := by
    rcases cd with ⟨-, ht⟩ | ⟨hdl, hdl'⟩
    · exact ⟨ht.1, ht.2.1⟩
    rcases cp with ⟨-, ht⟩ | ⟨hpl, hpl'⟩
    · obtain ⟨a₁, a₂, -, -⟩ := Foam.ends_of_thick hd
      obtain ⟨b₁, b₂, -, -⟩ := Foam.ends_of_thick hthick
      exact ⟨by rw [← b₂, ht.2.1, a₂], by rw [← b₁, ht.1, a₁]⟩
    -- two walls would be one
    exact absurd ((hone d (W.prev d) d' d' hs.symm (ea.trans hs.symm) he' he'
      (Or.inr ⟨hdl, hdl'⟩) (Or.inr ⟨hpl, hdl'⟩)).1.2 rfl).symm hl₀
  refine ⟨⟨⟨d', ⟨hthick, ?_⟩, ?_⟩, ?_⟩, hends.2, hends.1⟩
  · rw [pig ea ea' cp, pig eb eb' cpp]
    exact hcases
  · rw [Colouring.IsPositiveSide, pig ea ea' cp, pig eb eb' cpp]
    exact hpos
  · show (head V.vertex d').1 ∈ U
    rw [hends.2]
    exact hxU

/-- **The circles over the disc are equally many in the two contexts.** -/
theorem IsContext.innerCircleCount_eq (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam}
    {y' : Colouring N V.toFoam} (hb : W.bottomPigments y = γ) (ht : W.topPigments y = γ')
    (hb' : V.bottomPigments y' = δ) (ht' : V.topPigments y' = δ')
    (htw : IsTwinColouring U y y') :
    arcCircleCount (fun x : InnerArcs U y' i j => head V.vertex x.1.1)
        (fun x => tail V.vertex x.1.1) =
      arcCircleCount (fun x : InnerArcs U y i j => head W.vertex x.1.1)
        (fun x => tail W.vertex x.1.1) := by
  have hi : Function.Injective fun x : InnerArcs U y i j => head W.vertex x.1.1 :=
    (SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) (y := y) (i := i) (j := j)
      (show IsFillable (W.bottomPigments y) by rw [hb]; exact C.fillable)
      (show IsFillable (W.topPigments y) by rw [ht]; exact C.fillableTop)).start_injective.comp
      Subtype.val_injective
  have hi' : Function.Injective fun x : InnerArcs U y' i j => head V.vertex x.1.1 :=
    (SlabFoam.isOpenArcs_of_fillable (W := V.toSlab) (y := y') (i := i) (j := j)
      (show IsFillable (V.bottomPigments y') by rw [hb']; exact C.fillable')
      (show IsFillable (V.topPigments y') by rw [ht']; exact C.fillableTop')).start_injective.comp
      Subtype.val_injective
  choose f hf using C.exists_innerArc (i := i) (j := j) hW hV hb hb' htw
  have hbij : Function.Bijective f :=
    ⟨fun a b e => hi ((hf a).1.symm.trans ((congrArg (fun x => head V.vertex x.1.1) e).trans
      (hf b).1)), fun b => by
      obtain ⟨a, ha, -⟩ := C.symm.exists_innerArc (i := i) (j := j) hV hW hb' hb htw.symm b
      exact ⟨a, hi' ((hf a).1.trans ha)⟩⟩
  exact arcCircleCount_congr (Equiv.ofBijective f hbij) (f := id) Function.injective_id
    (fun e => (hf e).1) fun e => (hf e).2

/-- **The parity of the circles moves by a number of the contexts.** -/
theorem IsPlainContext.exists_circleShift (C : IsPlainContext U γ γ' δ δ') {L₀ L₁ M₀ M₁ : LevelData N}
    (h₀ : L₀.Fits γ) (h₁ : L₁.Fits γ') (k₀ : M₀.Fits δ) (k₁ : M₁.Fits δ') (hij : i < j) :
    ∃ n : ℕ, ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ'),
      T.IsRealizedBy U W → T.IsRealizedBy U V →
      ∀ (y : Colouring N W.toFoam) (y' : Colouring N V.toFoam),
        W.bottomPigments y = γ → W.topPigments y = γ' → V.bottomPigments y' = δ →
        V.topPigments y' = δ' → IsTwinColouring U y y' →
          Even (y.openCircleCount i j (L₀.refs i j) (L₁.refs i j) +
            y'.openCircleCount i j (M₀.refs i j) (M₁.refs i j) + n) := by
  refine ⟨pathCircleCount (Γ.upCrossings γ i j) (Γ'.downCrossings γ' i j) (L₀.refs i j)
      (L₁.refs i j) + pathCircleCount (Δ.upCrossings δ i j) (Δ'.downCrossings δ' i j)
        (M₀.refs i j) (M₁.refs i j), fun T W V hW hV y y' hb ht hb' ht' htw => ?_⟩
  rw [openCircleCount_eq (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hW) C.strict C.arcs
      (C.crossingless Γ (by simp)) (C.crossingless Γ' (by simp)) y hb ht C.fillable C.fillableTop
      h₀ h₁ hij,
    openCircleCount_eq (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hV) C.strict C.arcs'
      (C.crossingless Δ (by simp)) (C.crossingless Δ' (by simp)) y' hb' ht' C.fillable'
      C.fillableTop' k₀ k₁ hij,
    C.toIsContext.innerCircleCount_eq hW hV hb ht hb' ht' htw]
  exact ⟨arcCircleCount (fun x : InnerArcs U y i j => head W.vertex x.1.1)
    (fun x => tail W.vertex x.1.1) + pathCircleCount (Γ.upCrossings γ i j)
      (Γ'.downCrossings γ' i j) (L₀.refs i j) (L₁.refs i j) +
    pathCircleCount (Δ.upCrossings δ i j) (Δ'.downCrossings δ' i j) (M₀.refs i j) (M₁.refs i j),
    by ring⟩

end Match

end FloerLinks.Locality

end
