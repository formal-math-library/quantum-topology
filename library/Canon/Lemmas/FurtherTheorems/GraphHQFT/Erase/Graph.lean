/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Splice

/-!
# Graphs without one coupon

A coupon with one slot in a graph with cut arcs is erased: the two arcs at this coupon are spliced
to one.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable`: coupons that can be erased.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.erase`: the graph without this coupon.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The first input, or output, of a coupon. -/
def first (D : Fin Γ.coupons) : Γ.Arc :=
  ⟨D, ⟨0, Γ.size_pos D⟩⟩

/-- The arc that ends at the first output of a coupon. -/
def above (D : Fin Γ.coupons) : Γ.Arc :=
  Γ.perm.symm (Γ.first D)

theorem perm_above (D : Fin Γ.coupons) : Γ.perm (Γ.above D) = Γ.first D :=
  Γ.perm.apply_symm_apply _

open scoped Classical in
theorem swap_perm_first (D : Fin Γ.coupons) :
    (Equiv.swap (Γ.first D) (Γ.perm (Γ.first D)) * Γ.perm) (Γ.first D) = Γ.first D :=
  Equiv.swap_apply_right _ _

/-- The part of a coupon between an input and the output above it. -/
def port (a : Γ.Arc) (p : ℝ × ℝ × ℝ) : W.W :=
  Γ.coupon a.1 (portPlace (Γ.size a.1) a.2 p.1, p.2)

theorem portPlace_mem_box (a : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (portPlace (Γ.size a.1) a.2 p.1, p.2) ∈ box :=
  ⟨FurtherTheory.GraphHQFT.RibbonGraph.portPlace_mem _ hp.1, hp.2⟩

theorem isThick_port (a : Γ.Arc) : IsThick W ∅ (Γ.port a) := by
  have hn : (1 : ℝ) ≤ Γ.size a.1 := by exact_mod_cast Γ.size_pos a.1
  have e : (fun p : ℝ × ℝ × ℝ => (portPlace (Γ.size a.1) a.2 p.1, p.2)) =
      FurtherTheory.GraphHQFT.subBox ((4 * ((a.2 : ℕ) : ℝ) + 1) / (4 * (Γ.size a.1 : ℝ) - 1))
        (1 / (4 * (Γ.size a.1 : ℝ) - 1)) 0 1 := by
    funext p
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [portPlace, FurtherTheory.GraphHQFT.subBox]
      ring
    · simp [FurtherTheory.GraphHQFT.subBox]
  have h := (Γ.isThick_coupon a.1).comp_subBox (F' := ∅)
    (a := (4 * ((a.2 : ℕ) : ℝ) + 1) / (4 * (Γ.size a.1 : ℝ) - 1))
    (b := 1 / (4 * (Γ.size a.1 : ℝ) - 1)) (c := 0) (d := 1)
    (by rw [mul_one]; exact one_div_pos.2 (by linarith))
    (by rw [← e]; exact fun p hp => Γ.portPlace_mem_box a hp) isOpen_univ (subset_univ _)
    fun p _ => by simp [within]
  rwa [← e] at h

/-- The coupons other than `D`. -/
def keep (D : Fin Γ.coupons) : Fin (Γ.coupons - 1) ≃ {c : Fin Γ.coupons // c ≠ D} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq])).symm

open scoped Classical in
/-- The place of the coupon `D` on the arc that consists of the two arcs at this coupon. -/
def place (D : Fin Γ.coupons) (e : Bool) : Option Bool :=
  if Γ.above D ∈ Γ.cut ∨ Γ.first D ∈ Γ.cut then none else some e

/-- The coupon `D` can be erased: it has one slot, its arcs are different, and the lower arc
(`e = false`) or the upper arc (`e = true`) is not cut. -/
structure IsErasable (D : Fin Γ.coupons) (e : Bool) : Prop where
  size_eq : Γ.size D = 1
  above_ne : Γ.above D ≠ Γ.first D
  notMem_cut : cond e (Γ.above D) (Γ.first D) ∉ Γ.cut

variable {Γ} {D : Fin Γ.coupons} {e : Bool} (h : Γ.IsErasable D e)

namespace IsErasable

include h

theorem eq_first {a : Γ.Arc} (ha : a.1 = D) : a = Γ.first D := by
  obtain ⟨c, i⟩ := a
  subst ha
  have hs : Γ.size c = 1 := h.size_eq
  exact congrArg (Sigma.mk c) (Fin.ext (by simp only; omega))

theorem above_fst_ne : (Γ.above D).1 ≠ D :=
  fun ha => h.above_ne (h.eq_first ha)

theorem perm_first_fst_ne : (Γ.perm (Γ.first D)).1 ≠ D := fun ha =>
  h.above_ne (Γ.perm.injective ((Γ.perm_above D).trans (h.eq_first ha).symm))

/-- The arcs other than the one below the coupon `D`, by the coupons other than `D`. -/
def keepArc : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c)) ≃
    {a : Γ.Arc // a ≠ Γ.first D} where
  toFun b := ⟨⟨Γ.keep D b.1, b.2⟩, fun hb => (Γ.keep D b.1).2 (congrArg Sigma.fst hb)⟩
  invFun a := ⟨(Γ.keep D).symm ⟨a.1.1, fun ha => a.2 (h.eq_first ha)⟩,
    a.1.2.cast (by rw [Equiv.apply_symm_apply])⟩
  left_inv b := Sigma.ext (by simp) (by
    rw [Fin.heq_ext_iff (by simp)]
    rfl)
  right_inv a := Subtype.ext (Sigma.ext (by simp) (by
    rw [Fin.heq_ext_iff (by simp)]
    rfl))

open scoped Classical in
/-- The place at which an arc ends when the coupon `D` is erased. -/
def restPerm : Equiv.Perm ((c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) :=
  h.keepArc.symm.permCongr <|
    (Equiv.swap (Γ.first D) (Γ.perm (Γ.first D)) * Γ.perm).subtypePerm fun _ =>
      not_congr ⟨fun ha => (Equiv.injective _) (ha.trans (Γ.swap_perm_first D).symm),
        fun ha => ha ▸ Γ.swap_perm_first D⟩

theorem restPerm_of_eq {b} (hb : (h.keepArc b : Γ.Arc) = Γ.above D) :
    (h.keepArc (h.restPerm b) : Γ.Arc) = Γ.perm (Γ.first D) := by
  simp [restPerm, hb, Γ.perm_above]

theorem restPerm_of_ne {b} (hb : (h.keepArc b : Γ.Arc) ≠ Γ.above D) :
    (h.keepArc (h.restPerm b) : Γ.Arc) = Γ.perm (h.keepArc b) := by
  have h₁ : Γ.perm (h.keepArc b) ≠ Γ.first D := fun hb' =>
    hb (Γ.perm.injective (hb'.trans (Γ.perm_above D).symm))
  have h₂ : Γ.perm (h.keepArc b) ≠ Γ.perm (Γ.first D) := fun hb' =>
    (h.keepArc b).2 (Γ.perm.injective hb')
  simp [restPerm, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem exists_spliced (m : Option Bool) : ∃ f, IsThick W
    ({i | Γ.above D ∈ Γ.cut ∧ i = true} ∪ {i | Γ.first D ∈ Γ.cut ∧ i = false}) f ∧
    ∀ p ∈ column, f p = threeBoxes (Γ.arc (Γ.above D) true) (Γ.port (Γ.first D))
      (Γ.arc (Γ.first D) false) (lift (spliceHeight m) p) := by
  have h₁ := Γ.arc_end (Γ.above D)
  rw [Γ.perm_above] at h₁
  refine exists_splice (Γ.isThick_arc _ true) (Γ.isThick_port _) (Γ.isThick_arc _ false) (by simp)
    (by simp) h₁ (Γ.arc_start _) (fun p hp q hq hpq => ?_) (fun p hp q hq hpq => ?_)
    (Γ.arc_disjoint _ _ _ _ h.above_ne) m
  · rcases Γ.arc_coupon _ _ _ p hp _ (Γ.portPlace_mem_box _ hq) hpq with h' | h'
    exacts [(h.above_fst_ne h'.2.1.symm).elim, h'.1]
  · rcases Γ.arc_coupon _ _ _ p hp _ (Γ.portPlace_mem_box _ hq) hpq with h' | h'
    exacts [h'.1, (h.perm_first_fst_ne h'.2.1.symm).elim]

/-- The arc that consists of the two arcs at the coupon `D`. -/
def spliced : ℝ × ℝ × ℝ → W.W :=
  (h.exists_spliced (Γ.place D e)).choose

theorem isThick_spliced : IsThick W
    ({i | Γ.above D ∈ Γ.cut ∧ i = true} ∪ {i | Γ.first D ∈ Γ.cut ∧ i = false}) h.spliced :=
  (h.exists_spliced _).choose_spec.1

theorem spliced_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ column) : h.spliced p =
    threeBoxes (Γ.arc (Γ.above D) true) (Γ.port (Γ.first D)) (Γ.arc (Γ.first D) false)
      (lift (spliceHeight (Γ.place D e)) p) :=
  (h.exists_spliced _).choose_spec.2 p hp

/-- Near its upper end the spliced arc is the upper arc. -/
theorem spliced_of_ge {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (ht : 7 / 8 ≤ p.2.1) :
    h.spliced p = Γ.arc (Γ.above D) true p := by
  rw [h.spliced_eq hp, lift, spliceHeight_of_ge (by
    generalize Γ.place D e = m
    rcases m with _ | _ | _ <;> norm_num [spliceEnd] <;> linarith), threeBoxes,
    if_pos (by simp only; linarith)]
  refine congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl))
  simp [lift]

/-- Near its lower end the spliced arc is the lower arc. -/
theorem spliced_of_le {p : ℝ × ℝ × ℝ} (hp : p ∈ column) (ht : p.2.1 ≤ 1 / 8) :
    h.spliced p = Γ.arc (Γ.first D) false p := by
  rw [h.spliced_eq hp, lift, spliceHeight_of_le (by
    generalize Γ.place D e = m
    rcases m with _ | _ | _ <;> norm_num [spliceStart] <;> linarith), threeBoxes,
    if_neg (by simp only; linarith), if_neg (by simp only; linarith)]
  refine congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [lift]
  ring

/-- The spliced arc runs along the old arcs and through the coupon. -/
theorem exists_spliced_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (∃ t ∈ Icc (0 : ℝ) 1, h.spliced p = Γ.arc (Γ.above D) true (p.1, t, p.2.2) ∧
      (t = 1 → p.2.1 = 1)) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, h.spliced p = Γ.port (Γ.first D) (p.1, t, p.2.2)) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, h.spliced p = Γ.arc (Γ.first D) false (p.1, t, p.2.2) ∧
      (t = 0 → p.2.1 = 0) := by
  rw [h.spliced_eq ⟨hp.1, trivial, hp.2.2⟩]
  refine (exists_threeBoxes (spliceHeight_mem _ hp.2.1)).imp (fun ⟨t, ht, e, h'⟩ => ⟨t, ht, e,
    fun h₁ => ?_⟩) (Or.imp_right fun ⟨t, ht, e, h'⟩ => ⟨t, ht, e, fun h₀ => ?_⟩)
  · exact (strictMono_spliceHeight _).injective ((h' h₁).trans (spliceHeight_one _).symm)
  · exact (strictMono_spliceHeight _).injective ((h' h₀).trans (spliceHeight_zero _).symm)

/-- The old arc at the start (`false`) or at the end (`true`) of an arc of the graph without the
coupon `D`. -/
def old (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) (i : Bool) : Γ.Arc :=
  cond i (Γ.perm.symm (h.keepArc (h.restPerm b))) (h.keepArc b)

theorem old_true_of_eq {b} (hb : h.old b false = Γ.above D) : h.old b true = Γ.first D :=
  (Γ.perm.symm_apply_eq).2 (h.restPerm_of_eq hb)

theorem old_true_of_ne {b} (hb : h.old b false ≠ Γ.above D) : h.old b true = h.old b false :=
  (Γ.perm.symm_apply_eq).2 (h.restPerm_of_ne hb)

open scoped Classical in
/-- The thickened arcs of the graph without the coupon `D`. -/
def restArc (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) (i : Bool) :
    ℝ × ℝ × ℝ → W.W :=
  if h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut then h.spliced else Γ.arc (h.old b i) i

/-- The arcs that are cut when the coupon `D` is erased. -/
def restCut : Set ((c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) :=
  {b | h.old b false ∈ Γ.cut ∨ h.old b true ∈ Γ.cut}

variable {b b' : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))} {i j : Bool}

theorem restArc_of_mem (hb : h.old b false = Γ.above D) (hi : h.old b i ∉ Γ.cut) :
    h.restArc b i = h.spliced :=
  if_pos ⟨hb, hi⟩

theorem restArc_of_mem_cut (hi : h.old b i ∈ Γ.cut) : h.restArc b i = Γ.arc (h.old b i) i :=
  if_neg fun hb => hb.2 hi

theorem restArc_of_ne (hb : h.old b false ≠ Γ.above D) : h.restArc b i = Γ.arc (h.old b i) i :=
  if_neg fun hb' => hb hb'.1

/-- The two arcs at the coupon `D` are not both cut. -/
theorem old_notMem_cut (hb : h.old b false = Γ.above D) (hi : h.old b i ∈ Γ.cut) :
    h.old b (!i) ∉ Γ.cut := by
  have h₁ := h.old_true_of_eq hb
  have h₂ := h.notMem_cut
  cases i <;> cases e <;> simp only [Bool.not_true, Bool.not_false, cond_true, cond_false, h₁, hb]
    at hi h₂ ⊢
  exacts [h₂, (h₂ hi).elim, (h₂ hi).elim, h₂]

theorem isThick_restArc (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) (i : Bool) :
    IsThick W {j | b ∈ h.restCut ∧ j = i} (h.restArc b i) := by
  by_cases hb : h.old b false = Γ.above D
  · have h₁ := h.old_true_of_eq hb
    by_cases hi : h.old b i ∈ Γ.cut
    · rw [h.restArc_of_mem_cut hi]
      have hr : b ∈ h.restCut := by cases i; exacts [.inl hi, .inr hi]
      simpa [hr, hi] using Γ.isThick_arc (h.old b i) i
    · rw [h.restArc_of_mem hb hi]
      convert h.isThick_spliced using 1
      ext j
      simp only [restCut, mem_ofPred, mem_union]
      cases i <;> simp only [h₁, hb] at hi ⊢ <;> simp [hi]
  · rw [h.restArc_of_ne hb]
    have hr : b ∈ h.restCut ↔ h.old b i ∈ Γ.cut := by
      have := h.old_true_of_ne hb
      cases i <;> simp [restCut, this]
    simpa [hr] using Γ.isThick_arc (h.old b i) i

theorem old_false_ne (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) :
    h.old b false ≠ Γ.first D :=
  (h.keepArc b).2

theorem perm_old_true (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) :
    Γ.perm (h.old b true) = h.keepArc (h.restPerm b) :=
  Γ.perm.apply_symm_apply _

theorem old_ne (hb : b ≠ b') (i j : Bool) : h.old b i ≠ h.old b' j := by
  have h₀ : h.old b false ≠ h.old b' false := fun e =>
    hb (h.keepArc.injective (Subtype.ext e))
  have key : ∀ {b b'} (_ : h.old b false ≠ h.old b' false), h.old b false ≠ h.old b' true := by
    intro b b' h₀ e
    by_cases hb' : h.old b' false = Γ.above D
    · exact h.old_false_ne b (e.trans (h.old_true_of_eq hb'))
    · exact h₀ (e.trans (h.old_true_of_ne hb'))
  cases i <;> cases j
  · exact h₀
  · exact key h₀
  · exact (key h₀.symm).symm
  · exact fun e => hb (h.restPerm.injective (h.keepArc.injective (Subtype.ext
      (Γ.perm.symm.injective e))))

/-- The points of an arc of the graph without the coupon `D` are on old arcs or on the coupon. -/
theorem exists_restArc_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (∃ j k, ∃ q ∈ box, h.restArc b i p = Γ.arc (h.old b j) k q) ∨
      h.old b false = Γ.above D ∧ ∃ q ∈ box, h.restArc b i p = Γ.coupon D q := by
  by_cases hb : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
  · rw [h.restArc_of_mem hb.1 hb.2]
    rcases h.exists_spliced_eq hp with ⟨t, ht, e, -⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e, -⟩
    · exact .inl ⟨false, true, (p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, by rw [e, hb.1]⟩
    · exact .inr ⟨hb.1, _, Γ.portPlace_mem_box (Γ.first D) (p := (p.1, t, p.2.2))
        ⟨hp.1, ht, hp.2.2⟩, e⟩
    · exact .inl ⟨true, false, (p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, by
        rw [e, h.old_true_of_eq hb.1]⟩
  · exact .inl ⟨i, i, p, hp, congrFun (if_neg hb) p⟩

theorem disjoint_restArc (hb : b ≠ b') (i j : Bool) :
    Disjoint (h.restArc b i '' box) (h.restArc b' j '' box) := by
  have key : ∀ {b b'} (_ : b ≠ b') (_ : h.old b false = Γ.above D) (k : Bool) {p q : ℝ × ℝ × ℝ}
      (_ : p ∈ box) (_ : q ∈ box) (l : Bool), Γ.coupon D p ≠ Γ.arc (h.old b' k) l q := by
    intro b b' hb h₀ k p q hp hq l e
    have h₁ : h.old b' false ≠ Γ.above D := fun h₁ => h.old_ne hb false false (h₀.trans h₁.symm)
    have h₂ : h.old b' k = h.old b' false := by cases k; exacts [rfl, h.old_true_of_ne h₁]
    rcases Γ.arc_coupon _ _ _ q hq p hp e.symm with h' | h'
    · exact h.old_false_ne b' (h₂.symm.trans (h.eq_first h'.2.1.symm))
    · refine h₁ (h₂.symm.trans (Γ.perm.injective ?_))
      exact (h.eq_first h'.2.1.symm).trans (Γ.perm_above D).symm
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  rcases h.exists_restArc_eq (b := b) (i := i) hp with ⟨k, l, p', hp', e₁⟩ | ⟨h₁, p', hp', e₁⟩ <;>
    rcases h.exists_restArc_eq (b := b') (i := j) hq with ⟨k', l', q', hq', e₂⟩ | ⟨h₂, q', hq', e₂⟩
  · exact (Γ.arc_disjoint _ _ l l' (h.old_ne hb k k')).ne_of_mem (mem_image_of_mem _ hp')
      (mem_image_of_mem _ hq') (e₁.symm.trans (e.symm.trans e₂))
  · exact key hb.symm h₂ k hq' hp' l (e₂.symm.trans (e.trans e₁))
  · exact key hb h₁ k' hp' hq' l' (e₁.symm.trans (e.symm.trans e₂))
  · exact h.old_ne hb false false (h₁.trans h₂.symm)

/-- The arc through the place of the coupon `D` is disjoint from the other part of a cut arc. -/
theorem disjoint_spliced (hb : h.old b false = Γ.above D) (hi : h.old b i ∈ Γ.cut) :
    Disjoint (Γ.arc (h.old b i) i '' box) (h.spliced '' box) := by
  have h₁ := h.old_true_of_eq hb
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have hp' := mem_image_of_mem (Γ.arc (h.old b i) i) hp
  rcases h.exists_spliced_eq hq with ⟨t, ht, e', -⟩ | ⟨t, ht, e'⟩ | ⟨t, ht, e', -⟩
  · have hq' := mem_image_of_mem (Γ.arc (Γ.above D) true)
      (show (q.1, t, q.2.2) ∈ box from ⟨hq.1, ht, hq.2.2⟩)
    rw [← e', e] at hq'
    cases i
    · rw [hb] at hp' hq' hi
      exact disjoint_left.1 (Γ.cut_disjoint _ hi) hp' hq'
    · rw [h₁] at hp' hq' hi
      exact disjoint_left.1 (Γ.arc_disjoint _ _ _ _ h.above_ne) hq' hp'
  · have hq' := Γ.portPlace_mem_box (Γ.first D) (p := (q.1, t, q.2.2)) ⟨hq.1, ht, hq.2.2⟩
    rcases Γ.arc_coupon _ _ _ p hp _ hq' (e.symm.trans e') with ⟨-, h', hc⟩ | ⟨-, h', hc⟩
    · cases i
      · exact h.above_fst_ne (hb ▸ h'.symm)
      · exact Bool.noConfusion (hc hi)
    · cases i
      · exact Bool.noConfusion (hc hi)
      · exact h.perm_first_fst_ne (h₁ ▸ h'.symm)
  · have hq' := mem_image_of_mem (Γ.arc (Γ.first D) false)
      (show (q.1, t, q.2.2) ∈ box from ⟨hq.1, ht, hq.2.2⟩)
    rw [← e', e] at hq'
    cases i
    · rw [hb] at hp' hq' hi
      exact disjoint_left.1 (Γ.arc_disjoint _ _ _ _ h.above_ne) hp' hq'
    · rw [h₁] at hp' hq' hi
      exact disjoint_left.1 (Γ.cut_disjoint _ hi) hq' hp'

theorem disjoint_restArc_of_mem (hb : b ∈ h.restCut) :
    Disjoint (h.restArc b false '' box) (h.restArc b true '' box) := by
  by_cases h₀ : h.old b false = Γ.above D
  · rcases hb with hb | hb
    · rw [h.restArc_of_mem_cut hb, h.restArc_of_mem (i := true) h₀ (h.old_notMem_cut h₀ hb)]
      exact h.disjoint_spliced h₀ hb
    · rw [h.restArc_of_mem_cut hb, h.restArc_of_mem (i := false) h₀ (h.old_notMem_cut h₀ hb)]
      exact (h.disjoint_spliced h₀ hb).symm
  · have h₁ := h.old_true_of_ne h₀
    rw [h.restArc_of_ne h₀, h.restArc_of_ne h₀, h₁]
    exact Γ.cut_disjoint _ (by simpa [restCut, h₁] using hb)

theorem restArc_coupon (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) (i : Bool)
    (c : Fin (Γ.coupons - 1)) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (e : h.restArc b i p = Γ.coupon (Γ.keep D c) q) :
    (p.2.1 = 1 ∧ c = b.1 ∧ (b ∈ h.restCut → i = false)) ∨
      (p.2.1 = 0 ∧ c = (h.restPerm b).1 ∧ (b ∈ h.restCut → i = true)) := by
  have hc₀ : ∀ {a : Γ.Arc}, (Γ.keep D c : Fin Γ.coupons) = a.1 → a = h.old b false → c = b.1 :=
    fun ha hb => (Γ.keep D).injective (Subtype.ext (ha.trans (congrArg Sigma.fst hb)))
  have hc₁ : ∀ {a : Γ.Arc}, (Γ.keep D c : Fin Γ.coupons) = (Γ.perm a).1 → a = h.old b true →
      c = (h.restPerm b).1 := fun ha hb => (Γ.keep D).injective (Subtype.ext (ha.trans
    (congrArg Sigma.fst ((congrArg Γ.perm hb).trans (h.perm_old_true b)))))
  by_cases hb : h.old b false = Γ.above D
  · have h₁ := h.old_true_of_eq hb
    have hD : ∀ {a : Γ.Arc}, (Γ.keep D c : Fin Γ.coupons) = a.1 → a ≠ Γ.first D := fun ha hb =>
      (Γ.keep D c).2 (ha.trans (congrArg Sigma.fst hb))
    have hD' : ∀ {a : Γ.Arc}, (Γ.keep D c : Fin Γ.coupons) = (Γ.perm a).1 → a ≠ Γ.above D :=
      fun ha hb => hD ha ((congrArg Γ.perm hb).trans (Γ.perm_above D))
    by_cases hi : h.old b i ∈ Γ.cut
    · rw [h.restArc_of_mem_cut hi] at e
      refine (Γ.arc_coupon _ _ _ p hp q hq e).imp (fun h' => ⟨h'.1, ?_⟩) fun h' => ⟨h'.1, ?_⟩
      · cases i
        exacts [⟨hc₀ h'.2.1 rfl, fun _ => rfl⟩, (hD h'.2.1 h₁).elim]
      · cases i
        exacts [(hD' h'.2.1 hb).elim, ⟨hc₁ h'.2.1 rfl, fun _ => rfl⟩]
    · rw [h.restArc_of_mem hb hi] at e
      rcases h.exists_spliced_eq hp with ⟨t, ht, e', h₂⟩ | ⟨t, ht, e'⟩ | ⟨t, ht, e', h₂⟩
      · rcases Γ.arc_coupon _ _ _ _ (show (p.1, t, p.2.2) ∈ box from ⟨hp.1, ht, hp.2.2⟩) q hq
          (e'.symm.trans e) with h' | h'
        · refine .inl ⟨h₂ h'.1, hc₀ h'.2.1 hb.symm, fun hr => ?_⟩
          cases i
          · rfl
          · exact (Bool.noConfusion (h'.2.2 (hb ▸ hr.resolve_right hi)))
        · exact (hD' h'.2.1 rfl).elim
      · exact ((Γ.coupon_disjoint _ _ (Γ.keep D c).2.symm).ne_of_mem (mem_image_of_mem _
          (Γ.portPlace_mem_box (Γ.first D) (p := (p.1, t, p.2.2)) ⟨hp.1, ht, hp.2.2⟩))
          (mem_image_of_mem _ hq) (e'.symm.trans e)).elim
      · rcases Γ.arc_coupon _ _ _ _ (show (p.1, t, p.2.2) ∈ box from ⟨hp.1, ht, hp.2.2⟩) q hq
          (e'.symm.trans e) with h' | h'
        · exact (hD h'.2.1 rfl).elim
        · refine .inr ⟨h₂ h'.1, hc₁ h'.2.1 h₁.symm, fun hr => ?_⟩
          cases i
          · exact (Bool.noConfusion (h'.2.2 (h₁ ▸ hr.resolve_left hi)))
          · rfl
  · have h₁ := h.old_true_of_ne hb
    rw [h.restArc_of_ne hb] at e
    have hi : h.old b i = h.old b false := by cases i; exacts [rfl, h₁]
    have hr : b ∈ h.restCut → h.old b i ∈ Γ.cut := by simp [restCut, h₁, hi]
    exact (Γ.arc_coupon _ _ _ p hp q hq e).imp (fun h' => ⟨h'.1, hc₀ h'.2.1 hi, h'.2.2 ∘ hr⟩)
      fun h' => ⟨h'.1, hc₁ h'.2.1 (hi.trans h₁.symm), h'.2.2 ∘ hr⟩

/-- **The graph without the coupon `D`.**  The arc that ends at this coupon is continued by the one
that starts at it. -/
abbrev erase : CutGraph W where
  coupons := Γ.coupons - 1
  size c := Γ.size (Γ.keep D c)
  size_pos c := Γ.size_pos _
  perm := h.restPerm
  cut := h.restCut
  coupon c := Γ.coupon (Γ.keep D c)
  arc := h.restArc
  isThick_coupon c := Γ.isThick_coupon _
  isThick_arc := h.isThick_restArc
  arc_eq b hb := by
    obtain ⟨h₀, h₁⟩ := not_or.1 hb
    by_cases hb' : h.old b false = Γ.above D
    · rw [h.restArc_of_mem hb' h₀, h.restArc_of_mem hb' h₁]
    · rw [h.restArc_of_ne hb', h.restArc_of_ne hb', h.old_true_of_ne hb', Γ.arc_eq _ h₀]
  arc_start b := by
    obtain ⟨δ, hδ, H⟩ := Γ.arc_start (h.old b false)
    refine ⟨min δ (1 / 8), by positivity, fun s hs z hz t ht => ?_⟩
    obtain ⟨ht, ht'⟩ := lt_min_iff.1 ht
    refine Eq.trans ?_ (H s hs z hz t ht)
    by_cases hb : h.old b false = Γ.above D ∧ h.old b false ∉ Γ.cut
    · rw [h.restArc_of_mem hb.1 hb.2, h.spliced_of_ge ⟨hs, trivial, hz⟩ (by
        linarith [(abs_lt.1 ht').1]), ← hb.1, Γ.arc_eq _ hb.2]
    · exact congrFun (if_neg hb) _
  arc_end b := by
    have H := Γ.arc_end (h.old b true)
    rw [h.perm_old_true] at H
    obtain ⟨δ, hδ, H⟩ := H
    refine ⟨min δ (1 / 8), by positivity, fun s hs z hz t ht => ?_⟩
    obtain ⟨ht, ht'⟩ := lt_min_iff.1 ht
    refine Eq.trans ?_ (H s hs z hz t ht)
    by_cases hb : h.old b false = Γ.above D ∧ h.old b true ∉ Γ.cut
    · rw [h.restArc_of_mem hb.1 hb.2, h.spliced_of_le ⟨hs, trivial, hz⟩ (abs_lt.1 ht').2.le,
        ← h.old_true_of_eq hb.1, Γ.arc_eq _ hb.2]
    · exact congrFun (if_neg hb) _
  coupon_disjoint c c' hc := Γ.coupon_disjoint _ _ fun e =>
    hc ((Γ.keep D).injective (Subtype.ext e))
  arc_disjoint b b' i j hb := h.disjoint_restArc hb i j
  cut_disjoint b hb := h.disjoint_restArc_of_mem hb
  arc_coupon b i c p hp q hq e := h.restArc_coupon b i c hp hq e

end IsErasable

end CutGraph

end FurtherTheorems.GraphHQFT

end
