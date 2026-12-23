/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCycleHomotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thickening
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Two thickenings of the same slits

The spaces outside the blocks of two thickenings of the same slits are both the space cut open along
the slits.  So they are homeomorphic, and a homotopy from the inclusion to the homeomorphism does
not meet a graph in the slits.

## Main definitions

* `FieldTheoryResults.CutOpen.Thickening.Agree`: thickenings that agree on a set.

## Main results

* `FieldTheoryResults.CutOpen.Thickening.exists_homeomorph`: the spaces are homeomorphic.
* `FieldTheoryResults.CutOpen.Thickening.exists_shift`: the homotopy from the inclusion to the homeomorphism.
* `FieldTheoryResults.CutOpen.Thickening.isLocalCycleAt_apply`: the homeomorphism preserves the orientation.
-/

open Set Function Filter Topology AlgebraicTopology
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval Manifold

noncomputable section

namespace FieldTheoryResults.CutOpen

/-- The way along three sides of a square is contractible if the fourth side is constant. -/
theorem homotopic_refl_of_square {Y : Type*} [TopologicalSpace Y] (F : C(I × I, Y)) {a b c d : Y}
    (p : Path a b) (q : Path b c) (r : Path c d) (hp : ∀ t, p t = F (t, 1))
    (hq : ∀ t, q t = F (1, σ t)) (hr : ∀ t, r t = F (σ t, 0)) (h : ∀ t, F (0, t) = a) :
    ∃ e : a = d, (((p.trans q).trans r).cast rfl e).Homotopic (.refl a) := by
  obtain rfl : F (0, 1) = a := h 1
  obtain rfl : F (1, 1) = b := by simpa using (hp 1).symm
  obtain rfl : F (1, 0) = c := by simpa using (hq 1).symm
  obtain rfl : F (0, 0) = d := by simpa using (hr 1).symm
  have e : F (0, 1) = F (0, 0) := (h 0).symm
  refine ⟨e, ?_⟩
  let p' : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let q' : Path ((1, 1) : I × I) (1, 0) := ⟨⟨fun t => (1, σ t), by fun_prop⟩, by simp, by simp⟩
  let r' : Path ((1, 0) : I × I) (0, 0) := ⟨⟨fun t => (σ t, 0), by fun_prop⟩, by simp, by simp⟩
  let s' : Path ((0, 1) : I × I) (0, 0) := ⟨⟨fun t => (0, σ t), by fun_prop⟩, by simp, by simp⟩
  obtain rfl : p = p'.map F.continuous := Path.ext (funext hp)
  obtain rfl : q = q'.map F.continuous := Path.ext (funext hq)
  obtain rfl : r = r'.map F.continuous := Path.ext (funext hr)
  have hs : (s'.map F.continuous).cast rfl e = .refl _ := Path.ext (funext fun t => h (σ t))
  rw [← hs, ← Path.map_trans, ← Path.map_trans]
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have key : ∀ {a b b' : Y} (γ δ : Path a b) (h : b' = b), γ.Homotopic δ →
      (γ.cast rfl h).Homotopic (δ.cast rfl h) := by
    rintro a b _ γ δ rfl h
    exact h
  exact key _ _ e ((SimplyConnectedSpace.paths_homotopic ((p'.trans q').trans r') s').map F)

section Clear

variable {W : Type*} [TopologicalSpace W] {Y Y' : Set W} (Θ : Y ≃ₜ Y') (S : Set W)

/-- The points that are off `S` before and after a homeomorphism of two sets. -/
abbrev Clear : Type _ :=
  {x : Y // (x : W) ∉ S ∧ (Θ x : W) ∉ S}

/-- The points before the homeomorphism. -/
def before : C(Clear Θ S, ↥Sᶜ) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, by fun_prop⟩

/-- The points after the homeomorphism. -/
def after : C(Clear Θ S, ↥Sᶜ) :=
  ⟨fun x => ⟨Θ x.1, x.2.2⟩, by fun_prop⟩

end Clear

namespace Thickening

variable {W ι ι' : Type*} [TopologicalSpace W] {T : Thickening W ι} {T' : Thickening W ι'}

theorem push_mem_far (x : T.exterior) : (T.push (1, x) : W) ∈ T.far := fun h => x.2 (by
  have e : (T.push (1, x) : W) = T.flow 1 x := by simp [push]
  rwa [e, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h)

theorem injective_push (t : ℝ) : Injective fun x => T.push (t, x) := fun x x' h => by
  have h : T.flow (max t 0) x = T.flow (max t 0) x' := congrArg Subtype.val h
  have := congrArg (T.flow (-max t 0)) h
  rw [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply,
    Flow.map_zero_apply] at this
  exact Subtype.ext this

/-- **Two thickenings agree on a set** of lines of the flows and half-planes across the slits. -/
structure Agree (T : Thickening W ι) (T' : Thickening W ι') (A : Set W) : Prop where
  flow_mem : ∀ t, ∀ w ∈ A, T.flow t w ∈ A
  flow_eq : ∀ t, ∀ w ∈ A, T'.flow t w = T.flow t w
  exists_block : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    T.block a (s, u) ∈ A → ∃ b, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      T'.block b (s', v) = T.block a (s, v)
  exists_block' : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    T'.block a (s, u) ∈ A → ∃ b, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      T.block b (s', v) = T'.block a (s, v)

theorem Agree.mem_interior_iff {A : Set W} (hA : T.Agree T' A) {w : W} (hw : w ∈ A) :
    w ∈ interior T.body ↔ w ∈ interior T'.body := by
  constructor
  · intro h
    obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (interior_subset h)
    obtain ⟨b, s', hs', e⟩ := hA.exists_block a p.1 hp.1 p.2 hp.2 hw
    have h' := (T.mem_interior_iff hp).1 h
    rw [show p = (p.1, p.2) from rfl, ← e _ hp.2]
    exact (T'.mem_interior_iff (p := (s', p.2)) ⟨hs', hp.2⟩).2 h'
  · intro h
    obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (interior_subset h)
    obtain ⟨b, s', hs', e⟩ := hA.exists_block' a p.1 hp.1 p.2 hp.2 hw
    have h' := (T'.mem_interior_iff hp).1 h
    rw [show p = (p.1, p.2) from rfl, ← e _ hp.2]
    exact (T.mem_interior_iff (p := (s', p.2)) ⟨hs', hp.2⟩).2 h'

theorem Agree.far_iff {A : Set W} (hA : T.Agree T' A) {w : W} (hw : w ∈ A) :
    w ∈ T.far ↔ w ∈ T'.far := by
  show _ ∉ _ ↔ _ ∉ _
  rw [hA.flow_eq _ w hw, hA.mem_interior_iff (hA.flow_mem _ w hw)]

variable [T2Space W] [CompactSpace W] [Finite ι] [Finite ι']

/-- Points that are pushed out of the blocks do not move. -/
theorem press_push (x : T.exterior) (l : I) : T.press (T.push (1, x), l) = T.push (1, x) :=
  press_far (push_mem_far x) l

/-- **Points off the blocks do not meet others** on the way to the slits. -/
theorem eq_of_press_eq {x x' : T.exterior} (h : (x : W) ∉ T.body) {l : I}
    (he : T.press (x, l) = T.press (x', l)) : x = x' := by
  have hinj : ∀ {y u u' : ℝ}, 0 ≤ y → lower y u l = lower y u' l → u = u' := fun {y u u'} hy h => by
    unfold lower at h
    have h₁ := mul_nonneg l.2.1 hy
    have : (1 + l * y) * (u - u') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have key : ∀ {x x' : W} (hx : x ∈ T.far) (hx' : x' ∉ interior T.body),
      x = T.press (⟨x', hx'⟩, l) → x = x' := by
    intro x x' hx hx' h
    rcases exists_pos_eq hx' with h' | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
    · exact h.trans (press_far h' l)
    · rw [press_pos a hs hζ hu] at h
      have hσ := (edge_mem hζ).1
      have hm := lower_mem hσ hu l.2
      have h₁ := eq_one_of_far hx hs hζ hm.1 hm.2 h.symm
      have h₂ : u = 1 := hinj hσ.1 (h₁.trans (by simp [lower]))
      rw [h, h₁, h₂]
  obtain ⟨x, hx⟩ := x
  obtain ⟨x', hx'⟩ := x'
  refine Subtype.ext ?_
  rcases exists_pos_eq hx with h₁ | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · exact key h₁ hx' ((press_far h₁ l).symm.trans he)
  rcases exists_pos_eq hx' with h₂ | ⟨b, s', hs', ζ', hζ', u', hu', rfl⟩
  · exact (key h₂ hx ((press_far h₂ l).symm.trans he.symm)).symm
  have hσ := (edge_mem hζ).1
  have hσ' := (edge_mem hζ').1
  rw [press_pos a hs hζ hu, press_pos b hs' hζ' hu'] at he
  have hu₀ : 0 < u := lt_of_le_of_ne hu.1 fun h₀ => h (by
    show T.pos a s ζ u ∈ T.body
    rw [← h₀, pos_of_nonneg le_rfl, Flow.map_zero_apply]
    exact block_mem a (edge_mem_box hs hζ))
  have hm' := lower_mem hσ' hu' l.2
  have hlt : -(edge ζ).1 < lower (edge ζ).1 u l := by
    have h₁ : l * (edge ζ).1 * (1 - u) ≤ (edge ζ).1 * (1 - u) := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hσ.1 l.2.2) (sub_nonneg.2 hu.2)
    unfold lower
    nlinarith [mul_nonneg hσ.1 hu₀.le]
  have hlt' : -(edge ζ').1 < lower (edge ζ').1 u' l := lt_of_le_of_ne hm'.1 fun h₀ =>
    hlt.ne' ((pos_mem_slits_iff a hs hζ hlt.le).1
      (he ▸ (pos_mem_slits_iff b hs' hζ' hm'.1).2 h₀.symm))
  obtain ⟨h₁, rfl, h₂⟩ := eq_of_pos_eq hs hs' hζ hζ' hlt hlt' he
  obtain rfl := hinj hσ.1 h₁
  exact h₂ _ ((neg_nonpos.2 hσ.1).trans hu'.1)

/-- **The spaces outside the blocks are homeomorphic** over the space with the slits. -/
theorem exists_homeomorph (h : T.slits = T'.slits) [LocallyConnectedSpace T.exterior]
    [LocallyConnectedSpace T'.exterior] :
    ∃ Θ : T.exterior ≃ₜ T'.exterior, ∀ x, T'.close (Θ x) = T.close x := by
  have h₀ : CompactSpace T.exterior :=
    isCompact_iff_compactSpace.1 isOpen_interior.isClosed_compl.isCompact
  have h₁ : CompactSpace T'.exterior :=
    isCompact_iff_compactSpace.1 isOpen_interior.isClosed_compl.isCompact
  exact isClosing_close.exists_homeomorph (h ▸ isClosing_close)

/-- A point that goes to an end of a slit is this end. -/
theorem eq_of_close_notMem {x : T.exterior} (h : T.close x ∈ T.slits)
    (h' : T.close x ∉ interior T.body) : T.close x = x := by
  obtain ⟨a, s, hs, ζ, hζ, e⟩ := exists_eq_edge x ((close_mem_slits_iff x).1 h)
  have e' := close_edge x a hs hζ e
  rw [e', body, T.mem_interior_iff (p := (s, 0, ζ)) ⟨hs, by norm_num, hζ⟩] at h'
  have h₀ : |ζ| = 1 := le_antisymm (abs_le.2 hζ) (not_lt.1 fun h => h' ⟨one_pos, h⟩)
  have h₁ : edge ζ = (0, ζ) := by
    rcases (abs_eq zero_le_one).1 h₀ with rfl | rfl
    · rw [edge_of_ge (by norm_num)]
      norm_num
    · rw [edge_of_le_neg (by norm_num)]
      norm_num
  rw [e', e, h₁]

/-- The ends of the slits do not move after they were pushed away. -/
theorem close_push {x : T.exterior} (hx : (x : W) ∈ T.slits) (t : I) :
    T.close (T.push (t, x)) = T.push (t, x) := by
  obtain ⟨a, s, hs, ζ, hζ, e⟩ := exists_eq_edge x (slits_subset hx)
  have h₀ : (edge ζ).1 = 0 := by
    have := (close_edge x a hs hζ e).symm.trans ((press_of_mem_slits hx 1).trans e)
    exact ((T.injOn a (x₁ := (s, 0, ζ)) (x₂ := (s, edge ζ)) ⟨hs, by norm_num, hζ⟩
      (edge_mem_box hs hζ) this) ▸ rfl : (s, edge ζ).2.1 = 0)
  have e' : T.push (t, x) = ⟨T.pos a s ζ t, pos_notMem a hs hζ t.2.1⟩ := Subtype.ext (by
    simp only [push, max_eq_left t.2.1, pos_of_nonneg t.2.1]
    rw [e])
  rw [e', close_pos a hs hζ t.2, lower, h₀]
  simp

/-- The slits are closed in the same way. -/
theorem Agree.close_eq {A : Set W} (hA : T.Agree T' A) {x : T.exterior} (hx : (x : W) ∈ A)
    (hx' : (x : W) ∉ interior T'.body) :    T'.close ⟨x, hx'⟩ = T.close x := by
  obtain ⟨x, hx₀⟩ := x
  rcases exists_pos_eq hx₀ with h | ⟨a, s, hs, ζ, hζ, u, hu, rfl⟩
  · rw [close_far h]
    exact close_far ((hA.far_iff hx).1 h)
  · have hx : T.pos a s ζ u ∈ A := hx
    have hb : T.block a (s, edge ζ) ∈ A := by
      have := hA.flow_mem (-u) _ hx
      rwa [pos_of_nonneg hu.1, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this
    obtain ⟨b, s', hs', e⟩ := hA.exists_block a s hs _ (edge_mem hζ) hb
    have hσ := (edge_mem hζ).1
    have hp : ∀ v, -(edge ζ).1 ≤ v → T'.pos b s' ζ v = T.pos a s ζ v := fun v hv => by
      rcases le_total 0 v with h | h
      · rw [pos_of_nonneg h, pos_of_nonneg h, e _ (edge_mem hζ), hA.flow_eq _ _ hb]
      · rw [pos_of_nonpos h, pos_of_nonpos h, e _ (chord_mem hζ ⟨neg_nonneg.2 h, by linarith⟩)]
    rw [close_pos a hs hζ hu, ← hp _ (lower_mem hσ hu (by norm_num)).1, ← close_pos b hs' hζ hu]
    exact congrArg T'.close (Subtype.ext (hp u (by linarith [hσ.1, hu.1])).symm)

section Transfer

variable (Θ : T.exterior ≃ₜ T'.exterior)

/-- The points outside the blocks are pushed away from them. -/
def leave : C(I × T.exterior, W) :=
  ⟨fun x => T.push (x.1, x.2), continuous_subtype_val.comp (continuous_push.comp (by fun_prop))⟩

/-- The points that were pushed away open the slits for the other blocks. -/
def cross : C(I × T.exterior, W) :=
  T'.press.comp ⟨fun x => (Θ (T.push (1, x.2)), σ x.1),
    (Θ.continuous.comp (continuous_push.comp (by fun_prop))).prodMk (by fun_prop)⟩

/-- The points go back to the other blocks. -/
def arrive : C(I × T.exterior, W) :=
  ⟨fun x => Θ (T.push (σ x.1, x.2)),
    continuous_subtype_val.comp (Θ.continuous.comp (continuous_push.comp (by fun_prop)))⟩

omit [T2Space W] [CompactSpace W] [Finite ι] in
theorem leave_zero (x : T.exterior) : leave (0, x) = (x : W) :=
  congrArg Subtype.val (push_zero x)

omit [Finite ι] in
theorem cross_one (x : T.exterior) : cross Θ (1, x) = Θ (T.push (1, x)) := by
  show T'.press (Θ (T.push (1, x)), σ 1) = _
  rw [unitInterval.symm_one, press_zero]

omit [T2Space W] [CompactSpace W] [Finite ι] [Finite ι'] in
theorem arrive_one (x : T.exterior) : arrive Θ (1, x) = Θ x := by
  show (Θ (T.push ((σ 1 : ℝ), x)) : W) = _
  rw [unitInterval.symm_one, Icc.coe_zero, push_zero]

omit [T2Space W] [CompactSpace W] [Finite ι] [Finite ι'] in
theorem arrive_zero (x : T.exterior) : arrive Θ (0, x) = Θ (T.push (1, x)) := by
  show (Θ (T.push ((σ 0 : ℝ), x)) : W) = _
  rw [unitInterval.symm_zero, Icc.coe_one]

variable {Θ} (hΘ : ∀ x, T'.close (Θ x) = T.close x)

include hΘ

theorem cross_zero (x : T.exterior) : cross Θ (0, x) = T.push (1, x) := by
  show T'.press (Θ (T.push (1, x)), σ 0) = _
  rw [unitInterval.symm_zero]
  exact (hΘ _).trans (press_push x 1)

/-- The sides of the blocks correspond. -/
theorem apply_mem_body_iff (h : T.slits = T'.slits) (x : T.exterior) :
    (Θ x : W) ∈ T'.body ↔ (x : W) ∈ T.body := by
  rw [← close_mem_slits_iff, ← close_mem_slits_iff, hΘ, h]

variable {S : Set W} (hS : S ⊆ T.body) (hS' : S ⊆ T'.body)
  (hb : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    T'.block a (s, u) ∈ S ↔ u.2 = 0) ∨ ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      T'.block a (s, u) ∈ S ↔ u = 0)

omit hΘ [T2Space W] [CompactSpace W] [Finite ι] in
include hS in
theorem leave_notMem {x : T.exterior} (hx : (x : W) ∉ S) (t : I) : leave (t, x) ∉ S := by
  rcases t.2.1.eq_or_lt with ht | ht
  · obtain rfl : t = 0 := Subtype.ext ht.symm
    rwa [leave_zero]
  · exact fun h => push_notMem ht x (hS h)

include hS hS' hb in
theorem cross_notMem (x : T.exterior) (t : I) : cross Θ (t, x) ∉ S := by
  refine press_notMem (fun s _ w _ hn hs => hn (hS' hs)) hb (fun h => ?_) _
  rw [hΘ] at h
  exact push_notMem one_pos x (hS ((press_push x 1).symm ▸ h))

include hS' in
theorem arrive_notMem (h : T.slits = T'.slits) {x : T.exterior} (hx : (Θ x : W) ∉ S) (t : I) :
    arrive Θ (t, x) ∉ S := by
  rcases (σ t).2.1.eq_or_lt with ht | ht
  · show (Θ (T.push ((σ t : ℝ), x)) : W) ∉ S
    rwa [← ht, push_zero]
  · exact fun h' => push_notMem ht x ((apply_mem_body_iff hΘ h _).1 (hS' h'))

/-- The ends of the slits are kept. -/
theorem apply_of_mem_slits (h : T.slits = T'.slits) {x : T.exterior} (hx : (x : W) ∈ T.slits)
    (hx' : (x : W) ∈ T'.exterior) : (Θ x : W) = x := by
  have e := (hΘ x).trans (press_of_mem_slits hx 1)
  exact (eq_of_close_notMem (x := Θ x) (e ▸ h ▸ hx) (e ▸ hx')).symm.trans e

variable {A : Set W} (hA : T.Agree T' A)

include hA in
/-- **The homeomorphism keeps the points where the thickenings agree.** -/
theorem Agree.apply_eq (h : T.slits = T'.slits) {x : T.exterior} (hx : (x : W) ∈ A) :
    (Θ x : W) = x := by
  have key : ∀ t : ℝ, 0 < t → (Θ (T.push (t, x)) : W) = T.push (t, x) := fun t ht => by
    have hm : (T.push (t, x) : W) ∈ A := hA.flow_mem _ _ hx
    have hn : (T.push (t, x) : W) ∉ interior T'.body := fun h =>
      (T.push (t, x)).2 ((hA.mem_interior_iff hm).2 h)
    have hs : T'.close ⟨T.push (t, x), hn⟩ ∉ T'.slits := by
      rw [hA.close_eq hm hn, ← h, close_mem_slits_iff]
      exact push_notMem ht x
    exact congrArg Subtype.val (eq_of_close_eq hs ((hA.close_eq hm hn).trans (hΘ _).symm)).symm
  have hc : IsClosed {t : ℝ | (Θ (T.push (t, x)) : W) = T.push (t, x)} := isClosed_eq
    (continuous_subtype_val.comp (Θ.continuous.comp (continuous_push.comp (by fun_prop))))
    (continuous_subtype_val.comp (continuous_push.comp (by fun_prop)))
  have h₀ : (Θ (T.push (0, x)) : W) = T.push (0, x) :=
    closure_minimal (s := Ioi 0) key hc (by rw [closure_Ioi]; exact self_mem_Ici)
  rwa [push_zero] at h₀

include hS hS' hb hA in
/-- **The homotopy from the inclusion to the homeomorphism** off a graph in the slits.  Up to
homotopy it does not move the ends of the slits and the points where the thickenings agree. -/
theorem exists_shift (h : T.slits = T'.slits) : ∃ H : (before Θ S).Homotopy (after Θ S),
    ∀ x : Clear Θ S, ((x.1 : W) ∈ T.slits ∧ (x.1 : W) ∈ T'.exterior) ∨ (x.1 : W) ∈ A →
      ∃ e : before Θ S x = after Θ S x, ((H.evalAt x).cast rfl e).Homotopic (.refl _) := by
  let m₀ : C(Clear Θ S, ↥Sᶜ) :=
    ⟨fun x => ⟨T.push (1, x.1), fun h => push_notMem one_pos x.1 (hS h)⟩,
      (continuous_subtype_val.comp (continuous_push.comp (by fun_prop))).subtype_mk _⟩
  have hm : ∀ x : Clear Θ S, (Θ (T.push (1, x.1)) : W) ∈ Sᶜ := fun x => by
    rw [← cross_one]
    exact cross_notMem hΘ hS hS' hb x.1 1
  let m₁ : C(Clear Θ S, ↥Sᶜ) := ⟨fun x => ⟨Θ (T.push (1, x.1)), hm x⟩,
    (continuous_subtype_val.comp (Θ.continuous.comp (continuous_push.comp
      (by fun_prop)))).subtype_mk hm⟩
  let F₀ : (before Θ S).Homotopy m₀ :=
    { toFun := fun z => ⟨leave (z.1, z.2.1), leave_notMem hS z.2.2.1 z.1⟩
      continuous_toFun := (leave.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (leave_zero x.1)
      map_one_left := fun x => rfl }
  let F₁ : m₀.Homotopy m₁ :=
    { toFun := fun z => ⟨cross Θ (z.1, z.2.1), cross_notMem hΘ hS hS' hb z.2.1 z.1⟩
      continuous_toFun := ((cross Θ).continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (cross_zero hΘ x.1)
      map_one_left := fun x => Subtype.ext (cross_one Θ x.1) }
  let F₂ : m₁.Homotopy (after Θ S) :=
    { toFun := fun z => ⟨arrive Θ (z.1, z.2.1), arrive_notMem hΘ hS' h z.2.2.2 z.1⟩
      continuous_toFun := ((arrive Θ).continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (arrive_zero Θ x.1)
      map_one_left := fun x => Subtype.ext (arrive_one Θ x.1) }
  have hev : ∀ x, ((F₀.trans F₁).trans F₂).evalAt x =
      ((F₀.evalAt x).trans (F₁.evalAt x)).trans (F₂.evalAt x) := fun x => rfl
  refine ⟨(F₀.trans F₁).trans F₂, fun x hx => ?_⟩
  rw [hev]
  obtain ⟨hx, hx'⟩ | hx := hx
  · have hx₀ : Θ x.1 = ⟨x.1, hx'⟩ := Subtype.ext (apply_of_mem_slits hΘ h hx hx')
    have hF : ∀ z : I × I, T'.press (Θ (T.push (z.1, x.1)), z.2) ∈ Sᶜ := fun z => by
      rcases z.1.2.1.eq_or_lt with ht | ht
      · rw [← ht, push_zero, hx₀, press_of_mem_slits (h ▸ hx)]
        exact x.2.1
      · refine press_notMem (fun s _ w _ hn hs => hn (hS' hs)) hb (fun h' => ?_) _
        rw [hΘ, close_push hx] at h'
        exact push_notMem ht x.1 (hS h')
    refine homotopic_refl_of_square ⟨fun z => ⟨T'.press (Θ (T.push (z.1, x.1)), z.2), hF z⟩,
      (T'.press.continuous.comp ((Θ.continuous.comp (continuous_push.comp (by fun_prop))).prodMk
        (by fun_prop))).subtype_mk _⟩ _ _ _ (fun t => Subtype.ext ?_) (fun t => rfl)
          (fun t => Subtype.ext ?_) fun t => Subtype.ext ?_
    · exact ((hΘ _).trans (close_push hx t)).symm
    · exact (press_zero _).symm
    · show T'.press (Θ (T.push (((0 : I) : ℝ), x.1)), t) = x.1
      rw [Icc.coe_zero, push_zero, hx₀, press_of_mem_slits (h ▸ hx)]
  · have hp : ∀ t, (T.push (t, x.1) : W) ∈ A := fun t => hA.flow_mem _ _ hx
    have hx' := (hA.far_iff (hp 1)).1 (push_mem_far x.1)
    refine homotopic_refl_of_square ⟨fun z => ⟨leave (z.1, x.1), leave_notMem hS x.2.1 z.1⟩,
      (leave.continuous.comp (by fun_prop)).subtype_mk _⟩ _ _ _ (fun t => rfl)
        (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) fun t => Subtype.ext (leave_zero _)
    · have e : Θ (T.push (1, x.1)) = ⟨T.push (1, x.1), notMem_of_far hx'⟩ :=
        Subtype.ext (hA.apply_eq hΘ h (hp 1))
      show T'.press (Θ (T.push (1, x.1)), σ t) = T.push (1, x.1)
      rw [e, press_far hx']
    · exact hA.apply_eq hΘ h (hp _)

end Transfer

section Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ChartedSpace H M] [IsManifold J 1 M] {T : Thickening M ι} {T' : Thickening M ι'}
  {Θ : T.exterior ≃ₜ T'.exterior}

/-- **The homeomorphism preserves the orientation**, read in local homology, if inner points of the
manifold stay inner ones. -/
theorem isLocalCycleAt_apply (hΘ : ∀ x, T'.close (Θ x) = T.close x) (h : T.slits = T'.slits)
    (hf : ∀ t w, T.flow t w ∈ J.boundary M ↔ w ∈ J.boundary M)
    (hp : ∀ (x : T.exterior) l, T.press (x, l) ∈ J.boundary M ↔ (x : M) ∈ J.boundary M)
    (hp' : ∀ (x : T'.exterior) l, T'.press (x, l) ∈ J.boundary M ↔ (x : M) ∈ J.boundary M)
    {o : Manifold.Orientation J M} {n : ℕ} (hn : Module.finrank ℝ E = n) {x : T.exterior}
    (hi : J.IsInteriorPoint (x : M)) {c : singularChain T.exterior n}
    (hc : Manifold.IsLocalCycleAt o
      (singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ c) (x : M)) :
    Manifold.IsLocalCycleAt o (singularChainPush n
      ⟨fun y => (Θ y : M), continuous_subtype_val.comp Θ.continuous⟩ c) (Θ x : M) := by
  have hb : ∀ {w : M}, J.IsInteriorPoint w ↔ w ∉ J.boundary M := fun {w} =>
    J.isInteriorPoint_iff_not_isBoundaryPoint w
  have hpush : ∀ t, (T.push (t, x) : M) ∉ J.boundary M := fun t => by
    rw [push, hf]
    exact hb.1 hi
  have hΘb : ∀ y, (Θ y : M) ∈ J.boundary M ↔ (y : M) ∈ J.boundary M := fun y => by
    rw [← hp' _ 1, ← hp y 1]
    exact iff_of_eq (congrArg (· ∈ J.boundary M) (hΘ y))
  have hinj : Injective (fun y => (Θ y : M)) := Subtype.val_injective.comp Θ.injective
  have h₀ : homotopySlice (leave (T := T)) 0 = ⟨Subtype.val, continuous_subtype_val⟩ :=
    ContinuousMap.ext leave_zero
  have h₁ : homotopySlice (cross Θ) 0 = homotopySlice (leave (T := T)) 1 :=
    ContinuousMap.ext (cross_zero hΘ)
  have h₂ : homotopySlice (arrive Θ) 0 = homotopySlice (cross Θ) 1 :=
    ContinuousMap.ext fun y => (arrive_zero Θ y).trans (cross_one Θ y).symm
  have h₃ : homotopySlice (arrive Θ) 1 =
      ⟨fun y => (Θ y : M), continuous_subtype_val.comp Θ.continuous⟩ :=
    ContinuousMap.ext (arrive_one Θ)
  have s₁ := Manifold.IsLocalCycleAt.of_homotopy_injective (o := o) hn (leave (T := T)) (x := x)
    (fun t => hb.2 (hpush _)) (h₀ ▸ Subtype.val_injective)
    (fun t w e => injective_push _ (Subtype.ext e)) (c := c) (by rwa [h₀, leave_zero])
  have s₂ := Manifold.IsLocalCycleAt.of_homotopy_injective (o := o) hn (cross Θ) (x := x)
    (fun t => hb.2 fun h => hpush 1 ((hΘb _).1 ((hp' _ _).1 h)))
    (h₁ ▸ Subtype.val_injective.comp (injective_push 1))
    (fun t w e => injective_push 1 (Θ.injective (eq_of_press_eq (fun h' =>
      push_notMem one_pos x ((apply_mem_body_iff hΘ h _).1 h')) e.symm)).symm) (c := c)
        (by rw [h₁, cross_zero hΘ]; exact s₁)
  have s₃ := Manifold.IsLocalCycleAt.of_homotopy_injective (o := o) hn (arrive Θ) (x := x)
    (fun t => hb.2 fun h => hpush _ ((hΘb _).1 h))
    (fun y y' e => injective_push 1 (hinj ((arrive_zero Θ y).symm.trans
      (Eq.trans e (arrive_zero Θ y')))))
    (fun t w e => injective_push _ (hinj e)) (c := c)
        (by rw [h₂, arrive_zero, ← cross_one]; exact s₂)
  rwa [h₃, arrive_one] at s₃

end Orientation

end Thickening

end FieldTheoryResults.CutOpen

end
