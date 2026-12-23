/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Half

/-!
# The old arcs on those of a graph without one coupon

When a coupon is erased, the old arcs run on the new ones, at other speeds.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.support_erase_subset`: the graph without the coupon is
  part of the old one.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.exists_place`: the places of an old arc on a new one.
-/

open Set RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

theorem surjective_spliceHeight (m : Option Bool) : (spliceHeight m).Surjective := fun y => by
  have h₀ := (spliceStart_mem m).1
  have h₁ := spliceEnd_lt m
  rcases le_total y (-3) with h | h
  · exact ⟨(y + 3) / 3, by rw [spliceHeight_of_le (by linarith)]; ring⟩
  rcases le_total 4 y with h' | h'
  · exact ⟨(y - 1) / 3, by rw [spliceHeight_of_ge (by linarith)]; ring⟩
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one
      (contDiff_spliceHeight m).continuous.continuousOn
      ⟨(spliceHeight_zero m).trans_le h, h'.trans_eq (spliceHeight_one m).symm⟩
    exact ⟨t, ht⟩

/-- The places on a spliced arc of an interval of heights. -/
theorem exists_spliceHeight_eq (m : Option Bool) {f : ℝ → ℝ} (hf : Continuous f)
    (hf' : StrictMono f) (h₀ : -3 ≤ f 0) (h₁ : f 1 ≤ 4) : ∃ θ : C(I, I), StrictMono θ ∧
      (∀ t, spliceHeight m (θ t) = f t) ∧ (f 0 = -3 → θ 0 = 0) ∧ (f 1 = 4 → θ 1 = 1) := by
  let o := (strictMono_spliceHeight m).orderIsoOfSurjective _ (surjective_spliceHeight m)
  have ho : ∀ y, spliceHeight m (o.symm y) = y := o.apply_symm_apply
  have h3 : o.symm (-3) = 0 := (o.symm_apply_eq).2 (spliceHeight_zero m).symm
  have h4 : o.symm 4 = 1 := (o.symm_apply_eq).2 (spliceHeight_one m).symm
  refine ⟨⟨fun t => ⟨o.symm (f t), ?_, ?_⟩, ?_⟩, fun t t' h => ?_, fun t => ho _, fun h => ?_,
    fun h => ?_⟩
  · exact h3 ▸ o.symm.monotone (h₀.trans (hf'.monotone t.2.1))
  · exact h4 ▸ o.symm.monotone ((hf'.monotone t.2.2).trans h₁)
  · exact (o.symm.continuous.comp (hf.comp continuous_subtype_val)).subtype_mk _
  · exact o.symm.strictMono (hf' h)
  · exact Subtype.ext ((congrArg o.symm h).trans h3)
  · exact Subtype.ext ((congrArg o.symm h).trans h4)

namespace CutGraph.IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

/-- The graph without the coupon is part of the old one. -/
theorem support_erase_subset : h.erase.support ⊆ Γ.support := by
  have hl : ∀ {a : Γ.Arc} {i : Bool} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      Γ.arc a i (1 / 2, t, 0) ∈ Γ.support := fun {a i t} ht =>
    .inr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨i, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, rfl⟩⟩)
  rintro w (hw | hw) <;> simp only [mem_iUnion, mem_image] at hw
  · obtain ⟨c, p, hp, rfl⟩ := hw
    exact .inl (mem_iUnion.2 ⟨Γ.keep D c, p, hp, rfl⟩)
  · obtain ⟨b, i, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := hw
    have hb : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    change h.restArc b i _ ∈ _
    by_cases hj : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
    · rw [h.restArc_of_mem hj.1 hj.2]
      rcases h.exists_spliced_eq hb with ⟨t', ht', e', -⟩ | ⟨t', ht', e'⟩ | ⟨t', ht', e', -⟩ <;>
        rw [e']
      · exact hl ht'
      · exact .inl (mem_iUnion.2 ⟨D, (portPlace (Γ.size D) 0 (1 / 2), t', 0),
          ⟨(Γ.portPlace_mem_box (Γ.first D) hb).1, ht', rfl⟩, rfl⟩)
      · exact hl ht'
    · rw [show h.restArc b i = Γ.arc (h.old b i) i from if_neg hj]
      exact hl ht

variable {b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))} {i j : Bool}

/-- **The places of an old arc on a new one.** -/
theorem exists_place (hj : j = e ∨ j = i) : ∃ θ : C(I, I), StrictMono θ ∧ (j = true → θ 0 = 0) ∧
    (j = false → θ 1 = 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : I,
      Γ.arc (h.old b j) i (s, t, z) = h.erase.arc b i (s, θ t, z) := by
  by_cases hs : h.old b j = h.old b i ∧ h.restArc b i = Γ.arc (h.old b i) i
  · exact ⟨.id I, strictMono_id, fun _ => rfl, fun _ => rfl, fun s _ z _ t => by
      rw [hs.1, ← hs.2]
      rfl⟩
  have hb : h.old b false = Γ.above D := by
    by_contra hb
    have := h.old_true_of_ne hb
    exact hs ⟨by cases i <;> cases j <;> simp [this], h.restArc_of_ne hb⟩
  have hb' := h.old_true_of_eq hb
  have hi : h.old b i ∉ Γ.cut := fun hi => by
    have hn := h.notMem_cut
    obtain rfl : i = e := by
      cases i <;> cases e <;> simp_all
    rw [or_self] at hj
    exact hs ⟨by rw [hj], h.restArc_of_mem_cut hi⟩
  have ha : h.erase.arc b i = h.spliced := h.restArc_of_mem hb hi
  rw [ha]
  cases j
  · have h₁ : Γ.arc (h.old b false) i = Γ.arc (Γ.above D) true := by
      cases i
      exacts [hb ▸ Γ.arc_eq _ hi, by rw [hb]]
    obtain ⟨θ, hθ, hH, -, h4⟩ := exists_spliceHeight_eq (Γ.place D e) (f := fun t => 3 * t + 1)
      (by fun_prop) (fun t t' ht => by simp only; linarith) (by norm_num) (by norm_num)
    refine ⟨θ, hθ, nofun, fun _ => h4 (by norm_num), fun s hs z hz t => ?_⟩
    rw [h₁, h.spliced_of_one_le ⟨hs, trivial, hz⟩ (by simp only [hH]; linarith [t.2.1]), lift, hH]
    exact congrArg _ (Prod.ext rfl (Prod.ext (by ring) rfl))
  · have h₁ : Γ.arc (h.old b true) i = Γ.arc (Γ.first D) false := by
      cases i
      exacts [by rw [hb'], hb' ▸ (Γ.arc_eq _ hi).symm]
    obtain ⟨θ, hθ, hH, h3, -⟩ := exists_spliceHeight_eq (Γ.place D e) (f := fun t => 3 * t - 3)
      (by fun_prop) (fun t t' ht => by simp only; linarith) (by norm_num) (by norm_num)
    refine ⟨θ, hθ, fun _ => h3 (by norm_num), nofun, fun s hs z hz t => ?_⟩
    rw [h₁, h.spliced_of_le_zero ⟨hs, trivial, hz⟩ (by simp only [hH]; linarith [t.2.2]), lift, hH]
    exact congrArg _ (Prod.ext rfl (Prod.ext (by ring) rfl))

end CutGraph.IsErasable

end FurtherTheorems.GraphHQFT

end
