/-
Removing a disc that a curve crosses in one arc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The complement of a curve and a disc

A closed box in a chart onto the plane, in which a set `A` is a graph over the real line that leaves
the box to the left and to the right, may be added to `A` without disconnecting the complement: the
points of the box can be pushed up above the graph and down below it.

## Main results

* `BorderedFloer.Isotopy.isPreconnected_compl_union_box`.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace BorderedFloer.Isotopy

/-- The closed box of half width `m`. -/
def box (m : ℝ) : Set ℂ := {z | |z.re| ≤ m ∧ |z.im| ≤ m}

/-- It is compact. -/
theorem isCompact_box (m : ℝ) : IsCompact (box m) := by
  have h : box m = Complex.equivRealProdCLM.symm '' (Icc (-m) m ×ˢ Icc (-m) m) := by
    ext z
    refine ⟨fun hz => ⟨(z.re, z.im), ⟨abs_le.1 hz.1, abs_le.1 hz.2⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨abs_le.2 hq.1, abs_le.2 hq.2⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (ContinuousLinearEquiv.continuous _)

/-- How far the points of the plane are pushed up, above the graph of `f`, or down, below it. -/
private def push (f : ℝ → ℝ) (m M : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 (2 - |z.re| / m)) *
    if f z.re < z.im then max 0 (M - z.im) else -max 0 (M + z.im)

section Push

variable {f : ℝ → ℝ} {m M : ℝ}

private theorem continuousOn_push (hf : Continuous f) :
    ContinuousOn (push f m M) {z | z.im ≠ f z.re} := by
  have hw : Continuous fun z : ℂ => max (0 : ℝ) (min 1 (2 - |z.re| / m)) := by fun_prop
  intro z hz
  have hfc : Continuous fun z : ℂ => f z.re := hf.comp Complex.continuous_re
  refine ContinuousAt.continuousWithinAt (hw.continuousAt.mul ?_)
  rcases lt_or_gt_of_ne hz with h | h
  · have h' : (fun z : ℂ => -max 0 (M + z.im)) =ᶠ[𝓝 z]
        fun z => if f z.re < z.im then max 0 (M - z.im) else -max 0 (M + z.im) := by
      filter_upwards [(isOpen_lt Complex.continuous_im hfc).mem_nhds h] with w hw
      rw [if_neg (not_lt.2 (le_of_lt hw))]
    exact ContinuousAt.congr (by fun_prop) h'
  · have h' : (fun z : ℂ => max 0 (M - z.im)) =ᶠ[𝓝 z]
        fun z => if f z.re < z.im then max 0 (M - z.im) else -max 0 (M + z.im) := by
      filter_upwards [(isOpen_lt hfc Complex.continuous_im).mem_nhds h] with w hw
      rw [if_pos hw]
    exact ContinuousAt.congr (by fun_prop) h'

/-- Pushed points keep off the graph. -/
private theorem push_off_graph {z : ℂ} (hz : z.im ≠ f z.re) {s : ℝ} (hs : 0 ≤ s) :
    z.im + s * push f m M z ≠ f z.re := by
  have hw : 0 ≤ max (0 : ℝ) (min 1 (2 - |z.re| / m)) := le_max_left _ _
  rcases lt_or_gt_of_ne hz with h | h
  · have : push f m M z ≤ 0 := by
      rw [push, if_neg (not_lt.2 h.le)]
      exact mul_nonpos_of_nonneg_of_nonpos hw (neg_nonpos.2 (le_max_left _ _))
    exact (by linarith [mul_nonpos_of_nonneg_of_nonpos hs this] : _ < _).ne
  · have : 0 ≤ push f m M z := by
      rw [push, if_pos h]
      exact mul_nonneg hw (le_max_left _ _)
    exact (by linarith [mul_nonneg hs this] : _ < _).ne'

/-- Points off the box are pushed outside the box. -/
private theorem push_off_box (hf : ∀ x, |x| ≤ m → |f x| < m) {z : ℂ} (hz : z.im ≠ f z.re)
    (hzb : z ∉ box m) {s : ℝ} (hs : 0 ≤ s) :
    ¬(|z.re| ≤ m ∧ |z.im + s * push f m M z| ≤ m) := by
  rintro ⟨h1, h2⟩
  have hfz := abs_lt.1 (hf _ h1)
  have hw : 0 ≤ max (0 : ℝ) (min 1 (2 - |z.re| / m)) := le_max_left _ _
  have hm : m < |z.im| := not_le.1 fun h => hzb ⟨h1, h⟩
  rcases lt_or_gt_of_ne hz with h | h
  · have h3 : push f m M z ≤ 0 := by
      rw [push, if_neg (not_lt.2 h.le)]
      exact mul_nonpos_of_nonneg_of_nonpos hw (neg_nonpos.2 (le_max_left _ _))
    rcases lt_abs.1 hm with h4 | h4 <;>
      linarith [mul_nonpos_of_nonneg_of_nonpos hs h3, (abs_le.1 h2).1]
  · have h3 : 0 ≤ push f m M z := by
      rw [push, if_pos h]
      exact mul_nonneg hw (le_max_left _ _)
    rcases lt_abs.1 hm with h4 | h4 <;> linarith [mul_nonneg hs h3, (abs_le.1 h2).2]

/-- All points are pushed off the box. -/
private theorem push_leaves_box (hm : 0 < m) (hM : m < M) (z : ℂ) :
    ¬(|z.re| ≤ m ∧ |z.im + push f m M z| ≤ m) := by
  rintro ⟨h1, h2⟩
  have hw : max (0 : ℝ) (min 1 (2 - |z.re| / m)) = 1 := by
    have : |z.re| / m ≤ 1 := (div_le_one hm).2 h1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [push, hw, one_mul] at h2
  split_ifs at h2 with h
  · linarith [(abs_le.1 h2).2, le_max_right 0 (M - z.im)]
  · linarith [(abs_le.1 h2).1, le_max_right 0 (M + z.im)]

/-- Only the points of a large box are pushed. -/
private theorem push_eq_zero (hm : 0 < m) {N : ℝ} (hN : 2 * m ≤ N) (hMN : M ≤ N)
    (hf : ∀ x, |x| ≤ 2 * m → |f x| ≤ N) {z : ℂ} (hz : z ∉ box N) : push f m M z = 0 := by
  rcases le_or_gt (2 * m) |z.re| with h | h
  · have : 2 ≤ |z.re| / m := (le_div_iff₀ hm).2 h
    rw [push, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
  · have hfz := abs_le.1 (hf _ h.le)
    have h' : N < |z.im| := not_le.1 fun h' => hz ⟨h.le.trans hN, h'⟩
    rw [push]
    split_ifs with h1
    · rcases lt_abs.1 h' with h2 | h2
      · rw [max_eq_left (b := M - z.im) (by linarith), mul_zero]
      · linarith
    · rcases lt_abs.1 h' with h2 | h2
      · linarith
      · rw [max_eq_left (b := M + z.im) (by linarith), neg_zero, mul_zero]

end Push

/-- **Removing a box.**  The box may be added to a set that is a graph in the chart and leaves the
box to the left and to the right. -/
theorem isPreconnected_compl_union_box {S : Type*} [TopologicalSpace S] [T2Space S]
    (c : OpenPartialHomeomorph S ℂ) (hc : c.target = univ) {A : Set S} (hA : IsPreconnected Aᶜ)
    {f : ℝ → ℝ} (hf : Continuous f) (hAc : ∀ a ∈ c.source, a ∈ A ↔ (c a).im = f (c a).re) {m : ℝ}
    (hm : 0 < m) (hfm : ∀ x, |x| ≤ m → |f x| < m) :
    IsPreconnected (A ∪ c.symm '' box m)ᶜ := by
  obtain ⟨N₀, hN₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(2 * m)) (2 * m)) hf.continuousOn
  set M := m + 1
  set N := max (max (2 * m) M) N₀
  have hN : 2 * m ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hMN : M ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hfN : ∀ x, |x| ≤ 2 * m → |f x| ≤ N := fun x hx =>
    (hN₀ x (abs_le.1 hx)).trans (le_max_right _ _)
  have hct : ∀ z, z ∈ c.target := fun z => hc ▸ mem_univ z
  -- the pushed points
  set q : ℝ → ℂ → ℂ := fun s z => ⟨z.re, z.im + s * push f m M z⟩
  classical
  set P : S → S := fun a => if a ∈ c.source then c.symm (q 1 (c a)) else a
  have hqm : ∀ a ∈ c.source, a ∉ A → ∀ s, 0 ≤ s → c.symm (q s (c a)) ∉ A := fun a ha haA s hs h => by
    rw [hAc _ (c.map_target (hct _)), c.right_inv (hct _)] at h
    exact push_off_graph (fun h' => haA ((hAc a ha).2 h')) hs h
  have hPA : MapsTo P Aᶜ (A ∪ c.symm '' box m)ᶜ := by
    intro a ha
    by_cases has : a ∈ c.source
    · have hPa : P a = c.symm (q 1 (c a)) := if_pos has
      rw [hPa]
      rintro (h | ⟨z, hz, h⟩)
      · exact hqm a has ha 1 zero_le_one h
      · have h' : z = q 1 (c a) := by rw [← c.right_inv (hct z), h, c.right_inv (hct _)]
        refine push_leaves_box (f := f) (M := M) hm (lt_add_one m) (c a) ?_
        simpa [h', q, box] using hz
    · have hPa : P a = a := if_neg has
      rw [hPa]
      rintro (h | ⟨z, hz, h⟩)
      · exact ha h
      · exact has (h ▸ c.map_target (hct z))
  have hsymm : Continuous c.symm := continuousOn_univ.1 (hc ▸ c.continuousOn_symm)
  have hcont : ContinuousOn P Aᶜ := by
    intro a ha
    refine ContinuousAt.continuousWithinAt ?_
    by_cases has : a ∈ c.source
    · have hne : (c a).im ≠ f (c a).re := fun h => ha ((hAc a has).2 h)
      have hpush : ContinuousAt (push f m M) (c a) := (continuousOn_push hf).continuousAt
        ((isOpen_ne_fun Complex.continuous_im (hf.comp Complex.continuous_re)).mem_nhds hne)
      have hq : ContinuousAt (q 1) (c a) := by
        have h : q 1 = fun z => z + push f m M z * Complex.I := funext fun z => by
          apply Complex.ext <;> simp [q]
        rw [h]
        exact continuousAt_id.add
          ((Complex.continuous_ofReal.continuousAt.comp hpush).mul continuousAt_const)
      refine ContinuousAt.congr (f := fun b => c.symm (q 1 (c b)))
        (hsymm.continuousAt.comp (ContinuousAt.comp (f := c) hq
          (c.continuousOn.continuousAt (c.open_source.mem_nhds has)))) ?_
      filter_upwards [c.open_source.mem_nhds has] with b hb using (if_pos hb).symm
    · have hclosed : IsClosed (c.symm '' box N) := ((isCompact_box N).image hsymm).isClosed
      have hmem : a ∉ c.symm '' box N := by
        rintro ⟨z, -, rfl⟩
        exact has (c.map_target (hct z))
      refine continuousAt_id.congr ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hmem] with b hb
      by_cases hbs : b ∈ c.source
      · have hcb : c b ∉ box N := fun h => hb ⟨_, h, c.left_inv hbs⟩
        have h0 : q 1 (c b) = c b := by
          apply Complex.ext <;> simp [q, push_eq_zero hm hN hMN hfN hcb]
        show b = P b
        rw [show P b = _ from if_pos hbs, h0, c.left_inv hbs]
      · exact (if_neg hbs).symm
  have himage : IsPreconnected (P '' Aᶜ) := hA.image P hcont
  rcases (A ∪ c.symm '' box m)ᶜ.eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he]
    exact isPreconnected_empty
  have hsub : (A ∪ c.symm '' box m)ᶜ ⊆ Aᶜ := compl_subset_compl.2 subset_union_left
  refine isPreconnected_of_forall (P a₀) fun a ha => ?_
  by_cases has : a ∈ c.source
  · set γ : ℝ → S := fun s => c.symm (q s (c a))
    have hγ : Continuous γ := hsymm.comp (by
      have h : (fun s => q s (c a)) = fun s : ℝ => c a + (s * push f m M (c a) : ℝ) * Complex.I :=
        funext fun s => by apply Complex.ext <;> simp [q]
      rw [h]
      fun_prop)
    have h0 : γ 0 = a := by
      have : q 0 (c a) = c a := by apply Complex.ext <;> simp [q]
      show c.symm (q 0 (c a)) = a
      rw [this, c.left_inv has]
    have h1 : γ 1 = P a := (if_pos has).symm
    refine ⟨P '' Aᶜ ∪ γ '' Icc 0 1, union_subset hPA.image_subset ?_,
      .inl (mem_image_of_mem P (hsub ha₀)), .inr ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩,
      himage.union (P a) (mem_image_of_mem P (hsub ha)) ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
        (isPreconnected_Icc.image γ hγ.continuousOn)⟩
    rintro _ ⟨s, hs, rfl⟩ (h | ⟨z, hz, h⟩)
    · exact hqm a has (hsub ha) s hs.1 h
    · have h' : z = q s (c a) := by
        rw [← c.right_inv (hct z), h]
        exact c.right_inv (hct _)
      refine push_off_box (f := f) (M := M) hfm (fun h => hsub ha ((hAc a has).2 h))
        (fun h => ha (.inr ⟨_, h, c.left_inv has⟩)) hs.1 ?_
      simpa [h', q, box] using hz
  · exact ⟨P '' Aᶜ, hPA.image_subset, mem_image_of_mem P (hsub ha₀), ⟨a, hsub ha, if_neg has⟩,
      himage⟩

end BorderedFloer.Isotopy
