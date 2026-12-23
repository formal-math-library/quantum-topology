/-
The closed curves of the different cycles of a system of strands cross one another.
-/
import Canon.Lemmas.FurtherNotions.Band.StrandLoop
import Canon.Lemmas.FurtherNotions.Bracelet.JordanClass

/-!
# The curves of different cycles

* `FurtherNotions.cycleCurve σ E i₀`: the union of the images of the strands of the cycle of `i₀` under
  the exponential function.
* `FurtherNotions.IsStrandSystem.crossesAt_cycleCurve`: the curves of two different cycles cross at
  their common points.
* `FurtherNotions.IsStrandSystem.notMem_cycleCurve`: the curves of three different cycles have no common
  point.
-/

open Set Topology MarkedSurface
open scoped Real

namespace FurtherNotions

variable {θ : ℝ} {k : ℕ} {x : Fin k → ℝ} {σ : Equiv.Perm (Fin k)} {E : Fin k → Set ℂ}

/-- The closed curve of the cycle of `i₀`: the union of the images of the strands of the cycle under
the exponential function. -/
def cycleCurve (σ : Equiv.Perm (Fin k)) (E : Fin k → Set ℂ) (i₀ : Fin k) : Set ℂ :=
  ⋃ i ∈ {i | σ.SameCycle i₀ i}, Complex.exp '' E i

/-- A point of the open strip and a point of the closed strip with the same exponential are
equal. -/
theorem eq_of_exp_eq_of_abs_lt {v w : ℂ} (hv : |v.im| < π) (hw : |w.im| ≤ π)
    (h : Complex.exp v = Complex.exp w) : v = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him : v.im = w.im + n * (2 * π) := by
    rw [hn]
    simp
  have h1 := abs_lt.1 hv
  have h2 := abs_le.1 hw
  have h3 : (n : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [Real.pi_pos]
  have h4 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith [Real.pi_pos]
  have h5 : n = 0 := by
    have h6 : n < 1 := by exact_mod_cast h3
    have h7 : -1 < n := by exact_mod_cast h4
    omega
  rw [hn, h5]
  simp

namespace IsStrandSystem

/-- Points of strands of different cycles with the same exponential are equal. -/
theorem eq_of_exp_eq_of_not_sameCycle (h : IsStrandSystem θ x σ E) {i j : Fin k}
    (hij : ¬ σ.SameCycle i j) {v w : ℂ} (hv : v ∈ E i) (hw : w ∈ E j)
    (hvw : Complex.exp v = Complex.exp w) : v = w := by
  have hv1 := (h.strand i).abs_im_le v hv
  have hw1 := (h.strand j).abs_im_le w hw
  rcases hv1.lt_or_eq with h1 | h1
  · exact eq_of_exp_eq_of_abs_lt h1 hw1 hvw
  rcases hw1.lt_or_eq with h2 | h2
  · exact (eq_of_exp_eq_of_abs_lt h2 hv1 hvw.symm).symm
  -- otherwise both are ends of strands
  exfalso
  have hre : v.re = w.re := by
    have h3 := congrArg (fun z => ‖z‖) hvw
    simpa [Complex.norm_exp] using h3
  have hend : ∀ {i z}, z ∈ E i → |z.im| = π → ∃ l, σ.SameCycle i l ∧ z.re = x l := by
    intro i z hz h3
    rcases (abs_eq Real.pi_pos.le).1 h3 with h4 | h4
    · exact ⟨σ i, Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl σ i),
        (h.strand i).high z hz (by rw [h4]; exact (h.strand i).lt_pi)⟩
    · exact ⟨i, Equiv.Perm.SameCycle.refl σ i,
        (h.strand i).low z hz (by rw [h4]; exact neg_lt_neg (h.strand i).lt_pi)⟩
  obtain ⟨l, hl, hvl⟩ := hend hv h1
  obtain ⟨m, hm, hwm⟩ := hend hw h2
  have hlm : l = m := h.strictMono.injective (hvl.symm.trans (hre.trans hwm))
  exact hij (hl.trans (hlm ▸ hm.symm))

/-- A common point of the curves of two different cycles is the image of the crossing of a strand of
the one with a strand of the other. -/
theorem exists_mem_inter (h : IsStrandSystem θ x σ E) {i₀ j₀ : Fin k} (hij : ¬ σ.SameCycle i₀ j₀)
    {p : ℂ} (hp : p ∈ cycleCurve σ E i₀ ∩ cycleCurve σ E j₀) :
    ∃ i j w, σ.SameCycle i₀ i ∧ σ.SameCycle j₀ j ∧ i ≠ j ∧ w ∈ E i ∩ E j ∧ Complex.exp w = p := by
  obtain ⟨i, hi, v, hv, rfl⟩ := mem_iUnion₂.1 hp.1
  obtain ⟨j, hj, w, hw, hvw⟩ := mem_iUnion₂.1 hp.2
  have h1 : ¬ σ.SameCycle i j := fun h1 => hij (hi.trans (h1.trans hj.symm))
  have h2 := h.eq_of_exp_eq_of_not_sameCycle h1 hv hw hvw.symm
  exact ⟨i, j, v, hi, hj, fun e => h1 (e ▸ Equiv.Perm.SameCycle.refl σ i), ⟨hv, h2 ▸ hw⟩, rfl⟩

/-- **Curves of different cycles cross.**  The closed curves of two different cycles cross at their
common points. -/
theorem crossesAt_cycleCurve (h : IsStrandSystem θ x σ E) {i₀ j₀ : Fin k}
    (hij : ¬ σ.SameCycle i₀ j₀) {p : ℂ} (hp : p ∈ cycleCurve σ E i₀ ∩ cycleCurve σ E j₀) :
    CrossesAt (cycleCurve σ E i₀) (cycleCurve σ E j₀) p := by
  obtain ⟨i, j, w, hi, hj, hne, hw, rfl⟩ := h.exists_mem_inter hij hp
  obtain ⟨e, hwe, hw0, hei, hej⟩ := h.crosses i j hne w hw
  rw [image_inter_source_eq_iff] at hei hej
  -- a neighbourhood of the crossing without other strands
  have hU : IsClosed (⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, E l) :=
    (toFinite {l : Fin k | l ≠ i ∧ l ≠ j}).isClosed_biUnion fun l _ =>
      (h.strand l).isArc.isCompact.isClosed
  have hwU : w ∈ (⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, E l)ᶜ := fun h1 => by
    obtain ⟨l, hl, hwl⟩ := mem_iUnion₂.1 h1
    exact h.triple i j l hne hl.1.symm hl.2.symm w hw hwl
  have hws : w ∈ Complex.expOpenPartialHomeomorph.source := abs_lt.1 (h.abs_im_lt hne hw)
  have hlog : Complex.expOpenPartialHomeomorph.symm (Complex.exp w) = w :=
    Complex.expOpenPartialHomeomorph.left_inv hws
  -- near the crossing each curve is one strand
  have key : ∀ {i₁ j₁ i j : Fin k}, σ.SameCycle i₁ i → σ.SameCycle j₁ j → ¬ σ.SameCycle i₁ j₁ →
      ∀ z ∈ Complex.expOpenPartialHomeomorph.target,
        Complex.expOpenPartialHomeomorph.symm z ∉ ⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, E l →
        (z ∈ cycleCurve σ E i₁ ↔ Complex.expOpenPartialHomeomorph.symm z ∈ E i) := by
    intro i₁ j₁ i j hi hj hij z hz hzU
    have hz1 : |(Complex.expOpenPartialHomeomorph.symm z).im| < π :=
      abs_lt.2 (Complex.expOpenPartialHomeomorph.map_target hz)
    have hz2 : Complex.exp (Complex.expOpenPartialHomeomorph.symm z) = z :=
      Complex.expOpenPartialHomeomorph.right_inv hz
    constructor
    · intro h1
      obtain ⟨l, hl, v, hv, hvz⟩ := mem_iUnion₂.1 h1
      have h2 := eq_of_exp_eq_of_abs_lt hz1 ((h.strand l).abs_im_le v hv) (hz2.trans hvz.symm)
      by_contra h3
      refine hzU (mem_iUnion₂.2 ⟨l, ⟨?_, ?_⟩, h2 ▸ hv⟩)
      · rintro rfl
        exact h3 (h2 ▸ hv)
      · rintro rfl
        exact hij (Equiv.Perm.SameCycle.trans hl hj.symm)
    · exact fun h1 => mem_iUnion₂.2 ⟨i, hi, _, h1, hz2⟩
  refine ⟨Complex.expOpenPartialHomeomorph.symm.trans (e.restrOpen _ hU.isOpen_compl), ?_, ?_, ?_,
    ?_⟩
  · refine ⟨Complex.expOpenPartialHomeomorph.map_source hws, ?_⟩
    change Complex.expOpenPartialHomeomorph.symm (Complex.exp w) ∈ e.source ∩ _
    rw [hlog]
    exact ⟨hwe, hwU⟩
  · change e (Complex.expOpenPartialHomeomorph.symm (Complex.exp w)) = 0
    rw [hlog, hw0]
  · rw [image_inter_source_eq_iff]
    rintro z ⟨hz, hz1, hz2⟩
    exact (key hi hj hij z hz hz2).trans (hei _ hz1)
  · rw [image_inter_source_eq_iff]
    rintro z ⟨hz, hz1, hz2⟩
    refine (key hj hi (fun h1 => hij h1.symm) z hz fun h1 => hz2 ?_).trans (hej _ hz1)
    obtain ⟨l, hl, h2⟩ := mem_iUnion₂.1 h1
    exact mem_iUnion₂.2 ⟨l, ⟨hl.2, hl.1⟩, h2⟩

/-- The closed curves of three different cycles have no common point. -/
theorem notMem_cycleCurve (h : IsStrandSystem θ x σ E) {i₀ j₀ l₀ : Fin k}
    (hij : ¬ σ.SameCycle i₀ j₀) (hil : ¬ σ.SameCycle i₀ l₀) (hjl : ¬ σ.SameCycle j₀ l₀) {p : ℂ}
    (hp : p ∈ cycleCurve σ E i₀ ∩ cycleCurve σ E j₀) : p ∉ cycleCurve σ E l₀ := fun hpl => by
  obtain ⟨i, j, w, hi, hj, hne, hw, rfl⟩ := h.exists_mem_inter hij hp
  obtain ⟨l, hl, v, hv, hvw⟩ := mem_iUnion₂.1 hpl
  have h1 : v = w := h.eq_of_exp_eq_of_not_sameCycle
    (fun h2 => hil (hi.trans (h2.symm.trans (Equiv.Perm.SameCycle.symm hl)))) hv hw.1 hvw
  refine h.triple i j l hne ?_ ?_ w hw (h1 ▸ hv)
  · rintro rfl
    exact hil (hi.trans (Equiv.Perm.SameCycle.symm hl))
  · rintro rfl
    exact hjl (hj.trans (Equiv.Perm.SameCycle.symm hl))

end IsStrandSystem

/-- If two subsets of the ring cross at a point, then so do their images in the surface. -/
theorem crossesAt_ringMap_image {S : Type*} [TopologicalSpace S] {M L : Set S} {c : Circle × ℝ → S}
    (hc : IsAnnularNeighbourhood M L c) {K K' : Set ℂ} (hK : K ⊆ Bracelet.ring)
    (hK' : K' ⊆ Bracelet.ring) {z : ℂ} (hz : z ∈ Bracelet.ring) (h : CrossesAt K K' z) :
    CrossesAt (Bracelet.ringMap c '' K) (Bracelet.ringMap c '' K') (Bracelet.ringMap c z) := by
  obtain ⟨e, hsrc, het, hes⟩ := Bracelet.exists_ringChart hc
  obtain ⟨f, hzf, hf0, hfK, hfK'⟩ := h
  rw [image_inter_source_eq_iff] at hfK hfK'
  have hleft : ∀ w ∈ Bracelet.ring, e (Bracelet.ringMap c w) = w := fun w hw => by
    rw [← hes w hw]
    exact e.right_inv (het ▸ hw)
  have hmem : ∀ w ∈ Bracelet.ring, Bracelet.ringMap c w ∈ e.source := fun w hw => by
    rw [← hes w hw]
    exact e.map_target (het ▸ hw)
  have hiff : ∀ {K : Set ℂ}, K ⊆ Bracelet.ring → ∀ q ∈ e.source,
      (q ∈ Bracelet.ringMap c '' K ↔ e q ∈ K) := fun {K} hK q hq => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [hleft w (hK hw)]
    · exact fun hw => ⟨e q, hw, by rw [← hes _ (hK hw), e.left_inv hq]⟩
  refine ⟨e.trans f, ⟨hmem z hz, ?_⟩, ?_, ?_, ?_⟩
  · change e (Bracelet.ringMap c z) ∈ f.source
    rwa [hleft z hz]
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hleft z hz, hf0]
  · rw [image_inter_source_eq_iff]
    exact fun q hq => (hiff hK q hq.1).trans (hfK _ hq.2)
  · rw [image_inter_source_eq_iff]
    exact fun q hq => (hiff hK' q hq.1).trans (hfK' _ hq.2)

end FurtherNotions
