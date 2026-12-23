/-
The edges of a triangle cut the open pair of pants into two discs.
-/
import Canon.Lemmas.FurtherTheory.PantsTriangle.NormalForm

/-!
# The two sides of a triangle in a pair of pants

By the normal form the complement of the edges in the open pair of pants consists of two open
half planes.  So it is the union of two open discs, and every edge lies on the frontier of both.

## Main results

* `FurtherTheory.PantsTriangle.exists_discs`.
-/

open Metric Set Surface.Planar Filter Topology

noncomputable section

namespace FurtherTheory.PantsTriangle

variable {A B C : Set ℂ}

/-- An open half plane above or below the real axis is an open disc. -/
theorem nonempty_homeomorph_halfPlane {ε : ℝ} (hε : ε ≠ 0) :
    Nonempty ({z : ℂ | 0 < ε * z.im} ≃ₜ ball (0 : ℂ) 1) := by
  have hmem : ∀ w : ℝ × ℝ, 0 < ε * (⟨w.1, Real.exp w.2 / ε⟩ : ℂ).im := fun w => by
    rw [mul_div_cancel₀ _ hε]
    exact Real.exp_pos _
  have hc : Continuous fun w : ℝ × ℝ => (⟨w.1, Real.exp w.2 / ε⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun w : ℝ × ℝ => (w.1, Real.exp w.2 / ε))
  let e : {z : ℂ | 0 < ε * z.im} ≃ₜ ℝ × ℝ :=
    { toFun := fun z => (z.1.re, Real.log (ε * z.1.im))
      invFun := fun w => ⟨_, hmem w⟩
      left_inv := fun z => Subtype.ext (Complex.ext rfl (by
        simp only [Real.exp_log z.2]
        exact mul_div_cancel_left₀ _ hε))
      right_inv := fun w => Prod.ext rfl (by
        simp only
        rw [mul_div_cancel₀ _ hε, Real.log_exp])
      continuous_toFun := by
        refine (Complex.continuous_re.comp continuous_subtype_val).prodMk (Continuous.log ?_ ?_)
        · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)
        · exact fun z => (show 0 < ε * z.1.im from z.2).ne'
      continuous_invFun := hc.subtype_mk hmem }
  exact ⟨e.trans (Complex.equivRealProdCLM.symm.toHomeomorph.trans Homeomorph.unitBall)⟩

/-- **The two sides of a triangle.**  The edges cut the open pair of pants into two open discs,
and both have all edges on their frontier. -/
theorem exists_discs (hA : IsPantsArc A leftPoint rightPoint)
    (hB : IsPantsArc B leftPoint outerPoint) (hC : IsPantsArc C rightPoint outerPoint)
    (hAB : A ∩ B = {leftPoint}) (hAC : A ∩ C = {rightPoint}) (hBC : B ∩ C = {outerPoint}) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ∪ V = openHoledDisc 2 pantsHoles \ (A ∪ B ∪ C) ∧ Nonempty (U ≃ₜ ball (0 : ℂ) 1) ∧
      Nonempty (V ≃ₜ ball (0 : ℂ) 1) ∧ A ∪ B ∪ C ⊆ frontier U ∩ frontier V := by
  obtain ⟨Φ, hs, ht, hΦA, hΦB, hΦC⟩ := exists_normalForm hA hB hC hAB hAC hBC
  have hmem : ∀ ε : ℝ, {z : ℂ | 0 < ε * z.im} ⊆ Φ.target := by
    intro ε z hz
    rw [ht]
    rintro (rfl | rfl) <;> simp at hz
  have hdisc : ∀ ε : ℝ, ε ≠ 0 → Nonempty (Φ.symm '' {z : ℂ | 0 < ε * z.im} ≃ₜ ball (0 : ℂ) 1) :=
    fun ε hε => (nonempty_homeomorph_halfPlane hε).map
      (Φ.symm.homeomorphOfImageSubsetSource (hmem ε) rfl).symm.trans
  have hopen : ∀ ε : ℝ, IsOpen (Φ.symm '' {z : ℂ | 0 < ε * z.im}) := fun ε =>
    Φ.symm.isOpen_image_of_subset_source
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)) (hmem ε)
  have hside : ∀ {ε : ℝ} {z : ℂ}, z ∈ Φ.symm '' {z : ℂ | 0 < ε * z.im} ↔
      z ∈ openHoledDisc 2 pantsHoles ∧ 0 < ε * (Φ z).im := by
    intro ε z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hs ▸ Φ.map_target (hmem ε hw), by rwa [Φ.right_inv (hmem ε hw)]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Φ z, h2, Φ.left_inv (hs ▸ h1)⟩
  have hedge : ∀ z ∈ openHoledDisc 2 pantsHoles, z ∈ A ∪ B ∪ C ↔ (Φ z).im = 0 := by
    intro z hz
    constructor
    · rintro ((h | h) | h)
      · obtain ⟨x, -, hx⟩ := hΦA.le ⟨z, ⟨h, hz⟩, rfl⟩
        rw [← hx, Complex.ofReal_im]
      · obtain ⟨x, -, hx⟩ := hΦB.le ⟨z, ⟨h, hz⟩, rfl⟩
        rw [← hx, Complex.ofReal_im]
      · obtain ⟨x, -, hx⟩ := hΦC.le ⟨z, ⟨h, hz⟩, rfl⟩
        rw [← hx, Complex.ofReal_im]
    · intro h
      have hx : Φ z = ((Φ z).re : ℂ) := Complex.ext (by simp) (by simpa using h)
      have hback : ∀ {X : Set ℂ} {S : Set ℝ},
          Φ '' (X ∩ openHoledDisc 2 pantsHoles) = ((↑) : ℝ → ℂ) '' S → (Φ z).re ∈ S → z ∈ X := by
        intro X S hXS hS
        obtain ⟨w, ⟨hw, hwo⟩, h'⟩ := hXS.ge ⟨_, hS, rfl⟩
        exact Φ.injOn (hs.symm ▸ hwo) (hs.symm ▸ hz) (h'.trans hx.symm) ▸ hw
      have hne := ht.le (Φ.map_source (hs.symm ▸ hz))
      rcases lt_trichotomy (Φ z).re (-1) with h1 | h1 | h1
      · exact Or.inl (Or.inr (hback hΦB h1))
      · exact absurd (Or.inl (by rw [hx, h1]; simp)) hne
      rcases lt_trichotomy (Φ z).re 1 with h2 | h2 | h2
      · exact Or.inl (Or.inl (hback hΦA ⟨h1, h2⟩))
      · exact absurd (Or.inr (by rw [hx, h2]; simp)) hne
      · exact Or.inr (hback hΦC h2)
  have hclos : ∀ {X : Set ℂ} {p q : ℂ}, IsPantsArc X p q →
      X ⊆ closure (X ∩ openHoledDisc 2 pantsHoles) := by
    intro X p q h z hz
    have hsub : X \ {p, q} ⊆ X ∩ openHoledDisc 2 pantsHoles := fun w hw =>
      ⟨hw.1, mem_of_isPantsArc h hw.1 (fun e => hw.2 (Or.inl e)) fun e => hw.2 (Or.inr e)⟩
    by_cases hp : z = p
    · exact hp ▸ closure_mono hsub (isArc_of_isPantsArc h).left_mem_closure_diff
    by_cases hq : z = q
    · exact hq ▸ closure_mono hsub (isArc_of_isPantsArc h).right_mem_closure_diff
    exact subset_closure ⟨hz, mem_of_isPantsArc h hz hp hq⟩
  have hfront : ∀ ε : ℝ, ε ≠ 0 → A ∪ B ∪ C ⊆ frontier (Φ.symm '' {z : ℂ | 0 < ε * z.im}) := by
    intro ε hε
    have key : (A ∪ B ∪ C) ∩ openHoledDisc 2 pantsHoles ⊆
        frontier (Φ.symm '' {z : ℂ | 0 < ε * z.im}) := by
      rintro z ⟨hz, hzo⟩
      have him := (hedge z hzo).1 hz
      rw [(hopen ε).frontier_eq]
      refine ⟨?_, fun h => ?_⟩
      · have hz' : z ∈ Φ.source := hs.symm ▸ hzo
        have h1 : ContinuousAt Φ.symm (Φ z) := Φ.continuousAt_symm (Φ.map_source hz')
        have h2 : Φ z ∈ closure {z : ℂ | 0 < ε * z.im} := by
          have h3 : ContinuousWithinAt (fun t : ℝ => Φ z + (t * ε : ℝ) * Complex.I) (Ioi 0) 0 := by
            fun_prop
          have h4 : MapsTo (fun t : ℝ => Φ z + (t * ε : ℝ) * Complex.I) (Ioi 0)
              {z : ℂ | 0 < ε * z.im} := fun t ht => by
            have : 0 < ε * (t * ε) := by
              rw [mul_left_comm]
              exact mul_pos ht (mul_self_pos.2 hε)
            simpa [him] using this
          simpa using h3.mem_closure (by rw [closure_Ioi]; exact self_mem_Ici) h4
        rw [← Φ.left_inv hz']
        exact h1.continuousWithinAt.mem_closure_image h2
      · have := (hside.1 h).2
        rw [him, mul_zero] at this
        exact this.false
    refine fun z hz => isClosed_frontier.closure_subset_iff.2 key ?_
    rcases hz with (hz | hz) | hz
    · exact closure_mono (inter_subset_inter_left _ fun w hw => Or.inl (Or.inl hw)) (hclos hA hz)
    · exact closure_mono (inter_subset_inter_left _ fun w hw => Or.inl (Or.inr hw)) (hclos hB hz)
    · exact closure_mono (inter_subset_inter_left _ fun w hw => Or.inr hw) (hclos hC hz)
  refine ⟨_, _, hopen 1, hopen (-1), ?_, ?_, hdisc 1 one_ne_zero, hdisc (-1) (by norm_num),
    subset_inter (hfront 1 one_ne_zero) (hfront (-1) (by norm_num))⟩
  · refine disjoint_left.2 fun z h1 h2 => ?_
    linarith [(hside.1 h1).2, (hside.1 h2).2]
  · ext z
    rw [mem_union, hside, hside, Set.mem_sdiff, ← and_or_left]
    refine and_congr_right fun hz => ?_
    rw [hedge z hz, one_mul, neg_one_mul, neg_pos, or_comm, ← ne_eq, ne_iff_lt_or_gt]

end FurtherTheory.PantsTriangle
