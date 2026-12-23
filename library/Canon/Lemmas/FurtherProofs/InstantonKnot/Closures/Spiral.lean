/-
A stack of floors as a spiral staircase.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stack

/-!
# Spirals

In a space with a stack of floors over a surface the product of the band and a circle may be divided
into floors otherwise: each floor rises to the next one while it crosses the band.  Then the floors
and the stairs are one surface, the spiral staircase, and the space is made from the product of the
staircase with an interval.

## Main definition

* `InstantonKnot.IsSpiral r ψ w r'`: the map `r'` uses the staircase in the place of the floors.

## Main results

* `InstantonKnot.IsStack.exists_isSpiral`: the second map exists.
* `InstantonKnot.IsSpiral.isFolding`: it glues the top to the bottom.
* `InstantonKnot.IsSpiral.exp_height`: the heights differ by the map to the circle that winds once
  across the torus round the band.
-/

open Set Topology Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M S T Z : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace Z] {f : M → ℝ} {g : ℝ → ℝ} {r : M ⊕ Icc (-1 : ℝ) 1 × T → Z}
  {E : M → Icc (-1 : ℝ) 1 × T → Prop} {ψ : T → S × Circle} {k : ℕ} {b : Circle × ℝ → S}
  {A : Set S} {w : (Circle × Circle) × ℝ → Z} {r' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A → Z}

/-- The map `r'` is `r` off the torus `w` round the band, and it uses the staircase in the place of
the floors. -/
structure IsSpiral (r : M ⊕ Icc (-1 : ℝ) 1 × T → Z) (ψ : T → S × Circle)
    (w : (Circle × Circle) × ℝ → Z) (r' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A → Z) : Prop where
  apply_inl : ∀ m, r' (.inl m) = r (.inl m)
  apply_band : ∀ t q z s, q.1.1 = b (z, s) → r' (.inr (t, q)) = w ((heading k q.1.2 t, z), s)
  apply_off : ∀ t q x, ψ x = q.1 → q.1.1 ∉ range b → r' (.inr (t, q)) = r (.inr (t, x))

namespace IsStack

variable (h : IsStack f g E r ψ k b A)
include h

/-- The points of the staircase off the band are those of the floors. -/
theorem exists_apply_eq {q : stairs k b A} (hq : q.1.1 ∉ range b) : ∃ x, ψ x = q.1 :=
  h.range_eq.superset ⟨q.2.1.trans (wind_of_notMem hq), q.2.2⟩

/-- The space is made from the staircase in the place of the floors. -/
theorem exists_isSpiral (w : (Circle × Circle) × ℝ → Z) (hb : Injective b) :
    ∃ r' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A → Z, IsSpiral r ψ w r' := by
  refine ⟨Sum.elim (fun m => r (.inl m)) fun q =>
    extend b (fun p => w ((heading k q.2.1.2 q.1, p.1), p.2)) (fun _ =>
      extend ψ (fun x => r (.inr (q.1, x))) (fun _ => w ((1, 1), 0)) q.2.1) q.2.1.1,
    fun m => rfl, fun t q z s hq => ?_, fun t q x hx hq => ?_⟩
  · simp only [Sum.elim_inr, hq, hb.extend_apply]
  · simp only [Sum.elim_inr, extend_apply' _ _ _ hq]
    rw [← hx, h.isEmbedding.injective.extend_apply]

end IsStack

namespace IsSpiral

variable (hr : IsSpiral r ψ w r') (h : IsStack f g E r ψ k b A) (hw : IsTorusRound r ψ k b w)
include hr h

/-- A point off the torus has the same image as one of the floors, of the same height. -/
theorem exists_apply_eq (y' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A) (hy : r' y' ∉ range w) :
    ∃ y, r y = r' y' ∧ piecesHeight f g y = piecesHeight f g y' := by
  rcases y' with m | ⟨t, q⟩
  · exact ⟨.inl m, (hr.apply_inl m).symm, rfl⟩
  · have hq : q.1.1 ∉ range b := fun ⟨p, hp⟩ => hy ⟨_, (hr.apply_band t q p.1 p.2 hp.symm).symm⟩
    obtain ⟨x, hx⟩ := h.exists_apply_eq hq
    exact ⟨.inr (t, x), (hr.apply_off t q x hx hq).symm, rfl⟩

include hw

/-- The points over the torus are those of the staircase over the band. -/
theorem exists_of_mem (y' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A) (hy : r' y' ∈ range w) :
    ∃ t q, y' = .inr (t, q) ∧ q.1.1 ∈ range b := by
  rcases y' with m | ⟨t, q⟩
  · rw [hr.apply_inl] at hy
    obtain ⟨t, x, h1, -⟩ := hw.exists_of_mem _ hy
    exact absurd h1 Sum.inl_ne_inr
  · refine ⟨t, q, rfl, by_contra fun hq => ?_⟩
    obtain ⟨x, hx⟩ := h.exists_apply_eq hq
    rw [hr.apply_off t q x hx hq] at hy
    obtain ⟨t', x', h1, h2⟩ := hw.exists_of_mem _ hy
    obtain rfl := (Prod.mk.inj (Sum.inr_injective h1)).2
    exact hq (hx ▸ h2)

omit hw in
/-- A point off the torus has the same image as one of the staircase, of the same height. -/
theorem exists_eq_apply (hw : IsTorusRound r ψ k b w) (y : M ⊕ Icc (-1 : ℝ) 1 × T)
    (hy : r y ∉ range w) : ∃ y', r' y' = r y ∧ piecesHeight f g y' = piecesHeight f g y := by
  rcases y with m | ⟨t, x⟩
  · exact ⟨.inl m, hr.apply_inl m, rfl⟩
  · have hx : (ψ x).1 ∉ range b := fun ⟨p, hp⟩ => hy ⟨_, (hw.apply_eq t x p.1 p.2 hp.symm).symm⟩
    have h1 := h.range_eq.subset (mem_range_self x)
    exact ⟨.inr (t, ⟨ψ x, h1.1.trans (wind_of_notMem hx).symm, h1.2⟩), hr.apply_off _ _ x rfl hx,
      rfl⟩

/-- The map is continuous. -/
theorem continuous [T2Space S] (hb : IsOpenEmbedding b) : Continuous r' := by
  refine continuous_sum_dom.2 ⟨?_, continuous_iff_continuousAt.2 ?_⟩
  · exact (h.isFolding.continuous.comp continuous_inl).congr fun m => (hr.apply_inl m).symm
  rintro ⟨t, q⟩
  have hp : Continuous fun p : Icc (-1 : ℝ) 1 × stairs k b A => p.2.1.1 := by fun_prop
  by_cases hq : q.1.1 ∈ range b
  · have : Nonempty (Circle × ℝ) := ⟨(1, 0)⟩
    let B := hb.toOpenPartialHomeomorph b
    have hB : ∀ p, B.symm (b p) = p := fun p => B.left_inv (mem_univ p)
    have h1 : ContinuousAt (fun p : Icc (-1 : ℝ) 1 × stairs k b A => B.symm p.2.1.1) (t, q) :=
      ContinuousAt.comp (g := B.symm) (B.continuousAt_symm
        ((hb.toOpenPartialHomeomorph_target b).symm ▸ hq)) hp.continuousAt
    have h2 : Continuous fun p : Icc (-1 : ℝ) 1 × stairs k b A => heading k p.2.1.2 p.1 :=
      continuous_heading.comp (f := fun p : Icc (-1 : ℝ) 1 × stairs k b A => (p.2.1.2, (p.1 : ℝ)))
        (by fun_prop)
    refine (hw.isOpenEmbedding.continuous.continuousAt.comp
      ((h2.continuousAt.prodMk h1.fst).prodMk h1.snd)).congr ?_
    filter_upwards [hp.continuousAt.preimage_mem_nhds (hb.isOpen_range.mem_nhds hq)] with p hp
    obtain ⟨x, hx⟩ := hp
    refine Eq.trans ?_ (hr.apply_band p.1 p.2 x.1 x.2 hx.symm).symm
    simp only [comp_apply, ← hx, hB]
  · let O : Set (Icc (-1 : ℝ) 1 × stairs k b A) := {p | p.2.1.1 ∉ b '' (univ ×ˢ Icc (-1) 1)}
    have hO : IsOpen O := ((isCompact_univ.prod isCompact_Icc).image
      hb.continuous).isClosed.isOpen_compl.preimage hp
    have h1 : ∀ p : O, ∃ x, ψ x = p.1.2.1 := fun p => by
      refine h.range_eq.superset ⟨p.1.2.2.1.trans ?_, p.1.2.2.2⟩
      by_cases h2 : p.1.2.1.1 ∈ range b
      · obtain ⟨⟨z, s⟩, h2⟩ := h2
        rw [← h2]
        refine wind_apply_of_le hb.injective (not_lt.1 fun h3 => p.2 ⟨(z, s), ⟨trivial, ?_⟩, h2⟩)
        exact abs_le.1 h3.le
      · exact wind_of_notMem h2
    choose c hc using h1
    have hcc : Continuous c := h.isEmbedding.continuous_iff.2 <| by
      rw [show ψ ∘ c = fun p => p.1.2.1 from funext hc]
      fun_prop
    have h2 : ContinuousOn (fun p => r' (.inr p)) O := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      refine (h.isFolding.continuous.comp (continuous_inr.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk hcc))).congr fun p => ?_
      by_cases h2 : p.1.2.1.1 ∈ range b
      · obtain ⟨⟨z, s⟩, h2⟩ := h2
        refine (hw.apply_eq p.1.1 (c p) z s (by rw [hc, h2])).trans ?_
        rw [hc]
        exact (hr.apply_band p.1.1 p.1.2 z s h2.symm).symm
      · exact (hr.apply_off p.1.1 p.1.2 (c p) (hc p) h2).symm
    exact h2.continuousAt (hO.mem_nhds fun h3 => hq (image_subset_range _ _ h3))

/-- Two points of the staircase with one image in the torus. -/
theorem eq_or_of_mem (hk : 0 < k) {y y' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A}
    (hy : r' y ∈ range w) (he : r' y = r' y') : ∃ t q t' q', y = .inr (t, q) ∧ y' = .inr (t', q') ∧
      ((t : ℝ) = t' ∧ q = q' ∨ (t : ℝ) = 1 ∧ (t' : ℝ) = -1 ∨ (t : ℝ) = -1 ∧ (t' : ℝ) = 1) := by
  obtain ⟨t, q, rfl, ⟨⟨z, s⟩, hq⟩⟩ := hr.exists_of_mem h hw y hy
  obtain ⟨t', q', rfl, ⟨⟨z', s'⟩, hq'⟩⟩ := hr.exists_of_mem h hw y' (he ▸ hy)
  refine ⟨t, q, t', q', rfl, rfl, ?_⟩
  rw [hr.apply_band t q z s hq.symm, hr.apply_band t' q' z' s' hq'.symm] at he
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (hw.isOpenEmbedding.injective he)
  obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
  have h3 := congrArg (· ^ k) h2
  have h4 : q.1.1 = q'.1.1 := hq.symm.trans hq'
  simp only [heading_pow hk, q.2.1, q'.2.1, h4] at h3
  rcases eq_or_of_exp_eq t.2 t'.2 (mul_left_cancel h3) with h5 | h5 | h5
  · refine .inl ⟨h5, Subtype.ext (Prod.ext h4 ?_)⟩
    rw [h5] at h2
    exact mul_right_cancel h2
  · exact .inr (.inl h5)
  · exact .inr (.inr h5)

/-- **The space is made from the staircase in the place of the floors.** -/
theorem isFolding [T2Space S] (hk : 0 < k) (hb : IsOpenEmbedding b) (hbA : range b ⊆ A)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t) : IsFolding (piecesHeight f g) r' where
  continuous := hr.continuous h hw hb
  surjective z := by
    by_cases hz : z ∈ range w
    · obtain ⟨⟨⟨η, x⟩, s⟩, rfl⟩ := hz
      obtain ⟨ξ, hξ, t, ht, he⟩ := exists_heading_eq hk η (wind b (b (x, s)))
      exact ⟨.inr (⟨t, ht⟩, ⟨(b (x, s), ξ), hξ, .inl (hbA (mem_range_self _))⟩),
        (hr.apply_band _ _ x s rfl).trans (by rw [he])⟩
    · obtain ⟨y, rfl⟩ := h.isFolding.surjective z
      obtain ⟨y', h1, -⟩ := hr.exists_eq_apply h hw y hz
      exact ⟨y', h1⟩
  height y y' he := by
    by_cases hy : r' y ∈ range w
    · obtain ⟨t, q, t', q', rfl, rfl, h1⟩ := hr.eq_or_of_mem h hw hk hy he
      simp only [piecesHeight, Sum.elim_inr, hg _ t.2, hg _ t'.2]
      exact h1.imp_left And.left
    · obtain ⟨x, h1, h2⟩ := hr.exists_apply_eq h y hy
      obtain ⟨x', h3, h4⟩ := hr.exists_apply_eq h y' (he ▸ hy)
      rw [← h2, ← h4]
      exact h.isFolding.height x x' (by rw [h1, h3, he])
  top_eq_bottom := by
    -- the other end of a point at the top or at the bottom
    have key : ∀ s t : ℝ, (s = 1 ∧ t = -1 ∨ s = -1 ∧ t = 1) →
        r' '' {y | piecesHeight f g y = s} ⊆ r' '' {y | piecesHeight f g y = t} := by
      rintro s t hst _ ⟨y, hy, rfl⟩
      by_cases hw' : r' y ∈ range w
      · obtain ⟨s', q, rfl, ⟨⟨z, a⟩, hq⟩⟩ := hr.exists_of_mem h hw y hw'
        have hs : (s' : ℝ) = s := (hg _ s'.2).symm.trans hy
        have ht : t ∈ Icc (-1 : ℝ) 1 := by rcases hst with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
        obtain ⟨ξ, h1, h2⟩ := exists_heading_eq_heading hk q.1.2 hst
        let q' : stairs k b A := ⟨(q.1.1, ξ), h1.trans q.2.1, .inl (hbA ⟨_, hq⟩)⟩
        refine ⟨.inr (⟨t, ht⟩, q'), hg t ht, ?_⟩
        rw [hr.apply_band _ q' z a hq.symm, hr.apply_band s' q z a hq.symm, hs, ← h2]
      · obtain ⟨x, h1, h2⟩ := hr.exists_apply_eq h y hw'
        have h3 : r x ∈ r '' {y | piecesHeight f g y = t} := by
          have h4 := h.isFolding.top_eq_bottom
          rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h4.subset ⟨x, h2.trans hy, rfl⟩
          · exact h4.superset ⟨x, h2.trans hy, rfl⟩
        obtain ⟨x', h4, h5⟩ := h3
        obtain ⟨y', h6, h7⟩ := hr.exists_eq_apply h hw x' (by rwa [h5, h1])
        exact ⟨y', h7.trans h4, by rw [h6, h5, h1]⟩
    exact (key 1 (-1) (.inl ⟨rfl, rfl⟩)).antisymm (key (-1) 1 (.inr ⟨rfl, rfl⟩))

/-- At one height the staircase is glued where the floors are. -/
theorem apply_eq_iff (hk : 0 < k) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t)
    {y y' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A} (he : piecesHeight f g y = piecesHeight f g y') :
    r' y = r' y' ↔ GluedBy (fun m (p : Icc (-1 : ℝ) 1 × stairs k b A) =>
      ∃ x, ψ x = p.2.1 ∧ E m (p.1, x)) y y' := by
  -- the gluing of a point of `M` to one of the staircase
  have key : ∀ m (t : Icc (-1 : ℝ) 1) (q : stairs k b A), f m = g t →
      (r' (.inl m) = r' (.inr (t, q)) ↔ ∃ x, ψ x = q.1 ∧ E m (t, x)) := fun m t q he => by
    constructor
    · intro h1
      have h2 : q.1.1 ∉ range b := fun ⟨p, hp⟩ => by
        obtain ⟨t', q', h3, -⟩ := hr.exists_of_mem h hw (.inl m)
          (h1 ▸ ⟨_, (hr.apply_band t q p.1 p.2 hp.symm).symm⟩)
        exact Sum.inl_ne_inr h3
      obtain ⟨x, hx⟩ := h.exists_apply_eq h2
      rw [hr.apply_inl, hr.apply_off t q x hx h2] at h1
      exact ⟨x, hx, (h.apply_eq_iff (.inl m) (.inr (t, x)) he).1 h1⟩
    · rintro ⟨x, hx, h1⟩
      rw [hr.apply_inl, hr.apply_off t q x hx (hx ▸ h.notMem m _ h1)]
      exact (h.apply_eq_iff (.inl m) (.inr (t, x)) he).2 h1
  rcases y with m | ⟨t, q⟩ <;> rcases y' with m' | ⟨t', q'⟩
  · rw [hr.apply_inl, hr.apply_inl]
    exact h.apply_eq_iff (.inl m) (.inl m') he
  · exact key m t' q' he
  · exact eq_comm.trans (key m' t q he.symm)
  · have ht : t = t' := Subtype.ext (by
      simpa only [piecesHeight, Sum.elim_inr, hg _ t.2, hg _ t'.2] using he)
    subst ht
    refine ⟨fun h1 => ?_, fun h1 => congrArg (fun p => r' (.inr p)) h1⟩
    by_cases hy : r' (.inr (t, q)) ∈ range w
    · obtain ⟨_, _, _, _, h2, h3, h4⟩ := hr.eq_or_of_mem h hw hk hy h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective h3)
      rcases h4 with h4 | h4 | h4
      · exact congrArg (Prod.mk t) h4.2
      · linarith [h4.1.symm.trans h4.2]
      · linarith [h4.1.symm.trans h4.2]
    · have h2 : ∀ q : stairs k b A, r' (.inr (t, q)) ∉ range w → q.1.1 ∉ range b :=
        fun q hy ⟨p, hp⟩ => hy ⟨_, (hr.apply_band t q p.1 p.2 hp.symm).symm⟩
      have h4 := h2 q' (h1 ▸ hy)
      obtain ⟨x, hx⟩ := h.exists_apply_eq (h2 q hy)
      obtain ⟨x', hx'⟩ := h.exists_apply_eq h4
      rw [hr.apply_off t q x hx (h2 q hy), hr.apply_off t q' x' hx' h4] at h1
      have h3 := (h.apply_eq_iff (.inr (t, x)) (.inr (t, x')) rfl).1 h1
      exact congrArg (Prod.mk t) (Subtype.ext (hx ▸ hx' ▸ congrArg ψ (Prod.mk.inj h3).2))

/-- **The height of the staircase** is that of the floors and the turn across the torus. -/
theorem exp_height (hk : 0 < k) (hb : Injective b) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t)
    {y : M ⊕ Icc (-1 : ℝ) 1 × T} {y' : M ⊕ Icc (-1 : ℝ) 1 × stairs k b A} (he : r y = r' y') :
    Circle.exp (Real.pi * (1 + piecesHeight f g y)) =
      wind w (r y) * Circle.exp (Real.pi * (1 + piecesHeight f g y')) := by
  by_cases hy : r y ∈ range w
  · obtain ⟨t, x, rfl, ⟨⟨z, s⟩, hx⟩⟩ := hw.exists_of_mem y hy
    obtain ⟨t', q, rfl, ⟨⟨z', s'⟩, hq⟩⟩ := hr.exists_of_mem h hw y' (he ▸ hy)
    have h1 := hw.apply_eq t x z s hx.symm
    have h2 := he.symm.trans h1
    rw [hr.apply_band t' q z' s' hq.symm] at h2
    obtain ⟨h3, rfl⟩ := Prod.mk.inj (hw.isOpenEmbedding.injective h2)
    obtain ⟨h4, rfl⟩ := Prod.mk.inj h3
    have h5 := congrArg (· ^ k) h4
    simp only [heading_pow hk, q.2.1, (h.range_eq.subset (mem_range_self x)).1, one_mul] at h5
    simp only [piecesHeight, Sum.elim_inr, hg _ t.2, hg _ t'.2]
    rw [← h5, h1, ← hq, wind, wind, hb.extend_apply, hw.isOpenEmbedding.injective.extend_apply]
  · obtain ⟨x, h1, h2⟩ := hr.exists_apply_eq h y' (he ▸ hy)
    rw [wind_of_notMem hy, one_mul, ← h2]
    rcases h.isFolding.height y x (he.trans h1.symm) with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3]
    · rw [h3, h4, show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi, add_neg_cancel,
        mul_zero, Circle.exp_zero]
    · rw [h3, h4, show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi, add_neg_cancel,
        mul_zero, Circle.exp_zero]

end IsSpiral

end FurtherProofs.InstantonKnot
