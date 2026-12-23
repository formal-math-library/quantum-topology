/-
Parallel copies of the surface along which a space is folded.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Fold

/-!
# Parallel copies

A space is made by gluing the top of another one to its bottom.  It is cut along the image of the
top, and glued again with some product slabs between the two sides.  So it is made, as well, by
gluing the top to the bottom of the first space and the slabs together, and the image of the top is
then several parallel copies of the surface.

## Main definitions

* `InstantonKnot.IsSplit e q u`: the collar `u` of the image of the top has the upper part on its
  negative side and the lower part on its positive side.
* `InstantonKnot.copies e q u v φ Ψ m`: the map from the space and `m` slabs.

## Main results

* `InstantonKnot.IsSplit.isFolding_copies`: it glues the top to the bottom.
-/

open Set Topology Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {e : X → ℝ} {q : X → Y} {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S}
  {Ψ : Y ≃ Z}

/-- The collar `u` of the image of the top has the upper part of the space on its negative side and
the lower part on its positive side. -/
structure IsSplit (e : X → ℝ) (q : X → Y) (u : S × ℝ → Y) : Prop where
  isOpenEmbedding : IsOpenEmbedding u
  range_eq : range (fun p => u (p, 0)) = q '' {x | e x = 1}
  pos_of_neg : ∀ x p t, q x = u (p, t) → t < 0 → 0 < e x
  neg_of_pos : ∀ x p t, q x = u (p, t) → 0 < t → e x < 0

/-- The half-line pushed off the unit interval. -/
def pushOff (t : ℝ) : ℝ := max t (1 + t / 2)

theorem continuous_pushOff : Continuous pushOff := by unfold pushOff; fun_prop

theorem strictMono_pushOff : StrictMono pushOff := fun _ _ h => max_lt_max h (by linarith)

theorem pushOff_of_two_le {t : ℝ} (h : 2 ≤ t) : pushOff t = t := max_eq_left (by linarith)

theorem one_le_pushOff {t : ℝ} (h : 0 ≤ t) : 1 ≤ pushOff t := le_max_of_le_right (by linarith)

theorem pushOff_zero : pushOff 0 = 1 := by simp [pushOff]

/-- The space `X` and `m` slabs are mapped to `Z`, the space `Y` cut along the middle of the collar
`u` and glued again: the slabs between the times `0` and `1` of the collar `v`, the lower part of
`X` above them. -/
def copies (e : X → ℝ) (q : X → Y) (u : S × ℝ → Y) (v : S × ℝ → Z) (φ : S → S) (Ψ : Y → Z) (m : ℕ) :
    X ⊕ Icc (-1 : ℝ) 1 × Fin m × S → Z :=
  Sum.elim
    (fun x => if e x ≤ 0 then extend u (fun w => v (φ w.1, pushOff w.2)) Ψ (q x) else Ψ (q x))
    fun w => v (w.2.2, (w.2.1 + (1 + w.1) / 2) / m)

namespace IsSplit

/-- Off the middle of the collar there is neither top nor bottom. -/
theorem eq_one_or (h : IsSplit e q u) (hq : IsFolding e q) {x : X} {p : S} (hx : q x = u (p, 0)) :
    e x = 1 ∨ e x = -1 := by
  obtain ⟨x', hx', he⟩ := h.range_eq.subset (mem_range_self p)
  rcases hq.height _ _ (hx.trans he.symm) with h1 | h1 | h1
  exacts [.inl (h1.trans hx'), .inl h1.1, .inr h1.1]

theorem ne_zero (h : IsSplit e q u) (hq : IsFolding e q) {x : X} {w : S × ℝ} (hx : q x = u w) :
    e x ≠ 0 := fun h0 => by
  rcases lt_trichotomy w.2 0 with h1 | h1 | h1
  · exact (h.pos_of_neg x w.1 w.2 hx h1).ne' h0
  · rcases h.eq_one_or hq (p := w.1) (hx.trans (by rw [← h1])) with h2 | h2 <;> norm_num [h2] at h0
  · exact (h.neg_of_pos x w.1 w.2 hx h1).ne h0

variable (h : IsSplit e q u) (hr : IsReglued u v φ Ψ) {m : ℕ}

omit [TopologicalSpace X] [TopologicalSpace Z] in
include h in
theorem copies_of_nonpos {x : X} {w : S × ℝ} (hx : q x = u w) (he : e x ≤ 0) :
    0 ≤ w.2 ∧ copies e q u v φ Ψ m (.inl x) = v (φ w.1, pushOff w.2) :=
  ⟨not_lt.1 fun h1 => he.not_gt (h.pos_of_neg x w.1 w.2 hx h1), by
    rw [copies, Sum.elim_inl, if_pos he, hx, h.isOpenEmbedding.injective.extend_apply]⟩

omit [TopologicalSpace X] in
include h hr in
theorem copies_of_pos {x : X} {w : S × ℝ} (hx : q x = u w) (he : 0 < e x) :
    w.2 ≤ 0 ∧ copies e q u v φ Ψ m (.inl x) = v w := by
  have h1 : w.2 ≤ 0 := not_lt.1 fun h1 => he.not_gt (h.neg_of_pos x w.1 w.2 hx h1)
  exact ⟨h1, by rw [copies, Sum.elim_inl, if_neg he.not_ge, hx]; exact hr.apply_of_nonpos _ _ h1⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem copies_of_notMem {x : X} (hx : q x ∉ range u) :
    copies e q u v φ Ψ m (.inl x) = Ψ (q x) := by
  rw [copies, Sum.elim_inl, extend_apply' _ _ _ hx, ite_self]

end IsSplit

/-- The collars correspond. -/
private theorem IsReglued.apply_mem_range_iff (hr : IsReglued u v φ Ψ) (y : Y) :
    Ψ y ∈ range v ↔ y ∈ range u := by
  constructor
  · rintro ⟨⟨p, t⟩, h⟩
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨(p, t), Ψ.injective ((hr.apply_of_nonpos p t ht).trans h)⟩
    · refine ⟨(φ.symm p, t), Ψ.injective ((hr.apply_of_pos _ t ht).trans ?_)⟩
      rw [φ.apply_symm_apply, h]
  · rintro ⟨⟨p, t⟩, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨_, (hr.apply_of_nonpos p t ht).symm⟩
    · exact ⟨_, (hr.apply_of_pos p t ht).symm⟩

namespace IsSplit

variable [CompactSpace S] [T2Space Y] {m : ℕ}

/-- The map from the space and the slabs is continuous. -/
theorem continuous_copies (h : IsSplit e q u) (he : Continuous e) (hq : IsFolding e q)
    (hr : IsReglued u v φ Ψ) : Continuous (copies e q u v φ Ψ m) := by
  have hu := h.isOpenEmbedding
  have hv := hr.isOpenEmbedding_target.continuous
  refine .sumElim (continuous_if_le he continuous_const ?_ ?_ fun x hx => ?_) ?_
  · intro x hx
    by_cases hm : q x ∈ range u
    · obtain ⟨w, hw⟩ := hm
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp
        (g := extend u (fun w => v (φ w.1, pushOff w.2)) Ψ) ?_ hq.continuous.continuousAt)
      rw [← hw, ← hu.continuousAt_iff]
      rw [Function.extend_comp hu.injective]
      exact (hv.comp ((φ.continuous.comp continuous_fst).prodMk
        (continuous_pushOff.comp continuous_snd))).continuousAt
    · have h1 : IsClosed (u '' (univ ×ˢ Icc 0 2)) :=
        ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
      have h2 : ∀ᶠ x' in 𝓝[{x | e x ≤ 0}] x, Ψ (q x') =
          extend u (fun w => v (φ w.1, pushOff w.2)) Ψ (q x') := by
        filter_upwards [self_mem_nhdsWithin, (hq.continuous.continuousAt.eventually
          (h1.isOpen_compl.mem_nhds fun h3 => hm (image_subset_range _ _ h3))).filter_mono
            nhdsWithin_le_nhds] with x' h3 h4
        by_cases h5 : q x' ∈ range u
        · obtain ⟨⟨p, t⟩, h5⟩ := h5
          have h6 : 0 ≤ t := not_lt.1 fun h6 => (h.pos_of_neg x' p t h5.symm h6).not_ge h3
          have h7 : 2 < t := not_le.1 fun h7 => h4 ⟨(p, t), ⟨trivial, h6, h7⟩, h5⟩
          rw [← h5, hu.injective.extend_apply, hr.apply_of_pos p t (by linarith),
            pushOff_of_two_le h7.le]
        · rw [extend_apply' _ _ _ h5]
      refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x => Ψ (q x))
        (ContinuousAt.continuousWithinAt ?_) (h2.mono fun _ => Eq.symm) ?_
      · exact (hr.continuousAt _ fun ⟨p, hp⟩ => hm ⟨_, hp⟩).comp hq.continuous.continuousAt
      · rw [extend_apply' _ _ _ hm]
  · intro x hx
    by_cases hm : q x ∈ range u
    · obtain ⟨w, hw⟩ := hm
      have h1 : ContinuousAt (extend u v Ψ) (q x) := by
        rw [← hw, ← hu.continuousAt_iff, Function.extend_comp hu.injective]
        exact hv.continuousAt
      have h2 : ∀ x' ∈ {x | 0 ≤ e x}, Ψ (q x') = extend u v Ψ (q x') := fun x' h3 => by
        by_cases h5 : q x' ∈ range u
        · obtain ⟨⟨p, t⟩, h5⟩ := h5
          have h6 : t ≤ 0 := not_lt.1 fun h6 => (h.neg_of_pos x' p t h5.symm h6).not_ge h3
          rw [← h5, hu.injective.extend_apply, hr.apply_of_nonpos p t h6]
        · rw [extend_apply' _ _ _ h5]
      exact (h1.comp hq.continuous.continuousAt).continuousWithinAt.congr h2 (h2 x hx)
    · exact ((hr.continuousAt _ fun ⟨p, hp⟩ => hm ⟨_, hp⟩).comp
        hq.continuous.continuousAt).continuousWithinAt
  · exact extend_apply' _ _ _ fun ⟨w, hw⟩ => h.ne_zero hq hw.symm hx
  · have : Continuous fun j : Fin m => (j : ℝ) := continuous_of_discreteTopology
    exact hv.comp (by fun_prop)

end IsSplit

/-- The height of the space and the slabs. -/
def copiesHeight (e : X → ℝ) (g : ℝ → ℝ) (m : ℕ) : X ⊕ Icc (-1 : ℝ) 1 × Fin m × S → ℝ :=
  Sum.elim e fun w => g w.1

/-- The points of the space and the slabs that are glued at one height. -/
def CopiesGlued (e : X → ℝ) (q : X → Y) {m : ℕ} :
    X ⊕ Icc (-1 : ℝ) 1 × Fin m × S → X ⊕ Icc (-1 : ℝ) 1 × Fin m × S → Prop
  | .inl x, .inl x' => e x = e x' ∧ q x = q x'
  | .inr w, .inr w' => w = w'
  | _, _ => False

namespace IsSplit

variable {m : ℕ} {g : ℝ → ℝ}

/-- The time of a point of the slabs. -/
theorem slab_time (hm : 0 < m) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (0 ≤ (j + (1 + t) / 2) / m ∧ ((j + (1 + t) / 2) / m = 0 → t = -1)) ∧
      (j + (1 + t) / 2) / m ≤ 1 ∧ ((j + (1 + t) / 2) / m = 1 → t = 1) := by
  have h0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h2 : (j + 1 : ℝ) ≤ m := by exact_mod_cast j.2
  refine ⟨⟨div_nonneg (by linarith [ht.1]) h0.le, fun h => ?_⟩, (div_le_one h0).2
    (by linarith [ht.2]), fun h => ?_⟩
  · rw [div_eq_zero_iff] at h
    rcases h with h | h <;> linarith [ht.1]
  · rw [div_eq_one_iff_eq h0.ne'] at h
    linarith [ht.2]

/-- Two points of the slabs with one time. -/
theorem slab_eq (hm : 0 < m) {i j : Fin m} {s t : Icc (-1 : ℝ) 1}
    (h : ((i : ℝ) + (1 + s) / 2) / m = (j + (1 + t) / 2) / m) :
    (i = j ∧ s = t) ∨ ((s : ℝ) = 1 ∧ (t : ℝ) = -1) ∨ ((s : ℝ) = -1 ∧ (t : ℝ) = 1) := by
  have h0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have h1 : (i : ℝ) + (1 + s) / 2 = j + (1 + t) / 2 := by field_simp at h; linarith
  have hs := s.2
  have ht := t.2
  rcases lt_trichotomy (i : ℕ) j with h2 | h2 | h2
  · have h3 : (i + 1 : ℝ) ≤ j := by exact_mod_cast h2
    exact .inr (.inl ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩)
  · have h3 : (i : ℝ) = j := by exact_mod_cast h2
    exact .inl ⟨Fin.ext h2, Subtype.ext (by linarith)⟩
  · have h3 : (j + 1 : ℝ) ≤ i := by exact_mod_cast h2
    exact .inr (.inr ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩)

/-- The space and the slabs are glued at one height in the slabs nowhere and in the space as before,
and else the top is glued to the bottom. -/
theorem copies_eq (h : IsSplit e q u) (hq : IsFolding e q) (hr : IsReglued u v φ Ψ) (hm : 0 < m)
    (hg : g 1 = 1) (hg' : g (-1) = -1) {x x' : X ⊕ Icc (-1 : ℝ) 1 × Fin m × S}
    (hx : copies e q u v φ Ψ m x = copies e q u v φ Ψ m x') :
    CopiesGlued e q x x' ∨
      (copiesHeight e g m x = 1 ∧ copiesHeight e g m x' = -1) ∨
        (copiesHeight e g m x = -1 ∧ copiesHeight e g m x' = 1) := by
  have hv := hr.isOpenEmbedding_target.injective
  -- a point of the space and one of a slab
  have key : ∀ (x : X) (w : Icc (-1 : ℝ) 1 × Fin m × S),
      copies e q u v φ Ψ m (.inl x) = copies e q u v φ Ψ m (.inr w) →
        e x = 1 ∧ g w.1 = -1 ∨ e x = -1 ∧ g w.1 = 1 := by
    rintro x ⟨t, j, p⟩ hx
    have ht := slab_time hm j t.2
    have h1 : copies e q u v φ Ψ m (.inr (t, j, p)) = v (p, (j + (1 + t) / 2) / m) := rfl
    have h2 : q x ∈ range u := by
      by_contra h2
      rw [copies_of_notMem h2, h1] at hx
      exact h2 ((hr.apply_mem_range_iff _).1 ⟨_, hx.symm⟩)
    obtain ⟨w, hw⟩ := h2
    rcases le_or_gt (e x) 0 with h3 | h3
    · obtain ⟨h4, h5⟩ := h.copies_of_nonpos (v := v) (φ := φ) (Ψ := Ψ) (m := m) hw.symm h3
      have h6 := Prod.mk.inj (hv (h5.symm.trans (hx.trans h1)))
      have h7 : pushOff w.2 = 1 := le_antisymm (h6.2 ▸ ht.2.1) (one_le_pushOff h4)
      have h8 : w.2 = 0 := strictMono_pushOff.injective (h7.trans pushOff_zero.symm)
      refine .inr ⟨?_, by rw [ht.2.2 (h6.2.symm.trans h7), hg]⟩
      rcases h.eq_one_or hq (x := x) (p := w.1) (by rw [← hw, ← h8]) with h9 | h9
      · rw [h9] at h3; norm_num at h3
      · exact h9
    · obtain ⟨h4, h5⟩ := h.copies_of_pos hr (m := m) hw.symm h3
      have h6 := Prod.mk.inj (hv (h5.symm.trans (hx.trans h1)))
      have h8 : w.2 = 0 := le_antisymm h4 (h6.2 ▸ ht.1.1)
      refine .inl ⟨?_, by rw [ht.1.2 (h6.2.symm.trans h8), hg']⟩
      rcases h.eq_one_or hq (x := x) (p := w.1) (by rw [← hw, ← h8]) with h9 | h9
      · exact h9
      · rw [h9] at h3; norm_num at h3
  rcases x with x | ⟨t, j, p⟩ <;> rcases x' with x' | ⟨t', j', p'⟩
  · refine .inl (show e x = e x' ∧ q x = q x' from ?_)
    by_cases h1 : q x ∈ range u <;> by_cases h2 : q x' ∈ range u
    · obtain ⟨w, hw⟩ := h1
      obtain ⟨w', hw'⟩ := h2
      rcases le_or_gt (e x) 0 with h3 | h3 <;> rcases le_or_gt (e x') 0 with h4 | h4
      · obtain ⟨-, h5⟩ := h.copies_of_nonpos (v := v) (φ := φ) (Ψ := Ψ) (m := m) hw.symm h3
        obtain ⟨-, h6⟩ := h.copies_of_nonpos (v := v) (φ := φ) (Ψ := Ψ) (m := m) hw'.symm h4
        have h7 := Prod.mk.inj (hv (h5.symm.trans (hx.trans h6)))
        have h8 : q x = q x' := by
          rw [← hw, ← hw', Prod.ext (φ.injective h7.1) (strictMono_pushOff.injective h7.2)]
        rcases hq.height x x' h8 with h9 | h9 | h9
        exacts [⟨h9, h8⟩, by linarith [h9.1], by linarith [h9.2]]
      · obtain ⟨h7, h5⟩ := h.copies_of_nonpos (v := v) (φ := φ) (Ψ := Ψ) (m := m) hw.symm h3
        obtain ⟨h8, h6⟩ := h.copies_of_pos hr (m := m) hw'.symm h4
        have h9 := congrArg Prod.snd (hv (h5.symm.trans (hx.trans h6)))
        linarith [one_le_pushOff h7, show pushOff w.2 = w'.2 from h9]
      · obtain ⟨h8, h6⟩ := h.copies_of_pos hr (m := m) hw.symm h3
        obtain ⟨h7, h5⟩ := h.copies_of_nonpos (v := v) (φ := φ) (Ψ := Ψ) (m := m) hw'.symm h4
        have h9 := congrArg Prod.snd (hv (h5.symm.trans (hx.symm.trans h6)))
        linarith [one_le_pushOff h7, show pushOff w'.2 = w.2 from h9]
      · have h8 : q x = q x' := by
          rw [← hw, ← hw', hv ((h.copies_of_pos hr (m := m) hw.symm h3).2.symm.trans
            (hx.trans (h.copies_of_pos hr (m := m) hw'.symm h4).2))]
        rcases hq.height x x' h8 with h9 | h9 | h9
        exacts [⟨h9, h8⟩, by linarith [h9.2], by linarith [h9.1]]
    · have h3 : copies e q u v φ Ψ m (.inl x) ∈ range v := by
        obtain ⟨w, hw⟩ := h1
        rcases le_or_gt (e x) 0 with h3 | h3
        exacts [⟨_, (h.copies_of_nonpos hw.symm h3).2.symm⟩,
          ⟨_, (h.copies_of_pos hr hw.symm h3).2.symm⟩]
      rw [hx, copies_of_notMem h2, hr.apply_mem_range_iff] at h3
      exact absurd h3 h2
    · have h3 : copies e q u v φ Ψ m (.inl x') ∈ range v := by
        obtain ⟨w, hw⟩ := h2
        rcases le_or_gt (e x') 0 with h3 | h3
        exacts [⟨_, (h.copies_of_nonpos hw.symm h3).2.symm⟩,
          ⟨_, (h.copies_of_pos hr hw.symm h3).2.symm⟩]
      rw [← hx, copies_of_notMem h1, hr.apply_mem_range_iff] at h3
      exact absurd h3 h1
    · rw [copies_of_notMem h1, copies_of_notMem h2] at hx
      have h8 := Ψ.injective hx
      have h9 : q x ∉ q '' {x | e x = 1} := fun h9 => h1 <| by
        obtain ⟨p, hp⟩ := h.range_eq.superset h9
        exact ⟨_, hp⟩
      obtain ⟨h5, h6⟩ := hq.ne_of_notMem h9
      rcases hq.height x x' h8 with h7 | h7 | h7
      exacts [⟨h7, h8⟩, absurd h7.1 h5, absurd h7.1 h6]
  · rcases key _ _ hx with h1 | h1
    exacts [.inr (.inl h1), .inr (.inr h1)]
  · rcases key _ _ hx.symm with h1 | h1
    exacts [.inr (.inr h1.symm), .inr (.inl h1.symm)]
  · have h1 := Prod.mk.inj (hv hx)
    obtain rfl : p = p' := h1.1
    rcases slab_eq hm h1.2 with ⟨rfl, rfl⟩ | h2 | h2
    · exact .inl rfl
    · exact .inr (.inl ⟨(congrArg g h2.1).trans hg, (congrArg g h2.2).trans hg'⟩)
    · exact .inr (.inr ⟨(congrArg g h2.1).trans hg', (congrArg g h2.2).trans hg⟩)

omit [TopologicalSpace X] in
/-- The top goes to the middle of the collar. -/
theorem copies_top (h : IsSplit e q u) (hr : IsReglued u v φ Ψ) {x : X} {p : S}
    (hx : q x = u (p, 0)) (he : e x = 1) : copies e q u v φ Ψ m (.inl x) = v (p, 0) :=
  (h.copies_of_pos hr hx (by rw [he]; exact one_pos)).2

omit [TopologicalSpace X] [TopologicalSpace Z] in
/-- The bottom goes to the time one, after the gluing map. -/
theorem copies_bottom (h : IsSplit e q u) {x : X} {p : S} (hx : q x = u (p, 0)) (he : e x = -1) :
    copies e q u v φ Ψ m (.inl x) = v (φ p, 1) := by
  rw [(h.copies_of_nonpos hx (by rw [he]; norm_num)).2, pushOff_zero]

/-- **The space and the slabs are folded.** -/
theorem isFolding_copies [CompactSpace S] [T2Space Y] (h : IsSplit e q u) (he : Continuous e)
    (hq : IsFolding e q) (hr : IsReglued u v φ Ψ) (hm : 0 < m) (hg : g 1 = 1) (hg' : g (-1) = -1)
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, g t = 1 → t = 1) (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, g t = -1 → t = -1) :
    IsFolding (copiesHeight e g m) (copies e q u v φ Ψ m) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have htop : ∀ p, ∃ x, e x = 1 ∧ q x = u (p, 0) := fun p => h.range_eq.subset (mem_range_self p)
  have hbot : ∀ p, ∃ x, e x = -1 ∧ q x = u (p, 0) := fun p =>
    hq.top_eq_bottom.subset (h.range_eq.subset (mem_range_self p))
  refine ⟨h.continuous_copies he hq hr, fun z => ?_, fun x x' hx => ?_, ?_⟩
  · by_cases hz : z ∈ range v
    · obtain ⟨⟨p, t⟩, rfl⟩ := hz
      rcases lt_trichotomy t 0 with h3 | rfl | h3
      · obtain ⟨x, hx⟩ := hq.surjective (u (p, t))
        exact ⟨.inl x, (h.copies_of_pos hr hx (h.pos_of_neg x p t hx h3)).2⟩
      · obtain ⟨x, hx, hxp⟩ := htop p
        exact ⟨.inl x, h.copies_top hr hxp hx⟩
      rcases lt_or_ge t 1 with h4 | h4
      · have h5 : 0 ≤ t * m := by positivity
        have h6 : ⌊t * m⌋₊ < m := (Nat.floor_lt h5).2 (by nlinarith)
        have h7 := Nat.floor_le h5
        have h8 := Nat.lt_floor_add_one (t * m)
        refine ⟨.inr (⟨2 * (t * m - ⌊t * m⌋₊) - 1, by constructor <;> linarith⟩, ⟨_, h6⟩, p), ?_⟩
        refine congrArg v (Prod.ext rfl ?_)
        show ((⌊t * m⌋₊ : ℝ) + (1 + (2 * (t * m - ⌊t * m⌋₊) - 1)) / 2) / m = t
        field_simp
        ring
      · obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ pushOff s = t := by
          rcases le_or_gt t 2 with h5 | h5
          · exact ⟨2 * (t - 1), by linarith, by
              rw [pushOff, max_eq_right] <;> linarith⟩
          · exact ⟨t, h3.le, pushOff_of_two_le h5.le⟩
        obtain ⟨x, hx, he'⟩ : ∃ x, q x = u (φ.symm p, s) ∧ e x ≤ 0 := by
          rcases hs.eq_or_lt with rfl | hs
          · obtain ⟨x, hx, hxp⟩ := hbot (φ.symm p)
            exact ⟨x, hxp, by rw [hx]; norm_num⟩
          · obtain ⟨x, hx⟩ := hq.surjective (u (φ.symm p, s))
            exact ⟨x, hx, (h.neg_of_pos x _ s hx hs).le⟩
        exact ⟨.inl x, by rw [(h.copies_of_nonpos hx he').2, φ.apply_symm_apply]⟩
    · obtain ⟨x, hx⟩ := hq.surjective (Ψ.symm z)
      refine ⟨.inl x, ?_⟩
      rw [copies_of_notMem, hx, Ψ.apply_symm_apply]
      rwa [hx, ← hr.apply_mem_range_iff, Ψ.apply_symm_apply]
  · rcases h.copies_eq hq hr hm hg hg' hx with h3 | h3
    · refine .inl ?_
      rcases x with x | w <;> rcases x' with x' | w'
      exacts [h3.1, h3.elim, h3.elim, congrArg (fun w => g w.1) h3]
    · exact .inr h3
  · have hmem : ∀ x, e x = 1 ∨ e x = -1 → ∃ p, q x = u (p, 0) := fun x hx => by
      have h3 : q x ∈ range fun p => u (p, 0) := by
        rw [h.range_eq]
        rcases hx with hx | hx
        exacts [mem_image_of_mem q hx, hq.top_eq_bottom ▸ mem_image_of_mem q hx]
      exact h3.imp fun p => Eq.symm
    let A : Set Z := {z | ∃ p, ∃ i ≤ m, v (p, (i : ℝ) / m) = z}
    have hslab : ∀ (t : Icc (-1 : ℝ) 1) (j : Fin m) (p : S), copies e q u v φ Ψ m (.inr (t, j, p)) =
        v (p, (j + (1 + t) / 2) / m) := fun _ _ _ => rfl
    trans A
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x | ⟨t, j, p⟩, hx, rfl⟩
        · obtain ⟨p, hp⟩ := hmem x (.inl hx)
          exact ⟨p, 0, m.zero_le, by rw [h.copies_top hr hp hx]; simp⟩
        · have h3 := h1 t t.2 hx
          exact ⟨p, j + 1, j.2, by rw [hslab, h3]; push_cast; norm_num⟩
      · rintro _ ⟨p, i, hi, rfl⟩
        rcases i with _ | i
        · obtain ⟨x, hx, hxp⟩ := htop p
          exact ⟨.inl x, hx, by rw [h.copies_top hr hxp hx]; simp⟩
        · exact ⟨.inr (⟨1, by norm_num⟩, ⟨i, hi⟩, p), hg, by rw [hslab]; push_cast; norm_num⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, i, hi, rfl⟩
        rcases hi.eq_or_lt with rfl | hi
        · obtain ⟨x, hx, hxp⟩ := hbot (φ.symm p)
          exact ⟨.inl x, hx, by
            rw [h.copies_bottom hxp hx, φ.apply_symm_apply, div_self hm0.ne']⟩
        · exact ⟨.inr (⟨-1, by norm_num⟩, ⟨i, hi⟩, p), hg', by rw [hslab]; norm_num⟩
      · rintro _ ⟨x | ⟨t, j, p⟩, hx, rfl⟩
        · obtain ⟨p, hp⟩ := hmem x (.inr hx)
          exact ⟨φ p, m, le_rfl, by rw [h.copies_bottom hp hx, div_self hm0.ne']⟩
        · have h3 := h2 t t.2 hx
          exact ⟨p, j, j.2.le, by rw [hslab, h3]; norm_num⟩

end IsSplit

end FurtherProofs.InstantonKnot
