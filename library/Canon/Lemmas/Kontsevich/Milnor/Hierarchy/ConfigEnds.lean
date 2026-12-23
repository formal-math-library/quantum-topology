/-
Configurations of chords and marks on a string picture: marks at the top and at the bottom.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigNoMark
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigKey
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.EndStrut
import Canon.Lemmas.Kontsevich.Milnor.HierarchyInduction

/-!
# Configurations with marks at the top or at the bottom

The diagram of a configuration of chords and marks on a string picture
(`StringPicture.cfgClass`) contains, for each mark, a chord from the mark to the extra strand
`*`.  When the first mark is the first point of its string among the feet of the configuration,
this chord can be split off at the top: the diagram is the chord from the string to `*` stacked
on the diagram of the configuration without the mark (`StringPicture.cfgClass_eq_strut_stack`).
When the only mark is the last point of its string, the chord can be split off at the bottom
(`StringPicture.cfgClass_eq_stack_strut`).

Hence, for chords at strictly decreasing heights at which their edges are alive:

* `StringPicture.cfgClass_get_of_isTopMark`: if all marks are top ends of strings, the diagram
  is the diagram of the chords from the strings of the marks to `*` stacked on the chord diagram
  of the word;
* `StringPicture.cfgClass_get_of_bot`: if the only mark is the bottom end of the last edge of a
  string, the diagram is the chord diagram of the word stacked on the chord from that string to
  `*`.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest stringLinkIntegral TangleSpace

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

/-- In a picture whose edges are numbered string after string, the first edge of a string has
the least number among the edges of the string. -/
theorem le_of_isFirst (hmono : Monotone N.strand) {e f : Fin N.c} (he : N.IsFirst e)
    (hf : N.strand f = N.strand e) : e ≤ f := by
  by_contra hlt
  rw [not_le, Fin.lt_def] at hlt
  have hg : (e : ℕ) - 1 < N.c := lt_of_le_of_lt (Nat.sub_le _ _) e.2
  refine he ⟨(e : ℕ) - 1, hg⟩ (by simp only; omega) (le_antisymm ?_ ?_)
  · exact hmono (Fin.le_def.mpr (Nat.sub_le _ _))
  · rw [← hf]
    exact hmono (Fin.le_def.mpr (by simp only; omega))

/-- In a picture whose edges are numbered string after string, the last edge of a string has
the largest number among the edges of the string. -/
theorem le_of_not_isTip (hmono : Monotone N.strand) {e f : Fin N.c} (he : ¬ N.IsTip e)
    (hf : N.strand f = N.strand e) : f ≤ e := by
  by_contra hlt
  rw [not_le, Fin.lt_def] at hlt
  have h1 : (e : ℕ) + 1 < N.c := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) f.2
  refine he ⟨h1, le_antisymm ?_ ?_⟩
  · rw [← hf]
    exact hmono (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
  · exact hmono (Fin.le_def.mpr (Nat.le_succ _))

/-- The comparison of the places of two points of the edges. -/
theorem edgeKey_le_edgeKey_iff {e e' : Fin N.c} {t t' : ℝ} {r r' : ℕ} :
    N.edgeKey e t r ≤ N.edgeKey e' t' r' ↔
      e < e' ∨ e = e' ∧ ((if N.up e then t < t' else t' < t) ∨ t = t' ∧ r ≤ r') := by
  unfold edgeKey
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  rw [Fin.val_fin_lt, Fin.val_inj]
  refine or_congr_right (and_congr_right fun he => ?_)
  subst he
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  split_ifs
  · rfl
  · rw [neg_lt_neg_iff, neg_inj]

/-- The comparison of the places of two points does not change when their last entries are
replaced by entries in the same order. -/
theorem edgeKey_le_edgeKey_of_le {e e' : Fin N.c} {t t' : ℝ} {r r' s s' : ℕ}
    (h : N.edgeKey e t r ≤ N.edgeKey e' t' r') (hrs : r ≤ r' → s ≤ s') :
    N.edgeKey e t s ≤ N.edgeKey e' t' s' := by
  rw [edgeKey_le_edgeKey_iff] at h ⊢
  rcases h with h | ⟨he, h | ⟨ht, hr⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨he, Or.inl h⟩
  · exact Or.inr ⟨he, Or.inr ⟨ht, hrs hr⟩⟩

/-- A configuration with marks is the configuration without its first mark together with the
chord of that mark. -/
theorem isStrutInsertion_cfg (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ)
    (μ : Fin (n + 1) → Fin N.c × ℝ) :
    IsStrutInsertion (N.cfgSite w μ) (N.cfgKey w τ μ) (N.cfgSite w fun a => μ a.succ)
      (N.cfgKey w τ fun a => μ a.succ) (Sum.map id Fin.succ) (Sum.inr 0) (N.strand (μ 0).1) where
  injective := Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective n⟩
  range i := by
    rcases i with j | a
    · simp
    · simp only [Set.mem_range, Sum.exists, Sum.map_inl, id_eq, reduceCtorEq, exists_false,
        Sum.map_inr, Sum.inr.injEq, false_or, ne_eq]
      exact Fin.exists_succ_eq
  site_false := rfl
  site_true := rfl
  site_map := by
    rintro ⟨j | a, b⟩ <;> cases b <;> rfl
  key_map := by
    rintro ⟨j | a, b⟩ ⟨j' | a', b'⟩ hs hk
    · exact hk
    · cases b' with
      | false =>
        have hk' : N.edgeKey (N.footEdge w (j, b)) (τ j) 0 ≤
            N.edgeKey (μ a'.succ).1 (μ a'.succ).2 ((a' : ℕ) + 1) := hk
        exact N.edgeKey_le_edgeKey_of_le hk' fun _ => Nat.zero_le _
      | true => exact absurd hs Sum.inl_ne_inr
    · cases b with
      | false =>
        have hk' : N.edgeKey (μ a.succ).1 (μ a.succ).2 ((a : ℕ) + 1) ≤
            N.edgeKey (N.footEdge w (j', b')) (τ j') 0 := hk
        exact N.edgeKey_le_edgeKey_of_le hk' fun h => absurd h (Nat.not_succ_le_zero _)
      | true => exact absurd hs Sum.inr_ne_inl
    · cases b <;> cases b'
      · have hk' : N.edgeKey (μ a.succ).1 (μ a.succ).2 ((a : ℕ) + 1) ≤
            N.edgeKey (μ a'.succ).1 (μ a'.succ).2 ((a' : ℕ) + 1) := hk
        refine N.edgeKey_le_edgeKey_of_le hk' fun h => ?_
        rw [Fin.val_succ, Fin.val_succ]
        omega
      · exact absurd hs Sum.inl_ne_inr
      · exact absurd hs Sum.inr_ne_inl
      · have hk' : (toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) ≤
            toLex (2 * (a' : ℕ) + 1, toLex ((0 : ℝ), 0)) := hk
        change (toLex (2 * (a.succ : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) ≤
          toLex (2 * (a'.succ : ℕ) + 1, toLex ((0 : ℝ), 0))
        rw [Prod.Lex.toLex_le_toLex] at hk' ⊢
        simp only [Fin.val_succ] at hk' ⊢
        rcases hk' with h | ⟨h, -⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, le_rfl⟩

/-- **A mark at the top.**  In a configuration of chords between different edges at different
heights, let the first mark lie on the first edge of its string, which descends, above the
chords that end on this edge and not below the other marks on it.  Then the diagram of the
configuration is the chord from that string to `*` stacked on the diagram of the configuration
without this mark. -/
theorem cfgClass_eq_strut_stack (hmono : Monotone N.strand) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : Function.Injective τ)
    (μ : Fin (n + 1) → Fin N.c × ℝ) (hfirst : N.IsFirst (μ 0).1) (hup : N.up (μ 0).1 = false)
    (hchord : ∀ j b, N.footEdge w (j, b) = (μ 0).1 → τ j < (μ 0).2)
    (hmark : ∀ a, (μ a).1 = (μ 0).1 → (μ a).2 ≤ (μ 0).2) :
    N.cfgClass w τ μ = stack ℂ (starKinds m) (starKinds_free m)
      (strutClass ℂ m (N.strand (μ 0).1)) (N.cfgClass w τ fun a => μ a.succ) := by
  refine (N.isStrutInsertion_cfg w τ μ).keyedClass_eq_strut_stack ℂ (N.keyInj_cfg hw hτ μ)
    ?_ ?_
  · rintro ⟨j | a, b⟩ hs
    · have hs' : N.strand (N.footEdge w (j, b)) = N.strand (μ 0).1 := Sum.inl_injective hs
      change N.edgeKey (μ 0).1 (μ 0).2 (((0 : Fin (n + 1)) : ℕ) + 1) ≤
        N.edgeKey (N.footEdge w (j, b)) (τ j) 0
      rw [edgeKey_le_edgeKey_iff]
      rcases (N.le_of_isFirst hmono hfirst hs').lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, Or.inl ?_⟩
        rw [if_neg (by simp [hup])]
        exact hchord j b heq.symm
    · cases b with
      | false =>
        have hs' : N.strand (μ a).1 = N.strand (μ 0).1 := Sum.inl_injective hs
        change N.edgeKey (μ 0).1 (μ 0).2 (((0 : Fin (n + 1)) : ℕ) + 1) ≤
          N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1)
        rw [edgeKey_le_edgeKey_iff]
        rcases (N.le_of_isFirst hmono hfirst hs').lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, ?_⟩
          rw [if_neg (by simp [hup])]
          rcases (hmark a heq.symm).lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.symm, by simp⟩
      | true => exact absurd hs Sum.inr_ne_inl
  · rintro ⟨j | a, b⟩ hs
    · exact absurd hs Sum.inl_ne_inr
    · cases b with
      | false => exact absurd hs Sum.inl_ne_inr
      | true =>
        change (toLex (2 * ((0 : Fin (n + 1)) : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) ≤
          toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0))
        rw [Prod.Lex.toLex_le_toLex]
        simp only [Fin.val_zero]
        rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
        · exact Or.inr ⟨by omega, le_rfl⟩
        · exact Or.inl (by omega)

/-- **A mark at the bottom.**  In a configuration of chords between different edges at different
heights with one mark, let the mark lie on the last edge of its string, which descends, below
the chords that end on this edge.  Then the diagram of the configuration is the diagram of the
configuration without the mark stacked on the chord from that string to `*`. -/
theorem cfgClass_eq_stack_strut (hmono : Monotone N.strand) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : Function.Injective τ)
    (μ : Fin 1 → Fin N.c × ℝ) (hlast : ¬ N.IsTip (μ 0).1) (hup : N.up (μ 0).1 = false)
    (hchord : ∀ j b, N.footEdge w (j, b) = (μ 0).1 → (μ 0).2 < τ j) :
    N.cfgClass w τ μ = stack ℂ (starKinds m) (starKinds_free m)
      (N.cfgClass w τ fun a : Fin 0 => μ a.succ) (strutClass ℂ m (N.strand (μ 0).1)) := by
  refine (N.isStrutInsertion_cfg w τ μ).keyedClass_eq_stack_strut ℂ (N.keyInj_cfg hw hτ μ)
    ?_ ?_
  · rintro ⟨j | a, b⟩ hs
    · have hs' : N.strand (N.footEdge w (j, b)) = N.strand (μ 0).1 := Sum.inl_injective hs
      change N.edgeKey (N.footEdge w (j, b)) (τ j) 0 ≤
        N.edgeKey (μ 0).1 (μ 0).2 (((0 : Fin 1) : ℕ) + 1)
      rw [edgeKey_le_edgeKey_iff]
      rcases (N.le_of_not_isTip hmono hlast hs').lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, Or.inl ?_⟩
        rw [heq, if_neg (by simp [hup])]
        exact hchord j b heq
    · obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.2)
      cases b with
      | false => exact le_rfl
      | true => exact absurd hs Sum.inr_ne_inl
  · rintro ⟨j | a, b⟩ hs
    · exact absurd hs Sum.inl_ne_inr
    · obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.2)
      cases b with
      | false => exact absurd hs Sum.inl_ne_inr
      | true => exact le_rfl

/-- A chord of a configuration whose two edges are alive at its height has its feet at points of
edges that are alive at that height. -/
theorem alive_footEdge {w : Fin d → Fin N.c × Fin N.c} {τ : Fin d → ℝ}
    (halive : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) (j : Fin d) (b : Bool) :
    N.Alive (N.footEdge w (j, b)) (τ j) := by
  cases b
  · exact (halive j).1
  · exact (halive j).2

/-- **All marks at the top.**  If the edges are numbered string after string and the first edge
of every string descends, the diagram of a configuration of chords between different edges, at
strictly decreasing heights at which their edges are alive, with all marks at the top ends of
strings, is the diagram of the chords from the strings of the marks to `*`, in the order of the
marks, stacked on the chord diagram of the word. -/
theorem cfgClass_of_isTopMark (hmono : Monotone N.strand)
    (hfirst : ∀ e, N.IsFirst e → N.up e = false) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : StrictAnti τ)
    (halive : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) :
    ∀ {n : ℕ} (μ : Fin n → Fin N.c × ℝ), (∀ a, N.IsTopMark (μ a)) →
      N.cfgClass w τ μ = stack ℂ (starKinds m) (starKinds_free m)
        (of ℂ (starKinds m) (topDiagram (List.ofFn fun a => N.strand (μ a).1)))
        (emb ℂ m (ofFeet (N.wordFeet w)))
  | 0, μ, _ => by
    rw [List.ofFn_zero]
    change _ = stack ℂ (starKinds m) (starKinds_free m) (of ℂ (starKinds m) (TangleDiagram.empty _))
      (emb ℂ m (ofFeet (N.wordFeet w)))
    rw [stack_empty_left]
    exact N.cfgClass_eq_emb_ofFeet hw hτ μ
  | n + 1, μ, hμ => by
    have hchord : ∀ j b, N.footEdge w (j, b) = (μ 0).1 → τ j < (μ 0).2 := by
      intro j b hjb
      rw [(hμ 0).2, ← hjb]
      exact (N.alive_footEdge halive j b).2
    have hmark : ∀ a, (μ a).1 = (μ 0).1 → (μ a).2 ≤ (μ 0).2 := by
      intro a ha
      rw [(hμ a).2, (hμ 0).2, ha]
    rw [N.cfgClass_eq_strut_stack hmono hw hτ.injective μ (hμ 0).1 (hfirst _ (hμ 0).1) hchord
      hmark, cfgClass_of_isTopMark hmono hfirst hw hτ halive (fun a => μ a.succ)
        (fun a => hμ a.succ), List.ofFn_succ, ← stack_assoc, strutClass, stack_of_of]
    rfl

/-- **All marks at the top**, for a list of marks. -/
theorem cfgClass_get_of_isTopMark (hmono : Monotone N.strand)
    (hfirst : ∀ e, N.IsFirst e → N.up e = false) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : StrictAnti τ)
    (halive : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j))
    {μ : List (Fin N.c × ℝ)} (hμ : ∀ x ∈ μ, N.IsTopMark x) :
    N.cfgClass w τ μ.get = stack ℂ (starKinds m) (starKinds_free m)
      (of ℂ (starKinds m) (topDiagram (μ.map fun x => N.strand x.1)))
      (emb ℂ m (ofFeet (N.wordFeet w))) := by
  rw [N.cfgClass_of_isTopMark hmono hfirst hw hτ halive μ.get fun a => hμ _ (List.get_mem μ a)]
  have h : (List.ofFn fun a => N.strand (μ.get a).1) = μ.map fun x => N.strand x.1 := by
    conv_rhs => rw [← List.ofFn_get μ, List.map_ofFn]
    rfl
  rw [h]

/-- **One mark at the bottom.**  If the edges are numbered string after string, the diagram of a
configuration of chords between different edges, at strictly decreasing heights at which their
edges are alive, with one mark at the bottom end of the last edge `e` of a string, which
descends, is the chord diagram of the word stacked on the chord from that string to `*`. -/
theorem cfgClass_get_of_bot (hmono : Monotone N.strand) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : StrictAnti τ)
    (halive : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) {e : Fin N.c}
    (he : ¬ N.IsTip e) (hup : N.up e = false) :
    N.cfgClass w τ [(e, N.lo e)].get = stack ℂ (starKinds m) (starKinds_free m)
      (emb ℂ m (ofFeet (N.wordFeet w))) (strutClass ℂ m (N.strand e)) := by
  have hchord : ∀ j b, N.footEdge w (j, b) = e → N.lo e < τ j := by
    intro j b hjb
    rw [← hjb]
    exact (N.alive_footEdge halive j b).1
  have h := N.cfgClass_eq_stack_strut hmono hw hτ.injective (μ := [(e, N.lo e)].get) he hup
    hchord
  rw [N.cfgClass_eq_emb_ofFeet hw hτ] at h
  exact h

end StringPicture

end Milnor

end Kontsevich

end
