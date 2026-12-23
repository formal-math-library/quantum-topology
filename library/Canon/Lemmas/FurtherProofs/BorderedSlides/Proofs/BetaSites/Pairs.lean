/-
Pairs of fronts of double fingers.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.DoubleFaces
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.DoubleFinger

/-!
# Pairs of fronts

The two ends of a strip between two circles are fronts, with the one and with the other circle
outside.  All unmarked faces are bigons and squares, up to one more pair of corners before each
front.  A double finger along the back of the outer circle brings a front nearer to a marked face.

## Main definitions

* `FurtherProofs.BorderedSlides.IsPair`: two fronts.

## Main results

* `FurtherProofs.BorderedSlides.IsPair.double`: one step.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push

variable {M : SquareMap}

open scoped Classical in
/-- **Two fronts** `m` and `n` edges away from marked faces, with only bigons and squares off the
marked faces and the faces before the two fronts. -/
structure IsPair (T : Tracking M) (b : Bool) (s z : M.Dart) (m n : ℕ) : Prop where
  /-- The first front. -/
  fst : IsFront T b s
  /-- The second front. -/
  snd : IsFront T (!b) z
  /-- Both are seen with the same orientation. -/
  parity_eq : M.parity z = M.parity s
  /-- The first front is not behind the second one. -/
  ne_fst : s ≠ innerEnd M z
  /-- The second front is not behind the first one. -/
  ne_snd : z ≠ innerEnd M s
  /-- The way from the first front to a marked face. -/
  leads_fst : Leads {s, innerEnd M z} m (M.sA (M.sB s))
  /-- The way from the second front to a marked face. -/
  leads_snd : Leads {z, innerEnd M s} n (M.sA (M.sB z))
  /-- The other faces are bigons and squares. -/
  half_le : ∀ y, ¬ M.marked y → M.half y ≤
    2 + (if M.SameFace y s then 1 else 0) + if M.SameFace y z then 1 else 0

namespace IsPair

variable {T : Tracking M} {b : Bool} {s z : M.Dart} {m n : ℕ}

/-- The two fronts in the other order. -/
theorem symm (h : IsPair T b s z m n) : IsPair T (!b) z s n m where
  fst := h.snd
  snd := by simpa using h.fst
  parity_eq := h.parity_eq.symm
  ne_fst := h.ne_snd
  ne_snd := h.ne_fst
  leads_fst := h.leads_snd
  leads_snd := h.leads_fst
  half_le y hy := (h.half_le y hy).trans_eq (by ring)

/-- The tracked face of a front is a square. -/
theorem half_eq (h : IsPair T b s z m n) : M.half (M.fB s) = 2 := by
  have h1 : ∀ {x}, T.inside (M.fB x) → ¬ M.SameFace (M.fB s) x := fun hx hs =>
    Tracking.not_inside_fB ((T.inside_iff hs).1 h.fst.inside) hx
  have h2 := h.half_le _ (T.not_marked _ h.fst.inside)
  rw [if_neg (h1 h.fst.inside), if_neg (h1 h.snd.inside)] at h2
  exact le_antisymm h2 (Tracking.two_le_half h.fst.along h.fst.along_sA)

/-- The next double finger. -/
theorem canDouble (h : IsPair T b s z m n) (hm : ¬ M.marked s) :
    CanDouble T b s (M.sB (M.sA (M.sB s))) where
  inside := h.fst.inside
  along := h.fst.along
  along_sA := h.fst.along_sA
  half_eq := h.half_eq
  not_marked := hm
  sameFace := sameFace_sB_right.2 (sameFace_sA_right.2 (sameFace_sB s))
  parity_eq := by simp
  along_fB := by
    rw [← M.sB_fB, T.along_sB]
    exact h.fst.along_next

/-- **A double finger brings the first front nearer to a marked face.** -/
theorem double (h : IsPair T b s z (m + 1) n) (hm : ¬ M.marked s) :
    IsPair (h.canDouble hm).tracking b (h.canDouble hm).tip (.inl (.inl z)) m n := by
  have hd := h.canDouble hm
  obtain ⟨hne, hl⟩ := h.leads_fst
  have hc : M.fA (M.sB (M.sA (M.sB s))) ≠ innerEnd M z := by
    rcases hl.notMem_or_marked with h' | h'
    · exact fun e => h' (.inr e)
    · rintro e
      rw [e] at h'
      exact h.snd.not_marked ((M.marked_sB _).1 h')
  have hz := hd.innerEnd_inl h.snd h.parity_eq h.ne_fst
  exact
    { fst := hd.isFront
      snd := hd.isFront_inl h.snd h.parity_eq h.ne_fst h.ne_snd hc
      parity_eq := h.parity_eq.trans hd.parity_tip.symm
      ne_fst := by
        rw [hz]
        exact fun e => Sum.inr_ne_inl (Sum.inl_injective e)
      ne_snd := by
        rw [hd.innerEnd_tip]
        exact Sum.inl_ne_inr
      leads_fst := by
        rw [hd.sA_sB_tip, hz]
        refine hd.leads (b' := b) (fun {y} hy hF => ?_) ?_ (by simp) hl
        · refine ⟨fun e => hF (.inl e), fun e => ?_, ?_⟩
          · exact Tracking.not_along_not hy (e ▸ Tracking.along_fB_innerEnd hd.along_sA)
          · rintro (e | e)
            · exact Sum.inl_ne_inr (Sum.inl_injective e)
            · exact hF (.inr (Sum.inl_injective (Sum.inl_injective e)))
        · rw [← M.fA_fB, T.along_fA]
          exact hd.along_fB
      leads_snd := by
        rw [hd.sA_sB_inl_other h.snd h.parity_eq h.ne_snd, hd.innerEnd_tip]
        refine hd.leads (b' := !b) (fun {y} hy hF => ?_) h.snd.along_next
          (by simp [h.parity_eq]) h.leads_snd
        refine ⟨fun e => ?_, fun e => hF (.inr e), ?_⟩
        · exact Tracking.not_along_not hd.along (e ▸ hy)
        · rintro (e | e)
          · exact hF (.inl (Sum.inl_injective (Sum.inl_injective e)))
          · exact Sum.inl_ne_inr e
      half_le := fun y hy => by
        have hin : ∀ {x}, ¬ T.inside x → ¬ M.SameFace (M.fB s) x := fun hx hs =>
          hx ((T.inside_iff hs).1 hd.inside)
        have hb : ∀ {x y}, T.along (!b) (M.fB x) → T.along b (M.fB y) → x ≠ y :=
          fun hx hy e => Tracking.not_along_not hy (e ▸ hx)
        rw [hd.sameFace_tip]
        refine half_doubleFinger_le (z := z) (j := 1) hd.canPush hd.canPush_inner rfl ?_ le_rfl
          hd.half_eq (hin hd.not_inside) (hin (hd.not_inside_alphaEnd false true))
          (hin (Tracking.not_inside_fB ((T.inside_sA _).2 hd.inside))) ?_ ?_ hy
        · refine lt_of_le_of_ne (half_pos s) fun h1 => hne (.inl ?_)
          have h2 : M.rot s = s := minimalPeriod_eq_one_iff_isFixedPt.1 h1.symm
          have h3 : M.sA s = M.sB s := by
            rw [← M.sB_sB (M.sA s)]
            exact congrArg M.sB h2
          rw [← h3, M.sA_sA]
        · have key : ∀ x, T.along (!b) (M.fB x) →
              (∀ i ≤ 1, x ≠ M.corner s i) ∧ ∀ i < 1, x ≠ M.sA (M.corner s i) := fun x hx => by
            have h0 : T.along b (M.fB (M.sB s)) := by
              rw [← M.sB_fB, T.along_sB]
              exact hd.along
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · interval_cases i
              exacts [hb hx h0, hb hx hd.along_fB]
            · obtain rfl : i = 0 := by omega
              exact hb hx h.fst.along_next
          rintro x (rfl | rfl)
          exacts [key _ h.snd.along, key _ (by simpa using hd.along_sA)]
        · intro y hy
          have h1 := h.half_le y hy
          by_cases hv : M.SameFace y (M.fB (M.sA (M.fB s)))
          · have := hv.half_eq ▸ h.fst.half_le
            rw [if_pos hv]
            omega
          · rwa [if_neg hv] }

end IsPair

end FurtherProofs.BorderedSlides
