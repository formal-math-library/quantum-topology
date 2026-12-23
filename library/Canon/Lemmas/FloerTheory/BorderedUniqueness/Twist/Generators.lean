/-
The generators of the code of a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Rows
import Canon.Lemmas.BorderedFloer.GeometricTwist.Generators

/-!
# The generators of the fingered twisted code

A generator of the new code uses kept crossings only, and then is one of the twisted code, or its
point on the loop of the vertical axis is on the near or on the far side of the finger.  The
generators of the last two kinds are the old generators with a point on one of the first `R`
crossings of that loop, once for each side.

## Main definitions

* `FloerTheory.BorderedUniqueness.Reached`: the old generators that the finger reaches.
* `FloerTheory.BorderedUniqueness.fingerGen`: the generators of the new code.

## Main results

* `FloerTheory.BorderedUniqueness.fingerGen_bijective`: these are all of them.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CurveTwist HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {up : Fin m → Fin (g + 1)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-- A map of crossings that keeps the curves through them carries generators to generators. -/
theorem isBorderedGenerator_map {N : ℕ} {z₀ : Fin N} {low' : Fin N → Fin g ⊕ Fin 2}
    {up' : Fin N → Fin (g + 1)} {f : Fin m → Fin N} {x : Finset (Fin m)}
    (hf : Injective f) (hx : IsBorderedGenerator p₀ low up x) (h0 : ∀ p ∈ x, f p ≠ z₀)
    (hl : ∀ p ∈ x, low' (f p) = low p) (hu : ∀ p ∈ x, up' (f p) = up p) :
    IsBorderedGenerator z₀ low' up' (x.image f) := by
  obtain ⟨-, h1, h2, h3⟩ := hx
  have key : ∀ (Q : Fin N → Prop) [DecidablePred Q] (Q' : Fin m → Prop) [DecidablePred Q'],
      (∀ p ∈ x, Q (f p) ↔ Q' p) → ((x.image f).filter Q).card = (x.filter Q').card :=
    fun Q _ Q' _ h => by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hf, Finset.filter_congr h]
  refine ⟨fun h => ?_, fun j => ?_, fun i => ?_, ?_⟩
  · obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
    exact h0 p hp e
  · rw [key _ (fun p => up p = j) fun p hp => by rw [hu p hp], h1]
  · rw [key _ (fun p => low p = Sum.inl i) fun p hp => by rw [hl p hp], h2]
  · rw [key _ (fun p => ∃ t, low p = Sum.inr t) fun p hp => by rw [hl p hp], h3]

/-! ### Curves through the crossings -/

theorem fingerLow_kept (q : Fin (m + n)) : fingerLow s R (kept R q) = s.twistLow q := by
  simp [fingerLow, kept]

theorem fingerLow_far {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerLow s R (far s R k) = Sum.inr 0 := by
  rw [fingerLow, far_of_pos s R h h', Fin.addCases_right]

theorem fingerLow_near {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerLow s R (near s R k) = Sum.inr 0 := by
  rw [fingerLow, near_of_pos s R h h', Fin.addCases_right]

theorem fingerSite_kept (q : Fin (m + n)) : fingerSite s R (kept R q) = q := by
  simp [fingerSite, kept]

theorem fingerSite_far {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerSite s R (far s R k) = s.copy k := by
  rw [fingerSite, far_of_pos s R h h', Fin.addCases_right, Fin.addCases_left]
  exact congrArg s.copy (Nat.sub_add_cancel h)

theorem fingerSite_near {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerSite s R (near s R k) = s.copy k := by
  rw [fingerSite, near_of_pos s R h h', Fin.addCases_right, Fin.addCases_right]
  exact congrArg s.copy (Nat.sub_add_cancel h)

/-! ### The two sides of the finger -/

/-- The crossing that an old crossing becomes on a side of the finger. -/
def sideCrossing (side : ℕ → Fin (m + n + (R + R))) (p : Fin m) : Fin (m + n + (R + R)) :=
  if 1 ≤ s.pos p ∧ s.pos p ≤ R then side (s.pos p) else kept R (old n p)

/-- The old crossing of a crossing of the new code. -/
def fingerBase (q : Fin (m + n + (R + R))) : Fin m :=
  s.base (fingerSite s R q)

/-- A side of the finger. -/
def IsSide (side : ℕ → Fin (m + n + (R + R))) : Prop :=
  ∀ k, 1 ≤ k → k ≤ R → fingerSite s R (side k) = s.copy k ∧
    fingerLow s R (side k) = Sum.inr 0 ∧ ∀ q, kept R q ≠ side k

theorem isSide_far : IsSide s R (far s R) := fun _ h h' =>
  ⟨fingerSite_far s R h h', fingerLow_far s R h h', kept_ne_far s R h h'⟩

theorem isSide_near : IsSide s R (near s R) := fun _ h h' =>
  ⟨fingerSite_near s R h h', fingerLow_near s R h h', kept_ne_near s R h h'⟩

variable {side : ℕ → Fin (m + n + (R + R))}

theorem sideCrossing_pt {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hR : R ≤ n) :
    sideCrossing s R side (s.pt k) = side k := by
  rw [sideCrossing, s.pos_pt h (h'.trans hR), if_pos ⟨h, h'⟩]

theorem fingerBase_sideCrossing (hs : IsSide s R side) (p : Fin m) :
    fingerBase s R (sideCrossing s R side p) = p := by
  rw [sideCrossing, fingerBase]
  split_ifs with h
  · rcases s.pos_eq_zero_or p with h0 | ⟨h1, h2, e⟩
    · omega
    · rw [(hs _ h.1 h.2).1, s.base_copy h1 h2, e]
  · rw [fingerSite_kept, s.base_old]

theorem sideCrossing_injective (hs : IsSide s R side) : Injective (sideCrossing s R side) :=
  LeftInverse.injective (fingerBase_sideCrossing s R hs)

theorem fingerLow_sideCrossing (hs : IsSide s R side) {p : Fin m} (hp : p ≠ p₀) :
    fingerLow s R (sideCrossing s R side p) = low p := by
  rw [sideCrossing]
  split_ifs with h
  · rw [(hs _ h.1 h.2).2.1, (s.low_eq_zero_iff_pos hp).2 h.1]
  · rw [fingerLow_kept, s.twistLow_old]

theorem sideCrossing_ne (hs : IsSide s R side) {p : Fin m} (hp : p ≠ p₀) :
    sideCrossing s R side p ≠ kept R (old n p₀) := fun e => by
  rw [sideCrossing] at e
  split_ifs at e with h
  · exact (hs _ h.1 h.2).2.2 _ e.symm
  · exact hp (old_inj.1 (kept_inj.1 e))

theorem isBorderedGenerator_side (hs : IsSide s R side) {x : Finset (Fin m)}
    (hx : IsBorderedGenerator p₀ low up x) :
    IsBorderedGenerator (kept R (old n p₀)) (fingerLow s R) (fingerUp s R up)
      (x.image (sideCrossing s R side)) := by
  have hne : ∀ p ∈ x, p ≠ p₀ := fun p hp e => hx.1 (e ▸ hp)
  exact isBorderedGenerator_map (sideCrossing_injective s R hs) hx
    (fun p hp => sideCrossing_ne s R hs (hne p hp))
    (fun p hp => fingerLow_sideCrossing s R hs (hne p hp))
    fun p _ => congrArg up (fingerBase_sideCrossing s R hs p)

theorem isBorderedGenerator_kept {z : Finset (Fin (m + n))}
    (hz : IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up) z) :
    IsBorderedGenerator (kept R (old n p₀)) (fingerLow s R) (fingerUp s R up)
      (z.image (kept R)) :=
  isBorderedGenerator_map (Fin.castAdd_injective _ _) hz
    (fun _ hq e => hz.1 (kept_inj.1 e ▸ hq)) (fun q _ => fingerLow_kept s R q)
    fun q _ => congrArg (s.twistUp up) (fingerSite_kept s R q)

/-- An old generator has a point on one of the crossings that the finger reaches. -/
def Reached (x : Finset (Fin m)) : Prop :=
  ∃ k ∈ Finset.Icc 1 R, s.pt k ∈ x

instance (x : Finset (Fin m)) : Decidable (Reached s R x) := by
  unfold Reached
  infer_instance

theorem exists_pt_of_reached {x : Finset (Fin m)} (h : Reached s R x) :
    ∃ k, 1 ≤ k ∧ k ≤ R ∧ s.pt k ∈ x := by
  obtain ⟨k, hk, hx⟩ := h
  exact ⟨k, (Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2, hx⟩

variable (up) in
/-- The old generators that the finger reaches. -/
abbrev ReachedGen : Type :=
  {x : {x // IsBorderedGenerator p₀ low up x} // Reached s R x.1}

variable (up) in
/-- The generator of the new code of a twisted one, or of a reached one on the near or the far
side. -/
def fingerGen {i : {x // IsBorderedGenerator p₀ low up x} → ZMod 2}
    (u : TwistGen i ⊕ (ReachedGen up s R ⊕ ReachedGen up s R)) :
    {z : Finset (Fin (m + n + (R + R))) //
      IsBorderedGenerator (kept R (old n p₀)) (fingerLow s R) (fingerUp s R up) z} :=
  Sum.elim (fun v => ⟨_, isBorderedGenerator_kept s R (s.generatorMap up v).2⟩)
    (Sum.elim (fun y => ⟨_, isBorderedGenerator_side s R (isSide_near s R) y.1.2⟩)
      fun y => ⟨_, isBorderedGenerator_side s R (isSide_far s R) y.1.2⟩) u

/-! ### Membership -/

theorem kept_mem_image {z : Finset (Fin (m + n))} {q : Fin (m + n)} :
    kept R q ∈ z.image (kept R) ↔ q ∈ z := by
  simp

theorem far_notMem_kept {z : Finset (Fin (m + n))} {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    far s R k ∉ z.image (kept R) := fun e => by
  obtain ⟨q, -, e⟩ := Finset.mem_image.1 e
  exact kept_ne_far s R h h' q e

theorem near_notMem_kept {z : Finset (Fin (m + n))} {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    near s R k ∉ z.image (kept R) := fun e => by
  obtain ⟨q, -, e⟩ := Finset.mem_image.1 e
  exact kept_ne_near s R h h' q e

theorem side_mem_side_iff (hs : IsSide s R side) {x : Finset (Fin m)} {k : ℕ} (h : 1 ≤ k)
    (h' : k ≤ R) (hR : R ≤ n) : side k ∈ x.image (sideCrossing s R side) ↔ s.pt k ∈ x := by
  rw [← sideCrossing_pt s R (side := side) h h' hR,
    (sideCrossing_injective s R hs).mem_finset_image]

theorem side_notMem_other {side' : ℕ → Fin (m + n + (R + R))}
    (hs : IsSide s R side) (hne : ∀ k i, 1 ≤ k → k ≤ R → 1 ≤ i → i ≤ R → side k ≠ side' i)
    {x : Finset (Fin m)} {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    side k ∉ x.image (sideCrossing s R side') := fun e => by
  obtain ⟨p, -, e⟩ := Finset.mem_image.1 e
  rw [sideCrossing] at e
  split_ifs at e with hp
  · exact hne k _ h h' hp.1 hp.2 e.symm
  · exact (hs k h h').2.2 _ e

/-- The point of a reached generator on the loop is the only one on the loops. -/
theorem pt_eq_of_mem {x : Finset (Fin m)} (hx : IsBorderedGenerator p₀ low up x) (hR : R ≤ n)
    {k i : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R) (hi : 1 ≤ i) (hi' : i ≤ R) (h : s.pt k ∈ x)
    (h' : s.pt i ∈ x) : k = i :=
  s.eq_of_pt_mem hx hk (hk'.trans hR) hi (hi'.trans hR) h h'

/-! ### All generators -/

variable {i : {x // IsBorderedGenerator p₀ low up x} → ZMod 2}
  (hi : ∀ x, i x = generatorIdem low x.1)

theorem image_fingerBase_side (hs : IsSide s R side) (x : Finset (Fin m)) :
    (x.image (sideCrossing s R side)).image (fingerBase s R) = x := by
  rw [Finset.image_image, show fingerBase s R ∘ sideCrossing s R side = id from
    funext (fingerBase_sideCrossing s R hs), Finset.image_id]

theorem exists_side_eq {z : Finset (Fin (m + n + (R + R)))}
    (hz : IsBorderedGenerator (kept R (old n p₀)) (fingerLow s R) (fingerUp s R up) z)
    (hs : IsSide s R side) (hR : R ≤ n) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hk : side k ∈ z) :
    ∃ y : ReachedGen up s R, y.1.1.image (sideCrossing s R side) = z := by
  have honly : ∀ q ∈ z, (∃ t, fingerLow s R q = Sum.inr t) → q = side k := fun q hq hl =>
    Finset.card_le_one.1 hz.2.2.2.le q (Finset.mem_filter.2 ⟨hq, hl⟩) _
      (Finset.mem_filter.2 ⟨hk, 0, (hs k h h').2.1⟩)
  have hinv : ∀ q ∈ z, sideCrossing s R side (fingerBase s R q) = q := by
    intro q hq
    by_cases hqk : q = side k
    · rw [hqk, fingerBase, (hs k h h').1, s.base_copy h (h'.trans hR),
        sideCrossing_pt s R h h' hR]
    rcases eq_kept_or_finger s R q with ⟨q', rfl⟩ | ⟨l, hl, hl', hql⟩
    · rcases s.eq_old_or_copy q' with ⟨p, rfl⟩ | ⟨l, hl, hl', rfl⟩
      · have hp : p ≠ p₀ := fun e => hz.1 (e ▸ hq)
        rw [fingerBase, fingerSite_kept, s.base_old, sideCrossing, if_neg]
        exact fun hpos => hqk (honly _ hq ⟨0, by
          rw [fingerLow_kept, s.twistLow_old]; exact (s.low_eq_zero_iff_pos hp).2 hpos.1⟩)
      · exact absurd (honly _ hq ⟨1, by rw [fingerLow_kept, s.twistLow_copy hl hl']⟩) hqk
    · refine absurd (honly _ hq ⟨0, ?_⟩) hqk
      rcases hql with rfl | rfl
      exacts [fingerLow_far s R hl hl', fingerLow_near s R hl hl']
  have hne : ∀ q ∈ z, fingerBase s R q ≠ p₀ := fun q hq e => by
    have := hinv q hq
    rw [e, sideCrossing, s.pos_self, if_neg (by omega)] at this
    exact hz.1 (this ▸ hq)
  have hinj : Set.InjOn (fingerBase s R) ↑z := fun a ha b hb e => by
    rw [← hinv a ha, ← hinv b hb, e]
  have key : ∀ (Q : Fin (m + n + (R + R)) → Prop) [DecidablePred Q] (Q' : Fin m → Prop)
      [DecidablePred Q'], (∀ q ∈ z, Q q ↔ Q' (fingerBase s R q)) →
      ((z.image (fingerBase s R)).filter Q').card = (z.filter Q).card := fun Q _ Q' _ hQ => by
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))), Finset.filter_congr hQ]
  have hlow : ∀ q ∈ z, low (fingerBase s R q) = fingerLow s R q := fun q hq => by
    conv_rhs => rw [← hinv q hq]
    exact (fingerLow_sideCrossing s R hs (hne q hq)).symm
  refine ⟨⟨⟨z.image (fingerBase s R), fun e => ?_, fun j => ?_, fun t => ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 e
    exact hne q hq e
  · rw [key (fun q => fingerUp s R up q = j) _ fun q _ => Iff.rfl, hz.2.1]
  · rw [key (fun q => fingerLow s R q = Sum.inl t) _ fun q hq => by rw [hlow q hq], hz.2.2.1]
  · rw [key (fun q => ∃ t, fingerLow s R q = Sum.inr t) _ fun q hq => by rw [hlow q hq],
      hz.2.2.2]
  · refine ⟨k, Finset.mem_Icc.2 ⟨h, h'⟩, Finset.mem_image.2 ⟨_, hk, ?_⟩⟩
    rw [fingerBase, (hs k h h').1, s.base_copy h (h'.trans hR)]
  · rw [Finset.image_image]
    exact (Finset.image_congr fun q hq => hinv q hq).trans Finset.image_id

include hi in
/-- **These are all the generators of the new code.** -/
theorem fingerGen_bijective (hR : R ≤ n) :
    Bijective (fingerGen up s R : TwistGen i ⊕ _ → _) := by
  have hsn := isSide_near s R
  have hsf := isSide_far s R
  have hfn : ∀ k l, 1 ≤ k → k ≤ R → 1 ≤ l → l ≤ R → near s R k ≠ far s R l :=
    fun k l a b c d => (far_ne_near s R c d a b).symm
  refine ⟨?_, fun z => ?_⟩
  · rintro (u | y | y) (v | y' | y') e <;>
      have e' := congrArg Subtype.val e <;> simp only [fingerGen, Sum.elim_inl, Sum.elim_inr] at e'
    · exact congrArg _ ((s.generatorMap_bijective hi).1 (Subtype.ext
        (Finset.image_injective (Fin.castAdd_injective _ _) e')))
    · obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y'.2
      exact absurd (e' ▸ (side_mem_side_iff s R hsn h h' hR).2 hk) (near_notMem_kept s R h h')
    · obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y'.2
      exact absurd (e' ▸ (side_mem_side_iff s R hsf h h' hR).2 hk) (far_notMem_kept s R h h')
    · obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y.2
      exact absurd (e' ▸ (side_mem_side_iff s R hsn h h' hR).2 hk) (near_notMem_kept s R h h')
    · have := congrArg (Finset.image (fingerBase s R)) e'
      rw [image_fingerBase_side s R hsn, image_fingerBase_side s R hsn] at this
      rw [Subtype.ext (Subtype.ext this)]
    · obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y.2
      exact absurd (e' ▸ (side_mem_side_iff s R hsn h h' hR).2 hk)
        (side_notMem_other s R hsn hfn h h')
    · obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y.2
      exact absurd (e' ▸ (side_mem_side_iff s R hsf h h' hR).2 hk) (far_notMem_kept s R h h')
    · obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y'.2
      exact absurd (e' ▸ (side_mem_side_iff s R hsn h h' hR).2 hk)
        (side_notMem_other s R hsn hfn h h')
    · have := congrArg (Finset.image (fingerBase s R)) e'
      rw [image_fingerBase_side s R hsf, image_fingerBase_side s R hsf] at this
      rw [Subtype.ext (Subtype.ext this)]
  obtain ⟨z, hz⟩ := z
  by_cases hc : ∃ k, 1 ≤ k ∧ k ≤ R ∧ (far s R k ∈ z ∨ near s R k ∈ z)
  · obtain ⟨k, h, h', hk | hk⟩ := hc
    · obtain ⟨y, hy⟩ := exists_side_eq s R hz hsf hR h h' hk
      exact ⟨.inr (.inr y), Subtype.ext hy⟩
    · obtain ⟨y, hy⟩ := exists_side_eq s R hz hsn hR h h' hk
      exact ⟨.inr (.inl y), Subtype.ext hy⟩
  · have hinv : ∀ q ∈ z, kept R (fingerSite s R q) = q := fun q hq => by
      rcases eq_kept_or_finger s R q with ⟨q', rfl⟩ | ⟨k, h, h', hk⟩
      · rw [fingerSite_kept]
      · rcases hk with rfl | rfl
        exacts [absurd ⟨k, h, h', .inl hq⟩ hc, absurd ⟨k, h, h', .inr hq⟩ hc]
    have hinj : Set.InjOn (fingerSite s R) ↑z := fun a ha b hb e => by
      rw [← hinv a ha, ← hinv b hb, e]
    have key : ∀ (Q : Fin (m + n + (R + R)) → Prop) [DecidablePred Q] (Q' : Fin (m + n) → Prop)
        [DecidablePred Q'], (∀ q ∈ z, Q q ↔ Q' (fingerSite s R q)) →
        ((z.image (fingerSite s R)).filter Q').card = (z.filter Q).card := fun Q _ Q' _ hQ => by
      rw [Finset.filter_image, Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))), Finset.filter_congr hQ]
    have hlow : ∀ q ∈ z, s.twistLow (fingerSite s R q) = fingerLow s R q := fun q hq => by
      conv_rhs => rw [← hinv q hq]
      exact (fingerLow_kept s R _).symm
    have hw : IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up)
        (z.image (fingerSite s R)) := by
      refine ⟨fun e => ?_, fun j => ?_, fun t => ?_, ?_⟩
      · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 e
        have := hinv q hq
        rw [e] at this
        exact hz.1 (this ▸ hq)
      · rw [key (fun q => fingerUp s R up q = j) _ fun q _ => Iff.rfl, hz.2.1]
      · rw [key (fun q => fingerLow s R q = Sum.inl t) _ fun q hq => by rw [hlow q hq], hz.2.2.1]
      · rw [key (fun q => ∃ t, fingerLow s R q = Sum.inr t) _ fun q hq => by rw [hlow q hq],
          hz.2.2.2]
    obtain ⟨v, hv⟩ := (s.generatorMap_bijective hi).2 ⟨_, hw⟩
    refine ⟨.inl v, Subtype.ext ?_⟩
    show (s.generatorMap up v).1.image (kept R) = z
    rw [hv, Finset.image_image]
    exact (Finset.image_congr fun q hq => hinv q hq).trans Finset.image_id

/-- The idempotent of a generator of the new code. -/
def fingerIdem (u : TwistGen i ⊕ (ReachedGen up s R ⊕ ReachedGen up s R)) : ZMod 2 :=
  Sum.elim (twistIdem i) (fun _ => 0) u

include hi in
/-- The idempotents are those of the twist, and `ι₀` on the finger. -/
theorem generatorIdem_fingerGen (hR : R ≤ n)
    (u : TwistGen i ⊕ (ReachedGen up s R ⊕ ReachedGen up s R)) :
    generatorIdem (fingerLow s R) (fingerGen up s R u).1 = fingerIdem s R u := by
  rcases u with v | y | y
  · show generatorIdem (fingerLow s R) ((s.generatorMap up v).1.image (kept R)) = twistIdem i v
    rw [← s.generatorIdem_generatorMap hi v]
    simp [generatorIdem, fingerLow_kept]
  all_goals
    obtain ⟨k, h, h', hk⟩ := exists_pt_of_reached s R y.2
    rw [generatorIdem, if_pos]
    · rfl
  exacts [⟨_, (side_mem_side_iff s R (isSide_near s R) h h' hR).2 hk, fingerLow_near s R h h'⟩,
    ⟨_, (side_mem_side_iff s R (isSide_far s R) h h' hR).2 hk, fingerLow_far s R h h'⟩]

end FloerTheory.BorderedUniqueness
