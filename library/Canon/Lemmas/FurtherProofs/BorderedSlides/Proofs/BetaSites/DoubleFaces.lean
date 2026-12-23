/-
The faces after two fingers, one inside the other.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Tracked

/-!
# The faces after a double finger

An edge of a square is pushed across an edge of the face beyond it, and then the opposite edge of
the square after it, through the mouth of the first finger.  The square falls into squares, the tip
of the first finger becomes a square, and the other faces are counted.

## Main results

* `FurtherProofs.BorderedSlides.corner_inner`: the mouth of the first finger.
* `FurtherProofs.BorderedSlides.half_doubleFinger_le`: the faces after a double finger.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push

variable {M : SquareMap} {s c z : M.Dart} {j : ℕ}

/-- The mouth of the finger is at the second corner from the opposite edge of the square. -/
theorem corner_inner (h : M.CanPush s fun _ : Fin 1 => c) (hc : M.SameFace s c)
    (hD : M.half (M.fB s) = 2) (hA : ¬ M.SameFace (M.fB s) s)
    (hC : ¬ M.SameFace (M.fB s) (M.fA c)) :
    (poked h).corner (.inl (M.sA (M.fB s))) 1 = .inr (0, false, false, true) := by
  have hlast := sA_corner_last (M := M) (M.fB s)
  rw [hD] at hlast
  have hB : M.SameFace (M.fB s) (M.sB (M.sA (M.fB s))) := (sameFace_sA _).trans (sameFace_sB _)
  -- the opposite edge is not pushed
  have h₁ : (poked h).sB (.inl (M.sA (M.fB s))) = .inl (M.sB (M.sA (M.fB s))) := by
    refine push_sB_inl h ?_
    rintro ⟨⟨e, k⟩, hq⟩
    cases k
    · exact hA ((sameFace_sA _).trans (hq ▸ (sameFace_betaEnd e false).symm))
    · cases e
      · exact sA_ne_sB_of_half hD.ge (hq.symm.trans (M.sB_fB s).symm)
      · simpa [betaEnd] using congrArg M.parity hq
  -- its edge to the pushed one is not crossed
  have h₂ : (poked h).sA (.inl (M.sB (M.sA (M.fB s)))) = .inl (M.sB (M.fB s)) := by
    rw [push_sA_inl h]
    · rw [← M.sA_sA (M.sB (M.fB s))]
      refine congrArg (fun x => (.inl (M.sA x) : (poked h).Dart)) ?_
      rw [← M.sB_sB (M.sA (M.sB (M.fB s)))]
      exact congrArg M.sB ((congrArg M.sA hlast.symm).trans (M.sA_sA _))
    · rintro ⟨⟨i, e, f⟩, hq⟩
      obtain rfl := Fin.fin_one_eq_zero i
      cases f
      · exact hA (hB.trans (hq ▸ ((hc.trans (sameFace_near e)).symm)))
      · exact hC (hB.trans (hq ▸ (sameFace_beyond e).symm))
  show (poked h).sB ((poked h).sA ((poked h).sB (.inl (M.sA (M.fB s))))) = _
  rw [h₁, h₂]
  have h₃ := push_sB_betaEnd h false true
  simpa [betaEnd, M.sB_fB] using h₃

open scoped Classical in
/-- The faces after the first finger, off the square behind it. -/
theorem half_outerFinger_le (h : M.CanPush s fun _ : Fin 1 => c) (hc : c = M.corner s j)
    (hj : j < M.half s) (hj1 : j ≤ 1) (hA : ¬ M.SameFace (M.fB s) s) {v : M.Dart}
    (hlow : ∀ x ∈ ({z, v} : Set M.Dart), (∀ i ≤ j, x ≠ M.corner s i) ∧
      ∀ i < j, x ≠ M.sA (M.corner s i))
    (hle : ∀ y, ¬ M.marked y → M.half y + (if M.SameFace y v then 1 else 0) ≤
      2 + (if M.SameFace y s then j else 0) + if M.SameFace y z then 1 else 0)
    {y : (poked h).Dart} (hy : ¬ (poked h).marked y)
    (hD : ¬ (poked h).SameFace (.inl (M.fB s)) y) :
    (poked h).half y + (if (poked h).SameFace y (.inl v) then 1 else 0) ≤
      2 + (if (poked h).SameFace y (.inl (M.fA c)) then 1 else 0) +
        if (poked h).SameFace y (.inl z) then 1 else 0 := by
  have hcs : M.SameFace s c := hc ▸ sameFace_corner s j
  have hst : ¬ M.SameFace s (M.fB s) := fun h => hA h.symm
  have hif : ∀ {p q : Prop}, (p → q) → (if p then 1 else 0) ≤ if q then (1 : ℕ) else 0 :=
    fun {p q} e => by by_cases hp : p <;> simp [hp, e]
  rcases half_le_one_or_exists_inl h y with h1 | ⟨x, hx⟩
  · have := hif (p := (poked h).SameFace y (.inl v)) (q := True) fun _ => trivial
    rw [if_pos trivial] at this
    omega
  have hcongr : ∀ w, (poked h).SameFace y w ↔ (poked h).SameFace (.inl x) w := fun w =>
    ⟨hx.symm.trans, hx.trans⟩
  have hxm : ¬ M.marked x := mt hx.marked_iff.2 hy
  have h2 := hle x hxm
  have hv := hif (sameFace_of_inl h hcs (x := x) (y := v))
  simp only [hcongr, ← hx.half_eq]
  by_cases hxs : M.SameFace s x
  swap
  · -- a face off that of the pushed edge
    have hlift : ∀ {w}, M.SameFace x w → (poked h).SameFace (.inl x) (.inl w) :=
      sameFace_inl_of_not_sameFace h hcs hxs
    have h1 := half_inl_le h hcs hxs (k₁ := if M.SameFace x (M.fA c) then 1 else 0) (k₂ := 0)
      (fun e => by rw [if_pos e]) fun e => absurd ((hlift e).symm.trans hx.symm) hD
    have h3 : (if M.SameFace x s then j else 0) = 0 := if_neg fun e => hxs e.symm
    have := hif (@hlift z)
    have := hif (@hlift (M.fA c))
    omega
  -- the later darts are in the second part
  have hhigh : ∀ w ∈ ({z, v} : Set M.Dart), M.SameFace s w →
      (poked h).SameFace (.inl s) (.inl w) := fun w hw hsw => by
    obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hsw
    · have hij : j < i := not_le.1 fun hij => (hlow _ hw).1 i hij rfl
      exact (sameFace_high_part h hc hj hst hij.le hi).trans
        (sameFace_inl_corner h hc hj hi hij.ne').symm
    · exact sameFace_high_part h hc hj hst (not_lt.1 fun hij => (hlow _ hw).2 i hij rfl) hi
  rcases sameFace_part h hc hj hst hxs with e | e
  · -- the part after the crossed edge
    have h1 := half_high_le h hc hj hst
      (k := if (poked h).SameFace (.inl x) (.inl (M.fA c)) then 1 else 0) fun ⟨i, hji, hi, hE⟩ => by
        have h4 := sameFace_high_part h hc hj hst hji.le hi
        refine (if_pos (e.symm.trans ?_)).ge
        rcases hE with hE | hE <;> rw [hE]
        exacts [h4.trans (sameFace_inl_corner h hc hj hi hji.ne').symm, h4]
    have h3 : (if M.SameFace x s then j else 0) = j := if_pos hxs.symm
    have := hif fun hz : M.SameFace x z => e.symm.trans (hhigh z (.inl rfl) (hxs.trans hz))
    rw [e.half_eq]
    have := hxs.half_eq
    omega
  · -- the part before it
    have h1 := half_low_le h hc hj hst
      (k := if (poked h).SameFace (.inl x) (.inl (M.fA c)) then 1 else 0) fun ⟨i, hij, hE⟩ => by
        have h4 := sameFace_low_part h hc hj hst hij.le
        refine (if_pos (e.symm.trans ?_)).ge
        rcases hE with hE | hE <;> rw [hE]
        exacts [h4, h4.trans (sameFace_inl_corner h hc hj (hij.trans hj) hij.ne)]
    rw [e.half_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have := hif (p := (poked h).SameFace (.inl x) (.inl v)) (q := True) fun _ => trivial
      rw [if_pos trivial] at this
      omega
    · have h3 : (if (poked h).SameFace (.inl x) (.inl v) then 1 else 0) = 0 := if_neg fun hv =>
        not_sameFace_high_part h hc hj hst hj0 (.inl rfl)
          ((hhigh v (.inr rfl) (hxs.trans (sameFace_of_inl h hcs hv))).trans (e.trans hv).symm)
      omega

open scoped Classical in
/-- **The faces after a double finger.**  The edge of `s` is pushed across the edge of `c`, and the
opposite edge of the square behind it after it.  The only faces that grow are the one beyond the
edge of `c` and that of `z`. -/
theorem half_doubleFinger_le (h₁ : M.CanPush s fun _ : Fin 1 => c)
    (h₂ : (poked h₁).CanPush (.inl (M.sA (M.fB s))) fun _ : Fin 1 => .inr (0, false, false, true))
    (hc : c = M.corner s j) (hj : j < M.half s) (hj1 : j ≤ 1) (hD : M.half (M.fB s) = 2)
    (hA : ¬ M.SameFace (M.fB s) s) (hC : ¬ M.SameFace (M.fB s) (M.fA c))
    (hV : ¬ M.SameFace (M.fB s) (M.fB (M.sA (M.fB s))))
    (hlow : ∀ x ∈ ({z, M.fB (M.sA (M.fB s))} : Set M.Dart), (∀ i ≤ j, x ≠ M.corner s i) ∧
      ∀ i < j, x ≠ M.sA (M.corner s i))
    (hle : ∀ y, ¬ M.marked y →
      M.half y + (if M.SameFace y (M.fB (M.sA (M.fB s))) then 1 else 0) ≤
        2 + (if M.SameFace y s then j else 0) + if M.SameFace y z then 1 else 0)
    {y : (poked h₂).Dart} (hy : ¬ (poked h₂).marked y) :
    (poked h₂).half y ≤ 2 + (if (poked h₂).SameFace y (.inl (.inl (M.fA c))) then 1 else 0) +
      if (poked h₂).SameFace y (.inl (.inl z)) then 1 else 0 := by
  have hcs : M.SameFace s c := hc ▸ sameFace_corner s j
  have hst : ¬ M.SameFace s (M.fB s) := fun h => hA h.symm
  have hif : ∀ {p q : Prop}, (p → q) → (if p then 1 else 0) ≤ if q then (1 : ℕ) else 0 :=
    fun {p q} e => by by_cases hp : p <;> simp [hp, e]
  rcases half_le_one_or_exists_inl h₂ y with h | ⟨x, hx⟩
  · omega
  have hcongr : ∀ w, (poked h₂).SameFace y w ↔ (poked h₂).SameFace (.inl x) w := fun w =>
    ⟨hx.symm.trans, hx.trans⟩
  have hxm : ¬ (poked h₁).marked x := mt hx.marked_iff.2 hy
  simp only [hcongr, ← hx.half_eq]
  -- the mouth of the first finger
  have hcor := corner_inner h₁ hcs hD hA hC
  have hs₂ : (poked h₁).SameFace (.inl (M.sA (M.fB s))) (.inr (0, false, false, true)) :=
    hcor ▸ sameFace_corner _ 1
  have hDe : (poked h₁).SameFace (.inl (M.fB s)) (.inl (M.sA (M.fB s))) :=
    sameFace_inl_of_not_sameFace h₁ hcs hst (sameFace_sA _)
  have hst₂ : ¬ (poked h₁).SameFace (.inl (M.sA (M.fB s)))
      ((poked h₁).fB (.inl (M.sA (M.fB s)))) := fun e =>
    hV (sameFace_of_inl h₁ hcs (hDe.trans e))
  have htip : ∀ w : M.Dart, ¬ (poked h₁).SameFace (.inl w)
      ((poked h₁).fA (.inr (0, false, false, true))) := fun w e =>
    not_sameFace_tipDart_inner h₁ false w e.symm
  by_cases hxD : (poked h₁).SameFace (.inl (M.sA (M.fB s))) x
  · -- the square is cut into squares
    have h3 : (poked h₁).half (.inl (M.sA (M.fB s))) ≤ 3 := by
      have := half_inl_le h₁ hcs (x := M.fB s) hst (k₁ := 0) (k₂ := 1) (fun e => absurd e hC)
        fun _ => le_rfl
      rw [hDe.half_eq]
      omega
    have hlt : 1 < (poked h₁).half (.inl (M.sA (M.fB s))) := by
      refine lt_of_le_of_ne (half_pos (M := poked h₁) _) fun he => ?_
      have h4 := congrArg (poked h₁).sB (corner_half (M := poked h₁) (.inl (M.sA (M.fB s))))
      rw [← he, hcor, SquareMap.sB_sB, push_sB_zero h₁ false true] at h4
      exact sA_ne_sB_of_half hD.ge ((M.sB_fB s).trans (Sum.inl_injective h4)).symm
    have hfar : ∀ i, ¬ ((poked h₁).fA (.inr (0, false, false, true)) =
        (poked h₁).corner (.inl (M.sA (M.fB s))) i ∨
          (poked h₁).fA (.inr (0, false, false, true)) =
            (poked h₁).sA ((poked h₁).corner (.inl (M.sA (M.fB s))) i)) := by
      rintro i (e | e)
      exacts [htip _ (e ▸ sameFace_corner _ i),
        htip _ (e ▸ (sameFace_corner _ i).trans (sameFace_sA _))]
    rcases sameFace_part h₂ hcor.symm hlt hst₂ hxD with e | e
    · have := half_high_le h₂ hcor.symm hlt hst₂ (k := 0) fun ⟨i, _, _, e⟩ =>
        absurd e (hfar i)
      rw [e.half_eq]
      omega
    · have := half_low_le h₂ hcor.symm hlt hst₂ (k := 0) fun ⟨i, _, e⟩ => absurd e (hfar i)
      rw [e.half_eq]
      omega
  have hlift : ∀ {w}, (poked h₁).SameFace x w → (poked h₂).SameFace (.inl x) (.inl w) :=
    sameFace_inl_of_not_sameFace h₂ hs₂ hxD
  by_cases hxt : (poked h₁).SameFace x ((poked h₁).fA (.inr (0, false, false, true)))
  · -- the tip of the first finger
    have h1 := half_inl_le h₂ hs₂ hxD (k₁ := 1) (k₂ := 0) (fun _ => le_rfl) fun e =>
      absurd (e.symm.trans hxt) (htip _)
    have : (poked h₁).half x ≤ 1 := hxt.half_eq ▸ half_tipDart_inner h₁ false
    omega
  · have h1 := half_inl_le h₂ hs₂ hxD (k₁ := 0)
      (k₂ := if (poked h₁).SameFace x (.inl (M.fB (M.sA (M.fB s)))) then 1 else 0)
      (fun e => absurd e hxt) fun e => (if_pos e).ge
    have := half_outerFinger_le h₁ hc hj hj1 hA hlow hle hxm fun e => hxD (hDe.symm.trans e)
    have := hif (@hlift (.inl (M.fA c)))
    have := hif (@hlift (.inl z))
    omega

end FurtherProofs.BorderedSlides

end
