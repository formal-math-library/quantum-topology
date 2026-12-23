/-
The caps and cups of a closed string picture contribute negligibly to its terms.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertTerm
import Canon.Lemmas.Kontsevich.Plat.DatumCaps

/-!
# The caps and cups of a closed string picture

Above the height `1` a closed string picture is the picture of the caps of the plat data that
carry it: its edges there are the first edges of the strings and the returning edges.  Below the
height `-1` it is the picture of the cups.  If the tips are staggered and the caps are narrow,
the iterated integral of a nonempty word in these regions that has a completion without
isolated chord is small, and the terms of the closed picture are, up to a negligible family,
those of the three middle slabs.

* `Kontsevich.Closing.exists_norm_capCoeff_le`, `Kontsevich.Closing.exists_norm_cupCoeff_le`:
  the bounds.
* `Kontsevich.Closing.wMem_negligible_term_sub_middle`: the caps and cups drop out.
-/

open MeasureTheory Set Filter Topology KZAssociator ChordDiagram

noncomputable section

namespace Kontsevich

namespace Closing

open Invariance LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

/-- Outside the window the form of two edges is a form of the picture of the data. -/
theorem form_insert_outer {u t : ℝ} (ht : t ∉ Icc (-1 / 6 : ℝ) (1 / 6))
    (e e' : Fin (M.c + m)) :
    ((insertFamily M h π F δ).pic u).form (e, e') t =
      ((F.datum u).picture id id).form (outerPlace M π e, outerPlace M π e') t := by
  have hev : ∀ g : Fin (M.c + m), (insertFamily M h π F δ).pos g u =ᶠ[𝓝 t]
      (F.datum u).pos (outerPlace M π g) := by
    intro g
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    induction g using Fin.addCases with
    | left x =>
      simp only [insertFamily, outerPlace, Fin.addCases_left]
      exact if_neg fun hI => hs (Ioo_subset_Icc_self hI)
    | right i => simp only [insertFamily, outerPlace, Fin.addCases_right]
  change (deriv ((insertFamily M h π F δ).pos e u) t -
      deriv ((insertFamily M h π F δ).pos e' u) t) /
      ((insertFamily M h π F δ).pos e u t - (insertFamily M h π F δ).pos e' u t) =
    (deriv ((F.datum u).pos (outerPlace M π e)) t -
      deriv ((F.datum u).pos (outerPlace M π e')) t) /
      ((F.datum u).pos (outerPlace M π e) t - (F.datum u).pos (outerPlace M π e') t)
  rw [(hev e).deriv_eq, (hev e').deriv_eq, (hev e).eq_of_nhds, (hev e').eq_of_nhds]

/-- The ends of the edges depend only on the heights of the tips. -/
theorem lo_hi_insert_congr {u u₀ : ℝ} (hH : ∀ s, F.H s u = F.H s u₀) (e : Fin (M.c + m)) :
    (insertFamily M h π F δ).lo e u = (insertFamily M h π F δ).lo e u₀ ∧
      (insertFamily M h π F δ).hi e u = (insertFamily M h π F δ).hi e u₀ := by
  induction e using Fin.addCases with
  | left x => simp [insertFamily, hH]
  | right i => simp [insertFamily, hH]

/-- The coefficients above a level depend only on the edges, their ends and positions. -/
theorem aboveCoeff_congr_ends {c : ℕ} {up : Fin c → Bool} {lo lo' hi hi' : Fin c → ℝ}
    {pos : Fin c → ℝ → ℂ} (hlo : lo = lo') (hhi : hi = hi') (a : ℝ) (v : List (Fin c × Fin c)) :
    aboveCoeff ⟨c, up, lo, hi, pos⟩ a v = aboveCoeff ⟨c, up, lo', hi', pos⟩ a v := by
  subst hlo hhi
  rfl

/-- The coefficients below a level depend only on the edges, their ends and positions. -/
theorem belowCoeff_congr_ends {c : ℕ} {up : Fin c → Bool} {lo lo' hi hi' : Fin c → ℝ}
    {pos : Fin c → ℝ → ℂ} (hlo : lo = lo') (hhi : hi = hi') (b : ℝ) (v : List (Fin c × Fin c)) :
    belowCoeff ⟨c, up, lo, hi, pos⟩ b v = belowCoeff ⟨c, up, lo', hi', pos⟩ b v := by
  subst hlo hhi
  rfl

variable (hM : M.IsMorseLike h p) (hh : 0 < h) (hF : IsCarrier F π p B δ Λ)
  (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B)

/-- An upper edge reaches the cap of its place. -/
theorem hi_of_isUpper (u : ℝ) {e : Fin (M.c + m)} (he : IsUpper M e) :
    (insertFamily M h π F δ).hi e u = F.H (slot (outerPlace M π e)) u := by
  induction e using Fin.addCases with
  | left x =>
    simp only [IsUpper, Fin.addCases_left] at he
    simp [insertFamily, outerPlace, he]
  | right i => simp [insertFamily, outerPlace]

/-- A lower edge reaches the cup of its place. -/
theorem lo_of_isLower (u : ℝ) {e : Fin (M.c + m)} (he : IsLower M e) :
    (insertFamily M h π F δ).lo e u = -F.H (slot (outerPlace M π e)) u := by
  induction e using Fin.addCases with
  | left x =>
    simp only [IsLower, Fin.addCases_left] at he
    simp [insertFamily, outerPlace, he]
  | right i => simp [insertFamily, outerPlace]

include hM hF in
/-- The lower end of an upper edge is below the height `1`, the upper end of a lower edge above
the height `-1`. -/
theorem lo_lt_one_and_neg_one_lt_hi {u : ℝ} (hu : u ∈ Λ) (e : Fin (M.c + m)) :
    (insertFamily M h π F δ).lo e u < 1 ∧ -1 < (insertFamily M h π F δ).hi e u := by
  induction e using Fin.addCases with
  | left x =>
    have hH := hF.two_le u hu (π (M.strand x))
    have h1 := (windowLevel_mem (lo_mem hM x)).2
    have h2 := (windowLevel_mem (hi_mem hM x)).1
    simp only [insertFamily, Fin.addCases_left]
    constructor <;> split_ifs <;> linarith
  | right i =>
    have hH := hF.two_le u hu (π i)
    simp only [insertFamily, Fin.addCases_right]
    constructor <;> linarith

include hM in
/-- Two upper edges of one pair of places are the two edges at a cap. -/
theorem exists_cap_of_slot_outerPlace {u : ℝ} {a b : Fin (M.c + m)} (hab : a ≠ b)
    (ha : IsUpper M a) (hb : IsUpper M b)
    (hs : slot (outerPlace M π a) = slot (outerPlace M π b)) :
    ∃ e, ((insertFamily M h π F δ).pic u).up e = true ∧
      ((a, b) = (e, ((insertFamily M h π F δ).pic u).succ e) ∨
        (a, b) = (((insertFamily M h π F δ).pic u).succ e, e)) := by
  have hsucc : ∀ (x : Fin M.c) (i : Fin m), M.IsFirst x → M.strand x = i →
      ((insertFamily M h π F δ).pic u).succ (Fin.natAdd M.c i) = Fin.castAdd m x := by
    intro x i hx hxi
    obtain ⟨y, hy, hyi, hs⟩ := succ_insert_natAdd (h := h) (π := π) (F := F) (δ := δ) hM i
    refine hs.trans (congrArg _ (by_contra fun hne => ?_))
    exact hM.strand_ne_of_isFirst hy hx hne (hyi.trans hxi.symm)
  induction a using Fin.addCases with
  | left x =>
    simp only [IsUpper, Fin.addCases_left] at ha
    induction b using Fin.addCases with
    | left y =>
      simp only [IsUpper, Fin.addCases_left] at hb
      simp only [outerPlace, Fin.addCases_left, slot_even, π.injective.eq_iff] at hs
      exact absurd hs (hM.strand_ne_of_isFirst ha hb fun hc => hab (congrArg _ hc))
    | right j =>
      simp only [outerPlace, Fin.addCases_left, Fin.addCases_right, slot_even, slot_odd,
        π.injective.eq_iff] at hs
      refine ⟨Fin.natAdd M.c j, ?_, Or.inr ?_⟩
      · show insertUp M.up _ = true
        simp [insertUp]
      · rw [hsucc x j ha hs]
        rfl
  | right i =>
    induction b using Fin.addCases with
    | left y =>
      simp only [IsUpper, Fin.addCases_left] at hb
      simp only [outerPlace, Fin.addCases_left, Fin.addCases_right, slot_even, slot_odd,
        π.injective.eq_iff] at hs
      refine ⟨Fin.natAdd M.c i, ?_, Or.inl ?_⟩
      · show insertUp M.up _ = true
        simp [insertUp]
      · rw [hsucc y i hb hs.symm]
        rfl
    | right j =>
      simp only [outerPlace, Fin.addCases_right, slot_odd, π.injective.eq_iff] at hs
      exact absurd (by rw [hs]) hab

include hM in
/-- Two lower edges of one pair of places are the two edges at a cup. -/
theorem exists_cup_of_slot_outerPlace {u : ℝ} {a b : Fin (M.c + m)} (hab : a ≠ b)
    (ha : IsLower M a) (hb : IsLower M b)
    (hs : slot (outerPlace M π a) = slot (outerPlace M π b)) :
    ∃ e, ((insertFamily M h π F δ).pic u).up e = false ∧
      ((a, b) = (e, ((insertFamily M h π F δ).pic u).succ e) ∨
        (a, b) = (((insertFamily M h π F δ).pic u).succ e, e)) := by
  have hup : ∀ x : Fin M.c, ¬ M.IsTip x →
      ((insertFamily M h π F δ).pic u).up (Fin.castAdd m x) = false := by
    intro x hx
    show insertUp M.up _ = false
    simp [insertUp, (hM.last x hx).1]
  induction a using Fin.addCases with
  | left x =>
    simp only [IsLower, Fin.addCases_left] at ha
    induction b using Fin.addCases with
    | left y =>
      simp only [IsLower, Fin.addCases_left] at hb
      simp only [outerPlace, Fin.addCases_left, slot_even, π.injective.eq_iff] at hs
      exact absurd hs (hM.strand_ne_of_not_isTip ha hb fun hc => hab (congrArg _ hc))
    | right j =>
      simp only [outerPlace, Fin.addCases_left, Fin.addCases_right, slot_even, slot_odd,
        π.injective.eq_iff] at hs
      refine ⟨Fin.castAdd m x, hup x ha, Or.inl ?_⟩
      exact congrArg (Prod.mk _) ((congrArg _ hs.symm).trans
        (succ_insert_last (h := h) (π := π) (F := F) (δ := δ) hM ha).symm)
  | right i =>
    induction b using Fin.addCases with
    | left y =>
      simp only [IsLower, Fin.addCases_left] at hb
      simp only [outerPlace, Fin.addCases_left, Fin.addCases_right, slot_even, slot_odd,
        π.injective.eq_iff] at hs
      refine ⟨Fin.castAdd m y, hup y hb, Or.inr ?_⟩
      exact congrArg (fun z => (z, Fin.castAdd m y))
        ((congrArg _ hs).trans (succ_insert_last (h := h) (π := π) (F := F) (δ := δ) hM hb).symm)
    | right j =>
      simp only [outerPlace, Fin.addCases_right, slot_odd, π.injective.eq_iff] at hs
      exact absurd (by rw [hs]) hab

include hM hh hF hB in
/-- **The caps of a closed string picture are small.**  Let the tips of the data lie at heights
`H₀` that differ by at least `1` and let `v` be a nonempty word that begins a word without
isolated chord.  Then the coefficient of `v` above the height `1` is at most a constant times
`η`, if half the width of each cap is at most `η` times its distance to the places of the higher
caps. -/
theorem exists_norm_capCoeff_le (H₀ : Fin m → ℝ)
    (hH : ∀ s s', s ≠ s' → H₀ s + 1 ≤ H₀ s' ∨ H₀ s' + 1 ≤ H₀ s)
    (v x : List (Fin (M.c + m) × Fin (M.c + m))) (hv : v ≠ [])
    (hl : ∀ q ∈ v ++ x, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram (insertFamily M h π F δ).up (insertFamily M h π F δ).comp
      (insertFamily M h π F δ).rank (v ++ x).get).HasIsolatedChord) :
    ∃ K : ℝ, ∀ u ∈ Λ, (∀ s, F.H s u = H₀ s) → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ a b, H₀ (slot a) + 1 ≤ H₀ (slot b) → ∀ s,
        ‖F.x a u - F.x (partner a) u‖ / 2 ≤ η * ‖legPos (fun j => F.x j u) a s - F.x b u‖) →
      ‖capCoeff M h π F δ u v‖ ≤ K * η := by
  classical
  by_cases hex : ∃ u₀ ∈ Λ, ∀ s, F.H s u₀ = H₀ s
  swap
  · exact ⟨0, fun u hu hFH => absurd ⟨u, hu, hFH⟩ hex⟩
  obtain ⟨u₀, hu₀, hFH₀⟩ := hex
  have hML : ((insertFamily M h π F δ).pic u₀).IsMorseLike :=
    (isMorseLikeOn_insertFamily hM hh hF hB).pic hu₀
  have h2 : ∀ s, 2 ≤ H₀ s := fun s => hFH₀ s ▸ hF.two_le u₀ hu₀ s
  obtain ⟨C, hC, hC1, hC2⟩ := exists_abs_deriv_capProfile_le
  obtain ⟨T, hT⟩ := (Set.finite_range H₀).bddAbove
  set lev : Fin (M.c + m) × Fin (M.c + m) → ℝ := fun q =>
    min (H₀ (slot (outerPlace M π q.1))) (H₀ (slot (outerPlace M π q.2))) with hlev
  have hlev1 : ∀ q, lev q ≤ H₀ (slot (outerPlace M π q.1)) := fun q => min_le_left _ _
  have hlev2 : ∀ q, lev q ≤ H₀ (slot (outerPlace M π q.2)) := fun q => min_le_right _ _
  have hlev3 : ∀ q, 2 ≤ lev q := fun q => le_min (h2 _) (h2 _)
  set J : Fin (M.c + m) × Fin (M.c + m) → Set ℝ := fun q =>
    if IsUpper M q.1 ∧ IsUpper M q.2 then Ioo (lev q - 1) (lev q) else ∅ with hJ
  have hJmem : ∀ q t, t ∈ J q →
      (IsUpper M q.1 ∧ IsUpper M q.2) ∧ t ∈ Ioo (lev q - 1) (lev q) := by
    intro q t ht
    by_cases hq : IsUpper M q.1 ∧ IsUpper M q.2
    · rw [hJ] at ht
      simp only [if_pos hq] at ht
      exact ⟨hq, ht⟩
    · rw [hJ] at ht
      simp only [if_neg hq, mem_empty_iff_false] at ht
  obtain ⟨K, hK⟩ := exists_norm_clipBelow_wordIntegral_le_of_caps
    (M := (insertFamily M h π F δ).pic u₀) hML.mem_order hML.nodup_order hML.up_succ hML.hi_succ
    (b := 1) (B := T) hC lev J
    (fun q => by simp only [hJ]; split_ifs <;> [exact measurableSet_Ioo; exact MeasurableSet.empty])
    (fun q t ht => by
      obtain ⟨-, ht⟩ := hJmem q t ht
      exact ⟨by linarith [ht.1, hlev3 q],
        ht.2.trans_le ((hlev1 q).trans (hT (mem_range_self _)))⟩)
    (fun q t ht => by
      obtain ⟨⟨ha, hb⟩, ht⟩ := hJmem q t ht
      have h1 := (lo_lt_one_and_neg_one_lt_hi hM hF hu₀ (h := h) (π := π) (δ := δ) q.1).1
      have h1' := (lo_lt_one_and_neg_one_lt_hi hM hF hu₀ (h := h) (π := π) (δ := δ) q.2).1
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show (insertFamily M h π F δ).lo q.1 u₀ < t
        linarith [ht.1, hlev3 q]
      · show t < (insertFamily M h π F δ).hi q.1 u₀
        rw [hi_of_isUpper u₀ ha, hFH₀]
        exact ht.2.trans_le (hlev1 q)
      · show (insertFamily M h π F δ).lo q.2 u₀ < t
        linarith [ht.1, hlev3 q]
      · show t < (insertFamily M h π F δ).hi q.2 u₀
        rw [hi_of_isUpper u₀ hb, hFH₀]
        exact ht.2.trans_le (hlev2 q))
    v x hl hx hv
  refine ⟨K, fun u hu hFH η hη0 hη1 hw => ?_⟩
  have hD := hF.plat u hu
  have hτ : (F.datum u).τ = 1 := hF.perm
  have hHp : ∀ j, (F.datum u).H (slot ((F.datum u).τ j)) = H₀ (slot j) := by
    intro j
    rw [hτ]
    exact hFH _
  have hval : capCoeff M h π F δ u v = aboveCoeff
      ⟨((insertFamily M h π F δ).pic u₀).c, ((insertFamily M h π F δ).pic u₀).up,
        ((insertFamily M h π F δ).pic u₀).lo, ((insertFamily M h π F δ).pic u₀).hi,
        fun e => (insertFamily M h π F δ).pos e u⟩ 1 v :=
    aboveCoeff_congr_ends
      (funext fun e => (lo_hi_insert_congr (fun s => (hFH s).trans (hFH₀ s).symm) e).1)
      (funext fun e => (lo_hi_insert_congr (fun s => (hFH s).trans (hFH₀ s).symm) e).2) 1 v
  have hform : ∀ q t, 1 ≤ t →
      Picture.form ⟨((insertFamily M h π F δ).pic u₀).c, ((insertFamily M h π F δ).pic u₀).up,
        ((insertFamily M h π F δ).pic u₀).lo, ((insertFamily M h π F δ).pic u₀).hi,
        fun e => (insertFamily M h π F δ).pos e u⟩ q t =
      ((F.datum u).picture id id).form (outerPlace M π q.1, outerPlace M π q.2) t := by
    intro q t ht
    exact form_insert_outer (fun hI => by linarith [hI.2]) q.1 q.2
  have hkey := hK (fun e => (insertFamily M h π F δ).pos e u) η hη0 hη1 ?_ ?_ ?_
  · rw [hval]
    exact hkey
  · -- the forms vanish where both caps are vertical
    intro q t ht ha1 ha2 hJq
    have hu1 := isUpper_of_alive hM hF hu₀ (by linarith : (1 / 6 : ℝ) ≤ t) ha1
    have hu2 := isUpper_of_alive hM hF hu₀ (by linarith : (1 / 6 : ℝ) ≤ t) ha2
    have hb1 : t < (insertFamily M h π F δ).hi q.1 u₀ := ha1.2
    have hb2 : t < (insertFamily M h π F δ).hi q.2 u₀ := ha2.2
    rw [hi_of_isUpper u₀ hu1, hFH₀] at hb1
    rw [hi_of_isUpper u₀ hu2, hFH₀] at hb2
    have ht2 : t ≤ lev q - 1 := by
      by_contra hcon
      exact hJq (by rw [hJ]; simp only [if_pos (And.intro hu1 hu2)]
                    exact ⟨not_le.1 hcon, lt_min hb1 hb2⟩)
    rw [hform q t ht.le]
    exact Datum.form_eq_zero_of_one_le hD id id ht.le
      (by rw [hHp]; linarith [hlev1 q]) (by rw [hHp]; linarith [hlev2 q])
  · -- the two edges of a cap
    intro e he q hq t ht
    obtain ⟨⟨hu1, hu2⟩, ht⟩ := hJmem q t ht
    induction e using Fin.addCases with
    | left y =>
      exfalso
      have hy : M.up y = true := by
        have he' : insertUp M.up (Fin.castAdd m y) = true := he
        simpa [insertUp] using he'
      have hn := hM.not_isFirst_of_up hy
      rcases hq with rfl | rfl
      · simp only [IsUpper, Fin.addCases_left] at hu1
        exact hn hu1
      · simp only [IsUpper, Fin.addCases_left] at hu2
        exact hn hu2
    | right i =>
      obtain ⟨y, hy, hyi, hsucc⟩ := succ_insert_natAdd (h := h) (π := π) (F := F) (δ := δ) hM i
      have hsucc' : ((insertFamily M h π F δ).pic u₀).succ (Fin.natAdd M.c i) =
          Fin.castAdd m y := hsucc
      have hslot : slot (outerPlace M π (Fin.castAdd m y)) = π i := by
        simp [outerPlace, hyi]
      have hslot' : slot (outerPlace M π (Fin.natAdd M.c i)) = π i := by
        simp [outerPlace]
      rw [hsucc'] at hq
      have hq' : lev q = H₀ (π i) := by
        rcases hq with rfl | rfl <;> simp [hlev, hslot, hslot']
      rw [hq'] at ht
      have ht1 : 1 ≤ t := by linarith [ht.1, h2 (π i)]
      have hpos : 0 < H₀ (π i) - t := sub_pos.2 ht.2
      have hpair := Datum.form_cap_pair hD id id (e := odd (π i)) (e' := even (π i))
        (by rw [hτ]; simp) ht1 (by rw [hHp, slot_odd]; exact ht.2)
      rw [hHp, slot_odd] at hpair
      have hnorm : ∀ a b, (a, b) = (odd (π i), even (π i)) ∨ (a, b) = (even (π i), odd (π i)) →
          ‖((F.datum u).picture id id).form (a, b) t‖ =
            |deriv capProfile (H₀ (π i) - t)| / capProfile (H₀ (π i) - t) := by
        have hn : ‖((F.datum u).picture id id).form (odd (π i), even (π i)) t‖ =
            |deriv capProfile (H₀ (π i) - t)| / capProfile (H₀ (π i) - t) := by
          rw [hpair, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (capProfile_pos hpos)]
        intro a b hab
        rcases hab with hab | hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hab
        · exact hn
        · exact (congrArg norm (Picture.form_swap ((F.datum u).picture id id).toPicture
            (odd (π i)) (even (π i)) t)).trans hn
      have habs : |t - ((insertFamily M h π F δ).pic u₀).hi (Fin.natAdd M.c i)| =
          H₀ (π i) - t := by
        show |t - (insertFamily M h π F δ).hi (Fin.natAdd M.c i) u₀| = _
        simp only [insertFamily, Fin.addCases_right, hFH₀]
        rw [abs_of_neg (by linarith), neg_sub]
      rw [hform q t ht1, habs, hnorm _ _ (by
        rcases hq with rfl | rfl <;> simp [outerPlace, hyi])]
      exact hC2 _ hpos
  · -- an edge of a cap and an edge whose cap is vertical
    intro q hq t ht
    obtain ⟨⟨hu1, hu2⟩, ht⟩ := hJmem q t ht
    have ht1 : 1 ≤ t := by linarith [ht.1, hlev3 q]
    rw [hform q t ht1]
    have hlong : ∀ a b : Fin (2 * m), H₀ (slot a) + 1 ≤ H₀ (slot b) →
        t ∈ Ioo (H₀ (slot a) - 1) (H₀ (slot a)) →
        ‖((F.datum u).picture id id).form (a, b) t‖ ≤
          η * (C * |t - H₀ (slot a)| ^ (-(1 / 2) : ℝ)) := by
      intro a b hab ht
      have hpos : 0 < H₀ (slot a) - t := sub_pos.2 ht.2
      refine (Datum.norm_form_cap_le hD id id (e := a) (e' := b) hη0 ht1
        (by rw [hHp]; exact ht.2) (by rw [hHp]; linarith [ht.2]) ?_).trans ?_
      · rw [hHp, hτ]
        exact hw a b hab _
      · rw [hHp]
        refine mul_le_mul_of_nonneg_left ?_ hη0
        rw [abs_of_neg (by linarith : t - H₀ (slot a) < 0), neg_sub]
        exact (le_abs_self _).trans (hC1 _ hpos)
    by_cases hab : q.1 = q.2
    · unfold Picture.form
      rw [hab, sub_self, zero_div, norm_zero]
      exact mul_nonneg hη0 (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    by_cases hs : slot (outerPlace M π q.1) = slot (outerPlace M π q.2)
    · exact absurd (exists_cap_of_slot_outerPlace hM hab hu1 hu2 hs) hq
    rcases hH _ _ hs with h1 | h1
    · have hq' : lev q = H₀ (slot (outerPlace M π q.1)) := min_eq_left (by linarith)
      rw [hq'] at ht ⊢
      exact hlong _ _ h1 ht
    · have hq' : lev q = H₀ (slot (outerPlace M π q.2)) := min_eq_right (by linarith)
      rw [hq'] at ht ⊢
      exact le_trans (le_of_eq (congrArg norm (Picture.form_swap
        ((F.datum u).picture id id).toPicture (outerPlace M π q.2) (outerPlace M π q.1) t)))
        (hlong _ _ h1 ht)

include hM hh hF hB in
/-- **The cups of a closed string picture are small.**  Let the tips of the data lie at heights
`H₀` that differ by at least `1` and let `y` be a nonempty word that ends a word without isolated
chord.  Then the coefficient of `y` below the height `-1` is at most a constant times `η`, if
half the width of each cup is at most `η` times its distance to the places of the lower cups. -/
theorem exists_norm_cupCoeff_le (H₀ : Fin m → ℝ)
    (hH : ∀ s s', s ≠ s' → H₀ s + 1 ≤ H₀ s' ∨ H₀ s' + 1 ≤ H₀ s)
    (x y : List (Fin (M.c + m) × Fin (M.c + m))) (hy : y ≠ [])
    (hl : ∀ q ∈ x ++ y, q.1 ≠ q.2)
    (hx : ¬ (wordDiagram (insertFamily M h π F δ).up (insertFamily M h π F δ).comp
      (insertFamily M h π F δ).rank (x ++ y).get).HasIsolatedChord) :
    ∃ K : ℝ, ∀ u ∈ Λ, (∀ s, F.H s u = H₀ s) → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ a b, H₀ (slot a) + 1 ≤ H₀ (slot b) → ∀ s,
        ‖F.x a u - F.x (partner a) u‖ / 2 ≤ η * ‖legPos (fun j => F.x j u) a s - F.x b u‖) →
      ‖cupCoeff M h π F δ u y‖ ≤ K * η := by
  classical
  by_cases hex : ∃ u₀ ∈ Λ, ∀ s, F.H s u₀ = H₀ s
  swap
  · exact ⟨0, fun u hu hFH => absurd ⟨u, hu, hFH⟩ hex⟩
  obtain ⟨u₀, hu₀, hFH₀⟩ := hex
  have hML : ((insertFamily M h π F δ).pic u₀).IsMorseLike :=
    (isMorseLikeOn_insertFamily hM hh hF hB).pic hu₀
  have h2 : ∀ s, 2 ≤ H₀ s := fun s => hFH₀ s ▸ hF.two_le u₀ hu₀ s
  obtain ⟨C, hC, hC1, hC2⟩ := exists_abs_deriv_capProfile_le
  obtain ⟨T, hT⟩ := (Set.finite_range H₀).bddAbove
  set lev : Fin (M.c + m) × Fin (M.c + m) → ℝ := fun q =>
    max (-H₀ (slot (outerPlace M π q.1))) (-H₀ (slot (outerPlace M π q.2))) with hlev
  have hlev1 : ∀ q, -H₀ (slot (outerPlace M π q.1)) ≤ lev q := fun q => le_max_left _ _
  have hlev2 : ∀ q, -H₀ (slot (outerPlace M π q.2)) ≤ lev q := fun q => le_max_right _ _
  have hlev3 : ∀ q, lev q ≤ -2 := fun q =>
    max_le (by linarith [h2 (slot (outerPlace M π q.1))])
      (by linarith [h2 (slot (outerPlace M π q.2))])
  set J : Fin (M.c + m) × Fin (M.c + m) → Set ℝ := fun q =>
    if IsLower M q.1 ∧ IsLower M q.2 then Ioo (lev q) (lev q + 1) else ∅ with hJ
  have hJmem : ∀ q t, t ∈ J q →
      (IsLower M q.1 ∧ IsLower M q.2) ∧ t ∈ Ioo (lev q) (lev q + 1) := by
    intro q t ht
    by_cases hq : IsLower M q.1 ∧ IsLower M q.2
    · rw [hJ] at ht
      simp only [if_pos hq] at ht
      exact ⟨hq, ht⟩
    · rw [hJ] at ht
      simp only [if_neg hq, mem_empty_iff_false] at ht
  obtain ⟨K, hK⟩ := exists_norm_clipAbove_wordIntegral_le_of_cups
    (M := (insertFamily M h π F δ).pic u₀) hML.mem_order hML.nodup_order hML.up_succ hML.lo_succ
    (a := -1) (A := -T) hC lev J
    (fun q => by simp only [hJ]; split_ifs <;> [exact measurableSet_Ioo; exact MeasurableSet.empty])
    (fun q t ht => by
      obtain ⟨-, ht⟩ := hJmem q t ht
      exact ⟨(neg_le_neg (hT (mem_range_self _))).trans_lt ((hlev1 q).trans_lt ht.1),
        by linarith [ht.2, hlev3 q]⟩)
    (fun q t ht => by
      obtain ⟨⟨ha, hb⟩, ht⟩ := hJmem q t ht
      have h1 := (lo_lt_one_and_neg_one_lt_hi hM hF hu₀ (h := h) (π := π) (δ := δ) q.1).2
      have h1' := (lo_lt_one_and_neg_one_lt_hi hM hF hu₀ (h := h) (π := π) (δ := δ) q.2).2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show (insertFamily M h π F δ).lo q.1 u₀ < t
        rw [lo_of_isLower u₀ ha, hFH₀]
        exact (hlev1 q).trans_lt ht.1
      · show t < (insertFamily M h π F δ).hi q.1 u₀
        linarith [ht.2, hlev3 q]
      · show (insertFamily M h π F δ).lo q.2 u₀ < t
        rw [lo_of_isLower u₀ hb, hFH₀]
        exact (hlev2 q).trans_lt ht.1
      · show t < (insertFamily M h π F δ).hi q.2 u₀
        linarith [ht.2, hlev3 q])
    x y hl hx hy
  refine ⟨K, fun u hu hFH η hη0 hη1 hw => ?_⟩
  have hD := hF.plat u hu
  have hHd : ∀ s, (F.datum u).H s = H₀ s := hFH
  have hval : cupCoeff M h π F δ u y = belowCoeff
      ⟨((insertFamily M h π F δ).pic u₀).c, ((insertFamily M h π F δ).pic u₀).up,
        ((insertFamily M h π F δ).pic u₀).lo, ((insertFamily M h π F δ).pic u₀).hi,
        fun e => (insertFamily M h π F δ).pos e u⟩ (-1) y :=
    belowCoeff_congr_ends
      (funext fun e => (lo_hi_insert_congr (fun s => (hFH s).trans (hFH₀ s).symm) e).1)
      (funext fun e => (lo_hi_insert_congr (fun s => (hFH s).trans (hFH₀ s).symm) e).2) (-1) y
  have hform : ∀ q t, t ≤ -1 →
      Picture.form ⟨((insertFamily M h π F δ).pic u₀).c, ((insertFamily M h π F δ).pic u₀).up,
        ((insertFamily M h π F δ).pic u₀).lo, ((insertFamily M h π F δ).pic u₀).hi,
        fun e => (insertFamily M h π F δ).pos e u⟩ q t =
      ((F.datum u).picture id id).form (outerPlace M π q.1, outerPlace M π q.2) t := by
    intro q t ht
    exact form_insert_outer (fun hI => by linarith [hI.1]) q.1 q.2
  have hkey := hK (fun e => (insertFamily M h π F δ).pos e u) η hη0 hη1 ?_ ?_ ?_
  · rw [hval]
    exact hkey
  · -- the forms vanish where both cups are vertical
    intro q t ht ha1 ha2 hJq
    have hu1 := isLower_of_alive hM hF hu₀ (by linarith : t ≤ (-1 / 6 : ℝ)) ha1
    have hu2 := isLower_of_alive hM hF hu₀ (by linarith : t ≤ (-1 / 6 : ℝ)) ha2
    have hb1 : (insertFamily M h π F δ).lo q.1 u₀ < t := ha1.1
    have hb2 : (insertFamily M h π F δ).lo q.2 u₀ < t := ha2.1
    rw [lo_of_isLower u₀ hu1, hFH₀] at hb1
    rw [lo_of_isLower u₀ hu2, hFH₀] at hb2
    have ht2 : lev q + 1 ≤ t := by
      by_contra hcon
      exact hJq (by rw [hJ]; simp only [if_pos (And.intro hu1 hu2)]
                    exact ⟨max_lt hb1 hb2, not_le.1 hcon⟩)
    rw [hform q t ht.le]
    exact Datum.form_eq_zero_of_le_neg_one hD id id ht.le
      (by rw [hHd]; linarith [hlev1 q]) (by rw [hHd]; linarith [hlev2 q])
  · -- the two edges of a cup
    intro e he q hq t ht
    obtain ⟨⟨hu1, hu2⟩, ht⟩ := hJmem q t ht
    induction e using Fin.addCases with
    | right i =>
      have he' : insertUp M.up (Fin.natAdd M.c i) = false := he
      simp [insertUp] at he'
    | left y =>
      have hy : M.up y = false := by
        have he' : insertUp M.up (Fin.castAdd m y) = false := he
        simpa [insertUp] using he'
      have hny : ¬ M.IsTip y := by
        intro hT'
        have hn := (not_isLower_tip hM hT' hy).1
        rcases hq with rfl | rfl
        · exact hn hu1
        · exact hn hu2
      have hsucc : ((insertFamily M h π F δ).pic u₀).succ (Fin.castAdd m y) =
          Fin.natAdd M.c (M.strand y) :=
        succ_insert_last (h := h) (π := π) (F := F) (δ := δ) hM hny
      rw [hsucc] at hq
      have hq' : lev q = -H₀ (π (M.strand y)) := by
        rcases hq with rfl | rfl <;> simp [hlev, outerPlace]
      rw [hq'] at ht
      have ht1 : t ≤ -1 := by linarith [ht.2, h2 (π (M.strand y))]
      have hpos : 0 < t + H₀ (π (M.strand y)) := by linarith [ht.1]
      have hpair := Datum.form_cup_pair hD id id (even (π (M.strand y))) ht1
        (by rw [hHd, slot_even]; exact ht.1)
      rw [hHd, slot_even, partner_even] at hpair
      have hnorm : ∀ a b, (a, b) = (even (π (M.strand y)), odd (π (M.strand y))) ∨
          (a, b) = (odd (π (M.strand y)), even (π (M.strand y))) →
          ‖((F.datum u).picture id id).form (a, b) t‖ =
            |deriv capProfile (t + H₀ (π (M.strand y)))| /
              capProfile (t + H₀ (π (M.strand y))) := by
        have hn : ‖((F.datum u).picture id id).form
            (even (π (M.strand y)), odd (π (M.strand y))) t‖ =
            |deriv capProfile (t + H₀ (π (M.strand y)))| /
              capProfile (t + H₀ (π (M.strand y))) := by
          rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (capProfile_pos hpos)]
        intro a b hab
        rcases hab with hab | hab <;> obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hab
        · exact hn
        · exact (congrArg norm (Picture.form_swap ((F.datum u).picture id id).toPicture
            (even (π (M.strand y))) (odd (π (M.strand y))) t)).trans hn
      have habs : |t - ((insertFamily M h π F δ).pic u₀).lo (Fin.castAdd m y)| =
          t + H₀ (π (M.strand y)) := by
        show |t - (insertFamily M h π F δ).lo (Fin.castAdd m y) u₀| = _
        simp only [insertFamily, Fin.addCases_left, if_neg hny, hFH₀]
        rw [sub_neg_eq_add, abs_of_pos hpos]
      rw [hform q t ht1, habs, hnorm _ _ (by
        rcases hq with rfl | rfl <;> simp [outerPlace])]
      exact hC2 _ hpos
  · -- an edge of a cup and an edge whose cup is vertical
    intro q hq t ht
    obtain ⟨⟨hu1, hu2⟩, ht⟩ := hJmem q t ht
    have ht1 : t ≤ -1 := by linarith [ht.2, hlev3 q]
    rw [hform q t ht1]
    have hlong : ∀ a b : Fin (2 * m), H₀ (slot a) + 1 ≤ H₀ (slot b) →
        t ∈ Ioo (-H₀ (slot a)) (-H₀ (slot a) + 1) →
        ‖((F.datum u).picture id id).form (a, b) t‖ ≤
          η * (C * |t - -H₀ (slot a)| ^ (-(1 / 2) : ℝ)) := by
      intro a b hab ht
      have hpos : 0 < t + H₀ (slot a) := by linarith [ht.1]
      refine (Datum.norm_form_cup_le hD id id (e := a) (e' := b) hη0 ht1
        (by rw [hHd]; exact ht.1) (by rw [hHd]; linarith [ht.1]) ?_).trans ?_
      · rw [hHd]
        exact hw a b hab _
      · rw [hHd]
        refine mul_le_mul_of_nonneg_left ?_ hη0
        rw [sub_neg_eq_add, abs_of_pos hpos]
        exact (le_abs_self _).trans (hC1 _ hpos)
    by_cases hab : q.1 = q.2
    · unfold Picture.form
      rw [hab, sub_self, zero_div, norm_zero]
      exact mul_nonneg hη0 (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))
    by_cases hs : slot (outerPlace M π q.1) = slot (outerPlace M π q.2)
    · exact absurd (exists_cup_of_slot_outerPlace hM hab hu1 hu2 hs) hq
    rcases hH _ _ hs with h1 | h1
    · have hq' : lev q = -H₀ (slot (outerPlace M π q.1)) := max_eq_left (by linarith)
      rw [hq'] at ht ⊢
      exact hlong _ _ h1 ht
    · have hq' : lev q = -H₀ (slot (outerPlace M π q.2)) := max_eq_right (by linarith)
      rw [hq'] at ht ⊢
      exact le_trans (le_of_eq (congrArg norm (Picture.form_swap
        ((F.datum u).picture id id).toPicture (outerPlace M π q.2) (outerPlace M π q.1) t)))
        (hlong _ _ h1 ht)

include hM hh hF hB in
/-- **The caps and cups drop out.**  If the tips of the data are staggered and do not move and
half the width of each cap is `O(ε ^ α)` times its distance to the later caps, then the term of
the closed picture differs by a negligible family from that of its three middle slabs. -/
theorem wMem_negligible_term_sub_middle (hΛ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Λ) (H₀ : Fin m → ℝ)
    (hFH : ∀ u ∈ Λ, ∀ s, F.H s u = H₀ s)
    (hH : ∀ s s', s ≠ s' → H₀ s + 1 ≤ H₀ s' ∨ H₀ s' + 1 ≤ H₀ s) {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α)
    (hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, H₀ (slot a) + 1 ≤ H₀ (slot b) → ∀ s,
      ‖F.x a ε - F.x (partner a) ε‖ / 2 ≤
        C * ε ^ α * ‖legPos (fun j => F.x j ε) a s - F.x b ε‖)
    (hmid : IsTempered (StrandChord.ChordAlgebra.degreePart ℂ (Fin (M.c + m))) fun ε =>
      wordSeries (chordLetter (M.c + m)) (convCoeff (slabCoeff M h π F δ ε 1 (1 / 6))
        (convCoeff (windowCoeff M h π F δ ε) (slabCoeff M h π F δ ε (-1 / 6) (-1))))) (d : ℕ) :
    WMem negligible fun ε => ((insertFamily M h π F δ).pic ε).term d -
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d •
        LinkInvariance.kappa ℂ ((insertFamily M h π F δ).pic ε)
          (GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin (M.c + m))) d
            (wordSeries (chordLetter (M.c + m)) (convCoeff (slabCoeff M h π F δ ε 1 (1 / 6))
              (convCoeff (windowCoeff M h π F δ ε)
                (slabCoeff M h π F δ ε (-1 / 6) (-1)))))) := by
  set G := insertFamily M h π F δ with hG
  set K : StrandChord.ChordAlgebra ℂ (Fin (M.c + m)) →ₗ[ℂ] ReducedSpace ℂ m :=
    LinkInvariance.kappa ℂ (G.pic 0) with hK
  have ho : ∀ e i, e ∈ G.order i ↔ G.comp e = i := fun e i => mem_insertOrder
  have hnd : ∀ i, (G.order i).Nodup := nodup_insertOrder _
  have hkill : ∀ l : List (Fin (M.c + m) × Fin (M.c + m)),
      ((∀ q ∈ l, q.1 < q.2) → (wordDiagram G.up G.comp G.rank l.get).HasIsolatedChord) →
        K (wordProd (chordLetter (M.c + m)) l) = 0 := by
    intro l hl
    rw [wordProd_chordLetter_list]
    by_cases hv : ∀ q ∈ l, q.1 < q.2
    · rw [if_pos hv]
      exact (kappa_chordProd (R := ℂ) (G.pic 0) ho hnd l fun q hq => (hv q hq).ne).trans
        ((congrArg _ (ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (hl hv))).trans
          (smul_zero _))
    · rw [if_neg hv, map_zero]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Λ ∧ 0 ≤ C * ε ^ α ∧ C * ε ^ α ≤ 1 := by
    filter_upwards [hΛ, eventually_mul_rpow_le_one C hα, self_mem_nhdsWithin] with ε hε h1 hpos
    exact ⟨hε, mul_nonneg hC (Real.rpow_nonneg (le_of_lt hpos) _), h1⟩
  have hT : ∀ v, v ≠ [] → (∀ x, K (wordProd (chordLetter (M.c + m)) (v ++ x)) = 0) ∨
      (fun ε => capCoeff M h π F δ ε v) ∈ negligible := by
    intro v hv
    by_cases hall : ∀ x, (∀ q ∈ v ++ x, q.1 < q.2) →
        (wordDiagram G.up G.comp G.rank (v ++ x).get).HasIsolatedChord
    · exact Or.inl fun x => hkill _ (hall x)
    · push Not at hall
      obtain ⟨x, hlt, hx⟩ := hall
      obtain ⟨K', hK'⟩ := exists_norm_capCoeff_le hM hh hF hB H₀ hH v x hv
        (fun q hq => (hlt q hq).ne) hx
      refine Or.inr (mem_negligible_of_le hα (C := K' * C) ?_)
      filter_upwards [hsmall, hw] with ε hε hwε
      have h1 := hK' ε hε.1 (hFH ε hε.1) _ hε.2.1 hε.2.2 hwε
      rwa [← mul_assoc] at h1
  have hBt : ∀ y, y ≠ [] → (∀ x, K (wordProd (chordLetter (M.c + m)) (x ++ y)) = 0) ∨
      (fun ε => cupCoeff M h π F δ ε y) ∈ negligible := by
    intro y hy
    by_cases hall : ∀ x, (∀ q ∈ x ++ y, q.1 < q.2) →
        (wordDiagram G.up G.comp G.rank (x ++ y).get).HasIsolatedChord
    · exact Or.inl fun x => hkill _ (hall x)
    · push Not at hall
      obtain ⟨x, hlt, hx⟩ := hall
      obtain ⟨K', hK'⟩ := exists_norm_cupCoeff_le hM hh hF hB H₀ hH x y hy
        (fun q hq => (hlt q hq).ne) hx
      refine Or.inr (mem_negligible_of_le hα (C := K' * C) ?_)
      filter_upwards [hsmall, hw] with ε hε hwε
      have h1 := hK' ε hε.1 (hFH ε hε.1) _ hε.2.1 hε.2.2 hwε
      rwa [← mul_assoc] at h1
  have key := (wMem_negligible_map_component_mul_mul (chordLetter (M.c + m)) K
    (T := capCoeff M h π F δ) (B := cupCoeff M h π F δ)
    (fun ε => Picture.listIntegral_nil _) (fun ε => Picture.listIntegral_nil _) hT hBt hmid
      d).const_smul (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d)
  intro ℓ
  refine mem_negligible_congr (key ℓ) ?_
  filter_upwards [hΛ] with ε hε
  show ℓ ((G.pic ε).term d - _) = ℓ (_ • (_ - _))
  rw [term_insertFamily hM hh hF hB hε d, smul_sub, wordSeries_mul_wordSeries,
    wordSeries_mul_wordSeries]
  rfl

end Closing

end Kontsevich

end
