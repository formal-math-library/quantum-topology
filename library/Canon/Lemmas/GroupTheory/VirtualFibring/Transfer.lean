/-
Comparison of leading parts and seminorms along a tower of normal subgroups.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Rich
import Canon.Lemmas.GroupTheory.VirtualFibring.Seminorm

/-!
# Leading parts and seminorms in a tower

Let `K ≤ N ≤ H` with transversals.  An element of the division closure of `H` has coefficients in
that of `N`, and approximability of the element and of the coefficients at characters of `K`
pass to each other.

## Main results

* `VirtualFibring.isLead_sum`: the leading part of a sum over distinct cosets.
* `VirtualFibring.IsLead.eq_of_lt`: a close element has the same leading part.
* `VirtualFibring.Transversal.isApproximable_of_le`: from the coefficients to the element.
* `VirtualFibring.Transversal.isApproximable_entry`: from the element to its coefficients.
-/

open Set

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D] {ι : Γ →* D}

section Lead

variable {H : Subgroup Γ} {ψ : RealChars H}

/-- An element of one degree is its own leading part. -/
theorem isLead_of_mem_gradedPart {z : D} {r : ℝ} (hz : z ∈ gradedPart ι ψ {r}) (hz0 : z ≠ 0) :
    IsLead ι ψ z r z := by
  have h1 : IsLow ι ψ (1 : D) 0 1 :=
    ⟨AddSubgroup.subset_closure ⟨1, ⟨H.one_mem, ψ.map_one⟩, 1, one_mem _, by simp⟩, one_ne_zero,
      by simp⟩
  exact ⟨z, 1, z, 1, r, 0, ⟨hz, hz0, by simp⟩, h1, by simp, by simp, by simp⟩

theorem IsLead.mem_divClosure {x y : D} {r : ℝ} (h : IsLead ι ψ x r y) :
    y ∈ divClosure ι H :=
  cosetSpan_le_divClosure (charKer_le ψ) (gradedPart_le_cosetSpan _ h.lead_mem)

/-- An element closer to `x` than the valuation of `x` has the same leading part. -/
theorem IsLead.eq_of_lt (hι : CosetIndependent ι) {x y a y' : D} {r r' : ℝ}
    (hx : x ∈ divClosure ι H) (ha : a ∈ divClosure ι H) (h : IsLead ι ψ x r y)
    (hlt : (r : WithTop ℝ) < val ι ψ (x - a)) (h' : IsLead ι ψ a r' y') : r' = r ∧ y' = y := by
  have hxa := sub_mem hx ha
  have h1 := min_val_le_val_add (ψ := ψ) hι hx (neg_mem hxa)
  rw [← sub_eq_add_neg, sub_sub_cancel, val_neg hι, h.val_eq hι, h'.val_eq hι,
    min_eq_left hlt.le, WithTop.coe_le_coe] at h1
  have h2 := min_val_le_val_add (ψ := ψ) hι hxa ha
  rw [sub_add_cancel, h.val_eq hι, h'.val_eq hι] at h2
  obtain rfl : r' = r := by
    refine le_antisymm ?_ h1
    rcases min_le_iff.1 h2 with h3 | h3
    · exact absurd h3 (not_le.2 hlt)
    · exact WithTop.coe_le_coe.1 h3
  refine ⟨rfl, by_contra fun hne => ?_⟩
  have hmem := sub_mem h.lead_mem h'.lead_mem
  have h3 := (isLead_of_mem_gradedPart hmem (sub_ne_zero.2 (Ne.symm hne))).val_eq hι
  have hu := sub_mem hx h.mem_divClosure
  have hv := sub_mem ha h'.mem_divClosure
  have h4 := min_val_le_val_add (ψ := ψ) hι (add_mem hxa hv) (neg_mem hu)
  rw [show x - a + (a - y') + -(x - y) = y - y' by abel, h3, val_neg hι] at h4
  refine not_lt.2 h4 (lt_min ?_ (h.val_sub_lead hι))
  exact (lt_min hlt (h'.val_sub_lead hι)).trans_le (min_val_le_val_add hι hxa hv)

/-- The leading part of a sum over distinct cosets of a subgroup of the kernel consists of the
terms where the character is least. -/
theorem isLead_sum (hι : CosetIndependent ι) {N : Subgroup Γ} (hN : N ≤ charKer ψ)
    {u : Finset Γ} {c : Γ → D} (hu : ∀ k ∈ u, k ∈ H ∧ c k ≠ 0 ∧ c k ∈ divClosure ι N)
    (hd : ∀ k ∈ u, ∀ k' ∈ u, k⁻¹ * k' ∈ N → k = k') {v : Finset Γ} (hv : v ⊆ u)
    {k : Γ} (hk : k ∈ v) (heq : ∀ i ∈ v, charEval ψ i = charEval ψ k)
    (hlt : ∀ i ∈ u, i ∉ v → charEval ψ k < charEval ψ i) :
    IsLead ι ψ (∑ i ∈ u, ι i * c i) (charEval ψ k) (∑ i ∈ v, ι i * c i) := by
  classical
  have hterm : ∀ i ∈ u, ∀ J : Set ℝ, charEval ψ i ∈ J → ι i * c i ∈ gradedPart ι ψ J :=
    fun i hi J hiJ => AddSubgroup.subset_closure ⟨i, ⟨(hu i hi).1,
      by rwa [charEval_of_mem ψ (hu i hi).1] at hiJ⟩, c i, divClosure_mono hN (hu i hi).2.2, rfl⟩
  have hlow : IsLow ι ψ (∑ i ∈ u, ι i * c i) (charEval ψ k) (∑ i ∈ v, ι i * c i) := by
    refine ⟨AddSubgroup.sum_mem _ fun i hi => hterm i (hv hi) _ (heq i hi),
      fun h0 => (hu k (hv hk)).2.1 (hι N v c (fun i hi => (hu i (hv hi)).2.2)
        (fun i hi i' hi' => hd i (hv hi) i' (hv hi')) h0 k hk), ?_⟩
    rw [← Finset.sum_sdiff hv, add_sub_cancel_right]
    exact AddSubgroup.sum_mem _ fun i hi => hterm i (Finset.mem_sdiff.1 hi).1 _
      (hlt i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2)
  have h1 : IsLow ι ψ (1 : D) 0 1 :=
    ⟨AddSubgroup.subset_closure ⟨1, ⟨H.one_mem, ψ.map_one⟩, 1, one_mem _, by simp⟩, one_ne_zero,
      by simp⟩
  exact ⟨_, 1, _, 1, _, 0, hlow, h1, by simp, by simp, by simp⟩

/-- If `a` is closer to `x` than its own valuation then `a⁻¹ * x - 1` has positive valuation. -/
theorem val_inv_mul_sub_one_pos (hι : CosetIndependent ι) {x a : D} {r : ℝ}
    (hx : x ∈ divClosure ι H) (ha : a ∈ divClosure ι H) (hva : val ι ψ a = r)
    (hlt : (r : WithTop ℝ) < val ι ψ (x - a)) : (0 : WithTop ℝ) < val ι ψ (a⁻¹ * x - 1) := by
  have ha0 : a ≠ 0 := fun h => by simp [h, val_zero hι] at hva
  have hinv : ((-r : ℝ) : WithTop ℝ) = val ι ψ a⁻¹ := by
    obtain ⟨r', y', h'⟩ := exists_isLead (ψ := ψ) hι (inv_mem ha) (inv_ne_zero ha0)
    have := val_mul (ψ := ψ) hι ha (inv_mem ha)
    rw [mul_inv_cancel₀ ha0, val_one hι, hva, h'.val_eq hι, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_eq_coe] at this
    rw [h'.val_eq hι, WithTop.coe_eq_coe]
    linarith
  rw [← inv_mul_cancel₀ ha0, ← mul_sub, val_mul hι (inv_mem ha) (sub_mem hx ha), ← hinv]
  by_cases ht : val ι ψ (x - a) = ⊤
  · simp [ht]
  · rw [← WithTop.coe_untop _ ht] at hlt ⊢
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    rw [WithTop.coe_lt_coe] at hlt
    linarith

end Lead

/-- Conjugation carries approximable elements along. -/
theorem IsValApproximable.conj (hι : CosetIndependent ι) {H H' : Subgroup Γ} {ψ : RealChars H}
    {ψ' : RealChars H'} {g : Γ} (hg : ∀ h ∈ H', g * h * g⁻¹ ∈ H)
    (hψ : ∀ h : H', ψ'.1 h = ψ.1 ⟨g * h * g⁻¹, hg h h.2⟩) {z : D}
    (hz : IsValApproximable ι ψ' z) (hzm : z ∈ divClosure ι H') :
    IsValApproximable ι ψ (ι g * z * ι g⁻¹) := fun r => by
  obtain ⟨b, hb, hzb⟩ := hz r
  refine ⟨ι g * b * ι g⁻¹, ?_, ?_⟩
  · clear hzb
    induction hb using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨k, hk, q, hq, rfl⟩ := hb
      have hq' : ι g * q * ι g⁻¹ ∈ divClosure ι (⊥ : Subgroup Γ) :=
        conj_mem_divClosure (fun n hn => by simp [Subgroup.mem_bot.1 hn]) hq
      have e : ι g * (ι k * q) * ι g⁻¹ = ι (g * k * g⁻¹) * (ι g * q * ι g⁻¹) := by
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc (ι g⁻¹) (ι g), ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [e]
      exact mem_cosetSpan_of (hg k hk) hq'
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add, add_mul]; exact add_mem hu hv
    | neg u _ hu => rw [mul_neg, neg_mul]; exact neg_mem hu
  · rw [← sub_mul, ← mul_sub,
      val_conj hι hg hψ (sub_mem hzm (cosetSpan_le_divClosure bot_le hb))]
    exact hzb

namespace Transversal

variable {K N H : Subgroup Γ}

/-- Reading entries off an expansion over arbitrary elements. -/
theorem entry_eq_sum (hι : CosetIndependent ι) (R : Transversal K H) {α : Type*} [DecidableEq Γ]
    (s : Finset α) (g : α → Γ) (b : α → D) (τ : α → Γ) (hb : ∀ i ∈ s, b i ∈ divClosure ι K)
    (hτ : ∀ i ∈ s, τ i ∈ R.reps ∧ g i * (τ i)⁻¹ ∈ K) {x : D} (hx : x ∈ divClosure ι H) {t u : Γ}
    (ht : t ∈ R.reps) (hu : u ∈ R.reps) (h : ∑ i ∈ s, b i * ι (g i) = ι t * x) :
    R.entry ι x t u = ∑ i ∈ s.filter (fun i => τ i = u), b i * ι (g i * u⁻¹) := by
  refine R.entry_eq_of_sum hι hx ht
    (a := fun u => ∑ i ∈ s.filter (fun i => τ i = u), b i * ι (g i * u⁻¹))
    (fun u _ => sum_mem fun i hi => ?_) ?_ hu
  · obtain ⟨hi', hiu⟩ := Finset.mem_filter.1 hi
    exact mul_mem (hb i hi') (map_mem_divClosure (hiu ▸ (hτ i hi').2))
  · rw [← h, ← Finset.sum_fiberwise_of_maps_to (fun i hi => (hτ i hi).1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_assoc, ← map_mul, inv_mul_cancel_right]

/-- For the transversal of a subgroup in itself the seminorm is the valuation. -/
theorem cosetVal_self (hι : CosetIndependent ι) (R : Transversal H H) {ψ : RealChars H} {x : D}
    (hx : x ∈ divClosure ι H) : R.cosetVal ι ψ x = val ι ψ x := by
  have hone : ∀ t ∈ R.reps, t = 1 := fun t ht =>
    R.eq_of_mem t ht 1 R.one_mem_reps (by simpa using R.subset t ht)
  have hreps : R.reps = {1} := Finset.eq_singleton_iff_unique_mem.2 ⟨R.one_mem_reps, hone⟩
  have he : R.entry ι x 1 1 = x :=
    R.entry_eq_of_sum hι hx R.one_mem_reps (a := fun _ => x) (fun _ _ => hx)
      (by simp [hreps]) R.one_mem_reps
  refine le_antisymm ((R.cosetVal_le R.one_mem_reps R.one_mem_reps).trans_eq (by rw [he]))
    (R.le_cosetVal_iff.2 fun t ht u hu => ?_)
  rw [hone t ht, hone u hu, he]

/-- The term at a representative has at least the valuation of the sum. -/
theorem val_le_val_entry_mul (hι : CosetIndependent ι) (T : Transversal N H) {ψ : RealChars H}
    {z : D} (hz : z ∈ divClosure ι H) {c : Γ} (hc : c ∈ T.reps) :
    val ι ψ z ≤ val ι ψ (T.entry ι z 1 c * ι c) := by
  have hconj : ∀ t, ι t * (ι t⁻¹ * T.entry ι z 1 t * ι t) = T.entry ι z 1 t * ι t := fun t => by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have := val_sum_le hι (ψ := ψ) (ψ' := RealChars.restrict T.le ψ) T.le (fun g => rfl) T.reps
    (fun t => ι t⁻¹ * T.entry ι z 1 t * ι t) T.subset
    (fun t ht => T.conj_mem' ht (T.entry_mem z 1 t))
    (fun t ht t' ht' h => T.eq_of_mem_left ht ht' h) hc
  simp only [hconj] at this
  rwa [T.sum_entry hz T.one_mem_reps, map_one, one_mul] at this

/-- **From the coefficients to the element.** -/
theorem isApproximable_of_le (hι : CosetIndependent ι) (R : Transversal K H)
    (S : Transversal K N) (hN : N ≤ H) {ψ : RealChars K} {y : D} (hy : y ∈ divClosure ι N)
    (happ : ∀ t (ht : t ∈ H), t ∈ R.reps →
      S.IsApproximable ι (RealChars.conj t (R.normalised t ht) ψ) y) :
    R.IsApproximable ι ψ y := by
  classical
  have hy' := divClosure_mono hN hy
  refine ⟨hy', fun t ht u hu => ?_⟩
  have htH := R.subset t ht
  have hrep : ∀ w ∈ S.reps, ∃ v ∈ R.reps, t * w * v⁻¹ ∈ K := fun w hw =>
    R.exists_rep _ (H.mul_mem htH (hN (S.subset w hw)))
  choose! τ hτ hτK using hrep
  let b : Γ → D := fun w => ι t * S.entry ι y 1 w * ι t⁻¹
  have hb : ∀ w ∈ S.reps, b w ∈ divClosure ι K := fun w _ =>
    conj_mem_divClosure (R.normalised t htH) (S.entry_mem y 1 w)
  rw [R.entry_eq_sum hι S.reps (fun w => t * w) b τ hb (fun w hw => ⟨hτ w hw, hτK w hw⟩) hy' ht hu
    (by
      have e : ∀ w, b w * ι (t * w) = ι t * (S.entry ι y 1 w * ι w) := fun w => by
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (ι t⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
      simp only [e]
      rw [← Finset.mul_sum, S.sum_entry hy S.one_mem_reps, map_one, one_mul])]
  refine isValApproximable_sum hι _ _ (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨hwS, hwu⟩ := Finset.mem_filter.1 hw
    exact mul_mem (hb w hwS) (map_mem_divClosure (hwu ▸ hτK w hwS))
  obtain ⟨hwS, rfl⟩ := Finset.mem_filter.1 hw
  have hbapp : IsValApproximable ι ψ (b w) :=
    ((happ t htH ht).2 1 S.one_mem_reps w hwS).conj hι (R.normalised t htH) (fun _ => rfl)
      (S.entry_mem y 1 w)
  exact hbapp.mul hι (hb w hwS) (map_mem_divClosure (hτK w hwS))
    (isValApproximable_of_mem_cosetSpan hι (map_mem_cosetSpan (hτK w hwS)))

/-- **From the element to its coefficients.** -/
theorem isApproximable_entry (hι : CosetIndependent ι) (R : Transversal K H)
    (S : Transversal K N) (T : Transversal N H) {ψ : RealChars K} {c : Γ} (hc : c ∈ T.reps)
    {x : D} (happ : R.IsApproximable ι ψ x) :
    S.IsApproximable ι ψ (T.entry ι x 1 c) := by
  classical
  have hx := happ.1
  have hw0 : ∀ w ∈ S.reps, ∃ t ∈ R.reps, w * t⁻¹ ∈ K := fun w hw =>
    R.exists_rep w (T.le (S.subset w hw))
  choose! σ hσ hσK using hw0
  refine ⟨T.entry_mem x 1 c, fun w hw v hv => ?_⟩
  set k := w * (σ w)⁻¹
  have hk : k ∈ K := hσK w hw
  have hrep : ∀ p ∈ T.reps ×ˢ S.reps, ∃ u ∈ R.reps, p.2 * p.1 * u⁻¹ ∈ K := fun p hp =>
    R.exists_rep _ (H.mul_mem (T.le (S.subset _ (Finset.mem_product.1 hp).2))
      (T.subset _ (Finset.mem_product.1 hp).1))
  choose! τ hτ hτK using hrep
  let b : Γ × Γ → D := fun p => ι k⁻¹ * S.entry ι (T.entry ι x 1 p.1) w p.2 * ι k
  let g : Γ × Γ → Γ := fun p => k⁻¹ * (p.2 * p.1)
  have hg : ∀ p ∈ T.reps ×ˢ S.reps, τ p ∈ R.reps ∧ g p * (τ p)⁻¹ ∈ K := fun p hp => by
    refine ⟨hτ p hp, ?_⟩
    simp only [g, mul_assoc]
    exact K.mul_mem (K.inv_mem hk) (by simpa only [mul_assoc] using hτK p hp)
  have hb : ∀ p ∈ T.reps ×ˢ S.reps, b p ∈ divClosure ι K := fun p _ =>
    mul_mem (mul_mem (map_mem_divClosure (K.inv_mem hk)) (S.entry_mem _ _ _))
      (map_mem_divClosure hk)
  have hsum : ∑ p ∈ T.reps ×ˢ S.reps, b p * ι (g p) = ι (σ w) * x := by
    have e : ∀ p, b p * ι (g p) =
        ι k⁻¹ * (S.entry ι (T.entry ι x 1 p.1) w p.2 * ι p.2 * ι p.1) := fun p => by
      simp only [b, g, map_mul, mul_assoc]
      rw [← mul_assoc (ι k), ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_product]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun d hd => by rw [S.sum_entry (T.entry_mem x 1 d) hw, mul_assoc],
      ← Finset.mul_sum, T.sum_entry hx T.one_mem_reps, map_one, one_mul, ← mul_assoc, ← map_mul]
    simp [k]
  have hp : (c, v) ∈ T.reps ×ˢ S.reps := Finset.mem_product.2 ⟨hc, hv⟩
  set u := τ (c, v)
  have hu : u ∈ R.reps := hτ _ hp
  have he := R.entry_eq_sum hι _ g b τ hb hg hx (hσ w hw) hu hsum
  have hfilter : (T.reps ×ˢ S.reps).filter (fun p => τ p = u) = {(c, v)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hp', hpu⟩ => ?_, fun e => e ▸ ⟨hp, rfl⟩⟩
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp'
    have hKK : p.2 * p.1 * (v * c)⁻¹ ∈ K := by
      have := K.mul_mem (hτK p hp') (K.inv_mem (hτK (c, v) hp))
      rw [hpu] at this
      simpa [u, mul_assoc] using this
    have hp1c : p.1 = c := by
      refine T.eq_of_mem _ hp1 c hc ?_
      have := N.mul_mem (N.mul_mem (N.inv_mem (S.subset _ hp2)) (S.le hKK)) (S.subset _ hv)
      simpa [mul_assoc] using this
    exact Prod.ext hp1c (S.eq_of_mem _ hp2 v hv (by simpa [hp1c, mul_assoc] using hKK))
  rw [hfilter, Finset.sum_singleton] at he
  have hvc : v * c * u⁻¹ ∈ K := hτK _ hp
  have he' : R.entry ι x (σ w) u =
      ι k⁻¹ * S.entry ι (T.entry ι x 1 c) w v * ι (v * c * u⁻¹) := by
    rw [he]
    simp only [b, g]
    rw [mul_assoc, ← map_mul]
    simp [mul_assoc]
  have he'' : S.entry ι (T.entry ι x 1 c) w v =
      ι k * R.entry ι x (σ w) u * ι (v * c * u⁻¹)⁻¹ := by
    rw [he']
    simp only [mul_assoc]
    rw [← map_mul, mul_inv_cancel, map_one, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, one_mul]
  rw [he'']
  refine IsValApproximable.mul hι
    (IsValApproximable.mul hι (isValApproximable_of_mem_cosetSpan hι (map_mem_cosetSpan hk))
      (map_mem_divClosure hk) (R.entry_mem _ _ _) (happ.2 (σ w) (hσ w hw) u hu))
    (mul_mem (map_mem_divClosure hk) (R.entry_mem _ _ _))
    (map_mem_divClosure (K.inv_mem hvc))
    (isValApproximable_of_mem_cosetSpan hι (map_mem_cosetSpan (K.inv_mem hvc)))

end Transversal

end VirtualFibring
