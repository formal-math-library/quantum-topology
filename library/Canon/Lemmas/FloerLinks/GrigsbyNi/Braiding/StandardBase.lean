/-
Standardising the configuration at angle zero.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.LoopPush
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Reading
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.Knot.NearPath

/-!
# The configuration at angle zero in standard position

A loop of configurations off a meridian circle is changed, with an annular isotopy of the images,
to one whose configuration at angle zero consists of the points of radii `N, N - 1, …, 1` at height
`0`, while the circle becomes a vertical line between two of them.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_standard_base`: the standard position.
-/

open Braid Braid.ClosedBraid Knot Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {N l : ℕ} {π' : Equiv.Perm (Fin N)} {a ε : ℝ} {r z : Fin N → ℝ → ℝ} {f : Fin l → Fin N}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}

/-- A base move that keeps the parameters and gives a chosen configuration at angle zero. -/
theorem exists_base_move' (hc : IsConfLoop π' r z) (r₁ z₁ : Fin N → ℝ) (hr₁ : ∀ k, 0 < r₁ k)
    (hp : ∀ k j, k ≠ j → 0 < (r k 0 - r j 0) * (r₁ k - r₁ j) ∨
      0 < (z k 0 - z j 0) * (z₁ k - z₁ j))
    (ha : 0 < a) (hε : 0 ≤ ε)
    (hbase : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, BaseOff a ε ((1 - u) * r k 0 + u * r₁ k)
      ((1 - u) * z k 0 + u * z₁ k))
    (hf : ∀ k, ∃! c, π'.SameCycle (f c) k) (hK : IsLoopPush a ε π' r z f K) :
    ∃ (r' z' : Fin N → ℝ → ℝ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      IsConfLoop π' r' z' ∧ (∀ k, r' k 0 = r₁ k) ∧ (∀ k, z' k 0 = z₁ k) ∧
      IsLoopPush a ε π' r' z' f K' ∧ K.AnnularIsotopic K' := by
  obtain ⟨r', z', K', h1, h2, h3, -, h4⟩ := exists_base_move hc r₁ z₁ hr₁ hp ha hε ha hε
    (fun u hu k => by
      rw [show (1 - u) * a + u * a = a by ring, show (1 - u) * ε + u * ε = ε by ring]
      exact hbase u hu k) hf hK
  exact ⟨r', z', K', h1, fun k => (h2 k).1, fun k => (h2 k).2, h3, h4⟩

/-- The radii at angle zero can be made distinct. -/
theorem exists_injective_base (hc : IsConfLoop π' r z) (hb : ∀ k, BaseOff a ε (r k 0) (z k 0))
    (ha : 0 < a) (hε : 0 ≤ ε) (hf : ∀ k, ∃! c, π'.SameCycle (f c) k)
    (hK : IsLoopPush a ε π' r z f K) :
    ∃ (r' z' : Fin N → ℝ → ℝ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      IsConfLoop π' r' z' ∧ Function.Injective (fun k => r' k 0) ∧
      (∀ k, BaseOff a ε (r' k 0) (z' k 0)) ∧ IsLoopPush a ε π' r' z' f K' ∧
      K.AnnularIsotopic K' := by
  have hopen : ∀ k, ∃ δ, 0 < δ ∧ δ ≤ r k 0 ∧ ∀ x, |x - r k 0| < δ → BaseOff a ε x (z k 0) := by
    intro k
    have ho : IsOpen {x : ℝ | BaseOff a ε x (z k 0)} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 ho _ (hb k)
    exact ⟨min δ (r k 0), lt_min hδ (hc.pos k 0), min_le_right _ _,
      fun x hx => hsub (hx.trans_le (min_le_left _ _))⟩
  choose δ hδ hδr hδb using hopen
  have hgap : ∀ p : Fin N × Fin N, 0 < if r p.1 0 = r p.2 0 then 1 else |r p.1 0 - r p.2 0| := by
    intro p
    split_ifs with h
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 h)
  obtain ⟨d₁, hd₁, hd₁le⟩ := exists_pos_forall_le_of_finite δ hδ
  obtain ⟨d₂, hd₂, hd₂le⟩ := exists_pos_forall_le_of_finite _ hgap
  obtain ⟨r₁, hinj, hr₁⟩ := exists_injective_close (fun k => r k 0)
    (lt_min hd₁ (half_pos hd₂))
  have hr₁' : ∀ k, |r₁ k - r k 0| < δ k := fun k =>
    (hr₁ k).trans_le ((min_le_left _ _).trans (hd₁le k))
  have hpath : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, |(1 - u) * r k 0 + u * r₁ k - r k 0| < δ k := by
    intro u hu k
    rw [show (1 - u) * r k 0 + u * r₁ k - r k 0 = u * (r₁ k - r k 0) by ring, abs_mul,
      abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (hr₁' k)
  obtain ⟨r', z', K', h1, h2, h3, h4, h5⟩ := exists_base_move' hc r₁ (fun k => z k 0)
    (fun k => by linarith [(abs_lt.1 (hr₁' k)).1, hδr k])
    (fun k j hkj => by
      by_cases h : r k 0 = r j 0
      · rcases hc.ne_or_ne 0 hkj with h' | h'
        · exact absurd h h'
        · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h'))
      · have hd := hd₂le (k, j)
        rw [if_neg h] at hd
        exact Or.inl (mul_pos_of_close hd ((hr₁ k).trans_le (min_le_right _ _))
          ((hr₁ j).trans_le (min_le_right _ _))))
    ha hε (fun u hu k => by
      rw [show (1 - u) * z k 0 + u * z k 0 = z k 0 by ring]
      exact hδb k _ (hpath u hu k)) hf hK
  refine ⟨r', z', K', h1, by simpa only [h2] using hinj, fun k => ?_, h4, h5⟩
  rw [h2, h3]
  exact hδb k _ (hr₁' k)

/-- **The standard position.**  The slot `k` has radius `N - k` and height `0`, and the line has
`n'` of the points beyond it. -/
theorem exists_standard_base (hc : IsConfLoop π' r z) (hb : ∀ k, BaseOff a ε (r k 0) (z k 0))
    (ha : 0 < a) (hε : 0 ≤ ε) (hf : ∀ k, ∃! c, π'.SameCycle (f c) k)
    (hK : IsLoopPush a ε π' r z f K) :
    ∃ (π'' : Equiv.Perm (Fin N)) (g : Fin l → Fin N) (n' : ℕ) (_ : n' ≤ N)
      (r' z' : Fin N → ℝ → ℝ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      IsConfLoop π'' r' z' ∧ (∀ k, ∃! c, π''.SameCycle (g c) k) ∧
      (∀ k : Fin N, r' k 0 = (N : ℝ) - (k : ℕ) ∧ z' k 0 = 0) ∧
      IsLoopPush ((N : ℝ) - n' + 1 / 2) 0 π'' r' z' g K' ∧ K.AnnularIsotopic K' := by
  obtain ⟨r, z, K, hc, hinj, hb, hK, hi₁⟩ :
      ∃ (r' z' : Fin N → ℝ → ℝ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
        IsConfLoop π' r' z' ∧ Function.Injective (fun k => r' k 0) ∧
        (∀ k, BaseOff a ε (r' k 0) (z' k 0)) ∧ IsLoopPush a ε π' r' z' f K' ∧
        K.AnnularIsotopic K' := exists_injective_base hc hb ha hε hf hK
  set In : Fin N → Prop := fun k => ε * ((r k 0 - a) ^ 2 + (z k 0 - 1 / 2) ^ 2) < r k 0 - a
    with hIn
  have hout : ∀ k, ¬ In k → r k 0 - a < ε * ((r k 0 - a) ^ 2 + (z k 0 - 1 / 2) ^ 2) := fun k hk =>
    lt_of_le_of_ne (not_lt.1 hk) (hb k)
  have hrr : ∀ u : ℝ, ∀ k, (1 - u) * r k 0 + u * r k 0 = r k 0 := fun u k => by ring
  have hsame : ∀ k j, k ≠ j → 0 < (r k 0 - r j 0) * (r k 0 - r j 0) := fun k j h =>
    mul_self_pos.2 (sub_ne_zero.2 fun e => h (hinj e))
  -- heights to the middle inside, far away outside
  obtain ⟨H, hH, hHε, hHz⟩ : ∃ H : ℝ, 0 < H ∧ (∀ k, 0 < ε → r k 0 < ε * H ^ 2) ∧
      ∀ k, |z k 0 - 1 / 2| ≤ H := by
    obtain ⟨M, hM⟩ := Finite.exists_le fun k => max (r k 0 / ε) |z k 0 - 1 / 2|
    refine ⟨max M 0 + 1, by positivity, fun k hεk => ?_, fun k => ?_⟩
    · have h1 := ((le_max_left _ _).trans (hM k)).trans (le_max_left M 0)
      rw [div_le_iff₀ hεk] at h1
      nlinarith [mul_nonneg hεk.le (le_max_right M 0),
        mul_nonneg hεk.le (sq_nonneg (max M 0))]
    · linarith [((le_max_right _ _).trans (hM k)).trans (le_max_left M 0)]
  classical
  set z₁ : Fin N → ℝ := fun k =>
    if In k then 1 / 2 else if 1 / 2 ≤ z k 0 then 1 / 2 + H else 1 / 2 - H with hz₁
  obtain ⟨r₂, z₂, K₂, hc₂, hr₂, hz₂, hK₂, hi₂⟩ := exists_base_move' hc (fun k => r k 0) z₁
    (fun k => hc.pos k 0) (fun k j h => Or.inl (hsame k j h)) ha hε (fun u hu k heq => by
      rw [hrr u k] at heq
      by_cases h : In k
      · simp only [hz₁, if_pos h] at heq
        have : ((1 - u) * z k 0 + u * (1 / 2) - 1 / 2) ^ 2 ≤ (z k 0 - 1 / 2) ^ 2 := by
          rw [show (1 - u) * z k 0 + u * (1 / 2) - 1 / 2 = (1 - u) * (z k 0 - 1 / 2) by ring,
            mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hu.1, hu.2])
        linarith [show ε * _ < r k 0 - a from h, mul_le_mul_of_nonneg_left this hε]
      · simp only [hz₁, if_neg h] at heq
        have h' := hout k h
        have hz := abs_le.1 (hHz k)
        suffices hS : (z k 0 - 1 / 2) ^ 2 ≤ ((1 - u) * z k 0 + u *
            (if 1 / 2 ≤ z k 0 then 1 / 2 + H else 1 / 2 - H) - 1 / 2) ^ 2 by
          linarith [mul_le_mul_of_nonneg_left hS hε]
        split_ifs with hs
        · refine pow_le_pow_left₀ (by linarith) ?_ 2
          nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hz.2)]
        · rw [← neg_sq, ← neg_sq ((1 - u) * z k 0 + _ - _)]
          refine pow_le_pow_left₀ (by linarith) ?_ 2
          nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hz.1)]) hf hK
  -- outside radii below `a`
  set r₃ : Fin N → ℝ := fun k => if In k then r k 0 else a * r k 0 / (1 + r k 0) with hr₃
  have hlt : ∀ k, a * r k 0 / (1 + r k 0) < a := fun k => by
    rw [div_lt_iff₀ (by linarith [hc.pos k 0])]
    nlinarith
  obtain ⟨r₄, z₄, K₄, hc₄, hr₄, hz₄, hK₄, hi₄⟩ := exists_base_move' hc₂ r₃ z₁
    (fun k => by
      have := hc.pos k 0
      simp only [hr₃]
      split_ifs
      · exact this
      · positivity)
    (fun k j h => by
      simp only [hr₂, hz₂]
      by_cases h1 : z₁ k = z₁ j
      · left
        by_cases hk : In k
        · by_cases hj : In j
          · simpa [hr₃, hk, hj] using hsame k j h
          · simp only [hz₁, if_pos hk, if_neg hj] at h1
            split_ifs at h1 <;> linarith
        · by_cases hj : In j
          · simp only [hz₁, if_neg hk, if_pos hj] at h1
            split_ifs at h1 <;> linarith
          · simp only [hr₃, if_neg hk, if_neg hj]
            have hk0 := hc.pos k 0
            have hj0 := hc.pos j 0
            rw [show a * r k 0 / (1 + r k 0) - a * r j 0 / (1 + r j 0) =
              (r k 0 - r j 0) * (a / ((1 + r k 0) * (1 + r j 0))) by field_simp; ring, ← mul_assoc]
            exact mul_pos (hsame k j h) (by positivity)
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h1)))
    ha hε (fun u hu k heq => by
      rw [hr₂, hz₂, show (1 - u) * z₁ k + u * z₁ k = z₁ k by ring] at heq
      by_cases h : In k
      · simp only [hr₃, hz₁, if_pos h, hrr] at heq
        nlinarith [show ε * _ < r k 0 - a from h, mul_nonneg hε (sq_nonneg (z k 0 - 1 / 2))]
      · have hsq : (z₁ k - 1 / 2) ^ 2 = H ^ 2 := by
          simp only [hz₁, if_neg h]
          split_ifs <;> ring
        simp only [hr₃, if_neg h, hsq] at heq
        set x := (1 - u) * r k 0 + u * (a * r k 0 / (1 + r k 0)) with hx
        have hxa : x - a ≤ (1 - u) * (r k 0 - a) := by
          nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (hlt k).le)]
        rcases hε.eq_or_lt with h0 | h0
        · have h' := hout k h
          rw [← h0, zero_mul] at h' heq
          have h0x : x - a = 0 := heq
          rcases hu.1.eq_or_lt with rfl | hu0
          · simp [hx] at h0x
            linarith
          · nlinarith [mul_pos hu0 (sub_pos.2 (hlt k)), mul_nonneg (sub_nonneg.2 hu.2)
              (neg_nonneg.2 h'.le)]
        · have := hHε k h0
          have hxr : (1 - u) * (r k 0 - a) < ε * H ^ 2 := by
            rcases le_total (r k 0) a with hle | hle
            · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hle), hc.pos k 0]
            · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hle)]
          nlinarith [mul_nonneg h0.le (sq_nonneg (x - a))]) hf hK₂
  -- all heights to the middle
  have hr₃in : ∀ k, In k → a < r₃ k := fun k h => by
    simp only [hr₃, if_pos h]
    nlinarith [show ε * _ < r k 0 - a from h, mul_nonneg hε (sq_nonneg (r k 0 - a)),
      mul_nonneg hε (sq_nonneg (z k 0 - 1 / 2))]
  have hr₃out : ∀ k, ¬ In k → r₃ k < a := fun k h => by simpa [hr₃, h] using hlt k
  have hinj₃ : Function.Injective r₃ := fun k j e => by
    by_cases hk : In k <;> by_cases hj : In j
    · exact hinj (by simpa [hr₃, hk, hj] using e)
    · linarith [hr₃in k hk, hr₃out j hj]
    · linarith [hr₃out k hk, hr₃in j hj]
    · simp only [hr₃, if_neg hk, if_neg hj] at e
      have hk0 := hc.pos k 0
      have hj0 := hc.pos j 0
      rw [div_eq_div_iff (by positivity) (by positivity)] at e
      exact hinj (show r k 0 = r j 0 by
        have : a * (r k 0 - r j 0) = 0 := by linear_combination e
        linarith [(mul_eq_zero.1 this).resolve_left ha.ne'])
  have hsame₃ : ∀ k j, k ≠ j → 0 < (r₃ k - r₃ j) * (r₃ k - r₃ j) := fun k j h =>
    mul_self_pos.2 (sub_ne_zero.2 fun e => h (hinj₃ e))
  have hside : ∀ k, In k → ε * (r₃ k - a) ^ 2 < r₃ k - a := fun k h => by
    simp only [hr₃, if_pos h]
    nlinarith [show ε * _ < r k 0 - a from h, mul_nonneg hε (sq_nonneg (z k 0 - 1 / 2))]
  obtain ⟨r₅, z₅, K₅, hc₅, hr₅, hz₅, hK₅, hi₅⟩ := exists_base_move' hc₄ r₃ (fun _ => 1 / 2)
    (fun k => hr₄ k ▸ hc₄.pos k 0)
    (fun k j h => Or.inl (by simpa [hr₄] using hsame₃ k j h)) ha hε (fun u hu k heq => by
      rw [hr₄, show (1 - u) * r₃ k + u * r₃ k = r₃ k by ring, hz₄] at heq
      by_cases h : In k
      · simp only [hz₁, if_pos h] at heq
        have := hside k h
        ring_nf at heq this
        linarith
      · nlinarith [hr₃out k h, mul_nonneg hε (sq_nonneg (r₃ k - a)),
          mul_nonneg hε (sq_nonneg ((1 - u) * z₁ k + u * (1 / 2) - 1 / 2))]) hf hK₄
  -- the circle becomes a line
  obtain ⟨r₆, z₆, K₆, hc₆, hb₆, hK₆, -, hi₆⟩ := exists_base_move hc₅ r₃ (fun _ => 1 / 2)
    (fun k => hr₅ k ▸ hc₅.pos k 0)
    (fun k j h => Or.inl (by simpa [hr₅] using hsame₃ k j h)) ha hε ha le_rfl
    (fun u hu k heq => by
      rw [hr₅, hz₅, show (1 - u) * a + u * a = a by ring,
        show (1 - u) * r₃ k + u * r₃ k = r₃ k by ring] at heq
      by_cases h : In k
      · have := hside k h
        nlinarith [mul_nonneg (mul_nonneg hu.1 hε) (sq_nonneg (r₃ k - a))]
      · nlinarith [hr₃out k h, mul_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hε)
          (sq_nonneg (r₃ k - a))]) hf hK₅
  -- the radii to whole numbers
  obtain ⟨e, he⟩ := exists_slots_of_injective (Equiv.refl (Fin N)) hinj₃
  set T : Finset (Fin N) := Finset.univ.filter fun k => In k with hT
  have hTN : T.card ≤ N := (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
  have horder : ∀ k j, r₃ j ≤ r₃ k → e k ≤ e j := fun k j h => by
    by_contra hlt'
    linarith [he j k (not_le.1 hlt')]
  have hInslot : ∀ k, In k → (e k : ℕ) < T.card := fun k h => by
    have hsub : (Finset.Iic (e k)).map e.symm.toEmbedding ⊆ T := fun j hj => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_Iic] at hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by_contra fun hout' => ?_⟩
      rcases hj.eq_or_lt with hj | hj
      · exact hout' (e.injective hj ▸ h)
      · linarith [he j k hj, hr₃in k h, hr₃out j hout']
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Fin.card_Iic] at this
    omega
  have hOutslot : ∀ k, ¬ In k → T.card ≤ (e k : ℕ) := fun k h => by
    have hsub : T ⊆ (Finset.Iio (e k)).map e.symm.toEmbedding := fun j hj => by
      have hjIn := (Finset.mem_filter.1 hj).2
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_Iio]
      by_contra hlt'
      rcases (not_lt.1 hlt').eq_or_lt with h' | h'
      · exact h (e.injective h' ▸ hjIn)
      · linarith [he k j h', hr₃in j hjIn, hr₃out k h]
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Fin.card_Iio] at this
    omega
  set r₇ : Fin N → ℝ := fun k => (N : ℝ) - (e k : ℕ) with hr₇
  have hpos₇ : ∀ k, 0 < r₇ k := fun k => sub_pos.2 (by exact_mod_cast (e k).isLt)
  have ha₇ : 0 < (N : ℝ) - T.card + 1 / 2 := by
    have : (T.card : ℝ) ≤ N := by exact_mod_cast hTN
    linarith
  obtain ⟨r₈, z₈, K₈, hc₈, hb₈, hK₈, -, hi₈⟩ := exists_base_move hc₆ r₇ (fun _ => 0) hpos₇
    (fun k j h => Or.inl (by
      simp only [(hb₆ k).1, (hb₆ j).1, hr₇]
      rcases lt_or_gt_of_ne (e.injective.ne h) with hkj | hkj
      · have h1 := he k j hkj
        have h2 : ((e k : ℕ) : ℝ) < (e j : ℕ) := by exact_mod_cast hkj
        exact mul_pos (by linarith) (by linarith)
      · have h1 := he j k hkj
        have h2 : ((e j : ℕ) : ℝ) < (e k : ℕ) := by exact_mod_cast hkj
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)))
    ha le_rfl ha₇ le_rfl (fun u hu k heq => by
      simp only [(hb₆ k).1, mul_zero, add_zero, zero_mul] at heq
      have hsum : (1 - u) * (r₃ k - a) + u * (r₇ k - ((N : ℝ) - T.card + 1 / 2)) = 0 := by
        linear_combination heq
      refine (convex_combination_ne_zero ?_ hu.1 hu.2) hsum
      simp only [hr₇]
      by_cases h : In k
      · have : ((e k : ℕ) : ℝ) + 1 ≤ (T.card : ℕ) := by exact_mod_cast hInslot k h
        exact mul_pos (by linarith [hr₃in k h]) (by linarith)
      · have : ((T.card : ℕ) : ℝ) ≤ (e k : ℕ) := by exact_mod_cast hOutslot k h
        exact mul_pos_of_neg_of_neg (by linarith [hr₃out k h]) (by linarith)) hf hK₆
  -- name the strands by their slots
  set π'' : Equiv.Perm (Fin N) := (e.symm.trans π').trans e with hπ''
  refine ⟨π'', fun c => e (f c), T.card, hTN, fun k => r₈ (e.symm k), fun k => z₈ (e.symm k), K₈,
    hc₈.relabel e, fun k => ?_, fun k => ?_, fun c t => ?_,
    hi₁.trans (hi₂.trans (hi₄.trans (hi₅.trans (hi₆.trans hi₈))))⟩
  · obtain ⟨c, hc1, hc2⟩ := hf (e.symm k)
    exact ⟨c, (sameCycle_conj_iff e _ _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff e _ _ _).1 hc')⟩
  · exact ⟨by simp [(hb₈ (e.symm k)).1, hr₇], (hb₈ (e.symm k)).2⟩
  · rw [hK₈ c t, hπ'', minimalPeriod_conj]
    simp only [Equiv.symm_apply_apply]

end FloerLinks.GrigsbyNi.Braiding

end
