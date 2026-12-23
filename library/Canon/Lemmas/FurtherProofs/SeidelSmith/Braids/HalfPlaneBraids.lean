import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Crossings
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.LoopProducts

/-!
# Braids in a half plane

A braid is performed by its points inside a half plane, and further points at rest on the right
make it the same braid on more strands.

## Main results

* `SeidelSmith.exists_motion_of_braid`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff

namespace SeidelSmith

variable {m n : ℕ}

section Turn

/-- The half turn of the points `i` and `j` about their midpoint, clockwise if `b` is true. -/
noncomputable def turn (T : Fin m → ℝ) (i j : Fin m) (b : Bool) (s : ℝ) (k : Fin m) : ℂ :=
  if k = i then ((T i + T j) / 2 - (T j - T i) / 2 * Real.cos (Real.pi * s)) • (1 : ℂ) +
    ((if b then 1 else -1) * ((T j - T i) / 2 * Real.sin (Real.pi * s))) • Complex.I
  else if k = j then ((T i + T j) / 2 + (T j - T i) / 2 * Real.cos (Real.pi * s)) • (1 : ℂ) -
    ((if b then 1 else -1) * ((T j - T i) / 2 * Real.sin (Real.pi * s))) • Complex.I
  else T k

variable {T : Fin m → ℝ} {i j : Fin m} {b : Bool} {s : ℝ}

theorem contDiff_turn : ContDiff ℝ ∞ (turn T i j b) := by
  refine contDiff_pi.2 fun k => ?_
  unfold turn
  split_ifs <;> fun_prop

theorem turn_left : turn T i j b s i =
    ⟨(T i + T j) / 2 - (T j - T i) / 2 * Real.cos (Real.pi * s),
      (if b then 1 else -1) * ((T j - T i) / 2 * Real.sin (Real.pi * s))⟩ := by
  have key : ∀ x y : ℝ, x • (1 : ℂ) + y • Complex.I = ⟨x, y⟩ := fun x y => by
    apply Complex.ext <;> simp
  rw [← key, turn, if_pos rfl]

theorem turn_right (h : j ≠ i) : turn T i j b s j =
    ⟨(T i + T j) / 2 + (T j - T i) / 2 * Real.cos (Real.pi * s),
      -((if b then 1 else -1) * ((T j - T i) / 2 * Real.sin (Real.pi * s)))⟩ := by
  have key : ∀ x y : ℝ, x • (1 : ℂ) - y • Complex.I = ⟨x, -y⟩ := fun x y => by
    apply Complex.ext <;> simp
  rw [← key, turn, if_neg h, if_pos rfl]

theorem turn_of_ne {k : Fin m} (h : k ≠ i) (h' : k ≠ j) : turn T i j b s k = T k := by
  simp [turn, h, h']

theorem turn_zero (h : j ≠ i) : turn T i j b 0 = fun k => (T k : ℂ) := by
  funext k
  rcases eq_or_ne k i with rfl | h1
  · rw [turn_left]
    apply Complex.ext <;> simp
    ring
  rcases eq_or_ne k j with rfl | h2
  · rw [turn_right h]
    apply Complex.ext <;> simp
    ring
  exact turn_of_ne h1 h2

theorem turn_one (h : j ≠ i) : turn T i j b 1 = fun k => (T (Equiv.swap i j k) : ℂ) := by
  funext k
  rcases eq_or_ne k i with rfl | h1
  · rw [turn_left]
    apply Complex.ext <;> simp
    ring
  rcases eq_or_ne k j with rfl | h2
  · rw [turn_right h]
    apply Complex.ext <;> simp
    ring
  rw [turn_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem re_turn_mem (h : T i < T j) {k : Fin m} (hk : k = i ∨ k = j) :
    T i ≤ (turn T i j b s k).re ∧ (turn T i j b s k).re ≤ T j := by
  have c1 := Real.neg_one_le_cos (Real.pi * s)
  have c2 := Real.cos_le_one (Real.pi * s)
  rcases hk with rfl | rfl
  · rw [turn_left]
    constructor <;> simp only <;> nlinarith
  · rw [turn_right (by rintro rfl; exact lt_irrefl _ h)]
    constructor <;> simp only <;> nlinarith

/-- In a half turn of neighbours no other point changes its place in the order. -/
theorem turn_mem (hT : StrictMono T) (hij : i.val + 1 = j.val) (hs : s ∈ Icc (0 : ℝ) 1) :
    turn T i j b s ∈ crossingTuples i j b := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hr := hT hlt
  refine mem_crossingTuples_of_rest hij hT (fun k h1 h2 => by simp [turn_of_ne h1 h2])
    (fun k => re_turn_mem hr) fun he => ?_
  rw [turn_left, turn_right hlt.ne'] at he ⊢
  have c0 : Real.cos (Real.pi * s) = 0 := by
    simp only at he
    have : (T j - T i) * Real.cos (Real.pi * s) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hr.ne')
  have := mul_pos (half_pos (sub_pos.2 hr)) (sin_pos_of_cos_eq_zero hs c0)
  cases b <;> simp <;> linarith

theorem sum_turn (h : j ≠ i) : ∑ k, turn T i j b s k = ∑ k, (T k : ℂ) := by
  have e : ∀ k, turn T i j b s k = T k + ((if k = i then turn T i j b s i - T i else 0) -
      if k = j then turn T i j b s i - T i else 0) := by
    intro k
    rcases eq_or_ne k i with rfl | h1
    · simp [h.symm]
    rcases eq_or_ne k j with rfl | h2
    · rw [turn_left, turn_right h]
      apply Complex.ext <;> simp [h]
      ring
    simp [turn_of_ne h1 h2, h1, h2]
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp [Finset.sum_add_distrib]

/-- The half turn of two neighbours is a loop of Artin's generator or of its inverse. -/
theorem isBraidLoop_turn (hT : StrictMono T) (h0 : ∑ k, T k = 0) (hij : i.val + 1 = j.val) :
    IsBraidLoop T (BraidGroup.mk m (FreeGroup.mk [(⟨i.val, by omega⟩, b)])) (turn T i j b) := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hr := hT hlt
  have h0' : ∑ k, (T k : ℂ) = 0 := by exact_mod_cast h0
  refine isBraidLoop_of_crossing hT ⟨contDiff_turn, turn_zero hlt.ne', ?_, fun s hs =>
    ⟨injective_of_mem_crossingTuples (turn_mem hT hij hs), (sum_turn hlt.ne').trans h0'⟩⟩ hij b ?_
    (fun s hs => (turn_mem hT hij hs).1) fun s hs => (turn_mem hT hij hs).2
  · rw [turn_one hlt.ne']
    exact (Equiv.swap i j).surjective.range_comp fun k => (T k : ℂ)
  · simpa [turn_one hlt.ne'] using hr

end Turn

variable {t : Fin m → ℝ} {β : BraidGroup m} {γ γ' : ℝ → Fin m → ℂ}

/-- The constant loop belongs to the trivial braid. -/
theorem isBraidLoop_one (ht : StrictMono t) (h0 : ∑ k, t k = 0) :
    IsBraidLoop t 1 fun _ k => (t k : ℂ) := by
  have ha := isConfigurationOf_real ht
  obtain ⟨seg, hs⟩ := exists_segment ht ha
  have h0' : ∑ k, (t k : ℂ) = 0 := by exact_mod_cast h0
  have hγ : IsCentredLoop (fun k => (t k : ℂ)) fun _ k => (t k : ℂ) :=
    ⟨contDiff_const, rfl, rfl, fun _ _ => ⟨ha.1, h0'⟩⟩
  have e : (1 : BraidGroup m) = BraidGroup.mk m (FreeGroup.mk []) := (map_one _).symm
  rw [e]
  refine (isBraidLoop_iff hγ (p := Path.refl _) (fun _ => ha) hs _).2 ?_
  exact homotopic_conj_of_trans
    ((Path.Homotopic.refl_trans seg).trans (Path.Homotopic.trans_refl seg).symm)

/-- Loops of two braids follow each other smoothly and give a loop of the product; the right factor
is run through first. -/
theorem exists_isBraidLoop_mul {β' : BraidGroup m} (ht : StrictMono t) (h : IsBraidLoop t β γ)
    (h' : IsBraidLoop t β' γ') :
    ∃ (κ : ℝ → Fin m → ℂ) (τ : Equiv.Perm (Fin m)), IsBraidLoop t (β * β') κ ∧
      γ' 1 = (fun k => (t k : ℂ)) ∘ τ ∧
      (∀ s ≤ (1 / 2 : ℝ), κ s = γ' (Real.smoothTransition (2 * s))) ∧
      ∀ s, (1 / 2 : ℝ) ≤ s → κ s = γ (Real.smoothTransition (2 * s - 1)) ∘ τ := by
  have ha := isConfigurationOf_real ht
  have h0 : ∑ k, (t k : ℂ) = 0 := by
    have := (h.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2
    rwa [h.1.2.1] at this
  obtain ⟨κ, τ, hκ, hτ, k1, k2, H⟩ := exists_isCentredLoop_trans h'.1 h.1
  obtain ⟨γ'', h''⟩ := exists_isBraidLoop ht (by exact_mod_cast h0) (β * β')
  obtain ⟨p, hp⟩ := exists_hasTrace_loop h.1 ha
  obtain ⟨p', hp'⟩ := exists_hasTrace_loop h'.1 ha
  obtain ⟨p'', hp''⟩ := exists_hasTrace_loop h''.1 ha
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hκ ha
  exact ⟨κ, τ, isBraidLoop_of_homotopic h'' hκ hp'' hq ((H hp' hp hq).trans
    (homotopic_trans_of_isBraidLoop ht h h' h'' hp hp' hp'').symm), hτ, k1, k2⟩

section Performs

/-- The first points are put at `z`, the others at their places in `T`. -/
def putIn (T : Fin m → ℝ) (z : Fin n → ℂ) (k : Fin m) : ℂ :=
  if h : k.val < n then z ⟨k.val, h⟩ else T k

/-- A motion of `n` points in a half plane that is a loop of `β` whenever more points rest on the
right. -/
def Performs (t : Fin n → ℝ) (β : BraidGroup n) (δ : ℝ → Fin n → ℂ) : Prop :=
  ContDiff ℝ ∞ δ ∧ δ 0 = (fun k => (t k : ℂ)) ∧ range (δ 1) = range (fun k => (t k : ℂ)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, Injective (δ s) ∧ ∑ k, δ s k = ∑ k, (t k : ℂ) ∧
      ∀ k, ∃ l, (δ s k).re ≤ t l) ∧
    ∀ (m : ℕ) (h : n ≤ m) (T : Fin m → ℝ), StrictMono T → ∑ k, T k = 0 →
      (∀ k, T (Fin.castLE h k) = t k) → ∀ φ : BraidGroup n →* BraidGroup m,
      (∀ i, φ (BraidGroup.σ i) = BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i)) →
        IsBraidLoop T (φ β) fun s => putIn T (δ s)

variable {t : Fin n → ℝ} {β β' : BraidGroup n} {δ δ' : ℝ → Fin n → ℂ}

theorem putIn_castLE {T : Fin m → ℝ} {h : n ≤ m} {z : Fin n → ℂ} {k : Fin n} :
    putIn T z (Fin.castLE h k) = z k :=
  dif_pos k.2

theorem putIn_real {T : Fin m → ℝ} {h : n ≤ m} (hT : ∀ k, T (Fin.castLE h k) = t k) :
    putIn T (fun k => (t k : ℂ)) = fun k => (T k : ℂ) := by
  funext k
  rw [putIn]
  split_ifs with hk
  · rw [← hT]
    rfl
  · rfl

theorem performs_one (ht : StrictMono t) : Performs t 1 fun _ k => (t k : ℂ) := by
  refine ⟨contDiff_const, rfl, rfl, fun s _ => ⟨(isConfigurationOf_real ht).1, rfl, fun k =>
    ⟨k, by simp⟩⟩, fun m h T hT h0 hTt φ hφ => ?_⟩
  simpa only [map_one, putIn_real hTt] using isBraidLoop_one hT h0

theorem performs_letter (ht : StrictMono t) (i : Fin (n - 1)) (b : Bool) :
    Performs t (BraidGroup.mk n (FreeGroup.mk [(i, b)]))
      (turn t ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ b) := by
  let i₁ : Fin n := ⟨i.val, by omega⟩
  let i₂ : Fin n := ⟨i.val + 1, by omega⟩
  have hlt : i₁ < i₂ := Fin.lt_def.2 (Nat.lt_succ_self _)
  refine ⟨contDiff_turn, turn_zero hlt.ne', ?_, fun s hs =>
    ⟨injective_of_mem_crossingTuples (turn_mem ht rfl hs), sum_turn hlt.ne', fun k => ?_⟩,
    fun m h T hT h0 hTt φ hφ => ?_⟩
  · rw [turn_one hlt.ne']
    exact (Equiv.swap i₁ i₂).surjective.range_comp fun k => (t k : ℂ)
  · by_cases hk : k = i₁ ∨ k = i₂
    · exact ⟨i₂, (re_turn_mem (ht hlt) hk).2⟩
    · rw [not_or] at hk
      exact ⟨k, (congrArg Complex.re (turn_of_ne hk.1 hk.2)).le⟩
  · have e : φ (BraidGroup.mk n (FreeGroup.mk [(i, b)])) =
        BraidGroup.mk m (FreeGroup.mk [(⟨i.val, by omega⟩, b)]) := by
      cases b
      · exact (map_inv φ (BraidGroup.σ i)).trans (congrArg _ (hφ i))
      · exact hφ i
    have e' : (fun s => putIn T (turn t i₁ i₂ b s)) =
        turn T (Fin.castLE h i₁) (Fin.castLE h i₂) b := by
      funext s k
      rw [putIn]
      split_ifs with hk
      · simp only [turn, hTt, Fin.ext_iff, Fin.val_castLE]
        rw [← hTt ⟨k.val, hk⟩]
        rfl
      · rw [turn_of_ne] <;> rintro rfl <;> exact hk (by simp)
    rw [e, e']
    exact isBraidLoop_turn hT h0 rfl

/-- Around the mean of its points the motion is a centred loop. -/
theorem Performs.isCentredLoop (h : Performs t β δ) :
    IsCentredLoop (fun k => (t k : ℂ) - (∑ l, (t l : ℂ)) / n)
      fun s k => δ s k - (∑ l, (t l : ℂ)) / n := by
  refine ⟨contDiff_pi.2 fun k => (contDiff_pi.1 h.1 k).sub contDiff_const, by simp only [h.2.1], ?_,
    fun s hs => ⟨sub_left_injective.comp (h.2.2.2.1 s hs).1, ?_⟩⟩
  · have := congrArg (image fun z => z - (∑ l, (t l : ℂ)) / n) h.2.2.1
    rwa [← range_comp, ← range_comp] at this
  · rw [Finset.sum_sub_distrib, (h.2.2.2.1 s hs).2.1]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [mul_div_cancel₀ _ this]

theorem exists_performs_mul (h : Performs t β δ) (h' : Performs t β' δ') :
    ∃ κ, Performs t (β * β') κ := by
  obtain ⟨κ₀, τ, hκ, hτ, k1, k2, -⟩ := exists_isCentredLoop_trans h'.isCentredLoop h.isCentredLoop
  obtain ⟨κ, rfl⟩ : ∃ κ : ℝ → Fin n → ℂ, κ₀ = fun s k => κ s k - (∑ l, (t l : ℂ)) / n :=
    ⟨fun s k => κ₀ s k + (∑ l, (t l : ℂ)) / n, by simp⟩
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have e0 : ∀ k, δ' 1 k = t (τ k) := fun k => sub_left_injective (congrFun hτ k)
  have e1 : ∀ s ≤ (1 / 2 : ℝ), κ s = δ' (Real.smoothTransition (2 * s)) :=
    fun s hs => funext fun k => sub_left_injective (congrFun (k1 s hs) k)
  have e2 : ∀ s, (1 / 2 : ℝ) ≤ s → κ s = δ (Real.smoothTransition (2 * s - 1)) ∘ τ :=
    fun s hs => funext fun k => sub_left_injective (congrFun (k2 s hs) k)
  refine ⟨κ, contDiff_pi.2 fun k => ?_, ?_, ?_, fun s hs => ?_, fun m h₁ T hT h0 hTt φ hφ => ?_⟩
  · simpa using (contDiff_pi.1 hκ.1 k).add (contDiff_const (c := (∑ l, (t l : ℂ)) / n))
  · rw [e1 0 (by norm_num), mul_zero, Real.smoothTransition.zero, h'.2.1]
  · rw [e2 1 (by norm_num), EquivLike.range_comp, show (2 * 1 - 1 : ℝ) = 1 by norm_num,
      Real.smoothTransition.one, h.2.2.1]
  · rcases le_total s (1 / 2) with hs' | hs'
    · rw [e1 s hs']
      exact h'.2.2.2.1 _ (hρ _)
    · rw [e2 s hs']
      obtain ⟨i1, i2, i3⟩ := h.2.2.2.1 _ (hρ (2 * s - 1))
      exact ⟨i1.comp τ.injective, (Equiv.sum_comp τ _).trans i2, fun k => i3 (τ k)⟩
  · obtain ⟨η, τ', hη, hτ', m1, m2⟩ := exists_isBraidLoop_mul hT
      (h.2.2.2.2 m h₁ T hT h0 hTt φ hφ) (h'.2.2.2.2 m h₁ T hT h0 hTt φ hφ)
    have e : (fun s => putIn T (κ s)) = η := by
      funext s
      rcases le_total s (1 / 2) with hs' | hs'
      · rw [e1 s hs', m1 s hs']
      · rw [e2 s hs', m2 s hs']
        funext k
        have hk : putIn T (δ' 1) k = T (τ' k) := congrFun hτ' k
        rw [putIn] at hk
        split_ifs at hk with hn
        · have : τ' k = Fin.castLE h₁ (τ ⟨k, hn⟩) := hT.injective (by
            rw [hTt]
            exact_mod_cast hk.symm.trans (e0 _))
          rw [comp_apply, this, putIn_castLE, putIn, dif_pos hn, comp_apply]
        · have : τ' k = k := hT.injective (by exact_mod_cast hk.symm)
          rw [comp_apply, this, putIn, putIn, dif_neg hn, dif_neg hn]
    rw [map_mul, e]
    exact hη

end Performs

/-- **Braids in a half plane.**  A braid is a smooth motion of its points in a half plane with
constant sum, and more points at rest on the right make it the same braid on more strands. -/
theorem exists_motion_of_braid {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (β : BraidGroup n) :
    ∃ δ : ℝ → Fin n → ℂ, ContDiff ℝ ∞ δ ∧ δ 0 = (fun k => (t k : ℂ)) ∧
      range (δ 1) = range (fun k => (t k : ℂ)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Injective (δ s) ∧ ∑ k, δ s k = ∑ k, (t k : ℂ) ∧
        ∀ k, ∃ l, (δ s k).re ≤ t l) ∧
      ∀ (m : ℕ) (h : n ≤ m) (T : Fin m → ℝ), StrictMono T → ∑ k, T k = 0 →
        (∀ k, T (Fin.castLE h k) = t k) → ∀ φ : BraidGroup n →* BraidGroup m,
        (∀ i, φ (BraidGroup.σ i) = BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i)) →
          IsBraidLoop T (φ β) fun s k => if h : k.val < n then δ s ⟨k.val, h⟩ else (T k : ℂ) := by
  have key : ∀ w : List (Fin (n - 1) × Bool),
      ∃ δ, Performs t (BraidGroup.mk n (FreeGroup.mk w)) δ := by
    intro w
    induction w with
    | nil => exact ⟨_, (map_one (BraidGroup.mk n)).symm ▸ performs_one ht⟩
    | cons x w ih =>
      obtain ⟨δ, hδ⟩ := ih
      have e : BraidGroup.mk n (FreeGroup.mk (x :: w)) =
          BraidGroup.mk n (FreeGroup.mk [x]) * BraidGroup.mk n (FreeGroup.mk w) := by
        rw [← map_mul, FreeGroup.mul_mk, List.singleton_append]
      rw [e]
      exact exists_performs_mul (performs_letter ht x.1 x.2) hδ
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective n β
  rw [← FreeGroup.mk_toWord (x := g)]
  exact key g.toWord

end SeidelSmith
