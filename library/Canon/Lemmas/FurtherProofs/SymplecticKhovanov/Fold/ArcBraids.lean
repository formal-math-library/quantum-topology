import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Points

/-!
# Half turns near a small arc

Half turns of two neighbours among increasing points give Artin's generators, and those of the
points of a small arc are motions around the small pair or turns of the pair.

## Main results

* `SeidelSmith.hasBraid_of_crossing`, `SeidelSmith.hasBraid_conj_turn`
* `SeidelSmith.exists_perm_turn_arcPoints`, `SeidelSmith.exists_perm_turn_pair`
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff

namespace SeidelSmith

section Crossing

variable {m : ℕ} {t T : Fin m → ℝ} {γ γ' : ℝ → Fin m → ℂ}
  {a e : UnorderedConfigurationSpace (Fin m) ℂ}

/-- A path on which one point passes its neighbour on the right, followed by the reverse of a path
that keeps the order. -/
theorem hasBraid_of_crossing (ht : StrictMono t) (h0 : ∑ k, t k = 0) {p r : Path a e}
    (hp : HasTrace γ p) (hr : HasTrace γ' r) (hc : ContinuousOn γ (Icc 0 1))
    (hc' : ContinuousOn γ' (Icc 0 1)) (e0 : γ 0 = fun k => (t k : ℂ))
    (e0' : γ' 0 = fun k => (t k : ℂ)) {i j : Fin m} (hij : i.val + 1 = j.val) {b : Bool}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ crossingTuples i j b) (h1 : (γ 1 j).re < (γ 1 i).re)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun l => (γ' s l).re) :
    HasBraid t (BraidGroup.mk m (FreeGroup.mk [(⟨i.val, by omega⟩, b)])) (p.trans r.symm) := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have ha : IsConfigurationOf (fun k => (t k : ℂ)) a := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, e0] at this
  have hκ := isBraidLoop_turn (b := b) ht h0 hij
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hκ.1 ha
  let ρ := Equiv.swap i j
  have e1 : γ 1 ∘ ρ = γ' 1 := by
    refine eq_of_strictMono_re (fun k l hkl => ?_) (h' 1 l1) ?_
    · by_cases hk : k = i ∧ l = j
      · obtain ⟨rfl, rfl⟩ := hk
        simpa [ρ] using h1
      · exact (comp_swap_mem hij (h 1 l1)).1 k l hkl hk
    · rw [EquivLike.range_comp]
      exact range_eq_of_isConfigurationOf (p.target ▸ hp 1) (r.target ▸ hr 1)
  let δ : ℝ → Fin m → ℂ := fun s => γ' (1 - s) ∘ ρ
  have hδ : HasTrace δ r.symm := hasTrace_comp_perm (γ := fun s => γ' (1 - s))
    (fun s => by simpa using hr (unitInterval.symm s)) ρ
  have := (starConvex_crossingTuples hij b).contractibleSpace ⟨_, crossingCentre_mem hij b⟩
  refine ⟨_, q, hκ, hq, homotopic_of_contractibleSpace (S := crossingTuples i j b)
    (fun w => injective_of_mem_crossingTuples) (hasTrace_joinMotion hp hδ) hq ?_
    hκ.1.1.continuous.continuousOn (joinMotion_mem h fun s hs => ?_)
    (fun s hs => turn_mem ht hij hs) ?_ ?_⟩
  · refine continuousOn_joinMotion hc (continuousOn_pi.2 fun l => ?_) ?_
    · exact (continuousOn_pi.1 hc' (ρ l)).comp (by fun_prop) fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · funext l
      simp [δ, ← e1, ρ]
  · have h2 := comp_swap_mem hij (b := !b) (mem_crossingTuples_of_lt hij (!b)
      fun k l hkl => h' (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hkl)
    rwa [Bool.not_not] at h2
  · simp [joinMotion, hκ.1.2.1, e0]
  · rw [turn_one hlt.ne', joinMotion, if_neg (by norm_num)]
    funext l
    simp [δ, show (1 - (2 - 1) : ℝ) = 0 by norm_num, e0', ρ]

/-- The points between `T` and `t`. -/
noncomputable def slide (T t : Fin m → ℝ) (s : ℝ) (k : Fin m) : ℂ := ((1 - s) * T k + s * t k : ℝ)

theorem slide_zero (T t : Fin m → ℝ) : slide T t 0 = fun k => (T k : ℂ) :=
  funext fun k => by simp [slide]

theorem slide_one (T t : Fin m → ℝ) : slide T t 1 = fun k => (t k : ℂ) :=
  funext fun k => by simp [slide]

theorem continuous_slide (T t : Fin m → ℝ) : Continuous (slide T t) := by
  unfold slide
  fun_prop

/-- The points between increasing ones increase. -/
theorem strictMono_slide (hT : StrictMono T) (ht : StrictMono t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun k => (slide T t s k).re := fun k l hkl => by
  have h1 := convex_Ioi (𝕜 := ℝ) (0 : ℝ) (sub_pos.2 (hT hkl)) (sub_pos.2 (ht hkl))
    (sub_nonneg.2 hs.2) hs.1 (by ring)
  simp only [smul_eq_mul, mem_Ioi] at h1
  simp only [slide, Complex.ofReal_re]
  linarith

variable {x y : UnorderedConfigurationSpace (Fin m) ℂ}

/-- The numbering of the points does not matter. -/
theorem hasTrace_of_comp_perm {p : Path x y} (i : Equiv.Perm (Fin m))
    (h : HasTrace (fun s => γ s ∘ i) p) : HasTrace γ p := by
  simpa [comp_assoc] using hasTrace_comp_perm h i.symm

theorem exists_hasTrace_slide (hT : StrictMono T) (ht : StrictMono t)
    (hx : IsConfigurationOf (fun k => (T k : ℂ)) x)
    (hy : IsConfigurationOf (fun k => (t k : ℂ)) y) : ∃ p : Path x y, HasTrace (slide T t) p :=
  exists_hasTrace (continuous_slide T t) (fun _ hs _ _ h =>
    (strictMono_slide hT ht hs).injective (congrArg Complex.re h)) (slide_zero T t ▸ hx)
      (slide_one T t ▸ hy)

/-- The loop of a half turn. -/
theorem exists_hasTrace_turn (hT : StrictMono T) {i j : Fin m} (hij : i.val + 1 = j.val) (b : Bool)
    (hx : IsConfigurationOf (fun k => (T k : ℂ)) x) :
    ∃ w : Path x x, HasTrace (turn T i j b) w := by
  have hne : j ≠ i := fun h => by
    rw [h] at hij
    omega
  refine exists_hasTrace contDiff_turn.continuous (fun s hs =>
    injective_of_mem_crossingTuples (turn_mem hT hij hs)) (turn_zero hne ▸ hx) ?_
  rw [turn_one hne]
  exact isConfigurationOf_of_range_eq hx (Complex.ofReal_injective.comp
    (hT.injective.comp (Equiv.swap i j).injective))
    ((Equiv.swap i j).surjective.range_comp fun k => (T k : ℂ))

/-- **The half turn of two neighbours** among other increasing points. -/
theorem hasBraid_conj_turn (hT : StrictMono T) (ht : StrictMono t) (h0 : ∑ k, t k = 0) {i j : Fin m}
    (hij : i.val + 1 = j.val) {b : Bool} {p : Path x a} {w : Path x x}
    (hp : HasTrace (slide T t) p) (hw : HasTrace (turn T i j b) w) :
    HasBraid t (BraidGroup.mk m (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))
      ((p.symm.trans w).trans p) := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hps : HasTrace (fun s => slide T t (1 - s)) p.symm := fun s => hp (unitInterval.symm s)
  have hc : Continuous fun s => slide T t (1 - s) := (continuous_slide T t).comp (by fun_prop)
  have H := hasBraid_of_crossing ht h0 (hasTrace_joinMotion hps hw) hps
    (continuousOn_joinMotion hc.continuousOn contDiff_turn.continuous.continuousOn ?_)
    hc.continuousOn ?_ ?_ hij (b := b) (joinMotion_mem (fun s hs' => mem_crossingTuples_of_lt hij b
      fun k l hkl => strictMono_slide hT ht (hs s hs') hkl) fun s hs => turn_mem hT hij hs) ?_
    fun s hs' => strictMono_slide hT ht (hs s hs')
  · rwa [Path.symm_symm] at H
  · rw [turn_zero hlt.ne', sub_self, slide_zero]
  · simp [joinMotion, slide_one]
  · rw [sub_zero, slide_one]
  · rw [joinMotion, if_neg (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num, turn_one hlt.ne']
    simpa using hT hlt

end Crossing

variable {n i : ℕ}

/-- A tuple with two more points in the middle is renumbered so that they come after the first `i`
points. -/
theorem exists_perm_insertPair (hi : i ≤ 2 * n) : ∃ e : Equiv.Perm (Fin (2 * (n + 1))),
    ∀ {α : Type} (z : Fin (2 * n) → α) (p q : α) (k : Fin (2 * (n + 1))),
      (∀ _ : k.val < i, insertPair z p q (e k) = z ⟨k.val, by omega⟩) ∧
      (k.val = i → insertPair z p q (e k) = p) ∧ (k.val = i + 1 → insertPair z p q (e k) = q) ∧
      ∀ _ : i + 1 < k.val, insertPair z p q (e k) = z ⟨k.val - 2, by omega⟩ := by
  let f : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) := fun k =>
    ⟨if k.val < i then (if k.val < n then k.val else k.val + 2) else if k.val = i then n else
      if k.val = i + 1 then n + 1 else if k.val - 2 < n then k.val - 2 else k.val, by
        split_ifs <;> omega⟩
  have hf : Injective f := fun k l h => by
    have h1 := congrArg Fin.val h
    simp only [f] at h1
    refine Fin.ext ?_
    split_ifs at h1 <;> omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun z p q k =>
    ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · by_cases h1 : k.val < n
    · simp [f, insertPair, h, h1]
    · have h2 : ¬ k.val + 2 < n := by omega
      have h3 : ¬ k.val + 2 = n := by omega
      have h4 : ¬ k.val + 2 = n + 1 := by omega
      simp [f, insertPair, h, h1, h2, h3, h4]
  · simp [f, insertPair, h]
  · simp [f, insertPair, h]
  · have h5 : ¬ k.val < i := by omega
    have h6 : ¬ k.val = i := by omega
    have h7 : ¬ k.val = i + 1 := by omega
    by_cases h1 : k.val - 2 < n
    · simp [f, insertPair, h5, h6, h7, h1]
    · have h2 : ¬ k.val < n := by omega
      have h3 : ¬ k.val = n := by omega
      have h4 : ¬ k.val = n + 1 := by omega
      simp [f, insertPair, h5, h6, h7, h1, h2, h3, h4]

/-- The half turn of two points does not depend on the others and commutes with translations. -/
theorem turn_eq_sub {m m' : ℕ} {T : Fin m → ℝ} {T' : Fin m' → ℝ} {i j k : Fin m} {i' j' k' : Fin m'}
    {g : ℝ} (hi : T' i' = T i - g) (hj : T' j' = T j - g) (hk : T' k' = T k - g)
    (hik : k' = i' ↔ k = i) (hjk : k' = j' ↔ k = j) (b : Bool) (s : ℝ) :
    turn T' i' j' b s k' = turn T i j b s k - g := by
  unfold turn
  simp only [hik, hjk, hi, hj, hk]
  split_ifs <;> (try simp only [Complex.real_smul]) <;> push_cast <;> ring

/-- **The half turn of two points** on one side of a small arc. -/
theorem exists_perm_turn_arcPoints (hi : i ≤ 2 * n) {j j' : ℕ} (hj : j + 1 < 2 * n)
    (hj' : j' + 1 < 2 * (n + 1)) (h : j' = j ∧ j + 2 ≤ i ∨ j' = j + 2 ∧ i ≤ j) (b : Bool) (η : ℝ) :
    ∃ e : Equiv.Perm (Fin (2 * (n + 1))), (fun s => movingPair (fun s k =>
      turn (symmetricPoints n) ⟨j, by omega⟩ ⟨j + 1, hj⟩ b s k - gap n i) (fun _ => 1) (fun _ => 0)
        (s, η) ∘ e) = turn (arcPoints n i η) ⟨j', by omega⟩ ⟨j' + 1, hj'⟩ b := by
  obtain ⟨e, he⟩ := exists_perm_insertPair hi
  refine ⟨e, funext fun s => funext fun k => ?_⟩
  have h1 : pairVector (fun _ => 1) (fun _ => 0) s = 1 := by simp [pairVector]
  obtain ⟨e1, e2, e3, e4⟩ := he (fun k => turn (symmetricPoints n) ⟨j, by omega⟩ ⟨j + 1, hj⟩ b s k -
    gap n i) (-(η : ℂ)) η k
  simp only [movingPair, h1, mul_one, comp_apply]
  have a1 : arcPoints n i η ⟨j', by omega⟩ = symmetricPoints n ⟨j, by omega⟩ - gap n i := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact arcPoints_of_lt hi (by simp only; omega)
    · exact arcPoints_of_gt (by simp only; omega)
  have a2 : arcPoints n i η ⟨j' + 1, hj'⟩ = symmetricPoints n ⟨j + 1, hj⟩ - gap n i := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact arcPoints_of_lt hi (by simp only; omega)
    · exact arcPoints_of_gt (by simp only; omega)
  rcases lt_trichotomy k.val i with hk | hk | hk
  · rw [e1 hk, turn_eq_sub a1 a2 (arcPoints_of_lt hi hk)] <;> simp only [Fin.ext_iff] <;> omega
  · rw [e2 hk, turn_of_ne]
    · simp [arcPoints, hk]
    · simp only [ne_eq, Fin.ext_iff]
      omega
    · simp only [ne_eq, Fin.ext_iff]
      omega
  · rcases (Nat.succ_le_of_lt hk).eq_or_lt with hk | hk
    · rw [e3 hk.symm, turn_of_ne]
      · simp [arcPoints, ← hk]
      · simp only [ne_eq, Fin.ext_iff]
        omega
      · simp only [ne_eq, Fin.ext_iff]
        omega
    · rw [e4 hk, turn_eq_sub a1 a2 (arcPoints_of_gt hk)] <;> simp only [Fin.ext_iff] <;> omega

/-- **The clockwise half turn of the pair.** -/
theorem exists_perm_turn_pair (hi : i ≤ 2 * n) (η : ℝ) : ∃ e : Equiv.Perm (Fin (2 * (n + 1))),
    (fun s => movingPair (fun _ k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) (fun _ => 1)
      (fun s => -s) (s, η) ∘ e) =
        turn (arcPoints n i η) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ true := by
  obtain ⟨e, he⟩ := exists_perm_insertPair hi
  refine ⟨e, funext fun s => funext fun k => ?_⟩
  have h1 : pairVector (fun _ => 1) (fun s => -s) s =
      Real.cos (Real.pi * s) - Real.sin (Real.pi * s) * Complex.I := by
    rw [pairVector, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.sin_neg, Real.cos_neg]
    ring
  obtain ⟨e1, e2, e3, e4⟩ := he (fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ))
    (-(η * pairVector (fun _ => 1) (fun s => -s) s)) (η * pairVector (fun _ => 1) (fun s => -s) s) k
  simp only [movingPair, comp_apply]
  have a1 : arcPoints n i η ⟨i, by omega⟩ = -η := by simp [arcPoints]
  have a2 : arcPoints n i η ⟨i + 1, by omega⟩ = η := by simp [arcPoints]
  rcases lt_trichotomy k.val i with hk | hk | hk
  · rw [e1 hk, turn_of_ne, arcPoints_of_lt hi hk]
    · simp only [ne_eq, Fin.ext_iff]
      omega
    · simp only [ne_eq, Fin.ext_iff]
      omega
  · rw [e2 hk, turn, if_pos (Fin.ext hk), a1, a2, h1]
    simp
    ring
  · rcases (Nat.succ_le_of_lt hk).eq_or_lt with hk | hk
    · rw [e3 hk.symm, turn, if_neg (by simp [Fin.ext_iff, ← hk]), if_pos (Fin.ext hk.symm), a1, a2,
        h1]
      simp
      ring
    · rw [e4 hk, turn_of_ne, arcPoints_of_gt hk]
      · simp only [ne_eq, Fin.ext_iff]
        omega
      · simp only [ne_eq, Fin.ext_iff]
        omega

end SeidelSmith
