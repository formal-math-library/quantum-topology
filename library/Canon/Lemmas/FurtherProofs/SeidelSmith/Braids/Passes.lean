import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.HalfPlaneBraids

/-!
# A point passes two neighbours

A point that passes above its two neighbours on the right does so one by one, up to homotopy.

## Main results

* `SeidelSmith.exists_isBraidLoop_pass`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {m : ℕ}

/-- The tuples in which all points keep their order but the point `i`, which may pass the points up
to `k` on one side: above them if `b` is true. -/
def passTuples (i k : Fin m) (b : Bool) : Set (Fin m → ℂ) :=
  {z | (∀ p l : Fin m, p < l → ¬(p = i ∧ l ≤ k) → (z p).re < (z l).re) ∧
    ∀ l : Fin m, i < l → l ≤ k → (z i).re = (z l).re →
      if b then (z l).im < (z i).im else (z i).im < (z l).im}

/-- The point `i` is moved up, or down if `b` is false. -/
noncomputable def lift (i : Fin m) (b : Bool) (c : ℝ) (z : Fin m → ℂ) (l : Fin m) : ℂ :=
  z l + if l = i then (((if b then c else -c) : ℝ) : ℂ) * Complex.I else 0

theorem lift_re {i : Fin m} {b : Bool} {c : ℝ} {z : Fin m → ℂ} (l : Fin m) :
    (lift i b c z l).re = (z l).re := by
  rw [lift]
  split_ifs <;> simp

theorem lift_im_self {i : Fin m} {b : Bool} {c : ℝ} {z : Fin m → ℂ} :
    (lift i b c z i).im = (z i).im + if b then c else -c := by
  rw [lift, if_pos rfl]
  split_ifs <;> simp

theorem lift_im_of_ne {i l : Fin m} (h : l ≠ i) {b : Bool} {c : ℝ} {z : Fin m → ℂ} :
    (lift i b c z l).im = (z l).im := by
  rw [lift, if_neg h, add_zero]

theorem lift_mem {i k : Fin m} {b : Bool} {c : ℝ} (hc : 0 ≤ c) {z : Fin m → ℂ}
    (h : z ∈ passTuples i k b) : lift i b c z ∈ passTuples i k b := by
  refine ⟨fun p l hpl hn => ?_, fun l hl hlk he => ?_⟩
  · rw [lift_re, lift_re]
    exact h.1 p l hpl hn
  · rw [lift_re, lift_re] at he
    have := h.2 l hl hlk he
    rw [lift_im_self, lift_im_of_ne hl.ne']
    cases b <;> simp at this ⊢ <;> linarith

/-- These tuples form a contractible space: the point is moved far up. -/
theorem contractibleSpace_passTuples (i k : Fin m) (b : Bool) :
    ContractibleSpace (passTuples i k b) := by
  let K : Set (Fin m → ℂ) := {z | (∀ p l : Fin m, p < l → ¬(p = i ∧ l ≤ k) → (z p).re < (z l).re) ∧
    ∀ l ≠ i, if b then (z l).im < (z i).im else (z i).im < (z l).im}
  have hK : Convex ℝ K := by
    intro x hx y hy q r hq hr hqr
    have lt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → q * x + r * x' < q * y + r * y' := by
      intro x y x' y' h h'
      have := convex_Ioi (𝕜 := ℝ) (0 : ℝ) (sub_pos.2 h) (sub_pos.2 h') hq hr hqr
      simp only [mem_Ioi, smul_eq_mul] at this
      linarith
    refine ⟨fun p l hpl hn => ?_, fun l hl => ?_⟩
    · simpa using lt (hx.1 p l hpl hn) (hy.1 p l hpl hn)
    · have h1 := hx.2 l hl
      have h2 := hy.2 l hl
      cases b <;> simp at h1 h2 ⊢ <;> exact lt h1 h2
  have hK' : K.Nonempty := by
    refine ⟨fun l => (l.val : ℂ) + if l = i then (if b then 1 else -1) * Complex.I else 0,
      fun p l hpl _ => ?_, fun l hl => ?_⟩
    · have h1 : ∀ l : Fin m, ((l.val : ℂ) +
          if l = i then (if b then 1 else -1) * Complex.I else 0).re = l.val := fun l => by
        split_ifs <;> simp
      rw [h1, h1]
      exact_mod_cast hpl
    · cases b <;> simp [hl]
  have hKS : K ⊆ passTuples i k b := fun z hz => ⟨hz.1, fun l hl _ _ => hz.2 l hl.ne'⟩
  have := hK.contractibleSpace hK'
  let C : (Fin m → ℂ) → ℝ := fun z => 1 + ∑ l, |(z l).im - (z i).im|
  have hC : ∀ z, 0 ≤ C z := fun z => by positivity
  have hCK : ∀ z ∈ passTuples i k b, lift i b (C z) z ∈ K := fun z hz => by
    refine ⟨(lift_mem (hC z) hz).1, fun l hl => ?_⟩
    have h1 : |(z l).im - (z i).im| ≤ ∑ l, |(z l).im - (z i).im| :=
      Finset.single_le_sum (f := fun l => |(z l).im - (z i).im|) (fun l _ => abs_nonneg _)
        (Finset.mem_univ l)
    have h2 := abs_le.1 h1
    rw [lift_im_self, lift_im_of_ne hl]
    cases b <;> simp [C] <;> linarith
  have hc : Continuous fun x : I × passTuples i k b =>
      lift i b (x.1 * C x.2) (x.2 : Fin m → ℂ) := by
    refine continuous_pi fun l => ?_
    have h1 : ∀ l, Continuous fun x : I × passTuples i k b => (x.2 : Fin m → ℂ) l := fun l =>
      (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun x : I × passTuples i k b => (x.1 : ℝ) * C x.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_const.add
        (continuous_finsetSum _ fun l _ => ((Complex.continuous_im.comp (h1 l)).sub
          (Complex.continuous_im.comp (h1 i))).abs))
    unfold lift
    split_ifs
    · exact (h1 l).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
    · exact (h1 l).add ((Complex.continuous_ofReal.comp h2.neg).mul continuous_const)
    · exact (h1 l).add continuous_const
  let R : C(passTuples i k b, K) := ⟨fun z => ⟨lift i b (C z) z, hCK z z.2⟩,
    (by simpa [comp_def] using hc.comp (Continuous.prodMk_right (1 : I)) :
      Continuous fun z : passTuples i k b => lift i b (C z) z).subtype_mk _⟩
  let j : C(K, passTuples i k b) := ⟨inclusion hKS, continuous_inclusion hKS⟩
  obtain ⟨y, hy⟩ := ((id_nullhomotopic K).comp_left R).comp_right j
  refine (contractible_iff_id_nullhomotopic _).2 ⟨y, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun x => ⟨lift i b (x.1 * C x.2) x.2, lift_mem (mul_nonneg x.1.2.1 (hC _)) x.2.2⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩ hy⟩
  · refine Subtype.ext (funext fun l => ?_)
    simp [lift]
  · refine Subtype.ext (funext fun l => ?_)
    simp [j, R]

theorem injective_of_mem_passTuples {i k : Fin m} {b : Bool} {z : Fin m → ℂ}
    (h : z ∈ passTuples i k b) : Injective z := by
  have key : ∀ p l : Fin m, p < l → z p ≠ z l := by
    intro p l hpl e
    by_cases hn : p = i ∧ l ≤ k
    · obtain ⟨rfl, hl⟩ := hn
      have := h.2 l hpl hl (by rw [e])
      rw [e] at this
      split_ifs at this <;> exact lt_irrefl _ this
    · exact (h.1 p l hpl hn).ne (by rw [e])
  intro p l e
  rcases lt_trichotomy p l with hpl | hpl | hpl
  · exact (key p l hpl e).elim
  · exact hpl
  · exact (key l p hpl e.symm).elim

theorem mem_passTuples_of_crossing {i j k : Fin m} (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) {b : Bool} {z : Fin m → ℂ} (h : z ∈ crossingTuples i j b) :
    z ∈ passTuples i k b := by
  refine ⟨fun p l hpl hn => h.1 p l hpl fun hn' => hn ⟨hn'.1, ?_⟩, fun l hl hlk he => ?_⟩
  · rw [hn'.2, Fin.le_def]
    omega
  · rcases eq_or_ne l j with rfl | hlj
    · exact h.2 he
    · exact ((h.1 i l hl fun hn => hlj hn.2).ne he).elim

theorem comp_swap_mem_passTuples {i j k : Fin m} (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) {b : Bool} {z : Fin m → ℂ} (h : z ∈ crossingTuples j k b) :
    z ∘ Equiv.swap i j ∈ passTuples i k b := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  refine ⟨fun p l hpl hn => h.1 _ _ ?_ ?_, fun l hl hlk he => ?_⟩
  · have hpl' : p.val < l.val := hpl
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at hn ⊢
    split_ifs <;> omega
  · rintro ⟨h1, h2⟩
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h1
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))] at h2
    exact hn ⟨h1, h2.le⟩
  · rcases eq_or_ne l j with rfl | hlj
    · simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at he
      exact ((h.1 i l hl fun hn => hl.ne hn.1).ne he.symm).elim
    · obtain rfl : l = k := Fin.ext (by
        have := Fin.lt_def.1 hl
        have := Fin.le_def.1 hlk
        have := Fin.val_ne_of_ne hlj
        omega)
      simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hl.ne' hlj] at he ⊢
      exact h.2 he

/-- Tuples with the same values and increasing real parts are equal. -/
theorem eq_of_strictMono_re {w w' : Fin m → ℂ} (h : StrictMono fun l => (w l).re)
    (h' : StrictMono fun l => (w' l).re) (hr : range w = range w') : w = w' := by
  have e : (fun l => (w l).re) = fun l => (w' l).re := by
    refine (h.range_inj h').1 ?_
    simpa [← range_comp, comp_def] using congrArg (fun S => Complex.re '' S) hr
  funext l
  obtain ⟨l', hl'⟩ : w l ∈ range w' := hr ▸ mem_range_self l
  have : (w' l').re = (w' l).re := by
    rw [hl']
    exact congrFun e l
  rw [← hl', h'.injective this]

/-- The order of the points after a pass. -/
def passPerm (i j k : Fin m) : Equiv.Perm (Fin m) :=
  Equiv.swap i j * Equiv.swap j k

theorem passPerm_apply {i j k : Fin m} (hij : i.val + 1 = j.val) (hjk : j.val + 1 = k.val)
    (q : Fin m) : (passPerm i j k q).val = if q = i then j.val else if q = j then k.val else
      if q = k then i.val else q.val := by
  simp only [passPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> omega

theorem passPerm_symm_apply {i j k : Fin m} (hij : i.val + 1 = j.val) (hjk : j.val + 1 = k.val)
    (q : Fin m) : ((passPerm i j k).symm q).val = if q = i then k.val else if q = j then i.val else
      if q = k then j.val else q.val := by
  have : (passPerm i j k).symm q = Equiv.swap j k (Equiv.swap i j q) := by
    rw [Equiv.symm_apply_eq, passPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_self,
      Equiv.swap_apply_self]
  rw [this]
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> omega

/-- After a pass the real parts increase in the new order. -/
theorem strictMono_re_of_pass {i j k : Fin m} (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) {b : Bool} {z : Fin m → ℂ} (hz : z ∈ passTuples i k b)
    (h1 : (z k).re < (z i).re) : StrictMono fun l => (z (passPerm i j k l)).re := by
  have h2 : (z j).re < (z k).re := hz.1 j k (Fin.lt_def.2 (by omega)) fun hn => by
    have := congrArg Fin.val hn.1
    omega
  intro p l hpl
  have hpl' : p.val < l.val := hpl
  have hp := passPerm_apply hij hjk p
  have hl := passPerm_apply hij hjk l
  simp only [Fin.ext_iff] at hp hl
  by_cases hlk : l = k
  · have e1 : passPerm i j k l = i := Fin.ext (by subst hlk; split_ifs at hl <;> omega)
    simp only [e1]
    subst hlk
    by_cases h3 : p.val < i.val
    · have e2 : passPerm i j l p = p := Fin.ext (by split_ifs at hp <;> omega)
      rw [e2]
      exact hz.1 p i h3 fun hn => h3.ne (congrArg Fin.val hn.1)
    · have e2 : passPerm i j l p = j ∨ passPerm i j l p = l := by
        simp only [Fin.ext_iff]
        split_ifs at hp <;> omega
      rcases e2 with e2 | e2 <;> rw [e2]
      exacts [h2.trans h1, h1]
  · have hlk' := Fin.val_ne_of_ne hlk
    refine hz.1 _ _ ?_ ?_
    · rw [Fin.lt_def]
      split_ifs at hp hl <;> omega
    · simp only [Fin.ext_iff, Fin.le_def]
      split_ifs at hp hl <;> omega

/-- Ordered tuples, in the new order, belong to the end of a pass. -/
theorem comp_mem_passTuples {i j k : Fin m} (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) {b : Bool} {w : Fin m → ℂ} (hw : StrictMono fun l => (w l).re) :
    w ∘ (passPerm i j k).symm ∈ passTuples i k b := by
  refine ⟨fun p l hpl hn => hw ?_, fun l hl hlk he => ?_⟩
  · have hpl' : p.val < l.val := hpl
    rw [Fin.lt_def, passPerm_symm_apply hij hjk, passPerm_symm_apply hij hjk]
    simp only [Fin.ext_iff, Fin.le_def] at hn ⊢
    split_ifs <;> omega
  · exact (hl.ne ((passPerm i j k).symm.injective (hw.injective he))).elim

/-- **A pass.**  The point of index `i` passes above its two neighbours on the right one by one: a
loop of the product of two generators; below them it is the product of their inverses. -/
theorem exists_isBraidLoop_pass {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ l, t l = 0)
    {i j k : Fin m} (hij : i.val + 1 = j.val) (hjk : j.val + 1 = k.val) (b : Bool) :
    ∃ κ, IsBraidLoop t
      (BraidGroup.mk m (FreeGroup.mk [(⟨j.val, by omega⟩, b), (⟨i.val, by omega⟩, b)])) κ ∧
        (∀ s ∈ Icc (0 : ℝ) 1, κ s ∈ passTuples i k b) ∧
        κ 1 = (fun l => (t l : ℂ)) ∘ (passPerm i j k).symm := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hlt' : j < k := Fin.lt_def.2 (by omega)
  obtain ⟨κ, τ, hκ, hτ, k1, k2⟩ := exists_isBraidLoop_mul ht (isBraidLoop_turn ht h0 hjk (b := b))
    (isBraidLoop_turn ht h0 hij (b := b))
  have e : τ = Equiv.swap i j := by
    rw [turn_one hlt.ne'] at hτ
    exact Equiv.ext fun l => ht.injective (Complex.ofReal_injective (congrFun hτ l).symm)
  have hρ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  rw [← map_mul, FreeGroup.mul_mk] at hκ
  refine ⟨κ, hκ, fun s _ => ?_, funext fun l => ?_⟩
  · rcases le_total s (1 / 2) with hs | hs
    · rw [k1 s hs]
      exact mem_passTuples_of_crossing hij hjk (turn_mem ht hij (hρ _))
    · rw [k2 s hs, e]
      exact comp_swap_mem_passTuples hij hjk (turn_mem ht hjk (hρ _))
  · rw [k2 1 (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num, Real.smoothTransition.one,
      turn_one hlt'.ne', e]
    rfl

end SeidelSmith
