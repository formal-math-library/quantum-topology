/-
Words with positive `x` and the two gaps `0`, `2` in the orbit of `x ^ A * y ^ B`.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.GapShape
import Canon.Lemmas.GroupTheory.FreeGroup.SquaresPower

/-!
# Two gaps at distance two

No word in the orbit of `x ^ A * y ^ B` has positive letters `x` and gaps `0` and `2`, each at
least twice: read in the other letter and twisted twice it would have gaps too far apart, unless it
is a proper power of `x ^ 2 * y ^ 2`.

## Main statements

* `FreeGroup.sign_eq_of_gapShape`: without unit gaps all signs agree.
* `FreeGroup.IsSpread.le_add_two`: spread gaps with two classes of size two lie in a short interval.
* `FreeGroup.not_isConj_of_two_gaps`

This file contains lemmas and auxiliary definitions only.
-/

namespace List

variable {α β : Type*}

/-- A function that agrees on each pair of neighbours takes the value at the end on all entries. -/
theorem eq_of_succPairs {f : α → β} : ∀ {l : List α} {r : α},
    (∀ q ∈ l.succPairs r, f q.1 = f q.2) → ∀ a ∈ l, f a = f r
  | [], _, _, _, h => absurd h (by simp)
  | [b], r, h, a, ha => by
    obtain rfl := mem_singleton.1 ha
    exact h (a, r) (by simp [succPairs])
  | b :: c :: l, r, h, a, ha => by
    have h' : ∀ x ∈ c :: l, f x = f r :=
      eq_of_succPairs fun q hq => h q (by simp [succPairs, hq])
    rcases mem_cons.1 ha with rfl | ha
    · exact (h (a, c) (by simp [succPairs])).trans (h' c (by simp))
    · exact h' a ha

end List

namespace FreeGroup

open List

/-- If no gap is `1` or `-1` then all signs of a word of the orbit agree. -/
theorem sign_eq_of_gapShape {s : List (Bool × ℤ)} (h : GapShape s)
    (hg : ∀ p ∈ s, p.2.natAbs ≠ 1) : ∀ p ∈ s, ∀ p' ∈ s, p.1 = p'.1 := by
  rcases s with - | ⟨a, s⟩
  · simp
  have key : ∀ p ∈ a :: s, p.1 = a.1 := eq_of_succPairs fun q hq => by
    by_contra hne
    exact hg q.1 (mem_of_mem_succPairs hq).1 (h.opposite q hq hne)
  exact fun p hp p' hp' => (key p hp).trans (key p' hp').symm

/-- Spread gaps of which two classes have two entries each lie in an interval of length two. -/
theorem IsSpread.le_add_two {c : List ℤ} (h : IsSpread c) (p : ℤ → Bool) (h1 : 2 ≤ c.countP p)
    (h2 : 2 ≤ c.countP fun a => !p a) : ∀ a ∈ c, ∀ b ∈ c, a ≤ b + 2 := by
  rcases h with h | ⟨n, a, b, hp⟩
  · exact h
  rw [hp.countP_eq, countP_cons, countP_replicate] at h1 h2
  cases hpa : p a <;> cases hpb : p b <;> simp [hpa, hpb] at h1 h2

/-- A product in two factors `h * z` and `z` that begins with `h * z ^ a` splits after the powers
of `z`. -/
theorem exists_blocks_aux {G : Type*} [Group G] (h z : G) : ∀ (l : List Bool) (a : ℕ), 1 ≤ a →
    ∃ L : List ℕ, (∀ n ∈ L, 1 ≤ n) ∧ L.sum = a + l.length ∧ L.length = l.countP id + 1 ∧
      h * z ^ a * (l.map fun b => bif b then h * z else z).prod =
        (L.map fun n => h * z ^ n).prod
  | [], a, ha => ⟨[a], by simp [ha]⟩
  | true :: l, a, ha => by
    obtain ⟨L, hL, hs, hn, he⟩ := exists_blocks_aux h z l 1 le_rfl
    refine ⟨a :: L, by simpa [ha] using hL, by simp [hs]; omega, by simp [hn], ?_⟩
    simp only [map_cons, prod_cons, ← he, cond_true, pow_one, mul_assoc]
  | false :: l, a, ha => by
    obtain ⟨L, hL, hs, hn, he⟩ := exists_blocks_aux h z l (a + 1) (Nat.le_add_left _ _)
    refine ⟨L, hL, by rw [hs, length_cons]; omega, by simpa using hn, ?_⟩
    rw [← he, map_cons, prod_cons, cond_false, pow_succ]
    simp only [mul_assoc]

/-- A cyclic product in two factors `h * z` and `z` splits after the powers of `z`. -/
theorem exists_blocks {G : Type*} [Group G] (h z : G) (l : List Bool) (hl : true ∈ l) :
    ∃ L : List ℕ, (∀ n ∈ L, 1 ≤ n) ∧ L.sum = l.length ∧ L.length = l.countP id ∧
      IsConj ((l.map fun b => bif b then h * z else z).prod)
        (L.map fun n => h * z ^ n).prod := by
  obtain ⟨s, t, rfl⟩ := append_of_mem hl
  obtain ⟨L, hL, hs, hn, he⟩ := exists_blocks_aux h z (t ++ s) 1 le_rfl
  refine ⟨L, hL, by simp [hs]; omega, by simp [hn]; omega, ?_⟩
  refine isConj_iff.2 ⟨((s.map fun b => bif b then h * z else z).prod)⁻¹, ?_⟩
  rw [← he]
  simp only [map_append, map_cons, prod_append, prod_cons, cond_true, pow_one]
  group

/-- A product of conjugates by one element. -/
theorem prod_map_conj {G ι : Type*} [Group G] (c : G) (f : ι → G) (l : List ι) :
    (l.map fun i => c * f i * c⁻¹).prod = c * (l.map f).prod * c⁻¹ := by
  simpa [Function.comp_def, MulAut.conj_apply] using
    ((MulAut.conj c).toMonoidHom.map_list_prod (l.map f)).symm

/-- The product of syllables given in groups. -/
theorem syllableProd_flatMap {ι : Type*} (f : ι → List (Bool × ℤ)) (l : List ι) :
    syllableProd (l.flatMap f) = (l.map fun i => syllableProd (f i)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The inverses of some of the letters. -/
private def signChange (e s : Bool) : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (lift ![bif e then of 0 else (of 0)⁻¹, bif s then of 1 else (of 1)⁻¹])
    (lift ![bif e then of 0 else (of 0)⁻¹, bif s then of 1 else (of 1)⁻¹])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> cases e <;> cases s <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> cases e <;> cases s <;> simp)

/-- The shift `x ↦ x * y ^ k` of the gaps. -/
private def gapShift (k : ℤ) : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0 * of 1 ^ k, of 1]) (lift ![of 0 * of 1 ^ (-k), of 1])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/-- The substitution `x ↦ (y * x)⁻¹`, `y ↦ y * x ^ 2`. -/
private def doubleTwist : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![(of 0)⁻¹ * (of 1)⁻¹, of 1 * of 0 * of 0])
    (lift ![of 0 * of 1, (of 0)⁻¹ * (of 1)⁻¹ * (of 0)⁻¹])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> decide)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> decide)

/-- Signed syllables with shifted gaps are images. -/
theorem exists_mulAut_shift (e s : Bool) (t : ℤ) :
    ∃ ψ : MulAut (FreeGroup (Fin 2)), ∀ g : ℤ,
      ψ (syllableVal (e, g)) = syllableVal (true, (bif s then g - t else t - g)) := by
  refine ⟨gapShift (bif s then -t else t) * signChange e s, fun g => ?_⟩
  have h0 : gapShift (bif s then -t else t) (of 0) = of 0 * of 1 ^ (bif s then -t else t) := by
    simp [gapShift, MonoidHom.toMulEquiv]
  have h1 : gapShift (bif s then -t else t) (of 1) = of 1 := by
    simp [gapShift, MonoidHom.toMulEquiv]
  have g0 : signChange e s (of 0) = bif e then of 0 else (of 0)⁻¹ := by
    simp [signChange, MonoidHom.toMulEquiv]
  have g1 : signChange e s (of 1) = bif s then of 1 else (of 1)⁻¹ := by
    simp [signChange, MonoidHom.toMulEquiv]
  show gapShift _ (signChange e s (mk [(0, e)] * of 1 ^ g)) = of 0 * of 1 ^ _
  have hx : (mk [((0 : Fin 2), e)] : FreeGroup (Fin 2)) = bif e then of 0 else (of 0)⁻¹ := by
    cases e <;> rfl
  rw [hx]
  cases e <;> cases s <;> simp only [cond_true, cond_false] at h0 h1 g0 g1 ⊢ <;>
    simp only [_root_.map_mul, _root_.map_inv, _root_.map_zpow, g0, g1, h0, h1, inv_inv] <;> group

/-- **Two gaps.** A word `∏ x * y ^ g`, with `g = 2` at the entries that are true and `g = 0` at
the others, is not in the orbit of `x ^ A * y ^ B` when it has two of each. -/
theorem not_isConj_of_two_gaps (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ) (l : List Bool)
    (hc : 2 ≤ l.countP id) (hn : 2 ≤ l.countP fun b => !b) :
    ¬IsConj (syllableProd (l.map fun b => (true, bif b then 2 else 0)))
      (φ (of 0 ^ A * of 1 ^ B)) := by
  intro h
  have hmem : true ∈ l := by
    obtain ⟨a, ha, h'⟩ := countP_pos_iff.1 (Nat.lt_of_lt_of_le Nat.zero_lt_two hc)
    simp only [id] at h'
    exact h' ▸ ha
  have hlen := l.length_eq_countP_add_countP id
  have hnot : (fun b : Bool => decide ¬(id b = true)) = fun b => !b := by
    funext b; cases b <;> rfl
  rw [hnot] at hlen
  -- read in the other letter
  obtain ⟨L, hL, hsum, hlenL, hconj⟩ :=
    exists_blocks (of 0 * of 0 : FreeGroup (Fin 2)) (of 1) l hmem
  have he : IsConj ((l.map fun b => bif b then of 0 * of 0 * of 1 else of 1).prod)
      (Knot.GenusOneFibred.exchange (φ (of 0 ^ A * of 1 ^ B))) := by
    refine IsConj.trans ?_ (Knot.GenusOneFibred.exchange.toMonoidHom.map_isConj h)
    have hx : Knot.GenusOneFibred.exchange (of 0) = of 1 ∧
        Knot.GenusOneFibred.exchange (of 1) = of 0 := by decide
    refine isConj_iff.2 ⟨of 1, ?_⟩
    rw [← prod_map_conj, syllableProd, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      map_list_prod, map_map, map_map]
    refine congrArg List.prod (map_congr_left fun b _ => ?_)
    have hv : ∀ g : ℤ, syllableVal (true, g) = of 0 * of 1 ^ g := fun g => rfl
    cases b <;> simp [hv, hx.1, hx.2, pow_two, mul_assoc]
  let s : List (Bool × ℤ) := L.flatMap fun n : ℕ => [(true, 0), (true, (n : ℤ))]
  have hs : syllableProd s = (L.map fun n => of 0 * of 0 * of 1 ^ n).prod := by
    rw [syllableProd_flatMap]
    refine congrArg List.prod (map_congr_left fun n _ => ?_)
    simp [syllableVal, show (mk [((0 : Fin 2), true)] : FreeGroup (Fin 2)) = of 0 from rfl,
      mul_assoc]
  have hsT : ∀ p ∈ s, p.1 = true := by simp [s]
  have hshape : GapShape s := gapShape_of_isConj (Knot.GenusOneFibred.exchange * φ) A B
    (fun q hq _ => by rw [hsT _ (mem_of_mem_cyclicPairs hq).1, hsT _ (mem_of_mem_cyclicPairs hq).2])
    (hs ▸ hconj.symm.trans he)
  have hspread := hshape.spread fun p hp p' hp' => by rw [hsT p hp, hsT p' hp']
  have hmap : s.map Prod.snd = L.flatMap fun n : ℕ => [(0 : ℤ), (n : ℤ)] := by
    simp [s, map_flatMap]
  have hcount : ∀ M : List ℕ, (∀ n ∈ M, 1 ≤ n) →
      (M.flatMap fun n : ℕ => [(0 : ℤ), (n : ℤ)]).countP (· == 0) = M.length ∧
        (M.flatMap fun n : ℕ => [(0 : ℤ), (n : ℤ)]).countP (fun a => !(a == 0)) = M.length := by
    intro M hM
    induction M with
    | nil => simp
    | cons n M ih =>
      obtain ⟨i1, i2⟩ := ih fun m hm => hM m (mem_cons_of_mem _ hm)
      have h1 : 1 ≤ n := hM n (by simp)
      simp [i1, i2, show n ≠ 0 by omega]
  obtain ⟨hc0, hc1⟩ := hcount L hL
  rw [hmap] at hspread
  have hle : ∀ n ∈ L, n ≤ 2 := fun n hn' => by
    have := hspread.le_add_two (· == 0) (by rw [hc0]; omega) (by rw [hc1]; omega) n
      (mem_flatMap.2 ⟨n, hn', by simp⟩) 0 (mem_flatMap.2 ⟨n, hn', by simp⟩)
    omega
  -- twisted twice
  let l₂ : List Bool := L.map (· == 2)
  have htwo : L.countP (· == 2) + L.length = L.sum := by
    clear hc0 hc1 hspread hmap hs hconj hsum hlenL hshape hsT
    clear_value s
    induction L with
    | nil => simp
    | cons n L ih =>
      have h1 := hL n (by simp)
      have h2 := hle n (by simp)
      have := ih (fun m hm => hL m (mem_cons_of_mem _ hm)) fun m hm => hle m (mem_cons_of_mem _ hm)
      rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> simp <;> omega
  have hl₂c : l₂.countP id = L.countP (· == 2) := by simp [l₂, countP_map]
  have hmem₂ : true ∈ l₂ := by
    obtain ⟨a, ha, h'⟩ := countP_pos_iff.1
      (show 0 < l₂.countP id by rw [hl₂c]; omega)
    simp only [id] at h'
    exact h' ▸ ha
  obtain ⟨M, hM, hsumM, hlenM, hconjM⟩ :=
    exists_blocks (of 0 * of 1 * of 0 : FreeGroup (Fin 2)) (of 1)⁻¹ l₂ hmem₂
  have he₂ : IsConj ((l₂.map fun b => bif b then of 0 * of 1 * of 0 * (of 1)⁻¹ else (of 1)⁻¹).prod)
      (doubleTwist (Knot.GenusOneFibred.exchange (φ (of 0 ^ A * of 1 ^ B)))) := by
    refine IsConj.trans ?_ (doubleTwist.toMonoidHom.map_isConj (hconj.symm.trans he))
    have hd : doubleTwist (of 0 * of 0 * of 1) = (of 1 * of 0)⁻¹ * (of 1)⁻¹ * (of 1 * of 0) ∧
        doubleTwist (of 0 * of 0 * of 1 ^ 2) =
          (of 1 * of 0)⁻¹ * (of 0 * of 1 * of 0 * (of 1)⁻¹) * (of 1 * of 0) := by
      decide
    refine isConj_iff.2 ⟨(of 1 * of 0)⁻¹, ?_⟩
    rw [← prod_map_conj, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_list_prod, map_map,
      map_map]
    refine congrArg List.prod (map_congr_left fun n hn' => ?_)
    rcases (show n = 1 ∨ n = 2 by have := hL n hn'; have := hle n hn'; omega) with rfl | rfl
    · simp [hd.1]
    · simp [hd.2]
  let t : List (Bool × ℤ) := M.flatMap fun m : ℕ => [(true, 1), (true, -(m : ℤ))]
  have ht : syllableProd t = (M.map fun m => of 0 * of 1 * of 0 * (of 1)⁻¹ ^ m).prod := by
    rw [syllableProd_flatMap]
    refine congrArg List.prod (map_congr_left fun n _ => ?_)
    simp [syllableVal, show (mk [((0 : Fin 2), true)] : FreeGroup (Fin 2)) = of 0 from rfl,
      mul_assoc]
  have htT : ∀ p ∈ t, p.1 = true := by simp [t]
  have hshape₂ : GapShape t :=
    gapShape_of_isConj (doubleTwist * (Knot.GenusOneFibred.exchange * φ)) A B
      (fun q hq _ => by
        rw [htT _ (mem_of_mem_cyclicPairs hq).1, htT _ (mem_of_mem_cyclicPairs hq).2])
      (ht ▸ hconjM.symm.trans he₂)
  have hspread₂ := hshape₂.spread fun p hp p' hp' => by rw [htT p hp, htT p' hp']
  rw [show t.map Prod.snd = M.flatMap fun m : ℕ => [(1 : ℤ), -(m : ℤ)] by simp [t, map_flatMap]]
    at hspread₂
  have hcount₂ : ∀ K : List ℕ,
      (K.flatMap fun m : ℕ => [(1 : ℤ), -(m : ℤ)]).countP (· == 1) = K.length ∧
        (K.flatMap fun m : ℕ => [(1 : ℤ), -(m : ℤ)]).countP (fun a => !(a == 1)) = K.length := by
    intro K
    induction K with
    | nil => simp
    | cons n K ih => simp [ih.1, ih.2, show -(n : ℤ) ≠ 1 by omega]
  obtain ⟨hd0, hd1⟩ := hcount₂ M
  have hone : ∀ m ∈ M, m = 1 := fun m hm => by
    have := hspread₂.le_add_two (· == 1) (by rw [hd0, hlenM, hl₂c]; omega)
      (by rw [hd1, hlenM, hl₂c]; omega) 1 (mem_flatMap.2 ⟨m, hm, by simp⟩) (-(m : ℤ))
      (mem_flatMap.2 ⟨m, hm, by simp⟩)
    have := hM m hm
    omega
  have hall := sum_eq_card_nsmul M 1 hone
  simp only [smul_eq_mul, mul_one] at hall
  have hl₂ : l₂.length = L.length := length_map _
  have htwos : ∀ n ∈ L, n = 2 := fun n hn' => by
    simpa using countP_eq_length.1 (show L.countP (· == 2) = L.length by omega) n hn'
  refine not_isConj_pow_of_squares (Knot.GenusOneFibred.exchange * φ) A B (n := L.length)
    (by omega) ?_
  have e : (L.map fun n => of 0 * of 0 * of 1 ^ n).prod =
      (of 0 ^ (2 : ℤ) * of 1 ^ (2 : ℤ) : FreeGroup (Fin 2)) ^ L.length := by
    rw [map_congr_left (g := fun _ => (of 0 ^ (2 : ℤ) * of 1 ^ (2 : ℤ) : FreeGroup (Fin 2)))
      fun n hn' => by rw [htwos n hn', zpow_two, zpow_two, pow_two]]
    simp
  exact e ▸ hconj.symm.trans he

end FreeGroup
