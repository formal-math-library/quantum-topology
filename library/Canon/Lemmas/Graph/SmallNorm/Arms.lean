import Canon.Lemmas.Graph.SmallNorm.Classify

/-!
# Graphs of norm at most two with at most one branch vertex

A spider with at most two arms is a path; a spider with three arms of norm at most two is a
fork, one of `E₆`, `E₇`, `E₈`, or one of `Ẽ₆`, `Ẽ₇`, `Ẽ₈`.

* `SmallNormGraph.finite_or_infinite_of_leaf`, `SmallNormGraph.iso_intPath`: the paths.
* `SmallNormGraph.classify_of_three_arms`: three arms.
-/

namespace SmallNormGraph

variable {V : Type*} {A : V → V → ℕ}

section Paths

variable (symm : ∀ v w, A v w = A w v) (loopless : ∀ v, A v v = 0) (simple : ∀ v w, A v w ≤ 1)
include symm loopless simple

/-- A tree without a branch vertex that has a vertex with at most one neighbour is a path with
an end. -/
theorem finite_or_infinite_of_leaf (hT : (support A).IsTree) (c : V)
    (hleaf : ∀ x y, (support A).Adj c x → (support A).Adj c y → x = y)
    (hnb : ∀ v, ¬ IsBranch (support A) v) : Finite A ∨ Infinite A := by
  obtain ⟨κ, hκ⟩ := exists_spider hT c (fun x : {x // (support A).Adj c x} => x.1)
    Subtype.val_injective (fun v => ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩)
    (fun v _ => hnb v)
  have hsub : ∀ i j : {x // (support A).Adj c x}, i = j := fun i j =>
    Subtype.ext (hleaf i j i.2 j.2)
  let pos : Option ({x // (support A).Adj c x} × ℕ) → ℕ := fun o => o.elim 0 Prod.snd
  have hP : ∀ v, ∀ i k, κ v = some (i, k) → 1 ≤ k := hκ.pos
  have hinj : Function.Injective (pos ∘ κ) := fun v w h => by
    refine hκ.inj ?_
    rcases hv : κ v with _ | ⟨i, k⟩ <;> rcases hw : κ w with _ | ⟨j, l⟩ <;>
      simp only [Function.comp_apply, hv, hw, pos, Option.elim] at h
    · rfl
    · have := hP w j l hw; omega
    · have := hP v i k hv; omega
    · rw [hsub i j, h]
  have hdown : ∀ v i, i ≤ (pos ∘ κ) v → ∃ w, (pos ∘ κ) w = i := fun v i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨c, by simp [pos, hκ.center]⟩
    · rcases hv : κ v with _ | ⟨j, k⟩ <;>
        simp only [Function.comp_apply, hv, pos, Option.elim] at hi
      · omega
      · obtain ⟨w, hw⟩ := hκ.down v j k hv i hpos hi
        exact ⟨w, by simp [pos, hw]⟩
  have hB := hκ.eq_of_pos symm loopless simple
    (fun o => ∀ i k, o = some (i, k) → 1 ≤ k) hP pathAdj pathAdj_le_one pos (fun k l hk hl => by
      rcases k with _ | ⟨i, k⟩ <;> rcases l with _ | ⟨j, l⟩ <;>
        simp only [SpiderAdj, pos, Option.elim, pathAdj]
      · simp
      · have := hl j l rfl
        simp
        omega
      · have := hk i k rfl
        simp
        omega
      · obtain rfl := hsub i j
        simp only [true_and]
        split_ifs with h <;> simp [h])
  rcases iso_or_iso_of_nat (pos ∘ κ) hinj hdown hB with ⟨n, hn, hiso⟩ | hiso
  · exact .inl (.inl ⟨n, (hn 0).1 ⟨c, by simp [pos, hκ.center]⟩, hiso⟩)
  · exact .inr (.inl hiso)

/-- A tree without a branch vertex in which every vertex has two different neighbours is the
two-sided path. -/
theorem iso_intPath (hT : (support A).IsTree)
    (hleaf : ∀ c, ∃ x y, x ≠ y ∧ (support A).Adj c x ∧ (support A).Adj c y)
    (hnb : ∀ v, ¬ IsBranch (support A) v) : Iso A intPathAdj := by
  obtain ⟨c⟩ := hT.connected.nonempty
  obtain ⟨a, b, hab, ha, hb⟩ := hleaf c
  obtain ⟨κ, hκ⟩ := exists_spider hT c ![a, b]
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [hab, hab.symm])
    (fun v => ⟨fun h => by
      by_cases h1 : v = a
      · exact ⟨0, h1⟩
      · by_cases h2 : v = b
        · exact ⟨1, h2⟩
        · exact absurd ⟨a, b, v, hab, Ne.symm h1, Ne.symm h2, ha, hb, h⟩ (hnb c),
      fun ⟨i, hi⟩ => by fin_cases i <;> simp_all⟩)
    (fun v _ => hnb v)
  have hall : ∀ k i, 1 ≤ k → ∃ v, κ v = some (i, k) := by
    intro k
    induction k with
    | zero => intro i h; omega
    | succ k ih =>
      intro i _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨_, hκ.first i⟩
      obtain ⟨v, hv⟩ := ih i hk
      obtain ⟨x, y, hxy, hx, hy⟩ := hleaf v
      by_contra hno
      have key : ∀ z, (support A).Adj v z → κ z = if k = 1 then none else some (i, k - 1) := by
        intro z hz
        have h1 := (hκ.adj v z).1 hz
        rw [hv] at h1
        rcases hz' : κ z with _ | ⟨j, l⟩ <;> rw [hz'] at h1 <;> simp only [SpiderAdj] at h1
        · rw [if_pos h1]
        · obtain ⟨rfl, h1 | h1⟩ := h1
          · exact absurd ⟨z, by rw [hz', h1]⟩ hno
          · have := hκ.pos z _ l hz'
            rw [if_neg (by omega), show k - 1 = l by omega]
      exact hxy (hκ.inj ((key x hx).trans (key y hy).symm))
  let pos : Option (Fin 2 × ℕ) → ℤ := fun o =>
    o.elim 0 fun q => if q.1 = 0 then (q.2 : ℤ) else -(q.2 : ℤ)
  have hP : ∀ v, ∀ i k, κ v = some (i, k) → 1 ≤ k := hκ.pos
  have hinj : Function.Injective (pos ∘ κ) := fun v w h => by
    refine hκ.inj ?_
    rcases hv : κ v with _ | ⟨i, k⟩ <;> rcases hw : κ w with _ | ⟨j, l⟩ <;>
      simp only [Function.comp_apply, hv, hw, pos, Option.elim] at h
    · rfl
    · have := hP w j l hw; fin_cases j <;> simp at h <;> omega
    · have := hP v i k hv; fin_cases i <;> simp at h <;> omega
    · have := hP w j l hw
      have := hP v i k hv
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  have hsurj : Function.Surjective (pos ∘ κ) := fun z => by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · obtain ⟨v, hv⟩ := hall z.natAbs 1 (by omega)
      exact ⟨v, by simp [pos, hv, abs_of_neg hz]⟩
    · exact ⟨c, by simp [pos, hκ.center]⟩
    · obtain ⟨v, hv⟩ := hall z.natAbs 0 (by omega)
      exact ⟨v, by simp [pos, hv]; omega⟩
  have hB := hκ.eq_of_pos symm loopless simple
    (fun o => ∀ i k, o = some (i, k) → 1 ≤ k) hP intPathAdj intPathAdj_le_one pos
    (fun k l hk hl => by
      rcases k with _ | ⟨i, k⟩ <;> rcases l with _ | ⟨j, l⟩ <;>
        simp only [SpiderAdj, pos, Option.elim, intPathAdj]
      · simp
      · have := hl j l rfl
        fin_cases j <;> simp <;> omega
      · have := hk i k rfl
        fin_cases i <;> simp <;> omega
      · have := hk i k rfl
        have := hl j l rfl
        fin_cases i <;> fin_cases j <;> simp <;> omega)
  refine ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).symm, fun x y => ?_⟩
  rw [hB]
  exact congr_arg₂ intPathAdj ((Equiv.ofBijective _ ⟨hinj, hsurj⟩).apply_symm_apply x)
    ((Equiv.ofBijective _ ⟨hinj, hsurj⟩).apply_symm_apply y)

end Paths

section ThreeArms

variable {c : V} {a : Fin 3 → V} {κ : V → Option (Fin 3 × ℕ)}
variable (symm : ∀ v w, A v w = A w v) (loopless : ∀ v, A v v = 0) (simple : ∀ v w, A v w ≤ 1)
include symm loopless simple

/-- Three arms, two of which have one edge: a fork. -/
theorem finite_or_infinite_of_short_short (hκ : Spider (support A) c a κ)
    (h0 : ¬ Reaches κ 0 2) (h1 : ¬ Reaches κ 1 2) : Finite A ∨ Infinite A := by
  let pos : Option (Fin 3 × ℕ) → ℕ := fun o =>
    o.elim 2 fun q => if q.1 = 0 then 0 else if q.1 = 1 then 1 else 2 + q.2
  let P : Option (Fin 3 × ℕ) → Prop := fun o =>
    ∀ i k, o = some (i, k) → 1 ≤ k ∧ (i = 2 ∨ k = 1)
  have hP : ∀ v, P (κ v) := fun v i k hv => by
    refine ⟨hκ.pos v i k hv, ?_⟩
    have := hκ.pos v i k hv
    fin_cases i
    · exact .inr (by have := hκ.lt_of_not_reaches (by omega) h0 hv; omega)
    · exact .inr (by have := hκ.lt_of_not_reaches (by omega) h1 hv; omega)
    · exact .inl rfl
  have hinj : Function.Injective (pos ∘ κ) := fun v w h => by
    refine hκ.inj ?_
    have pv := hP v
    have pw := hP w
    rcases hv : κ v with _ | ⟨i, k⟩ <;> rcases hw : κ w with _ | ⟨j, l⟩ <;>
      simp only [Function.comp_apply, hv, hw, pos, Option.elim] at h
    · rfl
    · obtain ⟨q1, q2⟩ := pw j l hw
      fin_cases j <;> simp at *
      all_goals omega
    · obtain ⟨q1, q2⟩ := pv i k hv
      fin_cases i <;> simp at *
      all_goals omega
    · obtain ⟨q1, q2⟩ := pv i k hv
      obtain ⟨q3, q4⟩ := pw j l hw
      fin_cases i <;> fin_cases j <;> simp at * <;> omega
  have h3 : ∃ w, (pos ∘ κ) w = 3 := ⟨a 2, by simp [pos, hκ.first 2]⟩
  have hdown : ∀ v i, i ≤ (pos ∘ κ) v → ∃ w, (pos ∘ κ) w = i := fun v i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3
    · exact ⟨a 0, by simp [pos, hκ.first 0]⟩
    · exact ⟨a 1, by simp [pos, hκ.first 1]⟩
    · exact ⟨c, by simp [pos, hκ.center]⟩
    · rcases hv : κ v with _ | ⟨j, k⟩ <;>
        simp only [Function.comp_apply, hv, pos, Option.elim] at hi
      · omega
      · fin_cases j <;> simp at hi
        · omega
        · omega
        · obtain ⟨w, hw⟩ := hκ.down v 2 k hv (i - 2) (by omega) (by omega)
          exact ⟨w, by simp [pos, hw]; omega⟩
  have hB := hκ.eq_of_pos symm loopless simple P hP forkAdj forkAdj_le_one pos
    (fun k l hk hl => by
      rcases k with _ | ⟨i, k⟩ <;> rcases l with _ | ⟨j, l⟩ <;>
        simp only [SpiderAdj, pos, Option.elim, forkAdj]
      · simp
      · obtain ⟨q1, q2⟩ := hl j l rfl
        fin_cases j <;> simp at q2 ⊢ <;> omega
      · obtain ⟨q1, q2⟩ := hk i k rfl
        fin_cases i <;> simp at q2 ⊢ <;> omega
      · obtain ⟨q1, q2⟩ := hk i k rfl
        obtain ⟨q3, q4⟩ := hl j l rfl
        fin_cases i <;> fin_cases j <;> simp at q2 q4 ⊢ <;> omega)
  rcases iso_or_iso_of_nat (pos ∘ κ) hinj hdown hB with ⟨n, hn, hiso⟩ | hiso
  · exact .inl (.inr (.inl ⟨n, (hn 3).1 h3, hiso⟩))
  · exact .inr (.inr (.inr hiso))

/-- Three arms with `1`, `2` and at most `4` edges: one of `E₆`, `E₇`, `E₈`. -/
theorem finite_of_one_two (hκ : Spider (support A) c a κ) (h0 : ¬ Reaches κ 0 2)
    (h1 : ¬ Reaches κ 1 3) (h1' : Reaches κ 1 2) (h2 : Reaches κ 2 2) (h2' : ¬ Reaches κ 2 5) :
    Finite A := by
  obtain ⟨r, hr2, hr4, hr⟩ : ∃ r, 2 ≤ r ∧ r ≤ 4 ∧
      ∀ l, 1 ≤ l → (Reaches κ 2 l ↔ l ≤ r) := by
    classical
    refine ⟨if Reaches κ 2 4 then 4 else if Reaches κ 2 3 then 3 else 2,
      by split_ifs <;> omega, by split_ifs <;> omega, fun l hl => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hl5 : l < 5 := Nat.lt_of_not_le fun hle => h2' (hκ.reaches_of_le h (by omega) hle)
      split_ifs with g4 g3
      · omega
      · have : l < 4 := Nat.lt_of_not_le fun hle => g4 (hκ.reaches_of_le h (by omega) hle)
        omega
      · have : l < 3 := Nat.lt_of_not_le fun hle => g3 (hκ.reaches_of_le h (by omega) hle)
        omega
    · split_ifs at h with g4 g3
      · exact hκ.reaches_of_le g4 hl h
      · exact hκ.reaches_of_le g3 hl h
      · exact hκ.reaches_of_le h2 hl h
  let pos : Option (Fin 3 × ℕ) → ℕ := fun o =>
    o.elim 2 fun q => if q.1 = 0 then 3 + r else if q.1 = 1 then 2 - q.2 else 2 + q.2
  let P : Option (Fin 3 × ℕ) → Prop := fun o =>
    ∀ i k, o = some (i, k) → 1 ≤ k ∧ (i = 0 → k = 1) ∧ (i = 1 → k ≤ 2) ∧ (i = 2 → k ≤ r)
  have hP : ∀ v, P (κ v) := fun v i k hv => by
    have hk := hκ.pos v i k hv
    refine ⟨hk, ?_, ?_, ?_⟩ <;> rintro rfl
    · have := hκ.lt_of_not_reaches (by omega) h0 hv; omega
    · have := hκ.lt_of_not_reaches (by omega) h1 hv; omega
    · exact (hr k hk).1 ⟨v, hv⟩
  have hinj : Function.Injective (pos ∘ κ) := fun v w h => by
    refine hκ.inj ?_
    have pv := hP v
    have pw := hP w
    rcases hv : κ v with _ | ⟨i, k⟩ <;> rcases hw : κ w with _ | ⟨j, l⟩ <;>
      simp only [Function.comp_apply, hv, hw, pos, Option.elim] at h
    · rfl
    · obtain ⟨q1, q2, q3, q4⟩ := pw j l hw
      fin_cases j <;> simp at * <;> omega
    · obtain ⟨q1, q2, q3, q4⟩ := pv i k hv
      fin_cases i <;> simp at * <;> omega
    · obtain ⟨q1, q2, q3, q4⟩ := pv i k hv
      obtain ⟨p1, p2, p3, p4⟩ := pw j l hw
      fin_cases i <;> fin_cases j <;> simp at * <;> omega
  have hrange : ∀ i, (∃ v, (pos ∘ κ) v = i) ↔ i < 4 + r := fun i => by
    constructor
    · rintro ⟨v, rfl⟩
      have pv := hP v
      rcases hv : κ v with _ | ⟨j, k⟩ <;> simp only [Function.comp_apply, hv, pos, Option.elim]
      · omega
      · obtain ⟨q1, q2, q3, q4⟩ := pv j k hv
        fin_cases j <;> simp at q2 q3 q4 ⊢ <;> omega
    · intro hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ 2 + r) ∨ i = 3 + r) with
        rfl | rfl | rfl | ⟨hi1, hi2⟩ | rfl
      · obtain ⟨v, hv⟩ := h1'
        exact ⟨v, by simp [pos, hv]⟩
      · exact ⟨a 1, by simp [pos, hκ.first 1]⟩
      · exact ⟨c, by simp [pos, hκ.center]⟩
      · obtain ⟨v, hv⟩ := (hr (i - 2) (by omega)).2 (by omega)
        exact ⟨v, by simp [pos, hv]; omega⟩
      · exact ⟨a 0, by simp [pos, hκ.first 0]⟩
  have hB := hκ.eq_of_pos symm loopless simple P hP (twigAdj 2 (3 + r)) (twigAdj_le_one _ _)
    pos (fun k l hk hl => by
      rcases k with _ | ⟨i, k⟩ <;> rcases l with _ | ⟨j, l⟩ <;>
        simp only [SpiderAdj, pos, Option.elim, twigAdj]
      · simp; omega
      · obtain ⟨q1, q2, q3, q4⟩ := hl j l rfl
        fin_cases j <;> simp at q2 q3 q4 ⊢ <;> omega
      · obtain ⟨q1, q2, q3, q4⟩ := hk i k rfl
        fin_cases i <;> simp at q2 q3 q4 ⊢ <;> omega
      · obtain ⟨q1, q2, q3, q4⟩ := hk i k rfl
        obtain ⟨p1, p2, p3, p4⟩ := hl j l rfl
        fin_cases i <;> fin_cases j <;> simp at q2 q3 q4 p2 p3 p4 ⊢ <;> omega)
  have hiso := iso_of_nat_range (pos ∘ κ) hinj hB hrange
  rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl
  · exact .inr (.inr (.inl hiso))
  · exact .inr (.inr (.inr (.inl hiso)))
  · exact .inr (.inr (.inr (.inr hiso)))

variable (conn : (support A).Connected) (hN : NormLE A 2)
include conn hN

omit simple in
/-- Three arms of two edges each: `Ẽ₆`. -/
theorem extended_of_two_two_two (hκ : Spider (support A) c a κ) (h : ∀ i, Reaches κ i 2) :
    Extended A := by
  obtain ⟨f, hf⟩ := hκ.exists_embedding symm loopless (onFin tripodAdj 7)
    (fun i j => tripodAdj_le_one i j)
    ![some (0, 2), some (0, 1), none, some (1, 1), some (1, 2), some (2, 1), some (2, 2)]
    (by decide)
    (fun i => by
      fin_cases i
      exacts [h 0, hκ.reaches_one 0, ⟨c, hκ.center⟩, hκ.reaches_one 1, h 1, hκ.reaches_one 2,
        h 2])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [onFin, tripodAdj, SpiderAdj])
  exact .inr (.inr (.inl (superharmonic_tripod.iso symm conn hN f hf)))

omit simple in
/-- Arms of `1`, `3` and `3` edges: `Ẽ₇`. -/
theorem extended_of_one_three_three (hκ : Spider (support A) c a κ) (h1 : Reaches κ 1 3)
    (h2 : Reaches κ 2 3) : Extended A := by
  obtain ⟨f, hf⟩ := hκ.exists_embedding symm loopless (onFin (twigAdj 3 7) 8)
    (fun i j => twigAdj_le_one _ _ i j)
    ![some (1, 3), some (1, 2), some (1, 1), none, some (2, 1), some (2, 2), some (2, 3),
      some (0, 1)]
    (by decide)
    (fun i => by
      fin_cases i
      exacts [h1, hκ.reaches_of_le h1 (l := 2) (by omega) (by omega), hκ.reaches_one 1,
        ⟨c, hκ.center⟩, hκ.reaches_one 2, hκ.reaches_of_le h2 (l := 2) (by omega) (by omega),
        h2, hκ.reaches_one 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [onFin, twigAdj, SpiderAdj])
  exact .inr (.inr (.inr (.inl (superharmonic_twig_three.iso symm conn hN f hf))))

omit simple in
/-- Arms of `1`, `2` and `5` edges: `Ẽ₈`. -/
theorem extended_of_one_two_five (hκ : Spider (support A) c a κ) (h1 : Reaches κ 1 2)
    (h2 : Reaches κ 2 5) : Extended A := by
  obtain ⟨f, hf⟩ := hκ.exists_embedding symm loopless (onFin (twigAdj 2 8) 9)
    (fun i j => twigAdj_le_one _ _ i j)
    ![some (1, 2), some (1, 1), none, some (2, 1), some (2, 2), some (2, 3), some (2, 4),
      some (2, 5), some (0, 1)]
    (by decide)
    (fun i => by
      fin_cases i
      exacts [h1, hκ.reaches_one 1, ⟨c, hκ.center⟩, hκ.reaches_one 2,
        hκ.reaches_of_le h2 (l := 2) (by omega) (by omega),
        hκ.reaches_of_le h2 (l := 3) (by omega) (by omega),
        hκ.reaches_of_le h2 (l := 4) (by omega) (by omega), h2, hκ.reaches_one 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [onFin, twigAdj, SpiderAdj])
  exact .inr (.inr (.inr (.inr (superharmonic_twig_two.iso symm conn hN f hf))))

/-- The three arms when the first has one edge and the second at most two. -/
theorem classify_of_short_medium (hκ : Spider (support A) c a κ) (h0 : ¬ Reaches κ 0 2)
    (h1 : ¬ Reaches κ 1 3) : Finite A ∨ Extended A ∨ Infinite A := by
  by_cases h12 : Reaches κ 1 2
  · by_cases h22 : Reaches κ 2 2
    · by_cases h25 : Reaches κ 2 5
      · exact .inr (.inl (extended_of_one_two_five symm loopless conn hN hκ h12 h25))
      · exact .inl (finite_of_one_two symm loopless simple hκ h0 h1 h12 h22 h25)
    · refine (finite_or_infinite_of_short_short symm loopless simple
        (hκ.relabel (Equiv.swap 1 2)) ?_ ?_).imp_right .inr <;>
        rw [reaches_relabel, Equiv.symm_swap]
      · rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      · rwa [Equiv.swap_apply_left]
  · exact (finite_or_infinite_of_short_short symm loopless simple hκ h0 h12).imp_right .inr

/-- The three arms of the single branch vertex of a tree of norm at most two. -/
theorem classify_of_three_arms (hκ : Spider (support A) c a κ) :
    Finite A ∨ Extended A ∨ Infinite A := by
  by_cases hall : ∀ i, Reaches κ i 2
  · exact .inr (.inl (extended_of_two_two_two symm loopless conn hN hκ hall))
  obtain ⟨i, hi⟩ := not_forall.1 hall
  have hκ' := hκ.relabel (Equiv.swap 0 i)
  have h0 : ¬ Reaches (fun v => (κ v).map (Prod.map (Equiv.swap 0 i) id)) 0 2 := by
    rwa [reaches_relabel, Equiv.symm_swap, Equiv.swap_apply_left]
  generalize (fun v => (κ v).map (Prod.map (Equiv.swap 0 i) id)) = κ' at hκ' h0
  by_cases h13 : Reaches κ' 1 3
  · by_cases h23 : Reaches κ' 2 3
    · exact .inr (.inl (extended_of_one_three_three symm loopless conn hN hκ' h13 h23))
    · refine classify_of_short_medium symm loopless simple conn hN
        (hκ'.relabel (Equiv.swap 1 2)) ?_ ?_ <;> rw [reaches_relabel, Equiv.symm_swap]
      · rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      · rwa [Equiv.swap_apply_left]
  · exact classify_of_short_medium symm loopless simple conn hN hκ' h0 h13

end ThreeArms

end SmallNormGraph
