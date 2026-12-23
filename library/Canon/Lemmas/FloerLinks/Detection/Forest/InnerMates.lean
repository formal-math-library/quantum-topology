/-
Lemmas only: the inner points of a square refined nine times, after bumps, are paired.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Share

/-!
# Mates inside a square with bumps

A template leaves the inner points paired along its path, apart from its pairs and its bumps.  The
nine points raised on a spot and the diagonal neighbour of its centre below form five pairs: the
neighbour goes up, the others pair along the raised ring and from its centre.  So for every even
choice of single points the inner share is paired
(`FloerLinks.Detection.exists_innerMates`).
-/

namespace FloerLinks.Detection

/-- Disjoint paired sets along a list make a paired set. -/
theorem hasMates_list {α β : Type*} {R : α → α → Prop} (f : β → Set α) {l : List β}
    (h : ∀ b ∈ l, HasMates R (f b)) (hd : l.Pairwise fun a b => Disjoint (f a) (f b)) :
    HasMates R {x | ∃ b ∈ l, x ∈ f b} := by
  induction l with
  | nil => exact ⟨id, fun p hp => by simp at hp⟩
  | cons a l ih =>
    obtain ⟨ha, hd⟩ := List.pairwise_cons.1 hd
    have e : {x | ∃ b ∈ a :: l, x ∈ f b} = f a ∪ {x | ∃ b ∈ l, x ∈ f b} := by
      ext x
      simp
    rw [e]
    exact (h a (by simp)).union (ih (fun b hb => h b (by simp [hb])) hd)
      (Set.disjoint_left.2 fun x hx ⟨b, hb, hx'⟩ => Set.disjoint_left.1 (ha b hb) hx hx')

/-- The points that a bump pairs among themselves: the nine raised and the diagonal neighbour of
the centre. -/
def bumpBlock (c d : ℕ × ℕ) : Set ((ℕ × ℕ) × Bool) :=
  {x | (x.2 = true ∧ x.1 ∈ spotPoints (c.1 - 1, c.2 - 1)) ∨ x = (d, false)}

/-- **A bump is paired.** -/
theorem hasMates_bumpBlock (B : List (ℕ × ℕ)) {c d : ℕ × ℕ}
    (hB : (c.1 - 1, c.2 - 1) ∈ B) (h₁ : 1 ≤ c.1) (h₂ : 1 ≤ c.2)
    (hd₁ : d.1 + 1 = c.1 ∨ d.1 = c.1 + 1) (hd₂ : d.2 + 1 = c.2 ∨ d.2 = c.2 + 1) :
    HasMates (ArePointNeighbours B) (bumpBlock c d) := by
  obtain ⟨cx, cy⟩ := c
  obtain ⟨dx, dy⟩ := d
  simp only at h₁ h₂ hd₁ hd₂ hB
  have hmem : ∀ x y, (x, y) ∈ spotPoints (cx - 1, cy - 1) ↔
      cx ≤ x + 1 ∧ x ≤ cx + 1 ∧ cy ≤ y + 1 ∧ y ≤ cy + 1 := fun x y => by
    simp only [spotPoints, Finset.mem_product, Finset.mem_Icc]
    omega
  -- the corners opposite the diagonal neighbour
  set ex := 2 * cx - dx with hex
  set ey := 2 * cy - dy with hey
  have up : ∀ p q : ℕ × ℕ, p ∈ spotPoints (cx - 1, cy - 1) → q ∈ spotPoints (cx - 1, cy - 1) →
      IsGridStep p q → HasMates (ArePointNeighbours B) {(p, true), (q, true)} := fun p q hp hq h =>
    hasMates_pair (fun e => by
        obtain rfl := congrArg Prod.fst e
        simp only [IsGridStep] at h
        omega)
      (.inl ⟨rfl, h, fun _ => ⟨_, hB, hp, hq⟩⟩) (.inl ⟨rfl, h.symm, fun _ => ⟨_, hB, hq, hp⟩⟩)
  have hdm : (dx, dy) ∈ spotPoints (cx - 1, cy - 1) := (hmem _ _).2 (by omega)
  have h0 : HasMates (ArePointNeighbours B) {((dx, dy), false), ((dx, dy), true)} :=
    hasMates_pair (by simp) (.inr ⟨by simp, rfl, _, hB, hdm⟩) (.inr ⟨by simp, rfl, _, hB, hdm⟩)
  have hc := up (cx, cy) (cx, dy) ((hmem _ _).2 (by omega)) ((hmem _ _).2 (by omega))
    (by simp only [IsGridStep, true_and]; omega)
  have h3 := up (dx, cy) (dx, ey) ((hmem _ _).2 (by omega)) ((hmem _ _).2 (by omega))
    (by simp only [IsGridStep, true_and]; omega)
  have h4 := up (cx, ey) (ex, ey) ((hmem _ _).2 (by omega)) ((hmem _ _).2 (by omega))
    (by simp only [IsGridStep, true_and]; omega)
  have h5 := up (ex, cy) (ex, dy) ((hmem _ _).2 (by omega)) ((hmem _ _).2 (by omega))
    (by simp only [IsGridStep, true_and]; omega)
  have e : bumpBlock (cx, cy) (dx, dy) =
      {((dx, dy), false), ((dx, dy), true)} ∪ {((cx, cy), true), ((cx, dy), true)} ∪
        {((dx, cy), true), ((dx, ey), true)} ∪ {((cx, ey), true), ((ex, ey), true)} ∪
        {((ex, cy), true), ((ex, dy), true)} := by
    refine Set.ext fun ⟨⟨x, y⟩, z⟩ => ⟨?_, ?_⟩
    · rintro (⟨rfl : z = true, h⟩ | h)
      · obtain ⟨g₁, g₂, g₃, g₄⟩ := (hmem x y).1 h
        have hx : x = dx ∨ x = cx ∨ x = ex := by omega
        have hy : y = dy ∨ y = cy ∨ y = ey := by omega
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
      · simp [h]
    · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
      rintro (h | h | h | h | h | h | h | h | h | h) <;> rw [h]
      · exact .inr rfl
      all_goals exact .inl ⟨rfl, (hmem _ _).2 (by omega)⟩
  have nmem : ∀ {a b p q : ℕ × ℕ}, p ≠ a → q ≠ a → p ≠ b → q ≠ b →
      Disjoint ({(a, true), (b, true)} : Set ((ℕ × ℕ) × Bool)) {(p, true), (q, true)} :=
    fun h₁ h₂ h₃ h₄ => by simp [h₁, h₂, h₃, h₄]
  have nmem₀ : ∀ {a p q : ℕ × ℕ}, p ≠ a → q ≠ a →
      Disjoint ({(a, false), (a, true)} : Set ((ℕ × ℕ) × Bool)) {(p, true), (q, true)} :=
    fun h₁ h₂ => by simp [h₁, h₂]
  have ne : ∀ {a b x y : ℕ}, a ≠ x ∨ b ≠ y → (a, b) ≠ (x, y) := fun h e => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp at h
  rw [e]
  refine (((h0.union hc ?_).union h3 ?_).union h4 ?_).union h5 ?_ <;>
    (try simp only [Set.disjoint_union_left])
  · exact nmem₀ (ne (by omega)) (ne (by omega))
  · exact ⟨nmem₀ (ne (by omega)) (ne (by omega)),
      nmem (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega))⟩
  · exact ⟨⟨nmem₀ (ne (by omega)) (ne (by omega)),
      nmem (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega))⟩,
      nmem (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega))⟩
  · exact ⟨⟨⟨nmem₀ (ne (by omega)) (ne (by omega)),
      nmem (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega))⟩,
      nmem (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega))⟩,
      nmem (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega))⟩

/-- Single points are inner points. -/
theorem mem_boardPoints_of_mem_singlePoints {d : Fin 4 → Option (Fin 4)} {p : ℕ × ℕ}
    (h : p ∈ singlePoints d) : p ∈ boardPoints := by
  simp only [singlePoints, List.mem_flatMap, List.mem_finRange, true_and, Option.mem_toList,
    Option.map_eq_some_iff] at h
  obtain ⟨i, v, -, rfl⟩ := h
  match i with
  | 0 | 1 | 2 | 3 =>
    have := v.isLt
    simp only [sideInward, boardPoints, Set.mem_ofPred_eq]
    omega

/-- **The inner share is paired** by some bumps, two steps inside and apart, for every even choice
of single points. -/
theorem exists_innerMates (d : Fin 4 → Option (Fin 4)) (heven : (singlePoints d).length % 2 = 0) :
    ∃ B : List (ℕ × ℕ), (∀ b ∈ B, IsInnerSpot 9 b) ∧ B.Pairwise AreApart ∧
      HasMates (ArePointNeighbours B) (innerShare d B) := by
  obtain ⟨T, -, hT, halt⟩ := exists_boardTemplate d heven
  have hnd : (singlePoints d ++ T.extra).Nodup := halt.2.2.of_map _
  have hpath := T.hasMates hT (fun p hp => mem_boardPoints_of_mem_singlePoints hp) halt
  obtain ⟨hb, hd, hap⟩ := hT
  obtain ⟨-, hne, hdis⟩ := List.nodup_append.1 hnd
  obtain ⟨hdist, hpair⟩ := List.nodup_flatMap.1 hne
  obtain ⟨hpb, hpd, hpbd⟩ := List.pairwise_append.1 hpair
  set B := T.bumps.map fun b => (b.1.1 - 1, b.1.2 - 1) with hBdef
  refine ⟨B, ?_, ?_, ?_⟩
  · intro _ h
    obtain ⟨b, hm, rfl⟩ := List.mem_map.1 h
    have := hb b hm
    simp only [IsInnerSpot]
    omega
  · refine List.pairwise_map.2 (hap.imp_of_mem fun {b b'} hm hm' h => ?_)
    have := hb b hm
    have := hb b' hm'
    simp only [AreApart]
    omega
  have hsplit : innerShare d B =
      ((fun p => (p, false)) '' (boardPoints \ {p | p ∈ singlePoints d ++ T.extra}) ∪
        {x | ∃ b ∈ T.dominoes, x ∈ ({(b.1, false), (b.2, false)} : Set _)}) ∪
        {x | ∃ b ∈ T.bumps, x ∈ bumpBlock b.1 b.2} := by
    have hcentre : ∀ b ∈ T.bumps, (b.1.1 - 1 + 1, b.1.2 - 1 + 1) = b.1 := fun b hm => by
      have := hb b hm
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    ext ⟨p, z⟩
    cases z
    · constructor
      · rintro (⟨h, -⟩ | ⟨-, hp, hs, hc⟩)
        · simp at h
        by_cases he : p ∈ T.extra
        · obtain ⟨b, hm, hpb⟩ := List.mem_flatMap.1 he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
          rcases List.mem_append.1 hm with hm | hm
          · rcases hpb with rfl | rfl
            · exact absurd (hcentre b hm).symm (hc _ (List.mem_map.2 ⟨b, hm, rfl⟩))
            · exact .inr ⟨b, hm, .inr rfl⟩
          · exact .inl (.inr ⟨b, hm, hpb.imp (fun e => by rw [e]) fun e => by rw [e]; rfl⟩)
        · exact .inl (.inl ⟨p, ⟨hp, fun h => (List.mem_append.1 h).elim hs he⟩, rfl⟩)
      · intro h
        have hin : ∀ b ∈ T.bumps ++ T.dominoes, ∀ q, q = b.1 ∨ q = b.2 → q ∈ T.extra :=
          fun b hm q hq => List.mem_flatMap.2 ⟨b, hm, by simpa using hq⟩
        refine .inr ⟨rfl, ?_⟩
        obtain (⟨q, ⟨hq, hn⟩, e⟩ | ⟨b, hm, hpb⟩) | ⟨b, hm, hpb⟩ := h
        · obtain rfl := congrArg Prod.fst e
          refine ⟨hq, fun h => hn (List.mem_append_left _ h), fun c hc e => hn ?_⟩
          obtain ⟨b, hm, rfl⟩ := List.mem_map.1 hc
          exact List.mem_append_right _ (hin b (List.mem_append_left _ hm) _
            (.inl (e.trans (hcentre b hm))))
        · have hpb' : p = b.1 ∨ p = b.2 := hpb.imp (congrArg Prod.fst) (congrArg Prod.fst)
          obtain ⟨-, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈⟩ := hd b hm
          refine ⟨hpb'.elim (fun e => e ▸ ⟨g₁, g₂, g₃, g₄⟩) fun e => e ▸ ⟨g₅, g₆, g₇, g₈⟩,
            fun h => hdis _ h _ (hin b (List.mem_append_right _ hm) _ hpb') rfl, fun c hc e => ?_⟩
          obtain ⟨b', hm', rfl⟩ := List.mem_map.1 hc
          exact hpbd b' hm' b hm (List.mem_cons_self) (by
            rw [← hcentre b' hm', ← e]
            simpa using hpb')
        · rcases hpb with ⟨h, -⟩ | e
          · simp at h
          obtain rfl : p = b.2 := congrArg Prod.fst e
          have := hb b hm
          refine ⟨by simp only [boardPoints, Set.mem_ofPred_eq]; omega,
            fun h => hdis _ h _ (hin b (List.mem_append_left _ hm) _ (.inr rfl)) rfl,
            fun c hc e => ?_⟩
          obtain ⟨b', hm', rfl⟩ := List.mem_map.1 hc
          rw [hcentre b' hm'] at e
          by_cases hbb : b = b'
          · subst hbb
            obtain ⟨-, -, -, -, k₅, -⟩ := hb b hm
            have he : b.2.1 = b.1.1 := congrArg Prod.fst e
            omega
          · have : Std.Symm (Function.onFun List.Disjoint
                fun b : (ℕ × ℕ) × (ℕ × ℕ) => [b.1, b.2]) := ⟨fun _ _ h => h.symm⟩
            exact (hpb.forall hm hm' hbb)
              (show b.2 ∈ [b.1, b.2] by simp) (List.mem_cons.2 (.inl e))
    · simp [innerShare, bumpBlock, B]
  rw [hsplit]
  refine ((hpath.imageOn (fun _ _ _ _ h => congrArg Prod.fst h)
      fun p _ q _ h => .inl ⟨rfl, h, nofun⟩).union (hasMates_list _ (fun b hm => ?_) ?_) ?_).union
    (hasMates_list _ (fun b hm => ?_) ?_) ?_
  · refine hasMates_pair (fun e => ?_) (.inl ⟨rfl, (hd b hm).1, nofun⟩)
      (.inl ⟨rfl, (hd b hm).1.symm, nofun⟩)
    exact (by simpa using hdist b (List.mem_append_right _ hm) : ¬b.1 = b.2) (congrArg Prod.fst e)
  · refine hpd.imp fun {b b'} h => Set.disjoint_left.2 fun x hx hx' => ?_
    exact h (show x.1 ∈ [b.1, b.2] by rcases hx with rfl | rfl <;> simp)
      (by rcases hx' with rfl | rfl <;> simp)
  · rw [Set.disjoint_left]
    rintro _ ⟨q, ⟨-, hn⟩, rfl⟩ ⟨b, hm, h⟩
    refine hn (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, List.mem_append_right _ hm, ?_⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact h.imp (congrArg Prod.fst) (congrArg Prod.fst)
  · obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hb b hm
    exact hasMates_bumpBlock B (List.mem_map.2 ⟨b, hm, rfl⟩) (by omega) (by omega) k₅ k₆
  · refine (hpb.and hap).imp_of_mem fun {b b'} hm hm' h => Set.disjoint_left.2 ?_
    have := hb b hm
    have := hb b' hm'
    rintro x (⟨hz, hx⟩ | rfl) (⟨hz', hx'⟩ | hx')
    · simp only [spotPoints, Finset.mem_product, Finset.mem_Icc] at hx hx'
      omega
    · simp [hx'] at hz
    · simp at hz'
    · exact h.1 (show b.2 ∈ [b.1, b.2] by simp)
        (List.mem_cons.2 (.inr (List.mem_singleton.2 (congrArg Prod.fst hx'))))
  · rw [Set.disjoint_left]
    rintro x (⟨q, ⟨-, hn⟩, rfl⟩ | ⟨b, hm, hx⟩) ⟨b', hm', hx'⟩ <;>
      rcases hx' with ⟨hz, -⟩ | hx'
    · simp at hz
    · exact hn (List.mem_append_right _ (List.mem_flatMap.2
        ⟨b', List.mem_append_left _ hm',
          List.mem_cons.2 (.inr (List.mem_singleton.2 (congrArg Prod.fst hx')))⟩))
    · rcases hx with rfl | rfl <;> simp at hz
    · exact hpbd b' hm' b hm (show x.1 ∈ [b'.1, b'.2] by simp [hx'])
        (by rcases hx with rfl | rfl <;> simp)

end FloerLinks.Detection
