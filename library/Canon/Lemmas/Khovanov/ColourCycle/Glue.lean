/-
Single crossings are pieces and checked unions of pieces are pieces.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Piece

/-!
# Gluing pieces

* `KhovanovB.ColourCycle.isPiece_leaf`: a single crossing with its two smoothings is a piece.
* `KhovanovB.ColourCycle.isPiece_node`: a union that passes the checks is a piece.
-/

namespace KhovanovB

namespace ColourCycle

open Equiv

variable {N : ℕ} [NeZero N] {π : (ℕ → Bool) → Perm (Fin N)}

/-- The layer of a single crossing with the pairings of its two smoothings. -/
def leafLayer (c : ℕ) (t0 t1 : List (ℕ × ℕ)) : Layer where
  size := 2
  checked := 2
  delta := 1
  store := .fork (.tip ⟨t0, 0, 0, [], [(1, ⟨[(2 * c, 2 * c + 1)], [(1, [])]⟩)]⟩)
    (.tip ⟨t1, 1, 1, [], []⟩)

/-- The chains of a single crossing. -/
noncomputable def leafValue (c g : ℕ) (s : ℕ → Bool) (_κ : Fin N → Bool) : ℂ :=
  if g < 2 ∧ s c = (g == 1) then 1 else 0

/-- The check of a single crossing. -/
def leafOK (N c : ℕ) (t0 t1 : List (ℕ × ℕ)) : Bool :=
  decide (2 * c + 1 < N) && carriesBool t0 [(2 * c, 2 * c + 1)] t1 &&
    ((t0 ++ t1).all fun q => q.1 == 2 * c || q.1 == 2 * c + 1)

/-- **A single crossing is a piece.** -/
theorem isPiece_leaf {c : ℕ} {t0 t1 : List (ℕ × ℕ)} (h : leafOK N c t0 t1 = true)
    (hπ : ∀ s, ∀ x ∈ crossingPoints [c],
      π s (point N x) = point N (follow (if s c then t1 else t0) x)) :
    IsPiece π [c] (leafLayer c t0 t1) (leafValue c) := by
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.mem_append] at h
  obtain ⟨⟨hlt, hcar⟩, hkeys⟩ := h
  have hgen0 : (leafLayer c t0 t1).gen 0 =
      ⟨t0, 0, 0, [], [(1, ⟨[(2 * c, 2 * c + 1)], [(1, [])]⟩)]⟩ := rfl
  have hgen1 : (leafLayer c t0 t1).gen 1 = ⟨t1, 1, 1, [], []⟩ := rfl
  have hbig : ∀ g, 2 ≤ g → (leafLayer c t0 t1).gen g = blankGenerator := fun g hg =>
    Layer.gen_of_le hg
  have hmem : ∀ x, x = 2 * c ∨ x = 2 * c + 1 → x ∈ crossingPoints [c] := fun x hx => by
    simp [crossingPoints, hx]
  refine ⟨?_, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [crossingPoints] at hx
    omega
  · intro g s s' hs
    funext κ
    simp only [leafValue, hs c (List.mem_singleton_self c)]
  · intro g q hq
    rcases (show g = 0 ∨ g = 1 ∨ 2 ≤ g by omega) with rfl | rfl | hg
    · rw [hgen0] at hq
      exact hmem _ (hkeys q (Or.inl hq))
    · rw [hgen1] at hq
      exact hmem _ (hkeys q (Or.inr hq))
    · rw [hbig g hg] at hq
      simp [blankGenerator] at hq
  · intro g hg t ht
    change g < 2 at hg
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
    · rw [hgen0] at ht ⊢
      simp only [List.mem_singleton] at ht
      subst ht
      rw [hgen1]
      exact carries_of_carriesBool hcar
    · rw [hgen1] at ht
      simp at ht
  · intro g hg s hne
    change g < 2 at hg
    obtain ⟨κ, hκ⟩ := Function.ne_iff.1 hne
    simp only [leafValue, Pi.zero_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hκ
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
    · simp [hgen0, hκ.2]
    · simp [hgen1, hκ.2]
  · intro g hg s κ _
    change g < 2 at hg
    show ((1 : ℤ) : ℂ) * _ = _
    rw [Int.cast_one, one_mul]
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
    · simp only [hgen0, edgeSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        mul_zero, add_zero, leafValue, Coefficient.value, monValue, List.prod_cons, List.prod_nil,
        mul_one, Int.cast_one, Function.update_self]
      cases s c <;> simp
    · simp [hgen1, edgeSum, leafValue]
  · intro g hg s
    change g < 2 at hg
    by_cases hs : s c = (g == 1)
    · right
      intro e he
      refine ⟨1, fun z _ => rfl, fun x hx => ?_, fun M v hv => ?_⟩
      · rw [mul_one, he x hx, hπ s x hx, hs]
        rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> simp [hgen0, hgen1]
      · have hz : M + ((leafLayer c t0 t1).gen g).deg - ([c].countP s : ℕ) = M := by
          rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;>
            simp [hgen0, hgen1, hs]
        rw [mul_one, hz]
        convert hv using 1
        funext κ
        simp [leafValue, hg, hs]
    · left
      funext κ
      simp [leafValue, hs]

variable {La Lb : List ℕ} {A B T : Layer}
  {va vb : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ}

omit [NeZero N] in
/-- The points of crossings that are listed once lie in one part. -/
theorem crossingPoints_disjoint {La Lb : List ℕ} (h : (La ++ Lb).Nodup) {x : ℕ}
    (hx : x ∈ crossingPoints La) : x ∉ crossingPoints Lb := fun hy =>
  (List.nodup_append.1 h).2.2 _ (mem_crossingPoints.1 hx) _ (mem_crossingPoints.1 hy) rfl

/-- A list of transpositions of points of some crossings moves only these points. -/
theorem supportedOn_swapsPerm {L : List ℕ} : ∀ {l : List (ℕ × ℕ)},
    (∀ q ∈ l, q.1 ∈ crossingPoints L ∧ q.2 ∈ crossingPoints L) →
    SupportedOn L (swapsPerm N l) := by
  intro l
  induction l with
  | nil => exact fun _ z _ => rfl
  | cons q l ih =>
    intro h z hz
    have e : swapsPerm N (q :: l) z =
        swap (point N q.1) (point N q.2) (swapsPerm N l z) := by
      simp [swapsPerm, Perm.mul_apply]
    rw [e, ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) z hz]
    exact swap_apply_of_ne_of_ne (fun e => hz _ (h q List.mem_cons_self).1 e.symm)
      (fun e => hz _ (h q List.mem_cons_self).2 e.symm)

/-- A permutation that moves only some points maps these points to each other. -/
theorem SupportedOn.exists_point {L : List ℕ} {σ : Perm (Fin N)} (h : SupportedOn L σ)
    {x : ℕ} (hx : x ∈ crossingPoints L) : ∃ y ∈ crossingPoints L, σ (point N x) = point N y := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h1 := h (σ (point N x)) fun y hy e => hne y hy e.symm
  exact hne x hx (σ.injective h1)

/-- A permutation that moves only the points of one part fixes those of the other. -/
theorem SupportedOn.apply_point {La Lb : List ℕ} {σ : Perm (Fin N)} (h : SupportedOn La σ)
    (hla : ∀ x ∈ crossingPoints La, x < N) (hlb : ∀ x ∈ crossingPoints Lb, x < N)
    (hd : ∀ x ∈ crossingPoints La, x ∉ crossingPoints Lb)
    {x : ℕ} (hx : x ∈ crossingPoints Lb) : σ (point N x) = point N x :=
  h _ fun y hy e => hd y hy (point_injective (hla y hy) (hlb x hx) e ▸ hx)

/-- The points of a concatenation. -/
theorem mem_crossingPoints_append {La Lb : List ℕ} {x : ℕ} :
    x ∈ crossingPoints (La ++ Lb) ↔ x ∈ crossingPoints La ∨ x ∈ crossingPoints Lb := by
  simp [mem_crossingPoints]

omit [NeZero N] in
/-- The colours of the pairs of an invariant table agree. -/
theorem TableInvariant.eq_of_mem {t : List (ℕ × ℕ)} {k : ℕ → Bool} (h : TableInvariant t k)
    {p : ℕ × ℕ} (hp : p ∈ tablePairs t) : k p.1 = k p.2 := by
  simp only [tablePairs, mapOnto_eq, List.append_nil, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact (h q.1).symm

/-- The value of a product. -/
noncomputable def productValue (va vb : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ) (s : ℕ → Bool)
    (κ : Fin N → Bool) (p : Product) : ℂ :=
  summandValue (onNumbers κ) p.2 * (va p.1.1 s κ * vb p.1.2 s κ)

/-- The sum of a pointwise equal map of a flattened list. -/
theorem sum_flatMap_map {β γ δ : Type*} (r : List β) (f : β → List γ) (G : β → γ → δ)
    (w : δ → ℂ) :
    ((r.flatMap fun t => (f t).map (G t)).map w).sum =
      (r.map fun t => ((f t).map fun u => w (G t u)).sum).sum := by
  induction r with
  | nil => simp
  | cons t r ih => simp [List.flatMap_cons, List.map_map, Function.comp_def, ih]

variable (ha : IsPiece π La A va) (hb : IsPiece π Lb B vb)
  (hs : structureOK N T A B La Lb = true)

include ha hb hs

omit [NeZero N] ha hb in
/-- The facts that the check of the structure gives for all generators. -/
theorem structure_spec :
    (La ++ Lb).Nodup ∧ T.checked ≤ T.size ∧ T.delta ≠ 0 ∧
      (∀ g, ∀ q ∈ (T.gen g).tab, q.1 ∈ crossingPoints (La ++ Lb)) ∧
      (∀ g, ∀ t ∈ (T.gen g).inc,
        Carries (T.gen g).tab t.2.2.flips ((A.gen t.1).tab ++ (B.gen t.2.1).tab)) ∧
      ∀ g < T.checked, checkedOK N T A B (crossingMask La) (crossingMask Lb) g = true := by
  simp only [structureOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.all_eq_true, List.mem_range] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  refine ⟨h1, h2, h3, fun g q hq => ?_, fun g t ht => ?_, h5⟩
  · by_cases hg : g < T.size
    · have h := h4 g hg
      simp only [generatorOK, Bool.and_eq_true, allOf_eq_true] at h
      have h6 := h.1 q hq
      rw [bit_lor, Bool.or_eq_true, bit_crossingMask, bit_crossingMask] at h6
      exact mem_crossingPoints.2 (List.mem_append.2 h6)
    · simp [Layer.gen_of_le (not_lt.1 hg), blankGenerator] at hq
  · by_cases hg : g < T.size
    · have h := h4 g hg
      simp only [generatorOK, Bool.and_eq_true, allOf_eq_true] at h
      have h7 := carries_of_carriesBool (h.2 t ht)
      rwa [mapOnto_eq, List.map_id] at h7
    · simp [Layer.gen_of_le (not_lt.1 hg), blankGenerator] at ht

/-- The products with nonzero coefficients see invariant pairings of both factors. -/
theorem invariant_of_mem_products {g : ℕ} (hg : g < T.checked) {κ : Fin N → Bool}
    (hinv : TableInvariant (T.gen g).tab (onNumbers κ)) {p : Product} (hp : p ∈ products T A B g)
    (hne : summandValue (onNumbers κ) p.2 ≠ 0) :
    TableInvariant (A.gen p.1.1).tab (onNumbers κ) ∧
      TableInvariant (B.gen p.1.2).tab (onNumbers κ) := by
  obtain ⟨hnd, -, -, -, hcar, hchk⟩ := structure_spec hs
  have hsplit : ∀ g', TableInvariant (T.gen g').tab (onNumbers κ) → ∀ t ∈ (T.gen g').inc,
      t.2.2.value (onNumbers κ) ≠ 0 →
      TableInvariant (A.gen t.1).tab (onNumbers κ) ∧
        TableInvariant (B.gen t.2.1).tab (onNumbers κ) :=
    fun g' hi t ht h0 => (hi.of_carries (hcar g' t ht) h0).split (ha.keys _) (hb.keys _)
      fun x hx => crossingPoints_disjoint hnd hx
  simp only [summandValue, ne_eq, mul_eq_zero, not_or] at hne
  obtain ⟨⟨-, h1⟩, h2⟩ := hne
  have hc := hchk g hg
  simp only [checkedOK, Bool.and_eq_true, allOf_eq_true, Nat.blt_eq] at hc
  simp only [products_eq, List.mem_append, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨t, ht, u, hu, rfl⟩ | ⟨t, ht, u, hu, rfl⟩ | ⟨u, hu, t, ht, rfl⟩
  · obtain ⟨i1, i2⟩ := hsplit g hinv t ht h1
    exact ⟨i1.of_carries (ha.carries _ (hc.1 t ht).1.1.1.1 u hu) h2, i2⟩
  · obtain ⟨i1, i2⟩ := hsplit g hinv t ht h1
    exact ⟨i1, i2.of_carries (hb.carries _ (hc.1 t ht).1.1.1.2 u hu) h2⟩
  · exact hsplit u.1 (hinv.of_carries (carries_of_carriesBool (hc.2 u hu).2) h1) t ht h2

/-- The products of a checked generator sum to zero. -/
theorem sum_products_eq_zero {g : ℕ} (hg : g < T.checked) {depth width : ℕ}
    (he : equationOK T A B depth width g = true) (s : ℕ → Bool) {κ : Fin N → Bool}
    (hinv : TableInvariant (T.gen g).tab (onNumbers κ)) :
    ((products T A B g).map (productValue va vb s κ)).sum = 0 := by
  set bk := (products T A B g).foldr
    (fun p t => Buckets.insert depth (p.1.1 * width + p.1.2) p t) Buckets.nil with hbk
  have he' : bk.all (groupOK (T.gen g).tab A B) = true := by
    rw [← he]
    unfold equationOK
    congr 1
    rw [hbk]
    induction products T A B g with
    | nil => rfl
    | cons p l ih =>
      rw [List.foldr_cons, ih]
      exact (force_eq (p.1.1 * width + p.1.2) (fun i => Buckets.insert depth i p _)).symm
  have hperm : ∀ l : List Product, ((l.foldr
      (fun p t => Buckets.insert depth (p.1.1 * width + p.1.2) p t) Buckets.nil).flatten).Perm l := by
    intro l
    induction l with
    | nil => simp [Buckets.flatten]
    | cons p l ih => exact (Buckets.flatten_insert _ _ _ _).trans (ih.cons p)
  rw [← ((hperm _).map _).sum_eq]
  have key : ∀ t : Buckets Product, t.all (groupOK (T.gen g).tab A B) = true →
      (∀ p ∈ t.flatten, p ∈ products T A B g) →
      (t.flatten.map (productValue va vb s κ)).sum = 0 := by
    intro t
    induction t with
    | nil => intro _ _; simp [Buckets.flatten]
    | fork l r hl hr =>
      intro h hm
      rw [Buckets.all_fork, Bool.and_eq_true] at h
      simp [Buckets.flatten,
        hl h.1 fun p hp => hm p (List.mem_append_left _ hp),
        hr h.2 fun p hp => hm p (List.mem_append_right _ hp)]
    | bucket l =>
      intro h hm
      simp only [Buckets.flatten] at hm ⊢
      cases l with
      | nil => simp
      | cons p l =>
        change groupOK (T.gen g).tab A B (p :: l) = true at h
        simp only [groupOK, force_eq, Bool.and_eq_true, allOf_eq_true, Nat.beq_eq, mapOnto_eq,
          List.map_id,
          List.append_nil] at h
        obtain ⟨hkey, hv⟩ := h
        have hfac : ((p :: l).map (productValue va vb s κ)).sum =
            (((p :: l).map Prod.snd).map (summandValue (onNumbers κ))).sum *
              (va p.1.1 s κ * vb p.1.2 s κ) := by
          rw [List.map_map, ← List.sum_map_mul_right]
          refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
          rcases List.mem_cons.1 hq with rfl | hq
          · rfl
          · simp [productValue, (hkey q hq).1, (hkey q hq).2]
        rw [hfac]
        by_cases h0 : ∀ q ∈ p :: l, summandValue (onNumbers κ) q.2 = 0
        · rw [List.sum_eq_zero, zero_mul]
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
          exact h0 q hq
        · simp only [not_forall] at h0
          obtain ⟨q, hq, hne⟩ := h0
          obtain ⟨i1, i2⟩ := invariant_of_mem_products ha hb hs hg hinv (hm q hq) hne
          have hq1 : q.1 = p.1 := by
            rcases List.mem_cons.1 hq with rfl | hq
            · rfl
            · exact Prod.ext (hkey q hq).1 (hkey q hq).2
          rw [hq1] at i1 i2
          rw [sum_value_eq_zero hv, zero_mul]
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hinv.eq_of_mem hx
          rcases List.mem_append.1 hx with hx | hx
          · exact i1.eq_of_mem hx
          · exact i2.eq_of_mem hx
  exact key bk he' fun p hp => (hperm _).mem_iff.1 hp

omit hs in
/-- The expanded generators depend on the state only at the crossings of the union. -/
theorem glue_congr (g : ℕ) (s s' : ℕ → Bool) (h : ∀ c ∈ La ++ Lb, s c = s' c) :
    glue T va vb g s = glue T va vb g s' := by
  funext κ
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [ha.congr t.1 s s' fun c hc => h c (List.mem_append_left _ hc),
    hb.congr t.2.1 s s' fun c hc => h c (List.mem_append_right _ hc)]

omit ha hb hs in
/-- A nonzero summand of an expanded generator. -/
theorem exists_of_glue_ne_zero {g : ℕ} {s : ℕ → Bool} (hne : glue T va vb g s ≠ 0) :
    ∃ t ∈ (T.gen g).inc, va t.1 s ≠ 0 ∧ vb t.2.1 s ≠ 0 := by
  by_contra h
  apply hne
  funext κ
  refine List.sum_eq_zero fun x hx => ?_
  simp only [List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  by_cases h1 : va t.1 s = 0
  · simp [h1]
  · by_cases h2 : vb t.2.1 s = 0
    · simp [h2]
    · exact absurd ⟨t, ht, h1, h2⟩ h

/-- **A union that passes the checks is a piece.** -/
theorem isPiece_node {depth width : ℕ}
    (he : ∀ g < T.checked, equationOK T A B depth width g = true) :
    IsPiece π (La ++ Lb) T (glue T va vb) := by
  obtain ⟨hnd, hcs, hδ, hkeys, hcar, hchk⟩ := structure_spec hs
  have hchk' : ∀ g < T.checked, ∀ t ∈ (T.gen g).inc, t.1 < A.checked ∧ t.2.1 < B.checked ∧
      (A.gen t.1).ones + (B.gen t.2.1).ones = (T.gen g).ones ∧
      (∀ q ∈ t.2.2.flips, (q.1 ∈ crossingPoints (La ++ Lb) ∧ q.2 ∈ crossingPoints (La ++ Lb)) ∧
        q.1 < N ∧ q.2 < N ∧ q.1 ≠ q.2) ∧
      ∀ r ∈ t.2.2.terms, (T.gen g).deg + (t.2.2.flips.length + 2 * r.2.length : ℕ) ≤
        (A.gen t.1).deg + (B.gen t.2.1).deg := by
    intro g hg t ht
    have h := hchk g hg
    simp only [checkedOK, Bool.and_eq_true, allOf_eq_true, decide_eq_true_eq, Nat.blt_eq,
      Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h.1 t ht
    refine ⟨h1, h2, h3, fun q hq => ?_, h5⟩
    obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := h4 q hq
    refine ⟨⟨?_, ?_⟩, q3, q4, fun e => by simp [e] at q5⟩
    · rw [bit_lor, Bool.or_eq_true, bit_crossingMask, bit_crossingMask] at q1
      exact mem_crossingPoints.2 (List.mem_append.2 q1)
    · rw [bit_lor, Bool.or_eq_true, bit_crossingMask, bit_crossingMask] at q2
      exact mem_crossingPoints.2 (List.mem_append.2 q2)
  have hd : ∀ x ∈ crossingPoints La, x ∉ crossingPoints Lb := fun x hx =>
    crossingPoints_disjoint hnd hx
  have hd' : ∀ x ∈ crossingPoints Lb, x ∉ crossingPoints La := fun x hx hy => hd x hy hx
  have hlt : ∀ x ∈ crossingPoints (La ++ Lb), x < N := fun x hx =>
    (mem_crossingPoints_append.1 hx).elim (ha.lt x) (hb.lt x)
  refine ⟨hlt, hδ, fun g s s' h => glue_congr ha hb g s s' h, hkeys, ?_, ?_, ?_, ?_⟩
  · intro g hg u hu
    have h := hchk g hg
    simp only [checkedOK, Bool.and_eq_true, allOf_eq_true, Nat.blt_eq] at h
    exact carries_of_carriesBool (h.2 u hu).2
  · intro g hg s hne
    obtain ⟨t, ht, h1, h2⟩ := exists_of_glue_ne_zero hne
    obtain ⟨c1, c2, c3, -, -⟩ := hchk' g hg t ht
    rw [List.countP_append, ha.ones _ c1 s h1, hb.ones _ c2 s h2, c3]
  · intro g hg s κ hinv
    have hzero := sum_products_eq_zero ha hb hs hg (he g hg) s hinv
    rw [products_eq, List.map_append, List.map_append, List.sum_append, List.sum_append,
      sum_flatMap_map, sum_flatMap_map, sum_flatMap_map] at hzero
    set k := onNumbers κ with hk
    have hsplit : ∀ t ∈ (T.gen g).inc, t.2.2.value k ≠ 0 →
        TableInvariant (A.gen t.1).tab k ∧ TableInvariant (B.gen t.2.1).tab k :=
      fun t ht h0 => (hinv.of_carries (hcar g t ht) h0).split (ha.keys _) (hb.keys _) hd
    have hA : ∀ t ∈ (T.gen g).inc,
        (((A.gen t.1).bd.map fun u => productValue va vb s κ
            ((u.1, t.2.1), (T.delta * B.delta, t.2.2, u.2))).sum) =
          (T.delta : ℂ) * (A.delta * B.delta) *
            (t.2.2.value k * edgeSum k La s (fun s' => va t.1 s' κ) * vb t.2.1 s κ) := by
      intro t ht
      by_cases h0 : t.2.2.value k = 0
      · rw [h0, zero_mul, zero_mul, mul_zero]
        refine List.sum_eq_zero fun x hx => ?_
        simp only [List.mem_map] at hx
        obtain ⟨u, -, rfl⟩ := hx
        simp [productValue, summandValue, ← hk, h0]
      · have heq := ha.equation _ (hchk' g hg t ht).1 s κ (hsplit t ht h0).1
        rw [← hk] at heq
        calc _ = (((A.gen t.1).bd.map fun u => u.2.value k * va u.1 s κ).map fun x =>
              (T.delta : ℂ) * B.delta * t.2.2.value k * vb t.2.1 s κ * x).sum := by
              rw [List.map_map]
              refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
              simp only [Function.comp_apply, productValue, summandValue, ← hk]
              push_cast
              ring
          _ = _ := by
              rw [List.sum_map_mul_left, List.map_id'', ← heq]
              · ring
              · exact fun _ => rfl
    have hB : ∀ t ∈ (T.gen g).inc,
        (((B.gen t.2.1).bd.map fun u => productValue va vb s κ
            ((t.1, u.1), ((if (A.gen t.1).ones % 2 == 0 then T.delta * A.delta
              else -(T.delta * A.delta)), t.2.2, u.2))).sum) =
          (T.delta : ℂ) * (A.delta * B.delta) *
            (t.2.2.value k * va t.1 s κ *
              ((-1) ^ La.countP s * edgeSum k Lb s (fun s' => vb t.2.1 s' κ))) := by
      intro t ht
      by_cases h0 : t.2.2.value k = 0 ∨ va t.1 s = 0
      · have hr : t.2.2.value k * va t.1 s κ = 0 := by
          rcases h0 with h0 | h0 <;> simp [h0]
        rw [hr, zero_mul, mul_zero]
        refine List.sum_eq_zero fun x hx => ?_
        simp only [List.mem_map] at hx
        obtain ⟨u, -, rfl⟩ := hx
        rcases h0 with h0 | h0 <;> simp [productValue, summandValue, ← hk, h0]
      · simp only [not_or] at h0
        have heq := hb.equation _ (hchk' g hg t ht).2.1 s κ (hsplit t ht h0.1).2
        rw [← hk] at heq
        have hones := ha.ones _ (hchk' g hg t ht).1 s h0.2
        have hsign : ((if (A.gen t.1).ones % 2 == 0 then T.delta * A.delta
            else -(T.delta * A.delta) : ℤ) : ℂ) =
              (T.delta : ℂ) * A.delta * (-1) ^ La.countP s := by
          rw [hones]
          rcases Nat.even_or_odd (A.gen t.1).ones with h | h
          · rw [h.neg_one_pow, if_pos (by simpa using Nat.even_iff.1 h)]
            push_cast
            ring
          · rw [h.neg_one_pow, if_neg (by simp [Nat.odd_iff.1 h])]
            push_cast
            ring
        calc _ = (((B.gen t.2.1).bd.map fun u => u.2.value k * vb u.1 s κ).map fun x =>
              (T.delta : ℂ) * A.delta * (-1) ^ La.countP s * t.2.2.value k * va t.1 s κ * x).sum := by
              rw [List.map_map]
              refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
              simp only [Function.comp_apply, productValue, summandValue, ← hk, hsign]
              ring
          _ = _ := by
              rw [List.sum_map_mul_left, List.map_id'', ← heq]
              · ring
              · exact fun _ => rfl
    have hD : ∀ u ∈ (T.gen g).bd,
        (((T.gen u.1).inc.map fun t => productValue va vb s κ
            ((t.1, t.2.1), (-(A.delta * B.delta), u.2, t.2.2))).sum) =
          -((A.delta : ℂ) * B.delta) * (u.2.value k * glue T va vb u.1 s κ) := by
      intro u _
      rw [glue, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      simp only [productValue, summandValue, ← hk]
      push_cast
      ring
    rw [List.map_congr_left hA, List.map_congr_left hB, List.map_congr_left hD,
      List.sum_map_mul_left, List.sum_map_mul_left, List.sum_map_mul_left] at hzero
    have hsum : edgeSum k (La ++ Lb) s (fun s' => glue T va vb g s' κ) =
        ((T.gen g).inc.map fun t =>
            t.2.2.value k * edgeSum k La s (fun s' => va t.1 s' κ) * vb t.2.1 s κ).sum +
          ((T.gen g).inc.map fun t => t.2.2.value k * va t.1 s κ *
            ((-1) ^ La.countP s * edgeSum k Lb s (fun s' => vb t.2.1 s' κ))).sum := by
      rw [edgeSum_append]
      simp only [glue, ← hk]
      congr 1
      · rw [edgeSum_list_sum]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        have h1 : edgeSum k La s (fun s' => t.2.2.value k * va t.1 s' κ * vb t.2.1 s' κ) =
            edgeSum k La s (fun s' => (t.2.2.value k * vb t.2.1 s κ) * va t.1 s' κ) := by
          refine edgeSum_congr k s fun c hc => ?_
          rw [hb.congr t.2.1 (Function.update s c false) s fun d hd => by
            rw [Function.update_of_ne]
            rintro rfl
            exact (List.nodup_append.1 hnd).2.2 _ hc _ hd rfl]
          ring
        rw [h1, edgeSum_mul]
        ring
      · rw [edgeSum_list_sum, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        have h1 : edgeSum k Lb s (fun s' => t.2.2.value k * va t.1 s' κ * vb t.2.1 s' κ) =
            edgeSum k Lb s (fun s' => (t.2.2.value k * va t.1 s κ) * vb t.2.1 s' κ) := by
          refine edgeSum_congr k s fun c hc => ?_
          rw [ha.congr t.1 (Function.update s c false) s fun d hd => by
            rw [Function.update_of_ne]
            rintro rfl
            exact (List.nodup_append.1 hnd).2.2 _ hd _ hc rfl]
        rw [h1, edgeSum_mul]
        ring
    have hab : ((A.delta : ℂ) * B.delta) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 ha.delta_ne) (Int.cast_ne_zero.2 hb.delta_ne)
    apply mul_left_cancel₀ hab
    rw [hsum]
    linear_combination hzero
  · intro g hg s
    by_cases hne : glue T va vb g s = 0
    · exact Or.inl hne
    right
    intro e hfol
    have step : ∀ t ∈ (T.gen g).inc, va t.1 s = 0 ∨ vb t.2.1 s = 0 ∨
        ∃ σ, SupportedOn (La ++ Lb) σ ∧
          (∀ x ∈ crossingPoints (La ++ Lb), (e * σ) (point N x) = π s (point N x)) ∧
          ∀ M v, v ∈ Fil e M →
            (fun κ => v κ * (t.2.2.value (onNumbers κ) * va t.1 s κ * vb t.2.1 s κ)) ∈
              Fil (e * σ) (M + (T.gen g).deg - (La ++ Lb).countP s) := by
      intro t ht
      obtain ⟨c1, c2, -, c4, c5⟩ := hchk' g hg t ht
      have hfp : ∀ q ∈ t.2.2.flips, q.1 < N ∧ q.2 < N := fun q hq =>
        ⟨(c4 q hq).2.1, (c4 q hq).2.2.1⟩
      have hswap : ∀ x ∈ crossingPoints (La ++ Lb),
          (e * swapsPerm N t.2.2.flips) (point N x) =
            point N (follow ((A.gen t.1).tab ++ (B.gen t.2.1).tab) x) := by
        intro x hx
        obtain ⟨h1, -⟩ := swapsPerm_point hfp (hlt x hx)
        have h2 : swaps t.2.2.flips x ∈ crossingPoints (La ++ Lb) := by
          clear h1
          have key : ∀ l : List (ℕ × ℕ),
              (∀ q ∈ l, q.1 ∈ crossingPoints (La ++ Lb) ∧ q.2 ∈ crossingPoints (La ++ Lb)) →
              swaps l x ∈ crossingPoints (La ++ Lb) := by
            intro l
            induction l with
            | nil => exact fun _ => hx
            | cons q l ih =>
              intro h
              rw [swaps_cons]
              split_ifs
              · exact (h q List.mem_cons_self).2
              · exact (h q List.mem_cons_self).1
              · exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)
          exact key _ fun q hq => (c4 q hq).1
        rw [Perm.mul_apply, h1, hfol _ h2, hcar g t ht x]
      rcases ha.degree _ c1 s with h0 | hA
      · exact Or.inl h0
      rcases hb.degree _ c2 s with h0 | hB
      · exact Or.inr (Or.inl h0)
      refine Or.inr (Or.inr ?_)
      obtain ⟨σa, sa, pa, ma⟩ := hA (e * swapsPerm N t.2.2.flips) fun x hx => by
        rw [hswap x (mem_crossingPoints_append.2 (Or.inl hx))]
        by_cases hk : ∃ q ∈ (A.gen t.1).tab, q.1 = x
        · rw [follow_append_left hk]
        · simp only [not_exists, not_and] at hk
          rw [follow_append_right hk, follow_eq_self hk,
            follow_eq_self fun q hq (e : q.1 = x) => hd x hx (e ▸ hb.keys _ q hq)]
      obtain ⟨σb, sb, pb, mb⟩ := hB (e * swapsPerm N t.2.2.flips * σa) fun x hx => by
        rw [Perm.mul_apply, sa.apply_point ha.lt hb.lt hd hx,
          hswap x (mem_crossingPoints_append.2 (Or.inr hx)),
          follow_append_right fun q hq (e : q.1 = x) => hd' x hx (e ▸ ha.keys _ q hq)]
      refine ⟨swapsPerm N t.2.2.flips * σa * σb, fun z hz => ?_, fun x hx => ?_,
        fun M v hv => ?_⟩
      · rw [Perm.mul_apply, Perm.mul_apply,
          sb z fun x hx => hz x (mem_crossingPoints_append.2 (Or.inr hx)),
          sa z fun x hx => hz x (mem_crossingPoints_append.2 (Or.inl hx)),
          supportedOn_swapsPerm (fun q hq => (c4 q hq).1) z hz]
      · rw [← mul_assoc, ← mul_assoc]
        rcases mem_crossingPoints_append.1 hx with hx | hx
        · rw [Perm.mul_apply, sb.apply_point hb.lt ha.lt hd' hx, pa x hx]
        · exact pb x hx
      · have h1 := coefficient_mul_mem_fil (E := t.2.2)
          (d := (A.gen t.1).deg + (B.gen t.2.1).deg - (T.gen g).deg)
          (fun r hr => by have := c5 r hr; push_cast at this; omega)
          (fun q hq h => (c4 q hq).2.2.2 (point_injective (hfp q hq).1 (hfp q hq).2 h)) hv
        have h2 := mb _ _ (ma _ _ h1)
        rw [← mul_assoc, ← mul_assoc]
        convert fil_antitone _ (le_of_eq ?_) h2 using 1
        · funext κ; ring
        · rw [List.countP_append]; push_cast; ring
    obtain ⟨t₀, ht₀, hn1, hn2⟩ := exists_of_glue_ne_zero hne
    obtain ⟨σ, sσ, pσ, -⟩ := ((step t₀ ht₀).resolve_left hn1).resolve_left hn2
    refine ⟨σ, sσ, pσ, fun M v hv => ?_⟩
    have hall : ∀ r : List (ℕ × ℕ × Coefficient), (∀ t ∈ r, t ∈ (T.gen g).inc) →
        (fun κ => v κ * (r.map fun t =>
          t.2.2.value (onNumbers κ) * va t.1 s κ * vb t.2.1 s κ).sum) ∈
            Fil (e * σ) (M + (T.gen g).deg - (La ++ Lb).countP s) := by
      intro r
      induction r with
      | nil =>
        intro _
        convert Submodule.zero_mem _ using 1
        funext κ
        simp
      | cons t r ih =>
        intro hr
        have hterm : (fun κ => v κ * (t.2.2.value (onNumbers κ) * va t.1 s κ * vb t.2.1 s κ)) ∈
            Fil (e * σ) (M + (T.gen g).deg - (La ++ Lb).countP s) := by
          rcases step t (hr t List.mem_cons_self) with h0 | h0 | ⟨σ', sσ', pσ', mσ'⟩
          · convert Submodule.zero_mem _ using 1
            funext κ
            simp [h0]
          · convert Submodule.zero_mem _ using 1
            funext κ
            simp [h0]
          · have hσ : σ = σ' := by
              refine Equiv.ext fun z => ?_
              by_cases hz : ∀ x ∈ crossingPoints (La ++ Lb), point N x ≠ z
              · rw [sσ z hz, sσ' z hz]
              · simp only [not_forall, not_not] at hz
                obtain ⟨x, hx, rfl⟩ := hz
                have h3 := (pσ x hx).trans (pσ' x hx).symm
                rw [Perm.mul_apply, Perm.mul_apply] at h3
                exact e.injective h3
            rw [hσ]
            exact mσ' M v hv
        convert Submodule.add_mem _ hterm (ih fun u hu => hr u (List.mem_cons_of_mem _ hu))
          using 1
        funext κ
        simp [mul_add]
    exact hall _ fun t ht => ht

end ColourCycle

end KhovanovB
