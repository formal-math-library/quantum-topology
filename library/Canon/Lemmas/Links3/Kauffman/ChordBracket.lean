import Canon.Lemmas.Links3.Kauffman.ChordStateSum
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Brackets of stacked chords are free on the diagrams without crossings

By the skein relation a Kauffman bracket of stacked chords is determined by its values on the
diagrams without crossings. These values are arbitrary: among the states of such a diagram the one
with the lowest gaps tells the diagram, so the state sums of the diagrams without crossings are
linearly independent, and a linear map takes them to any values.

## Main results

* `Published2.KauffmanBracket.exists_linearMap_stateSum`: linear maps with given values at the state
  sums of the diagrams without crossings.
* `Published2.KauffmanBracket.existsUnique_isChordBracket`: there is one bracket with given values
  on the diagrams without crossings.
-/

namespace Published2.KauffmanBracket

open NoncrossingChords

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}

/-! ### The lowest state -/

/-- The sum of the gaps among some places. -/
def gapLevel (m : Multiset (ℕ ⊕ ℕ)) : ℕ :=
  (m.map (Sum.elim (fun _ => 0) id)).sum

theorem gapLevel_add (m m' : Multiset (ℕ ⊕ ℕ)) : gapLevel (m + m') = gapLevel m + gapLevel m' := by
  simp [gapLevel]

theorem gapLevel_endPlaces (c : Sym2 (Fin n)) : gapLevel (endPlaces c) = 0 := by
  simp [gapLevel, endPlaces]

theorem gapLevel_inr (j : ℕ) : gapLevel {.inr j} = j := by
  simp [gapLevel]

/-- The places of a list of chords each of which has its lowest state. -/
def lowestPlaces (l : List (Sym2 (Fin n))) : Multiset (ℕ ⊕ ℕ) :=
  (l.map fun c => endPlaces c + {.inr (c.inf : ℕ)}).sum

theorem lowestPlaces_cons (c : Sym2 (Fin n)) (l : List (Sym2 (Fin n))) :
    lowestPlaces (c :: l) = endPlaces c + {.inr (c.inf : ℕ)} + lowestPlaces l := by
  simp [lowestPlaces]

/-- The other terms of a state sum have a higher level than the lowest state. -/
theorem gapLevel_of_stateSum_ne_zero (A : Rˣ) {l : List (Sym2 (Fin n))} {x m : Multiset (ℕ ⊕ ℕ)}
    (h : stateSum A l x m ≠ 0) :
    gapLevel (x + lowestPlaces l) ≤ gapLevel m ∧
      (gapLevel m ≤ gapLevel (x + lowestPlaces l) → m = x + lowestPlaces l) := by
  induction l generalizing x with
  | nil =>
    rw [stateSum, Finsupp.single_apply] at h
    obtain rfl : x = m := by_contra fun h' => h (if_neg h')
    simp [lowestPlaces]
  | cons c l ih =>
    rw [stateSum, Finsupp.finsetSum_apply] at h
    obtain ⟨j, hj, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_Ico] at hj
    obtain ⟨h1, h2⟩ := ih (x := x + (endPlaces c + {.inr j})) fun h0 => h' (by
      rw [Finsupp.smul_apply, h0, smul_zero])
    simp only [gapLevel_add, gapLevel_endPlaces, gapLevel_inr, lowestPlaces_cons] at h1 h2 ⊢
    refine ⟨by omega, fun h3 => ?_⟩
    obtain rfl : j = c.inf := by omega
    rw [h2 (by omega), add_assoc x, add_assoc]

/-- The coefficient of the lowest state is a power of `A`. -/
theorem exists_stateSum_lowestPlaces (A : Rˣ) {l : List (Sym2 (Fin n))}
    (hl : ∀ c ∈ l, c.inf ≠ c.sup) (x : Multiset (ℕ ⊕ ℕ)) :
    ∃ k : ℤ, stateSum A l x (x + lowestPlaces l) = ((A ^ k : Rˣ) : R) := by
  induction l generalizing x with
  | nil => exact ⟨0, by simp [stateSum, lowestPlaces]⟩
  | cons c l ih =>
    obtain ⟨k, hk⟩ := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
      (x + (endPlaces c + {.inr (c.inf : ℕ)}))
    refine ⟨chargeExponent x (endPlaces c + {.inr (c.inf : ℕ)}) + k, ?_⟩
    have hc : c.inf < c.sup := lt_of_le_of_ne c.inf_le_sup (hl c List.mem_cons_self)
    rw [stateSum, Finsupp.finsetSum_apply, Finset.sum_eq_single (c.inf : ℕ)]
    · rw [Finsupp.smul_apply, lowestPlaces_cons, ← add_assoc x (_ + _), hk, zpow_add,
        Units.val_mul, Units.smul_def, smul_eq_mul]
    · intro j hj hne
      rw [Finset.mem_Ico] at hj
      by_contra h
      have h1 := (gapLevel_of_stateSum_ne_zero A (fun h0 => h (by
        rw [Finsupp.smul_apply, h0, smul_zero]))).1
      simp only [gapLevel_add, gapLevel_endPlaces, gapLevel_inr, lowestPlaces_cons] at h1
      omega
    · exact fun h => (h (Finset.mem_Ico.2 ⟨le_rfl, hc⟩)).elim

/-! ### The lowest state of a diagram without crossings -/

theorem IsDiagram.inf_ne_sup {l : List (Sym2 (Fin n))} (hl : IsDiagram l) {c : Sym2 (Fin n)}
    (hc : c ∈ l) : c.inf ≠ c.sup := by
  simpa using (List.nodup_flatMap.1 hl).1 c hc

/-- In a diagram the chords with a given end are equal. -/
theorem IsDiagram.eq_of_mem {l : List (Sym2 (Fin n))} (hl : IsDiagram l) {c d : Sym2 (Fin n)}
    (hc : c ∈ l) (hd : d ∈ l) {p : Fin n} (hpc : p = c.inf ∨ p = c.sup)
    (hpd : p = d.inf ∨ p = d.sup) : c = d := by
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint fun c : Sym2 (Fin n) => [c.inf, c.sup]) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have h : List.Disjoint [c.inf, c.sup] [d.inf, d.sup] :=
    (List.nodup_flatMap.1 hl).2.forall hc hd hne
  exact h (a := p) (by simpa using hpc) (by simpa using hpd)

theorem IsDiagram.nodup {l : List (Sym2 (Fin n))} (hl : IsDiagram l) : l.Nodup :=
  (List.nodup_flatMap.1 hl).2.imp fun {c d} h hcd => by
    subst hcd
    exact h (a := c.inf) (by simp) (by simp)

/-- Without crossings no chord starts inside another one and ends outside. -/
theorem not_lt_lt_of_isNoncrossing {l : List (Sym2 (Fin n))} (h : IsNoncrossing l.get)
    {c d : Sym2 (Fin n)} (hc : c ∈ l) (hd : d ∈ l) :
    ¬ (c.inf < d.inf ∧ d.inf < c.sup ∧ c.sup < d.sup) := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  obtain ⟨j, rfl⟩ := List.get_of_mem hd
  rintro ⟨h1, h2, h3⟩
  exact h i j _ _ _ _ (Sym2.sortEquiv.left_inv _).symm (Sym2.sortEquiv.left_inv _).symm
    (Fin.sbtw_iff.2 (Or.inl ⟨h1, h2⟩)) (Fin.sbtw_iff.2 (Or.inr (Or.inr ⟨h1.trans h2, h3⟩)))

/-- Two diagrams without crossings that have the same lower and the same upper ends have a chord in
common if they have the chords that start further up in common. -/
theorem mem_of_forall_lt {l l' : List (Sym2 (Fin n))} (hl : IsDiagram l) (hl' : IsDiagram l')
    (h : IsNoncrossing l.get) (h' : IsNoncrossing l'.get)
    (hinf : ∀ p, (∃ c ∈ l, c.inf = p) ↔ ∃ c ∈ l', c.inf = p)
    (hsup : ∀ p, (∃ c ∈ l, c.sup = p) ↔ ∃ c ∈ l', c.sup = p) {c : Sym2 (Fin n)} (hc : c ∈ l)
    (ih : ∀ e : Sym2 (Fin n), c.inf < e.inf → (e ∈ l ↔ e ∈ l')) : c ∈ l' := by
  obtain ⟨c', hc', h1⟩ := (hinf _).1 ⟨c, hc, rfl⟩
  rcases lt_trichotomy c.sup c'.sup with h2 | h2 | h2
  · obtain ⟨e, he, h3⟩ := (hsup _).1 ⟨c, hc, rfl⟩
    rcases lt_trichotomy c.inf e.inf with h4 | h4 | h4
    · have := hl.eq_of_mem hc ((ih e h4).2 he) (Or.inr rfl) (Or.inr h3.symm)
      exact absurd (congrArg Sym2.inf this) h4.ne
    · have := hl'.eq_of_mem he hc' (Or.inl rfl) (Or.inl (h4.symm.trans h1.symm))
      exact absurd (h3.symm.trans (congrArg Sym2.sup this)) h2.ne
    · have h5 := lt_of_le_of_ne c.inf_le_sup (hl.inf_ne_sup hc)
      exact absurd ⟨by rwa [h1], by rwa [h1, h3], by rwa [h3]⟩
        (not_lt_lt_of_isNoncrossing h' he hc')
  · obtain rfl : c' = c := Sym2.inf_eq_inf_and_sup_eq_sup.1 ⟨h1, h2.symm⟩
    exact hc'
  · obtain ⟨e, he, h3⟩ := (hsup _).2 ⟨c', hc', rfl⟩
    rcases lt_trichotomy c.inf e.inf with h4 | h4 | h4
    · have := hl'.eq_of_mem hc' ((ih e h4).1 he) (Or.inr rfl) (Or.inr h3.symm)
      exact absurd (h1.symm.trans (congrArg Sym2.inf this)) h4.ne
    · have := hl.eq_of_mem he hc (Or.inl rfl) (Or.inl h4.symm)
      exact absurd (h3.symm.trans (congrArg Sym2.sup this)) h2.ne
    · have h5 := lt_of_le_of_ne c'.inf_le_sup (hl'.inf_ne_sup hc')
      exact absurd ⟨h4, by rwa [h3, ← h1], by rwa [h3]⟩ (not_lt_lt_of_isNoncrossing h he hc)

/-- A diagram without crossings is determined by the lower and the upper ends of its chords. -/
theorem mem_iff_of_ends {l l' : List (Sym2 (Fin n))} (hl : IsDiagram l) (hl' : IsDiagram l')
    (h : IsNoncrossing l.get) (h' : IsNoncrossing l'.get)
    (hinf : ∀ p, (∃ c ∈ l, c.inf = p) ↔ ∃ c ∈ l', c.inf = p)
    (hsup : ∀ p, (∃ c ∈ l, c.sup = p) ↔ ∃ c ∈ l', c.sup = p) (c : Sym2 (Fin n)) :
    c ∈ l ↔ c ∈ l' := by
  induction hc : c.inf using WellFoundedGT.induction generalizing c with
  | ind p ih =>
    subst hc
    exact ⟨fun hc => mem_of_forall_lt hl hl' h h' hinf hsup hc fun e he => ih _ he e rfl,
      fun hc => mem_of_forall_lt hl' hl h' h (fun p => (hinf p).symm) (fun p => (hsup p).symm) hc
        fun e he => (ih _ he e rfl).symm⟩

theorem count_inr_lowestPlaces (l : List (Sym2 (Fin n))) (p : ℕ) :
    (lowestPlaces l).count (.inr p) = (l.map fun c => (c.inf : ℕ)).count p := by
  induction l with
  | nil => simp [lowestPlaces]
  | cons c l ih =>
    rw [lowestPlaces_cons, Multiset.count_add, Multiset.count_add, ih, List.map_cons,
      List.count_cons, Multiset.count_singleton,
      Multiset.count_eq_zero_of_notMem (by simp [endPlaces]), zero_add, add_comm]
    simp only [Sum.inr.injEq, beq_iff_eq, @eq_comm _ p]

theorem count_inl_lowestPlaces (l : List (Sym2 (Fin n))) (p : ℕ) :
    (lowestPlaces l).count (.inl p) = (l.map fun c => (c.inf : ℕ)).count p +
      (l.map fun c => (c.sup : ℕ)).count p := by
  induction l with
  | nil => simp [lowestPlaces]
  | cons c l ih =>
    rw [lowestPlaces_cons, Multiset.count_add, Multiset.count_add, ih, List.map_cons,
      List.count_cons, List.map_cons, List.count_cons]
    simp only [endPlaces, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Sum.inl.injEq, reduceCtorEq, if_false, beq_iff_eq, @eq_comm _ p]
    omega

theorem exists_mem_iff_of_count {g : Sym2 (Fin n) → Fin n} {l l' : List (Sym2 (Fin n))}
    (h : ∀ p : ℕ, (l.map fun c => (g c : ℕ)).count p = (l'.map fun c => (g c : ℕ)).count p)
    (p : Fin n) : (∃ c ∈ l, g c = p) ↔ ∃ c ∈ l', g c = p := by
  have key : ∀ l : List (Sym2 (Fin n)),
      (∃ c ∈ l, g c = p) ↔ 0 < (l.map fun c => (g c : ℕ)).count (p : ℕ) := fun l => by
    rw [List.count_pos_iff, List.mem_map]
    simp only [Fin.val_inj]
  rw [key, key, h]

/-- A diagram without crossings is determined by its lowest state. -/
theorem toFinset_eq_of_lowestPlaces_eq {l l' : List (Sym2 (Fin n))} (hl : IsDiagram l)
    (hl' : IsDiagram l') (h : IsNoncrossing l.get) (h' : IsNoncrossing l'.get)
    (hll' : lowestPlaces l = lowestPlaces l') : l.toFinset = l'.toFinset := by
  have h1 : ∀ p, (l.map fun c => (c.inf : ℕ)).count p = (l'.map fun c => (c.inf : ℕ)).count p :=
    fun p => by rw [← count_inr_lowestPlaces, hll', count_inr_lowestPlaces]
  have h2 : ∀ p, (l.map fun c => (c.sup : ℕ)).count p = (l'.map fun c => (c.sup : ℕ)).count p :=
    fun p => by
      have := count_inl_lowestPlaces l p
      rw [hll', count_inl_lowestPlaces, h1] at this
      omega
  ext c
  rw [List.mem_toFinset, List.mem_toFinset]
  exact mem_iff_of_ends hl hl' h h' (exists_mem_iff_of_count h1) (exists_mem_iff_of_count h2) c

/-! ### Brackets with given values -/

/-- A linear map with given values at the state sums of the diagrams without crossings. -/
theorem exists_linearMap_stateSum (A : Rˣ) (f : Finset (Sym2 (Fin n)) → V) :
    ∃ Φ : (Multiset (ℕ ⊕ ℕ) →₀ R) →ₗ[R] V, ∀ D : Finset (Sym2 (Fin n)), IsDiagram D.toList →
      IsNoncrossing D.toList.get → Φ (stateSum A D.toList 0) = f D := by
  classical
  suffices H : ∀ s : Finset (Finset (Sym2 (Fin n))),
      (∀ D ∈ s, IsDiagram D.toList ∧ IsNoncrossing D.toList.get) →
      ∃ Φ : (Multiset (ℕ ⊕ ℕ) →₀ R) →ₗ[R] V, ∀ D ∈ s, Φ (stateSum A D.toList 0) = f D by
    obtain ⟨Φ, hΦ⟩ := H (Finset.univ.filter fun D => IsDiagram D.toList ∧
      IsNoncrossing D.toList.get) fun D hD => (Finset.mem_filter.1 hD).2
    exact ⟨Φ, fun D h h' => hΦ D (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)⟩
  intro s
  induction s using Finset.induction_on_min_value
    (fun D : Finset (Sym2 (Fin n)) => gapLevel (lowestPlaces D.toList)) with
  | empty => exact fun _ => ⟨0, fun D hD => absurd hD (Finset.notMem_empty D)⟩
  | insert D s hD hle ih =>
    intro hs
    obtain ⟨Φ, hΦ⟩ := ih fun D' hD' => hs D' (Finset.mem_insert_of_mem hD')
    obtain ⟨h, h'⟩ := hs D (Finset.mem_insert_self _ _)
    obtain ⟨k, hk⟩ := exists_stateSum_lowestPlaces A (l := D.toList)
      (fun c hc => h.inf_ne_sup hc) 0
    rw [zero_add] at hk
    refine ⟨Φ + (Finsupp.lapply (lowestPlaces D.toList)).smulRight
      ((A ^ k)⁻¹ • (f D - Φ (stateSum A D.toList 0))), fun D' hD' => ?_⟩
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, Finsupp.lapply_apply]
    obtain rfl | hD' := Finset.mem_insert.1 hD'
    · rw [hk, ← Units.smul_def, smul_inv_smul, add_sub_cancel]
    · obtain ⟨h1, h1'⟩ := hs D' (Finset.mem_insert_of_mem hD')
      have h0 : stateSum A D'.toList 0 (lowestPlaces D.toList) = 0 := by
        by_contra h2
        have h3 := (gapLevel_of_stateSum_ne_zero A h2).2
        rw [zero_add] at h3
        have h4 := toFinset_eq_of_lowestPlaces_eq h h1 h' h1' (h3 (hle D' hD'))
        rw [Finset.toList_toFinset, Finset.toList_toFinset] at h4
        exact hD (h4 ▸ hD')
      rw [h0, zero_smul, add_zero, hΦ D' hD']

section Order

variable {P : Type*} [CircularOrder P]

/-- A list of chords is without crossings if any two of its chords are. -/
theorem isNoncrossing_get_iff {l : List (Sym2 P)} :
    IsNoncrossing l.get ↔ ∀ c ∈ l, ∀ d ∈ l, IsNoncrossing ![c, d] := by
  refine ⟨fun h c hc d hd => ?_, fun h i j => h _ (l.get_mem i) _ (l.get_mem j) 0 1⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  obtain ⟨j, rfl⟩ := List.get_of_mem hd
  intro p q
  fin_cases p <;> fin_cases q
  exacts [h i i, h i j, h j i, h j j]

theorem isNoncrossing_self (c : Sym2 P) : IsNoncrossing ![c, c] := by
  have hc : ∀ i, ![c, c] i = c := fun i => by fin_cases i <;> rfl
  intro i j a b x y h1 h2 h3 h4
  rw [hc] at h1 h2
  rcases Sym2.eq_iff.1 (h1.symm.trans h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [sbtw_irrefl_left h3, sbtw_irrefl_right h3]

theorem isNoncrossing_swap {c d : Sym2 P} (h : IsNoncrossing ![c, d]) :
    IsNoncrossing ![d, c] := by
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h 1 1, h 1 0, h 0 1, h 0 0]

/-- The ends of two chords that cross are in cyclic order. -/
theorem exists_sbtw_of_not_isNoncrossing {c d : Sym2 P} (h : ¬ IsNoncrossing ![c, d]) :
    ∃ a x b y, c = s(a, b) ∧ d = s(x, y) ∧ sbtw a x b ∧ sbtw b y a := by
  simp only [IsNoncrossing, not_forall, not_not] at h
  obtain ⟨i, j, a, b, x, y, h1, h2, h3, h4⟩ := h
  fin_cases i <;> fin_cases j
  · exact absurd h4 (isNoncrossing_self c 0 0 a b x y h1 h2 h3)
  · exact ⟨a, x, b, y, h1, h2, h3, h4⟩
  · exact ⟨x, b, y, a, h2, h1.trans Sym2.eq_swap, (h4.trans_right h3.cyclic_right).cyclic_right,
      (h3.trans_right h4.cyclic_right).cyclic_right⟩
  · exact absurd h4 (isNoncrossing_self d 0 0 a b x y h1 h2 h3)

variable {A : Rˣ} {v : List (Sym2 P) → V}

/-- Chords that do not cross may be put in any order. -/
theorem IsChordBracket.eq_of_perm (hv : IsChordBracket A v) {l l' : List (Sym2 P)} (h : l.Perm l')
    (hl : ∀ c ∈ l, ∀ d ∈ l, IsNoncrossing ![c, d]) (pre : List (Sym2 P)) :
    v (pre ++ l) = v (pre ++ l') := by
  induction h generalizing pre with
  | nil => rfl
  | cons x h ih =>
    simpa using ih (fun c hc d hd => hl c (.tail _ hc) d (.tail _ hd)) (pre ++ [x])
  | swap x y l => exact hv.exchange pre l y x (hl y (.head _) x (.tail _ (.head _)))
  | trans h h' ih ih' =>
    exact (ih hl pre).trans (ih' (fun c hc d hd => hl c (h.mem_iff.2 hc) d (h.mem_iff.2 hd)) pre)

/-- The image of a bracket under a linear map is a bracket. -/
theorem IsChordBracket.map {W : Type*} [AddCommGroup W] [Module R W] (hv : IsChordBracket A v)
    (Φ : V →ₗ[R] W) : IsChordBracket A fun l => Φ (v l) :=
  ⟨fun l l' c d h => congrArg Φ (hv.exchange l l' c d h), fun l l' a b c d h h' => by
    rw [hv.resolve l l' a b c d h h', map_add, Units.smul_def, Units.smul_def, map_smul, map_smul,
      Units.smul_def, Units.smul_def]⟩

/-- A chord may pass those that it does not cross. -/
theorem IsChordBracket.pass (hv : IsChordBracket A v) {c : Sym2 P} {m : List (Sym2 P)}
    (h : ∀ d ∈ m, IsNoncrossing ![c, d]) (pre l : List (Sym2 P)) :
    v (pre ++ c :: (m ++ l)) = v (pre ++ (m ++ c :: l)) := by
  induction m generalizing pre with
  | nil => rfl
  | cons d m ih =>
    have := ih (fun e he => h e (.tail _ he)) (pre ++ [d])
    simp only [List.append_assoc, List.singleton_append] at this
    exact (hv.exchange pre (m ++ l) c d (h d (.head _))).trans this

/-- If there is a crossing, two chords that cross can be made neighbours. -/
theorem IsChordBracket.exists_neighbours (hv : IsChordBracket A v) (l : List (Sym2 P)) :
    (∀ c ∈ l, ∀ d ∈ l, IsNoncrossing ![c, d]) ∨ ∃ l₁ c d l₂, ¬ IsNoncrossing ![c, d] ∧
      l.Perm (l₁ ++ c :: d :: l₂) ∧ ∀ pre, v (pre ++ l) = v (pre ++ (l₁ ++ c :: d :: l₂)) := by
  classical
  induction l with
  | nil => exact Or.inl fun c hc => absurd hc List.not_mem_nil
  | cons e l ih =>
    obtain h | ⟨l₁, c, d, l₂, h, hp, hl⟩ := ih
    · by_cases he : ∀ d ∈ l, IsNoncrossing ![e, d]
      · refine Or.inl fun c hc d hd => ?_
        rw [List.mem_cons] at hc hd
        obtain rfl | hc := hc <;> obtain rfl | hd := hd
        exacts [isNoncrossing_self _, he d hd, isNoncrossing_swap (he c hc), h c hc d hd]
      · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
          (show ∃ d ∈ l, decide (¬ IsNoncrossing ![e, d]) by simpa using he))
        obtain ⟨h1, m, m', rfl, hm⟩ := List.find?_eq_some_iff_append.1 hd
        exact Or.inr ⟨m, e, d, m', of_decide_eq_true h1, List.perm_middle.symm,
          fun pre => hv.pass (by simpa using hm) pre (d :: m')⟩
    · exact Or.inr ⟨e :: l₁, c, d, l₂, h, hp.cons e, fun pre => by simpa using hl (pre ++ [e])⟩

end Order

/-! ### Resolving the crossings -/

/-- The number of the gaps on one side of a chord times the number of those on the other side. -/
def chordSize (c : Sym2 (Fin n)) : ℕ :=
  (c.sup - c.inf : ℕ) * (n - (c.sup - c.inf))

theorem chordSize_mk {a b : Fin n} (h : a < b) :
    (chordSize s(a, b) : ℤ) = (b - a : ℤ) * (n - (b - a)) := by
  have h' : (a : ℕ) < b := h
  rw [chordSize, Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.2 h.le, sup_eq_right.2 h.le, Nat.cast_mul,
    Nat.cast_sub h'.le, Nat.cast_sub (by omega), Nat.cast_sub h'.le]

/-- The size drops when a crossing is resolved. -/
theorem chordSize_lt_of_lt {a b c d : Fin n} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    chordSize s(a, b) + chordSize s(c, d) < chordSize s(a, c) + chordSize s(b, d) ∧
      chordSize s(a, d) + chordSize s(b, c) < chordSize s(a, c) + chordSize s(b, d) := by
  have e1 : (0 : ℤ) < b - a := by omega
  have e2 : (0 : ℤ) < c - b := by omega
  have e3 : (0 : ℤ) < d - c := by omega
  have e4 : (0 : ℤ) < n - (d - a) := by omega
  zify
  rw [chordSize_mk h1, chordSize_mk h3, chordSize_mk (h1.trans h2), chordSize_mk (h2.trans h3),
    chordSize_mk (h1.trans (h2.trans h3)), chordSize_mk h2]
  constructor
  · linear_combination 2 * mul_pos e2 e4
  · linear_combination 2 * mul_pos e1 e3

theorem chordSize_lt {a b c d : Fin n} (h : sbtw a b c) (h' : sbtw c d a) :
    chordSize s(b, c) + chordSize s(d, a) < chordSize s(a, c) + chordSize s(b, d) ∧
      chordSize s(a, b) + chordSize s(c, d) < chordSize s(a, c) + chordSize s(b, d) := by
  rw [Fin.sbtw_iff] at h h'
  have h4 : a < b ∧ b < c ∧ c < d ∨ b < c ∧ c < d ∧ d < a ∨ c < d ∧ d < a ∧ a < b ∨
      d < a ∧ a < b ∧ b < c := by omega
  have hs : ∀ p q : Fin n, chordSize s(p, q) = chordSize s(q, p) := fun _ _ => by rw [Sym2.eq_swap]
  rcases h4 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    have h5 := chordSize_lt_of_lt h1 h2 h3
  · rw [hs d a]
    omega
  · rw [hs a b, hs a c]
    omega
  · rw [hs b c, hs a c, hs b d]
    omega
  · rw [hs c d, hs b d]
    omega

/-- A bracket that vanishes on the diagrams without crossings is zero. -/
theorem IsChordBracket.eq_zero {A : Rˣ} {w : List (Sym2 (Fin n)) → V} (hw : IsChordBracket A w)
    (h0 : ∀ l, ¬ IsDiagram l → w l = 0) (h1 : ∀ l, IsDiagram l → IsNoncrossing l.get → w l = 0)
    (l : List (Sym2 (Fin n))) : w l = 0 := by
  induction hs : (l.map chordSize).sum using Nat.strong_induction_on generalizing l with
  | h N ih =>
    by_cases hl : IsDiagram l
    · obtain h | ⟨l₁, c, d, l₂, h, hp, he⟩ := hw.exists_neighbours l
      · exact h1 l hl (isNoncrossing_get_iff.2 h)
      · obtain ⟨a, x, b, y, rfl, rfl, h2, h3⟩ := exists_sbtw_of_not_isNoncrossing h
        have h4 := chordSize_lt h2 h3
        have h5 := (hp.map chordSize).sum_eq
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h5
        refine (he []).trans ?_
        rw [List.nil_append, hw.resolve l₁ l₂ a x b y h2 h3, ih _ ?_ _ rfl, ih _ ?_ _ rfl,
          smul_zero, smul_zero, add_zero]
        all_goals
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
    · exact h0 l hl

/-- **Brackets are given freely by their values on the diagrams without crossings.** -/
theorem existsUnique_isChordBracket (A : Rˣ) (f : Finset (Sym2 (Fin n)) → V) :
    ∃! v : List (Sym2 (Fin n)) → V, IsChordBracket A v ∧ (∀ l, ¬ IsDiagram l → v l = 0) ∧
      ∀ l, IsDiagram l → IsNoncrossing l.get → v l = f l.toFinset := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_stateSum A f
  have hv := (isChordBracket_universalBracket A (n := n)).map Φ
  refine existsUnique_of_exists_of_unique ⟨_, hv, fun l hl => ?_, fun l hl h => ?_⟩
    fun v w ⟨hv, hv0, hv1⟩ ⟨hw, hw0, hw1⟩ => funext fun l => sub_eq_zero.1 ?_
  · rw [universalBracket, if_neg hl, map_zero]
  · have hp := List.toFinset_toList hl.nodup
    have hl' : IsDiagram l.toFinset.toList := (isDiagram_congr (hp.flatMap_right _)).2 hl
    have h' := isNoncrossing_get_iff.1 h
    rw [← hΦ l.toFinset hl' (isNoncrossing_get_iff.2 fun c hc d hd =>
      h' c (hp.mem_iff.1 hc) d (hp.mem_iff.1 hd))]
    refine (hv.eq_of_perm hp.symm h' []).trans ?_
    rw [List.nil_append, universalBracket, if_pos hl']
  · refine IsChordBracket.eq_zero (A := A) (w := fun l => v l - w l) ⟨fun l l' c d h => ?_,
      fun l l' a b c d h h' => ?_⟩ (fun l hl => ?_) (fun l hl h => ?_) l
    · rw [hw.exchange l l' c d h, hv.exchange l l' c d h]
    · rw [hw.resolve l l' a b c d h h', hv.resolve l l' a b c d h h', smul_sub, smul_sub]
      abel
    · rw [hw0 l hl, hv0 l hl, sub_zero]
    · rw [hw1 l hl h, hv1 l hl h, sub_self]

end Published2.KauffmanBracket
