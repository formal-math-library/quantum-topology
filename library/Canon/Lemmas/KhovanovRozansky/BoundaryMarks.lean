import Canon.KhovanovRozansky.CobordismMap

/-!
# Marks on the boundary of the disc of a matching

In a matching of two marked link diagrams the marks outside the disc and those on its boundary are
matched.  A matched mark lies on the boundary when a factor inside the disc ends at it.

## Main results

* `KhovanovRozansky.LinkMarking.sum_endSum`: counted with signs, as many factors end at a mark as
  start there.
* `KhovanovRozansky.DiscMatching.exists_end_inside_iff`: of two matched marks either both lie on the
  boundary of the disc or neither does.
-/

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation}

namespace LinkMarking

variable (m : LinkMarking X) (T : m.MarkVar → ℤ)

/-- The sum of a function of the marks over the ends of a tensor factor, with the sign `+` where a
strand leaves the factor and `-` where it enters. -/
def endSum : m.Position → ℤ
  | .inl c =>
    let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
    T x.1 + T x.2.1 - T x.2.2.1 - T x.2.2.2
  | .inr (.inl a) => T (m.linkArcs.get a).2 - T (m.linkArcs.get a).1
  | .inr (.inr _) => 0

/-- Every mark ends one factor and starts one, so the sum over all factors is zero. -/
theorem sum_endSum : ∑ r, m.endSum T r = 0 := by
  have h := Marking.sum_crossings_add_sum_arcs m (linkOrientation X.1 X.2) T
  rw [Fintype.sum_eq_zero _ fun p : Fin 0 ⊕ Fin 0 => isEmptyElim p] at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h2 : ∑ a : Fin m.marklessLoops.length, m.endSum T (.inr (.inr a)) = 0 :=
    Finset.sum_eq_zero fun _ _ => rfl
  rw [h2, add_zero, ← h]
  congr 1
  rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
  rfl

variable {m T}

/-- A factor at whose ends the function is zero contributes nothing. -/
theorem endSum_eq_zero {r : m.Position} (h : ∀ x ∈ m.ends r, T x = 0) : m.endSum T r = 0 := by
  rcases r with c | a | a
  · simp only [ends, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    simp [endSum, h]
  · simp only [ends, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    simp only [endSum, h, sub_self]
  · rfl

/-- A factor with exactly one end where the function is not zero contributes something. -/
theorem endSum_ne_zero {r : m.Position} {i : ℕ} {x : m.MarkVar} (hi : (m.ends r)[i]? = some x)
    (hx : T x ≠ 0) (h : ∀ (j : ℕ) y, (m.ends r)[j]? = some y → j ≠ i → T y = 0) :
    m.endSum T r ≠ 0 := by
  rcases r with c | a | a
  · have hi4 : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
    have k0 := h 0 _ rfl
    have k1 := h 1 _ rfl
    have k2 := h 2 _ rfl
    have k3 := h 3 _ rfl
    interval_cases i <;> obtain rfl := Option.some.inj hi <;> simp only [endSum] <;>
      simp_all
  · have hi2 : i < 2 := (List.getElem?_eq_some_iff.1 hi).1
    have k0 := h 0 _ rfl
    have k1 := h 1 _ rfl
    interval_cases i <;> obtain rfl := Option.some.inj hi <;> simp only [endSum] <;>
      simp_all
  · simp [ends] at hi

end LinkMarking

namespace DiscMatching

variable {L : DiscMatching X Y}

/-- On matched factors a function of the marks has the sum that the same function of the matched
marks has. -/
theorem endSum_eq_endSum {r : L.marking.Position} {r' : L.marking'.Position}
    (hk : L.marking.kind r = L.marking'.kind r')
    (he : List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    {T : L.marking.MarkVar → ℤ} {T' : L.marking'.MarkVar → ℤ}
    (hT : ∀ x x', x' ∈ L.marks x → T x = T' x') :
    L.marking.endSum T r = L.marking'.endSum T' r' := by
  rcases r with c | a | a <;> rcases r' with c' | a' | a' <;>
    simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hk
  · simp only [LinkMarking.ends, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at he
    obtain ⟨h0, h1, h2, h3⟩ := he
    simp only [LinkMarking.endSum, hT _ _ h0, hT _ _ h1, hT _ _ h2, hT _ _ h3]
  · simp only [LinkMarking.ends, List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at he
    obtain ⟨h0, h1⟩ := he
    simp only [LinkMarking.endSum, hT _ _ h0, hT _ _ h1]
  · rfl

open Classical in
/-- A matched mark is an end of a factor inside when the signs of the factors inside there do not
cancel. -/
theorem exists_end_inside_iff_sum_ne_zero (h : L.HasDistinctBoundary) {x : L.marking.MarkVar}
    (hx : L.marks x ≠ none) :
    (∃ r, L.positions r = none ∧ x ∈ L.marking.ends r) ↔
      ∑ r with L.positions r = none, L.marking.endSum (fun y => if y = x then 1 else 0) r ≠ 0 := by
  constructor
  · rintro ⟨r, hr, hxr⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxr
    rw [Finset.sum_eq_single_of_mem r (by simpa using hr) fun s hs hsr =>
      LinkMarking.endSum_eq_zero fun y hy => if_neg ?_]
    · refine LinkMarking.endSum_ne_zero hi (by simp) fun j y hj hji => if_neg ?_
      rintro rfl
      exact hji (h y hx r r hr hr j i hj hi).2
    · rintro rfl
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
      exact hsr (h y hx s r (by simpa using hs) hr j i hj hi).1
  · intro hne
    by_contra! hno
    refine hne (Finset.sum_eq_zero fun r hr => LinkMarking.endSum_eq_zero fun y hy => if_neg ?_)
    rintro rfl
    exact hno r (by simpa using hr) hy

/-- The sums over the factors outside are the same for both diagrams. -/
theorem sum_endSum_outside_eq
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    {T : L.marking.MarkVar → ℤ} {T' : L.marking'.MarkVar → ℤ}
    (hT : ∀ x x', x' ∈ L.marks x → T x = T' x') :
    ∑ r with L.positions r ≠ none, L.marking.endSum T r =
      ∑ r' with L.positions.symm r' ≠ none, L.marking'.endSum T' r' := by
  have key : ∀ r, L.positions r ≠ none → ∃ r', r' ∈ L.positions r := fun r hr =>
    Option.ne_none_iff_exists'.1 hr
  choose g hg using key
  refine Finset.sum_bij (fun r hr => g r (Finset.mem_filter.1 hr).2) (fun r hr => ?_)
    (fun r hr s hs e => ?_) (fun r' hr' => ?_) fun r hr => ?_
  · have := L.positions.mem_iff_mem.2 (hg r (Finset.mem_filter.1 hr).2)
    simp [Option.mem_def.1 this]
  · exact L.positions.inj (hg r (Finset.mem_filter.1 hr).2) (e ▸ hg s (Finset.mem_filter.1 hs).2)
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hr').2
    have hr2 : r' ∈ L.positions r := L.positions.mem_iff_mem.1 hr
    have hr3 : L.positions r ≠ none := by rw [Option.mem_def.1 hr2]; simp
    exact ⟨r, by simpa using hr3, Option.some.inj ((hg r hr3).symm.trans hr2)⟩
  · obtain ⟨hk, he⟩ := hL r _ (hg r (Finset.mem_filter.1 hr).2)
    exact endSum_eq_endSum hk he hT

/-- Of two matched marks either both are ends of factors inside the disc or neither is: every mark
ends one factor and starts one, and the factors outside are the same on both sides. -/
theorem exists_end_inside_iff
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))
    (h : L.HasDistinctBoundary) (h' : L.symm.HasDistinctBoundary)
    {x : L.marking.MarkVar} {x' : L.marking'.MarkVar} (hx : x' ∈ L.marks x) :
    (∃ r, L.positions r = none ∧ x ∈ L.marking.ends r) ↔
      ∃ r', L.positions.symm r' = none ∧ x' ∈ L.marking'.ends r' := by
  classical
  have hx' : x ∈ L.marks.symm x' := L.marks.mem_iff_mem.2 hx
  refine (exists_end_inside_iff_sum_ne_zero h (by rw [hx]; simp)).trans
    (Iff.trans (not_congr ?_)
      (exists_end_inside_iff_sum_ne_zero (L := L.symm) h'
        (show L.marks.symm x' ≠ none by rw [hx']; simp)).symm)
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => L.positions r = none)
    (L.marking.endSum fun y => if y = x then 1 else 0)
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => L.positions.symm r = none)
    (L.marking'.endSum fun y => if y = x' then 1 else 0)
  rw [LinkMarking.sum_endSum] at h1 h2
  have h3 := sum_endSum_outside_eq hL (T := fun y => if y = x then 1 else 0)
    (T' := fun y => if y = x' then 1 else 0) fun y y' hy => by
      have : y = x ↔ y' = x' := by
        constructor
        · rintro rfl
          exact Option.some.inj (hy.symm.trans hx)
        · rintro rfl
          exact L.marks.inj hy hx
      simp only [this]
  change _ = 0 ↔ ∑ r with L.positions.symm r = none,
    L.marking'.endSum (fun y => if y = x' then 1 else 0) r = 0
  simp only [ne_eq] at h3
  constructor <;> intro h4 <;> linarith

end DiscMatching

end KhovanovRozansky
