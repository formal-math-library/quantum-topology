/-
Erasing crossings of a tangle diagram does not change the complex of its dart wiring.
-/
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.KhovanovRozansky.Moves.LocalErased
import Canon.Lemmas.KhovanovRozansky.Moves.Reduct
import Canon.Lemmas.Tangle.CodeMoves

/-!
# Erasing crossings in a dart wiring

Let `D` be the tangle diagram `D'` with the crossings of a list `cs` erased, the strands being
pulled straight through them and directions carried (`TangleB.RawPD.ErasesCarrying`).  The dart
wiring of `D'` in which each crossing of `cs` is replaced by the two arcs through it
(`KhovanovRozansky.Raw.dartCodesErased D' o' cs`) has more variables than the dart wiring of `D`:
the four darts at each crossing of `cs`.  This file removes them by the calculus of wirings and
so identifies the two complexes.

The crossings of `cs` are treated one after the other, from the last to the first, as in the
definition of `TangleB.RawPD.straightened`, and at each crossing first the strand through the darts
`0` and `2`, then the strand through the darts `1` and `3`.  Pulling one strand straight
contracts the dart `x` at which it arrives and the dart `y` at which it leaves: the arc along the
edge that ends at `x`, the arc through the crossing from `x` to `y` and the arc along the edge
that starts at `y` become one arc, or, when the two edges are one edge from `y` to `x`, a circle.
In terms of the pairing `τ` of the darts by the edges this is `Diagram.detach τ x y`, and the
circles are counted by `TangleB.RawPD.closedStrands`.  What is left in the end are the darts in the
image of the relabelling `TangleB.RawPD.dartMap f r`, and the wiring is the dart wiring of `D`.

## Main definitions and results

* `KhovanovRozansky.reducedCodes D o cs R τ m`: the wiring after the darts of `R` are contracted.
* `KhovanovRozansky.ErasedState o R τ`: the conditions on `R` and `τ` kept along the way.
* `KhovanovRozansky.ErasedState.eraseStrand`: one strand is pulled straight.
* `KhovanovRozansky.isReduct_straightened`: all crossings of a final part of the list are pulled
  straight.
* `KhovanovRozansky.perm_map_dartCodes`: the dart wiring of `D`, read in the darts of `D'`, is
  the wiring reached in the end.
* `KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_of_erasesCarrying`: the complex of
  the dart wiring of `D` is equivalent to that of the dart wiring of `D'` with the crossings of
  `cs` pulled straight.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- In a list without repetition, the members with the property `p` are, up to order, one such
member `x` followed by the members with a property `q` that holds for the other members with
`p` only. -/
theorem perm_cons_filter {α : Type*} {l : List α} (hl : l.Nodup) {x : α} (hx : x ∈ l)
    (p q : α → Bool) (hpx : p x = true) (hq : ∀ y ∈ l, q y = true ↔ p y = true ∧ y ≠ x) :
    (l.filter p).Perm (x :: l.filter q) := by
  refine (List.perm_ext_iff_of_nodup (hl.filter p) (List.nodup_cons.2
    ⟨fun h => ((hq x hx).1 (List.mem_filter.1 h).2).2 rfl, hl.filter q⟩)).2 fun y => ?_
  rw [List.mem_cons, List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨hy, hpy⟩
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ⟨hy, (hq y hy).2 ⟨hpy, hyx⟩⟩
  · rintro (rfl | ⟨hy, hqy⟩)
    · exact ⟨hx, hpx⟩
    · exact ⟨hy, ((hq y hy).1 hqy).1⟩

variable {a b : ℕ} {n : ℕ}

section Codes

variable (D : TangleB.RawPD a b) (o : D.Orientation) (cs : List D.Crossing)

/-- The factors at the crossings of the dart wiring of an oriented diagram with the crossings of
the list `cs` pulled straight: the code of every crossing outside `cs`, and the two arcs through
every crossing of `cs`. -/
def crossingCodesErased : List (PieceCode D.Dart) :=
  (List.finRange D.numCrossings).flatMap fun c =>
    if c ∈ cs then Raw.throughCodes D o c else [Raw.crossingCode D o c]

/-- The dart wiring with the crossings of `cs` pulled straight, after the darts of `R` have been
contracted: the factors at the crossings that do not involve a dart of `R`, an arc from `d` to
`τ d` for every dart `d` outside `R` at which a strand leaves, and `m` circles. -/
def reducedCodes (R : Finset D.Dart) (τ : D.Dart → D.Dart) (m : ℕ) : List (PieceCode D.Dart) :=
  (crossingCodesErased D o cs).filter (fun p => ∀ v ∈ p.vars, v ∉ R) ++
    ((Raw.allDarts D).filter fun d => o.out d = true ∧ d ∉ R).map (fun d => .arc d (τ d)) ++
    List.replicate m .circle

/-- Before any dart is contracted, this is the dart wiring with the crossings of `cs` pulled
straight. -/
theorem reducedCodes_empty : reducedCodes D o cs ∅ D.edge D.loops = Raw.dartCodesErased D o cs := by
  unfold reducedCodes Raw.dartCodesErased Raw.edgeCodes crossingCodesErased
  congr 2
  · exact List.filter_eq_self.2 fun p _ => by simp
  · congr 1
    exact List.filter_congr fun d _ => by simp

variable {D o cs}

/-- The variables of a factor at the crossing `c` are darts at `c`, and there is one. -/
theorem exists_mem_vars_of_mem_ite {c : D.Crossing} {p : PieceCode D.Dart}
    (hp : p ∈ if c ∈ cs then Raw.throughCodes D o c else [Raw.crossingCode D o c]) :
    (∃ j, Sum.inl (c, j) ∈ p.vars) ∧ ∀ v ∈ p.vars, ∃ j, v = Sum.inl (c, j) := by
  split_ifs at hp
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨⟨_, List.mem_cons_self⟩, fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨_, rfl⟩
        · exact ⟨_, List.mem_singleton.1 hv⟩⟩
    · obtain rfl := List.mem_singleton.1 hp
      exact ⟨⟨_, List.mem_cons_self⟩, fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨_, rfl⟩
        · exact ⟨_, List.mem_singleton.1 hv⟩⟩
  · obtain rfl := List.mem_singleton.1 hp
    refine ⟨⟨_, List.mem_cons_self⟩, fun v hv => ?_⟩
    simp only [Raw.crossingCode, PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- Two factors at the crossing `c` with a common variable are the same factor. -/
theorem eq_of_mem_vars_of_mem_ite {c : D.Crossing} {p q : PieceCode D.Dart}
    (hp : p ∈ if c ∈ cs then Raw.throughCodes D o c else [Raw.crossingCode D o c])
    (hq : q ∈ if c ∈ cs then Raw.throughCodes D o c else [Raw.crossingCode D o c]) {v : D.Dart}
    (hvp : v ∈ p.vars) (hvq : v ∈ q.vars) : p = q := by
  have h4 : ∀ i : ZMod 4, i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 1 ∧ i ≠ i + 3 ∧ i ≠ i + 1 := by decide
  obtain ⟨h23, h21, h03, h01⟩ := h4 (Raw.outIndex o c)
  split_ifs at hp hq
  · simp only [Raw.throughCodes, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · simp only [PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hvp hvq
      rcases hvp with rfl | rfl <;> rcases hvq with h | h <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      · exact absurd h h23
      · exact absurd h h21
      · exact absurd h h03
      · exact absurd h h01
    · simp only [PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hvp hvq
      rcases hvp with rfl | rfl <;> rcases hvq with h | h <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      · exact absurd h.symm h23
      · exact absurd h.symm h03
      · exact absurd h.symm h21
      · exact absurd h.symm h01
    · rfl
  · rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]

/-- The list of factors at the crossings has no repetition. -/
theorem nodup_crossingCodesErased : (crossingCodesErased D o cs).Nodup := by
  unfold crossingCodesErased
  refine List.nodup_flatMap.2 ⟨fun c _ => ?_, ?_⟩
  · split_ifs
    · have h4 : ∀ i : ZMod 4, i + 2 ≠ i + 3 := by decide
      simp [Raw.throughCodes, h4]
    · exact List.nodup_singleton _
  · refine (List.nodup_finRange _).pairwise_of_forall_ne fun c _ c' _ hcc' => ?_
    intro p hp hp'
    obtain ⟨j, hj⟩ := (exists_mem_vars_of_mem_ite hp).1
    obtain ⟨j', hj'⟩ := (exists_mem_vars_of_mem_ite hp').2 _ hj
    exact hcc' (congrArg Prod.fst (Sum.inl_injective hj'))

/-- Two factors at the crossings with a common variable are the same factor. -/
theorem eq_of_mem_vars_of_mem_crossingCodesErased {p q : PieceCode D.Dart}
    (hp : p ∈ crossingCodesErased D o cs) (hq : q ∈ crossingCodesErased D o cs) {v : D.Dart}
    (hvp : v ∈ p.vars) (hvq : v ∈ q.vars) : p = q := by
  obtain ⟨c, -, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨c', -, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨j, hj⟩ := (exists_mem_vars_of_mem_ite hp).2 v hvp
  obtain ⟨j', hj'⟩ := (exists_mem_vars_of_mem_ite hq).2 v hvq
  obtain rfl : c = c' := congrArg Prod.fst (Sum.inl_injective (hj.symm.trans hj'))
  exact eq_of_mem_vars_of_mem_ite hp hq hvp hvq

/-- The conditions kept while crossings are pulled straight, for the set `R` of the darts that
have been contracted and the pairing `τ` of the darts: `τ` is an involution without fixed points
that reverses the directions and keeps the darts outside `R` outside `R`, and no end point is in
`R`. -/
structure ErasedState (o : D.Orientation) (R : Finset D.Dart) (τ : D.Dart → D.Dart) : Prop where
  /-- The pairing is an involution. -/
  invol : ∀ d, τ (τ d) = d
  /-- No dart is paired with itself. -/
  ne : ∀ d, τ d ≠ d
  /-- Of two paired darts, a strand leaves at exactly one. -/
  out : ∀ d, o.out (τ d) = !o.out d
  /-- The partner of a dart that is not contracted is not contracted. -/
  not_mem : ∀ d, d ∉ R → τ d ∉ R
  /-- No end point is contracted. -/
  inr_not_mem : ∀ p, Sum.inr p ∉ R

/-- The conditions are kept when an incoming dart `x` and an outgoing dart `y` outside `R`, not
end points, are paired with each other and contracted. -/
theorem ErasedState.detach {R R' : Finset D.Dart} {τ : D.Dart → D.Dart}
    (hs : ErasedState o R τ) {x y : D.Dart} (hx : x ∉ R) (hy : y ∉ R) (hox : o.out x = false)
    (hoy : o.out y = true) (hxl : ∀ p, Sum.inr p ≠ x) (hyl : ∀ p, Sum.inr p ≠ y)
    (hR' : ∀ d, d ∈ R' ↔ d ∈ R ∨ d = x ∨ d = y) : ErasedState o R' (Diagram.detach τ x y) := by
  have hne : x ≠ y := fun h => by
    rw [h, hoy] at hox
    exact Bool.noConfusion hox
  have hxx : Diagram.detach τ x y x = y := Diagram.detach_left hs.invol hs.ne hne
  have hyy : Diagram.detach τ x y y = x := Diagram.detach_right hs.ne hne
  refine ⟨Diagram.detach_detach hs.invol x y, Diagram.detach_ne hs.ne x y, fun d => ?_,
    fun d hd => ?_, fun p hp => ?_⟩
  · by_cases hdx : d = x
    · rw [hdx, hxx, hoy, hox]
      rfl
    by_cases hdy : d = y
    · rw [hdy, hyy, hoy, hox]
      rfl
    by_cases hτx : τ d = x
    · rw [Diagram.detach_apply_of_eq_left hs.invol hs.ne hne hτx, hs.out y, ← hs.invol d, hτx,
        hs.out x, hox, hoy]
      rfl
    by_cases hτy : τ d = y
    · rw [Diagram.detach_apply_of_eq_right hs.invol hs.ne hne hτy, hs.out x, ← hs.invol d, hτy,
        hs.out y, hox, hoy]
      rfl
    rw [Diagram.detach_apply_of_ne_of_ne hs.invol hdx hdy hτx hτy, hs.out d]
  · have hdR : d ∉ R := fun h => hd ((hR' d).2 (Or.inl h))
    have hdx : d ≠ x := fun h => hd ((hR' d).2 (Or.inr (Or.inl h)))
    have hdy : d ≠ y := fun h => hd ((hR' d).2 (Or.inr (Or.inr h)))
    intro h
    rcases (hR' _).1 h with h | h | h
    · by_cases hτx : τ d = x
      · rw [Diagram.detach_apply_of_eq_left hs.invol hs.ne hne hτx] at h
        exact hs.not_mem y hy h
      by_cases hτy : τ d = y
      · rw [Diagram.detach_apply_of_eq_right hs.invol hs.ne hne hτy] at h
        exact hs.not_mem x hx h
      rw [Diagram.detach_apply_of_ne_of_ne hs.invol hdx hdy hτx hτy] at h
      exact hs.not_mem d hdR h
    · apply hdy
      rw [← Diagram.detach_detach hs.invol x y d, h, hxx]
    · apply hdx
      rw [← Diagram.detach_detach hs.invol x y d, h, hyy]
  · rcases (hR' _).1 hp with h | h | h
    · exact hs.inr_not_mem p h
    · exact hxl p h
    · exact hyl p h

/-- **One strand is pulled straight.**  Let `x` and `y` be the darts at which a strand arrives at
and leaves a crossing that is pulled straight, neither of them contracted so far.  Then the two
darts may be contracted: the arcs that end at `x` and start at `y` are joined with the arc
through the crossing into one arc, or, if they are one arc from `y` to `x`, into a circle. -/
theorem ErasedState.eraseStrand (C : WiringCalculus n) {w : MvPolynomial (Fin a ⊕ Fin b) ℚ}
    {X : CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n w) ℤ} {R R' : Finset D.Dart}
    {τ : D.Dart → D.Dart} {m : ℕ} (hs : ErasedState o R τ)
    (h : IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) w X ↑R (reducedCodes D o cs R τ m))
    {x y : D.Dart} (hx : x ∉ R) (hy : y ∉ R) (hox : o.out x = false) (hoy : o.out y = true)
    (hxy : PieceCode.arc x y ∈ crossingCodesErased D o cs)
    (hR' : ∀ d, d ∈ R' ↔ d ∈ R ∨ d = x ∨ d = y) :
    ErasedState o R' (Diagram.detach τ x y) ∧
      IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) w X ↑R'
        (reducedCodes D o cs R' (Diagram.detach τ x y) (m + if τ x = y then 1 else 0)) := by
  have hne : x ≠ y := fun h => by
    rw [h, hoy] at hox
    exact Bool.noConfusion hox
  -- `x` and `y` are darts at a crossing
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hxy
  have hxl : ∀ p, Sum.inr p ≠ x := fun p hp => by
    obtain ⟨j, hj⟩ := (exists_mem_vars_of_mem_ite hc).2 x (by simp [PieceCode.vars])
    rw [← hp] at hj
    exact Sum.inr_ne_inl hj
  have hyl : ∀ p, Sum.inr p ≠ y := fun p hp => by
    obtain ⟨j, hj⟩ := (exists_mem_vars_of_mem_ite hc).2 y (by simp [PieceCode.vars])
    rw [← hp] at hj
    exact Sum.inr_ne_inl hj
  refine ⟨hs.detach hx hy hox hoy hxl hyl hR', ?_⟩
  -- the factors at the crossings
  have hcr : ((crossingCodesErased D o cs).filter fun p => ∀ v ∈ p.vars, v ∉ R).Perm
      (PieceCode.arc x y ::
        (crossingCodesErased D o cs).filter fun p => ∀ v ∈ p.vars, v ∉ R') := by
    refine perm_cons_filter nodup_crossingCodesErased hxy _ _ ?_ fun q hq => ?_
    · simp [PieceCode.vars, hx, hy]
    · simp only [decide_eq_true_eq]
      constructor
      · intro hq'
        refine ⟨fun v hv hvR => hq' v hv ((hR' v).2 (Or.inl hvR)), ?_⟩
        rintro rfl
        exact hq' x (by simp [PieceCode.vars]) ((hR' x).2 (Or.inr (Or.inl rfl)))
      · rintro ⟨hq', hqne⟩ v hv hvR
        rcases (hR' v).1 hvR with hvR | rfl | rfl
        · exact hq' v hv hvR
        · exact hqne (eq_of_mem_vars_of_mem_crossingCodesErased hq hxy hv
            (by simp [PieceCode.vars]))
        · exact hqne (eq_of_mem_vars_of_mem_crossingCodesErased hq hxy hv
            (by simp [PieceCode.vars]))
  -- the factors that are not touched
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = (Raw.allDarts D).filter fun d =>
      o.out d = true ∧ d ∉ R ∧ d ≠ τ x ∧ d ≠ y := ⟨_, rfl⟩
  have hE₀mem : ∀ d ∈ E₀, o.out d = true ∧ d ∉ R ∧ d ≠ τ x ∧ d ≠ y := fun d hd => by
    rw [hE₀] at hd
    exact of_decide_eq_true (List.mem_filter.1 hd).2
  obtain ⟨M, hM⟩ : ∃ M, M = ((crossingCodesErased D o cs).filter fun p => ∀ v ∈ p.vars, v ∉ R') ++
      E₀.map (fun d => PieceCode.arc d (τ d)) ++ List.replicate m PieceCode.circle := ⟨_, rfl⟩
  have hMvars : ∀ q ∈ M, ∀ v ∈ q.vars, v ≠ x ∧ v ≠ y := by
    intro q hq v hv
    rw [hM] at hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · have hvR : v ∉ R' := of_decide_eq_true (List.mem_filter.1 hq).2 v hv
        exact ⟨fun h => hvR ((hR' v).2 (Or.inr (Or.inl h))),
          fun h => hvR ((hR' v).2 (Or.inr (Or.inr h)))⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hq
        obtain ⟨hd₁, -, hd₃, hd₄⟩ := hE₀mem d hd
        simp only [PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · refine ⟨fun h => ?_, hd₄⟩
          rw [h, hox] at hd₁
          exact Bool.noConfusion hd₁
        · refine ⟨fun h => hd₃ (by rw [← h, hs.invol]), fun h => ?_⟩
          have h1 := hs.out d
          rw [h, hoy, hd₁] at h1
          exact Bool.noConfusion h1
    · rw [List.eq_of_mem_replicate hq] at hv
      exact absurd hv List.not_mem_nil
  by_cases hc' : τ x = y
  · -- the two arcs close up
    have hyx : τ y = x := by rw [← hc', hs.invol]
    rw [if_pos hc', Diagram.detach_of_eq hs.invol hc']
    have hE : ((Raw.allDarts D).filter fun d => o.out d = true ∧ d ∉ R).Perm (y :: E₀) := by
      rw [hE₀]
      refine perm_cons_filter (nodup_allDarts D) (Raw.mem_allDarts D y) _ _ (by simp [hoy, hy])
        fun d _ => ?_
      simp only [decide_eq_true_eq]
      rw [hc']
      tauto
    have hE' : ((Raw.allDarts D).filter fun d => o.out d = true ∧ d ∉ R') = E₀ := by
      rw [hE₀]
      refine List.filter_congr fun d _ => ?_
      rw [hc']
      have h1 : o.out d = true → d ≠ x := fun hd hdx => by
        rw [hdx, hox] at hd
        exact Bool.noConfusion hd
      have h2 := hR' d
      simp only [decide_eq_decide]
      tauto
    have h1 : (reducedCodes D o cs R τ m).Perm
        (PieceCode.arc y x :: PieceCode.arc x y :: M) := by
      rw [hM]
      unfold reducedCodes
      refine ((hcr.append (hE.map _)).append_right _).trans ?_
      rw [List.map_cons, hyx]
      exact List.perm_middle.append_right _
    have h2 := (h.perm C h1).loop C Sum.inr_injective hne hMvars hxl hyl (R' := ↑R') hR'
    refine h2.perm C ?_
    rw [hM]
    unfold reducedCodes
    rw [hE', List.replicate_succ', ← List.append_assoc]
    exact (List.perm_append_singleton _ _).symm
  · -- the three arcs are joined into one
    have hyx : τ y ≠ x := fun h => hc' (by rw [← h, hs.invol])
    rw [if_neg hc', Nat.add_zero]
    have hoτx : o.out (τ x) = true := by rw [hs.out, hox]; rfl
    have hE : ((Raw.allDarts D).filter fun d => o.out d = true ∧ d ∉ R).Perm (τ x :: y :: E₀) := by
      rw [hE₀]
      refine (perm_cons_filter (nodup_allDarts D) (Raw.mem_allDarts D (τ x)) _
        (fun d => o.out d = true ∧ d ∉ R ∧ d ≠ τ x) (by simp [hoτx, hs.not_mem x hx])
        fun d _ => by simp only [decide_eq_true_eq, and_assoc]).trans (List.Perm.cons _ ?_)
      refine perm_cons_filter (nodup_allDarts D) (Raw.mem_allDarts D y) _ _
        (by simp [hoy, hy, Ne.symm hc']) fun d _ => ?_
      simp only [decide_eq_true_eq]
      tauto
    have hE' : ((Raw.allDarts D).filter fun d => o.out d = true ∧ d ∉ R').Perm (τ x :: E₀) := by
      rw [hE₀]
      refine perm_cons_filter (nodup_allDarts D) (Raw.mem_allDarts D (τ x)) _ _ ?_ fun d _ => ?_
      · have h1 : τ x ∉ R' := fun h => by
          rcases (hR' _).1 h with h | h | h
          · exact hs.not_mem x hx h
          · exact hs.ne x h
          · exact hc' h
        simp [hoτx, h1]
      · have h1 : o.out d = true → d ≠ x := fun hd hdx => by
          rw [hdx, hox] at hd
          exact Bool.noConfusion hd
        have h2 := hR' d
        simp only [decide_eq_true_eq]
        tauto
    have h1 : (reducedCodes D o cs R τ m).Perm
        (PieceCode.arc (τ x) x :: PieceCode.arc x y :: PieceCode.arc y (τ y) :: M) := by
      rw [hM]
      unfold reducedCodes
      refine ((hcr.append (hE.map _)).append_right _).trans ?_
      rw [List.map_cons, List.map_cons, hs.invol]
      exact ((List.perm_middle (l₁ := PieceCode.arc x y :: _)).trans
        ((List.perm_middle.cons _).cons _)).append_right _
    have h2 := (h.perm C h1).contract C Sum.inr_injective hne (hs.ne x) hc' hyx (hs.ne y)
      hMvars hxl hyl (R' := ↑R') hR'
    refine h2.perm C ?_
    rw [hM]
    unfold reducedCodes
    have h3 : E₀.map (fun d => PieceCode.arc d (Diagram.detach τ x y d)) =
        E₀.map (fun d => PieceCode.arc d (τ d)) := by
      refine List.map_congr_left fun d hd => ?_
      have hv := hMvars (PieceCode.arc d (τ d)) (by
        rw [hM]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hd)))
      have hv₁ := hv d (by simp [PieceCode.vars])
      have hv₂ := hv (τ d) (by simp [PieceCode.vars])
      rw [Diagram.detach_apply_of_ne_of_ne hs.invol hv₁.1 hv₁.2 hv₂.1 hv₂.2]
    refine List.Perm.symm (((List.Perm.append_left _ (hE'.map _)).append_right _).trans ?_)
    rw [List.map_cons, Diagram.detach_partner hs.invol hs.ne hne, h3]
    exact List.perm_middle.append_right _

/-- The arc through a crossing from the dart opposite to an outgoing dart `(c, j)` to this dart
is one of the two arcs through the crossing. -/
theorem arc_mem_throughCodes (c : D.Crossing) {j : ZMod 4}
    (hj : o.out (Sum.inl (c, j)) = true) :
    PieceCode.arc (Sum.inl (c, j + 2)) (Sum.inl (c, j)) ∈ Raw.throughCodes D o c := by
  have h1 := out_outIndex_add o c (j - Raw.outIndex o c)
  rw [add_sub_cancel, hj] at h1
  rcases of_decide_eq_true h1.symm with h2 | h2
  · obtain rfl : j = Raw.outIndex o c := sub_eq_zero.1 h2
    exact List.mem_cons_self
  · obtain rfl : j = Raw.outIndex o c + 1 := by rw [← h2, add_sub_cancel]
    rw [show Raw.outIndex o c + 1 + 2 = Raw.outIndex o c + 3 by ring]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **The strand through two opposite darts is pulled straight.**  The darts `(c, k)` and
`(c, k + 2)` of a crossing `c` that is pulled straight, neither contracted so far, may be
contracted, whichever the direction of the strand. -/
theorem ErasedState.erasePair (C : WiringCalculus n) {w : MvPolynomial (Fin a ⊕ Fin b) ℚ}
    {X : CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n w) ℤ} {R R' : Finset D.Dart}
    {τ : D.Dart → D.Dart} {m : ℕ} (hs : ErasedState o R τ)
    (h : IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) w X ↑R (reducedCodes D o cs R τ m))
    {c : D.Crossing} (hc : c ∈ cs) {k k' : ZMod 4} (hk' : k' = k + 2)
    (hk : Sum.inl (c, k) ∉ R) (hkR : Sum.inl (c, k') ∉ R)
    (hR' : ∀ d, d ∈ R' ↔ d ∈ R ∨ d = Sum.inl (c, k) ∨ d = Sum.inl (c, k')) :
    ErasedState o R' (Diagram.detach τ (Sum.inl (c, k)) (Sum.inl (c, k'))) ∧
      IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) w X ↑R'
        (reducedCodes D o cs R' (Diagram.detach τ (Sum.inl (c, k)) (Sum.inl (c, k')))
          (m + if τ (Sum.inl (c, k)) = Sum.inl (c, k') then 1 else 0)) := by
  subst hk'
  have hmem : ∀ j, o.out (Sum.inl (c, j)) = true →
      PieceCode.arc (Sum.inl (c, j + 2)) (Sum.inl (c, j)) ∈ crossingCodesErased D o cs :=
    fun j hj => List.mem_flatMap.2 ⟨c, List.mem_finRange c, by
      rw [if_pos hc]
      exact arc_mem_throughCodes c hj⟩
  have hopp : o.out (Sum.inl (c, k + 2)) = !o.out (Sum.inl (c, k)) := o.out_opp (c, k)
  cases hout : o.out (Sum.inl (c, k))
  · -- the strand arrives at `(c, k)` and leaves at `(c, k + 2)`
    rw [hout] at hopp
    have harc := hmem (k + 2) hopp
    rw [show k + 2 + 2 = k from (by decide : ∀ k : ZMod 4, k + 2 + 2 = k) k] at harc
    exact hs.eraseStrand C h hk hkR hout hopp harc hR'
  · -- the strand arrives at `(c, k + 2)` and leaves at `(c, k)`
    rw [hout] at hopp
    have hne : (Sum.inl (c, k + 2) : D.Dart) ≠ Sum.inl (c, k) := fun h => by
      rw [h, hout] at hopp
      exact Bool.noConfusion hopp
    have key := hs.eraseStrand C h hkR hk hopp hout (hmem k hout) (R' := R') fun d => by
      rw [hR' d]
      tauto
    rw [Diagram.detach_comm hs.invol hs.ne hne] at key
    have hiff : τ (Sum.inl (c, k + 2)) = Sum.inl (c, k) ↔
        τ (Sum.inl (c, k)) = Sum.inl (c, k + 2) :=
      ⟨fun h => by rw [← h, hs.invol], fun h => by rw [← h, hs.invol]⟩
    simp only [hiff] at key
    exact key

/-- **A crossing is pulled straight.**  The four darts of a crossing `c` that is pulled
straight, none of them contracted so far, may be contracted: first the strand through `(c, 0)`
and `(c, 2)`, then the strand through `(c, 1)` and `(c, 3)`. -/
theorem ErasedState.eraseCrossing (C : WiringCalculus n) {w : MvPolynomial (Fin a ⊕ Fin b) ℚ}
    {X : CochainComplex (GradedFactorization (Fin a ⊕ Fin b) n w) ℤ} {R R' : Finset D.Dart}
    {τ : D.Dart → D.Dart} {m : ℕ} (hs : ErasedState o R τ)
    (h : IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) w X ↑R (reducedCodes D o cs R τ m))
    {c : D.Crossing} (hc : c ∈ cs) (hcR : ∀ j, Sum.inl (c, j) ∉ R)
    (hR' : ∀ d, d ∈ R' ↔ d ∈ R ∨ ∃ j, d = Sum.inl (c, j)) :
    ErasedState o R' (Diagram.detach (Diagram.detach τ (Sum.inl (c, 0)) (Sum.inl (c, 2)))
        (Sum.inl (c, 1)) (Sum.inl (c, 3))) ∧
      IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) w X ↑R'
        (reducedCodes D o cs R' (Diagram.detach (Diagram.detach τ (Sum.inl (c, 0)) (Sum.inl (c, 2)))
            (Sum.inl (c, 1)) (Sum.inl (c, 3)))
          (m + (if τ (Sum.inl (c, 0)) = Sum.inl (c, 2) then 1 else 0) +
            if Diagram.detach τ (Sum.inl (c, 0)) (Sum.inl (c, 2)) (Sum.inl (c, 1)) =
              Sum.inl (c, 3) then 1 else 0)) := by
  obtain ⟨hs₁, h₁⟩ := hs.erasePair C h hc (k := 0) (k' := 2) (by decide) (hcR 0) (hcR 2)
    (R' := insert (Sum.inl (c, 0)) (insert (Sum.inl (c, 2)) R)) fun d => by
      rw [Finset.mem_insert, Finset.mem_insert]
      tauto
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hne : ∀ {j j' : ZMod 4}, j ≠ j' → (Sum.inl (c, j) : D.Dart) ≠ Sum.inl (c, j') :=
    fun hj h => hj (congrArg Prod.snd (Sum.inl_injective h))
  refine hs₁.erasePair C h₁ hc (k := 1) (k' := 3) (by decide) ?_ ?_ fun d => ?_
  · rw [Finset.mem_insert, Finset.mem_insert]
    rintro (h | h | h)
    · exact hne (by decide) h
    · exact hne (by decide) h
    · exact hcR 1 h
  · rw [Finset.mem_insert, Finset.mem_insert]
    rintro (h | h | h)
    · exact hne (by decide) h
    · exact hne (by decide) h
    · exact hcR 3 h
  · rw [hR' d, Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro (h | ⟨j, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr h))
      · rcases h4 j with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr rfl)
    · rintro ((h | h | h) | h | h)
      · exact Or.inr ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩

variable (D) in
/-- The darts at the crossings of the list `cs`. -/
def erasedDarts (cs : List D.Crossing) : Finset D.Dart :=
  Finset.univ.filter fun d => ∃ x : D.Crossing × ZMod 4, x.1 ∈ cs ∧ d = Sum.inl x

/-- A dart is at a crossing of the list `cs` when it is a dart `Sum.inl x` at a crossing `x.1`
of the list. -/
theorem mem_erasedDarts {cs : List D.Crossing} {d : D.Dart} :
    d ∈ erasedDarts D cs ↔ ∃ x : D.Crossing × ZMod 4, x.1 ∈ cs ∧ d = Sum.inl x := by
  simp [erasedDarts]

variable (D o cs) in
/-- **All crossings of a list are pulled straight.**  The complex of the dart wiring with the
crossings of `cs` pulled straight is that of the wiring in which, for a final part `cs₂` of the
list, the darts at the crossings of `cs₂` are contracted: the arcs along the edges are replaced
by arcs along the pairing `D.straightened cs₂`, with one more circle for every strand that
closes up. -/
theorem isReduct_straightened (C : WiringCalculus n) (hcs : cs.Nodup)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (cs₂ : List D.Crossing)
    (hsuf : cs₂ <:+ cs) :
    ErasedState o (erasedDarts D cs₂) (D.straightened cs₂) ∧
      IsReduct n (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)
        (wiringComplex n (Raw.dartCodesErased D o cs) Sum.inr (boundaryPotential n ε))
        ↑(erasedDarts D cs₂)
        (reducedCodes D o cs (erasedDarts D cs₂) (D.straightened cs₂)
          (D.loops + D.closedStrands cs₂)) := by
  induction cs₂ with
  | nil =>
    have h0 : erasedDarts D [] = ∅ := by
      ext d
      simp [mem_erasedDarts]
    rw [h0]
    refine ⟨⟨D.edge_edge, D.edge_ne, o.out_edge, fun d _ => Finset.notMem_empty _,
      fun p => Finset.notMem_empty _⟩, ?_⟩
    show IsReduct n _ _ _ ↑(∅ : Finset D.Dart) (reducedCodes D o cs ∅ D.edge (D.loops + 0))
    rw [Nat.add_zero, reducedCodes_empty, Finset.coe_empty]
    exact IsReduct.refl _ _ _ (wiringPiece_dartCodesErased_fst D o cs ε hε)
  | cons c cs₂ ih =>
    obtain ⟨hs, h⟩ := ih ((List.suffix_cons c cs₂).trans hsuf)
    have hnd : (c :: cs₂).Nodup := hsuf.sublist.nodup hcs
    have hcR : ∀ j, Sum.inl (c, j) ∉ erasedDarts D cs₂ := fun j hj => by
      obtain ⟨x, hx, hxe⟩ := mem_erasedDarts.1 hj
      obtain rfl : (c, j) = x := Sum.inl_injective hxe
      exact (List.nodup_cons.1 hnd).1 hx
    have key := hs.eraseCrossing C h (hsuf.subset List.mem_cons_self) hcR
      (R' := erasedDarts D (c :: cs₂)) fun d => by
        rw [mem_erasedDarts, mem_erasedDarts]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases List.mem_cons.1 hx with hx | hx
          · exact Or.inr ⟨x.2, by rw [← hx]⟩
          · exact Or.inl ⟨x, hx, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
          · exact ⟨(c, j), List.mem_cons_self, rfl⟩
    have hm : D.loops + D.closedStrands (c :: cs₂) =
        D.loops + D.closedStrands cs₂ +
          (if D.straightened cs₂ (Sum.inl (c, 0)) = Sum.inl (c, 2) then 1 else 0) +
          if Diagram.detach (D.straightened cs₂) (Sum.inl (c, 0)) (Sum.inl (c, 2))
            (Sum.inl (c, 1)) = Sum.inl (c, 3) then 1 else 0 := by
      simp only [TangleB.RawPD.closedStrands, Nat.add_assoc]
    rw [hm]
    exact key

/-- The factors at the crossings that involve no dart of a crossing of `cs` are the codes of the
crossings outside `cs`. -/
theorem filter_crossingCodesErased :
    ((crossingCodesErased D o cs).filter fun p => ∀ v ∈ p.vars, v ∉ erasedDarts D cs) =
      ((List.finRange D.numCrossings).filter fun c => c ∉ cs).map (Raw.crossingCode D o) := by
  unfold crossingCodesErased
  rw [List.filter_flatMap]
  induction List.finRange D.numCrossings with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, ih]
    by_cases hc : c ∈ cs
    · rw [List.filter_cons_of_neg (by simpa using hc)]
      refine List.append_left_eq_self.2 (List.filter_eq_nil_iff.2 fun p hp => ?_)
      obtain ⟨j, hj⟩ := (exists_mem_vars_of_mem_ite hp).1
      simp only [decide_eq_true_eq]
      exact fun h => h _ hj (mem_erasedDarts.2 ⟨(c, j), hc, rfl⟩)
    · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, if_neg hc]
      refine congrArg (· ++ _) (List.filter_eq_self.2 fun p hp => ?_)
      simp only [decide_eq_true_eq]
      intro v hv hvR
      obtain ⟨j, rfl⟩ := (exists_mem_vars_of_mem_ite (cs := cs) (by rw [if_neg hc]; exact hp)).2
        v hv
      obtain ⟨x, hx, hxe⟩ := mem_erasedDarts.1 hvR
      obtain rfl : (c, j) = x := Sum.inl_injective hxe
      exact hc hx

end Codes

section Erases

variable {D D' : TangleB.RawPD a b} (o : D.Orientation) (o' : D'.Orientation)
  {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The map of darts given by an injective map of crossings and rotations is injective. -/
theorem dartMap_injective (hf : Function.Injective f) :
    Function.Injective (TangleB.RawPD.dartMap f r) := by
  rintro (⟨c, j⟩ | p) (⟨c', j'⟩ | p') h
  · simp only [TangleB.RawPD.dartMap, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain rfl := hf h.1
    rw [add_right_cancel h.2]
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- When the crossings of `cs` are those outside the image of `f`, the darts in the image of the
map of darts are the darts at the crossings outside `cs` and the end points. -/
theorem mem_range_dartMap_iff (hcs : ∀ c, c ∈ cs ↔ ∀ x, f x ≠ c) (d : D'.Dart) :
    d ∈ Set.range (TangleB.RawPD.dartMap f r) ↔ d ∉ erasedDarts D' cs := by
  rw [mem_erasedDarts]
  constructor
  · rintro ⟨d₀, rfl⟩ ⟨x, hx, hxe⟩
    rcases d₀ with ⟨c, j⟩ | p
    · obtain rfl : (f c, j + r c) = x := Sum.inl_injective hxe
      exact (hcs _).1 hx c rfl
    · exact Sum.inr_ne_inl hxe
  · intro hd
    rcases d with ⟨c, j⟩ | p
    · have hc : c ∉ cs := fun hc => hd ⟨(c, j), hc, rfl⟩
      rw [hcs c, not_forall] at hc
      obtain ⟨x, hx⟩ := hc
      obtain rfl : f x = c := not_not.1 hx
      exact ⟨Sum.inl (x, j - r x), by simp [TangleB.RawPD.dartMap]⟩
    · exact ⟨Sum.inr p, rfl⟩

variable {o o'}

/-- When the directions are carried, the outgoing position at the image of a crossing is the
outgoing position at the crossing, rotated. -/
theorem outIndex_dartMap (hout : ∀ d, o'.out (TangleB.RawPD.dartMap f r d) = o.out d)
    (c : D.Crossing) : Raw.outIndex o' (f c) = Raw.outIndex o c + r c := by
  obtain ⟨h0, h1⟩ := out_outIndex o c
  refine outIndex_eq_of_out o' (f c) _ ?_ ?_
  · rw [← h0, ← hout]
    rfl
  · rw [← h1, ← hout, add_right_comm]
    rfl

/-- When the strands in front and the directions are carried, the code of a crossing, with its
variables renamed by the map of darts, is the code of the image of the crossing. -/
theorem map_crossingCode_dartMap
    (hover : ∀ x : D.Crossing × ZMod 4, D'.isOver (f x.1, x.2 + r x.1) = D.isOver x)
    (hout : ∀ d, o'.out (TangleB.RawPD.dartMap f r d) = o.out d) (c : D.Crossing) :
    (Raw.crossingCode D o c).map (TangleB.RawPD.dartMap f r) = Raw.crossingCode D' o' (f c) := by
  have hpos : Raw.isPositive D' o' (f c) = Raw.isPositive D o c := by
    unfold Raw.isPositive
    rw [outIndex_dartMap hout c]
    exact congrArg (!·) (hover (c, Raw.outIndex o c))
  unfold Raw.crossingCode
  rw [hpos, outIndex_dartMap hout c]
  simp only [PieceCode.map, TangleB.RawPD.dartMap, add_right_comm]

/-- **The dart wiring of a diagram with crossings erased.**  If `D` is `D'` with the crossings
of `cs` erased, directions carried, the dart wiring of `D`, read in the darts of `D'`, is up to
the order of its factors the dart wiring of `D'` with the crossings of `cs` pulled straight and
their darts contracted. -/
theorem perm_map_dartCodes (h : D'.ErasesVia cs D f r)
    (hout : ∀ d, o'.out (TangleB.RawPD.dartMap f r d) = o.out d) :
    ((Raw.dartCodes D o).map (PieceCode.map (TangleB.RawPD.dartMap f r))).Perm
      (reducedCodes D' o' cs (erasedDarts D' cs) (D'.straightened cs)
        (D'.loops + D'.closedStrands cs)) := by
  obtain ⟨hloops, hf, hcs, hedge, hover⟩ := h
  have hflat : ((List.finRange D.numCrossings).flatMap fun c =>
      if c ∈ ([] : List D.Crossing) then Raw.throughCodes D o c else [Raw.crossingCode D o c]) =
      (List.finRange D.numCrossings).map (Raw.crossingCode D o) := by
    rw [← List.flatMap_pure_eq_map]
    refine List.flatMap_congr fun c _ => ?_
    rw [if_neg List.not_mem_nil]
    rfl
  unfold Raw.dartCodes Raw.dartCodesErased reducedCodes
  rw [filter_crossingCodesErased, hflat, List.map_append, List.map_append]
  refine (List.Perm.append ?_ ?_).append ?_
  · -- the crossings
    rw [List.map_map]
    have h1 : (PieceCode.map (TangleB.RawPD.dartMap f r) ∘ Raw.crossingCode D o) =
        Raw.crossingCode D' o' ∘ f := funext fun c => map_crossingCode_dartMap hover hout c
    rw [h1, ← List.map_map]
    refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hf)
      ((List.nodup_finRange _).filter _)).2 fun c => ?_)
    rw [List.mem_map, List.mem_filter, decide_eq_true_eq, hcs c, not_forall]
    exact ⟨fun ⟨x, _, hx⟩ => ⟨List.mem_finRange c, x, not_not.2 hx⟩,
      fun ⟨_, x, hx⟩ => ⟨x, List.mem_finRange x, not_not.1 hx⟩⟩
  · -- the arcs along the edges
    unfold Raw.edgeCodes
    rw [List.map_map]
    have h2 : (PieceCode.map (TangleB.RawPD.dartMap f r) ∘ fun d => PieceCode.arc d (D.edge d)) =
        (fun d' => PieceCode.arc d' (D'.straightened cs d')) ∘ TangleB.RawPD.dartMap f r :=
      funext fun d => by
        simp only [Function.comp_apply, PieceCode.map, hedge]
    rw [h2, ← List.map_map]
    refine List.Perm.map _ ((List.perm_ext_iff_of_nodup
      (((nodup_allDarts D).filter _).map (dartMap_injective hf))
      ((nodup_allDarts D').filter _)).2 fun d' => ?_)
    rw [List.mem_map, List.mem_filter, decide_eq_true_eq, ← mem_range_dartMap_iff hcs]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨Raw.mem_allDarts D' _, (hout d).trans (List.mem_filter.1 hd).2, d, rfl⟩
    · rintro ⟨-, hd', d, rfl⟩
      exact ⟨d, List.mem_filter.2 ⟨Raw.mem_allDarts D d, (hout d).symm.trans hd'⟩, rfl⟩
  · -- the circles
    rw [List.map_replicate, hloops]
    exact List.Perm.refl _

/-- **Erasing crossings.**  If `D` is `D'` with the crossings of `cs` erased, directions carried,
the complex of the dart wiring of `D` is equivalent to that of the dart wiring of `D'` in which
each crossing of `cs` is replaced by the two arcs through it. -/
theorem WiringCalculus.complexEquiv_dartComplex_of_erasesCarrying (C : WiringCalculus n)
    (o : D.Orientation) (o' : D'.Orientation) (cs : List D'.Crossing) (hcs : cs.Nodup)
    (h : D'.ErasesCarrying cs D o'.out o.out) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (wiringComplex n (Raw.dartCodesErased D' o' cs) (Sum.inr : Fin a ⊕ Fin b → D'.Dart)
        (boundaryPotential n ε)) := by
  obtain ⟨f, r, hvia, hout⟩ := h
  have hε' : ∀ p, o'.out (Sum.inr p) = ε p := fun p => (hout (Sum.inr p)).trans (hε p)
  obtain ⟨-, hred⟩ := isReduct_straightened D' o' cs C hcs ε hε' cs List.suffix_rfl
  exact (hred.complexEquiv C (TangleB.RawPD.dartMap f r) (dartMap_injective hvia.2.1)
    (mem_range_dartMap_iff hvia.2.2.1) Sum.inr (fun _ => rfl) (Raw.dartCodes D o)
    (perm_map_dartCodes hvia hout)).symm

end Erases

end KhovanovRozansky
