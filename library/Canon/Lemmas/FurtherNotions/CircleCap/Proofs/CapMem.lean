/-
Capped surfaces lie in the chains of the pairing at the new interval.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMoves
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapRim

/-!
# Capped stable surfaces

If no unit is at the marked point of the circle, all terms of a capped stable surface are stable.
With a unit there, the first term is one disc around the new interval and the other ones vanish.

## Main results

* `FurtherNotions.CircleCap.exists_cap_sub_mem`: the capped surface is one term up to sign and stable
  terms with more slots around the interval.
* `FurtherNotions.CircleCap.cap_mem`: capped surfaces are critical up to surfaces in which the edge of
  the pairing is missing.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {K : Type w} [Field K] [CharZero K] {d : ℤ} {α β X : OpenClosedBoundary L}
  {b : L}

/-- A disc beside the interval was one beside the circle. -/
theorem disc_mem_besideInterval {w : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))} (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (h : disc w ∈ post.map (besideInterval X b)) : disc w ∈ post := by
  obtain ⟨z, hz, e⟩ := List.mem_map.1 h
  have := hpost z hz
  cases z <;> simp_all [besideInterval, annulusIndex]

/-- An edge beside the interval was one beside the circle. -/
theorem edge_mem_besideInterval {a c : ℕ} {post : CellList α (X.union (circleBoundary L))}
    (h : edge a c ∈ post.map (besideInterval X b)) : edge a c ∈ post := by
  obtain ⟨z, hz, e⟩ := List.mem_map.1 h
  cases z <;> first | (rw [besideInterval] at e; split at e <;> cases e) | simp_all [besideInterval]

section Stable

variable {w : ℕ × Option L} {post : CellList α (X.union (circleBoundary L))}

/-- A list with the small discs and the edges of a stable surface, without a unit at the marked
point of the circle, is stable. -/
theorem isStable_of_post {rest : List (ℕ × Option L)} (hann : ∀ z ∈ post, z.annulusIndex = none)
    (hst : CellList.IsStable (annulus (capCircle X) (w :: rest) :: post))
    {m : CellList α (X.union (capInterval b))}
    (h₁ : ∀ w', disc w' ∈ m → w'.length ≤ 2 → disc w' ∈ post)
    (h₂ : ∀ a c, edge a c ∈ m → a ∈ CellList.slots post ∨ c ∈ CellList.slots post →
      edge a c ∈ post)
    (h₃ : ∀ u lu, disc [(u, lu)] ∈ m → edge w.1 u ∉ m ∧ edge u w.1 ∉ m) : m.IsStable := by
  intro w' hw hw' a c hac hc
  have hd := h₁ w' hw (by omega)
  have hc' : c ∈ CellList.slots post := CellList.mem_slots.2 ⟨_, hd, hc⟩
  refine (hst w' (List.mem_cons_of_mem _ hd) hw' a c
    (hac.imp (fun h => List.mem_cons_of_mem _ (h₂ a c h (.inr hc')))
      fun h => List.mem_cons_of_mem _ (h₂ c a h (.inl hc'))) hc).imp_right ?_
  rintro ⟨h₄, c', z, t, hz, rfl⟩
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 h₄
  rcases List.mem_cons.1 hz with hz | hz
  · obtain ⟨-, rfl, -⟩ : c' = _ ∧ z = w ∧ _ := by simpa using hz
    obtain rfl : c = u.1 := by simpa using hc
    exact (hac.elim (h₃ _ _ hw).1 (h₃ _ _ hw).2).elim
  · exact absurd (hann _ hz) (by simp [annulusIndex])

/-- The slots of the other items. -/
theorem mem_slots_cons {x : CellItem L _ _ _ _} {l : CellList α β} {a : ℕ} (ha : a ∈ l.slots) :
    a ∈ CellList.slots (x :: l) := by
  obtain ⟨z, hz, ha⟩ := CellList.mem_slots.1 ha
  exact CellList.mem_slots.2 ⟨z, List.mem_cons_of_mem _ hz, ha⟩

/-- If no unit is at the marked point of the circle, the terms of the capped surface are stable. -/
theorem isStable_capTerm (hX : X.numClosed = 0) {P B R : List (ℕ × Option L)}
    (hl : CellList.IsNodal (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post))
    (hst : CellList.IsStable (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post))
    (hu : ∀ u lu, disc [(u, lu)] ∈ post → edge w.1 u ∉ post ∧ edge u w.1 ∉ post) {v x y p q : ℕ}
    (hs : (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post)).Nodup) :
    (capTerm X b v x y p q w P B R post).IsStable := by
  have hann := annulusIndex_eq_none hX hl
  have hdisc (w') (hw : disc w' ∈ capTerm X b v x y p q w P B R post) (hw' : w'.length ≤ 2) :
      disc w' ∈ post := by
    refine disc_mem_besideInterval (b := b) hann ?_
    simp only [capTerm, List.mem_cons, disc.injEq, reduceCtorEq, false_or] at hw
    rcases hw with rfl | rfl | hw
    · simp at hw'
    · simp only [List.length_cons, List.length_append] at hw'
      omega
    · exact hw
  have hedge (a c) (h : edge a c ∈ capTerm X b v x y p q w P B R post)
      (h' : a ∈ CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post) ∨
        c ∈ CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post)) :
      edge a c ∈ post := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hs
    simp only [capTerm, List.mem_cons, edge.injEq, reduceCtorEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · exact (h'.elim hs.2.1.2.2.2 hs.2.2.2.1.2).elim
    · exact (h'.elim hs.2.2.1.2.2 hs.2.2.2.2.1).elim
    · exact edge_mem_besideInterval h
  have hw : w.1 ∈ CellList.slots (annulus (capCircle X) (w :: (P ++ B ++ R)) :: post) :=
    CellList.mem_slots.2 ⟨_, List.mem_cons_self, by simp [word]⟩
  refine isStable_of_post hann hst hdisc
    (fun a c h h' => hedge a c h (h'.imp mem_slots_cons mem_slots_cons)) fun u lu h => ?_
  have hu' := hu u lu (hdisc _ h (by simp))
  exact ⟨fun h => hu'.1 (hedge _ _ h (.inl hw)), fun h => hu'.2 (hedge _ _ h (.inr hw))⟩

/-- With a unit at the marked point of the circle, one disc around the interval is stable. -/
theorem isStable_loop (hX : X.numClosed = 0) {B : List (ℕ × Option L)} {u : ℕ} {lu : Option L}
    (hl : CellList.IsNodal
      (annulus (capCircle X) (w :: B) :: disc [(u, lu)] :: edge w.1 u :: post))
    (hst : CellList.IsStable
      (annulus (capCircle X) (w :: B) :: disc [(u, lu)] :: edge w.1 u :: post))
    {v x y : ℕ} (hs : (v :: x :: y :: CellList.slots
      (annulus (capCircle X) (w :: B) :: disc [(u, lu)] :: edge w.1 u :: post)).Nodup)
    {lx : Option L} :
    CellList.IsStable (disc ((v, some b) :: (x, lx) :: (B ++ [(y, some b)])) :: edge x y ::
      openOut (capSlot X b) v :: post.map (besideInterval X b)) := by
  have hann := annulusIndex_eq_none hX hl
  have hw : w.1 ∈ CellList.slots
      (annulus (capCircle X) (w :: B) :: disc [(u, lu)] :: edge w.1 u :: post) :=
    CellList.mem_slots.2 ⟨_, List.mem_cons_self, by simp [word]⟩
  have hT {a c : ℕ} (h : edge a c ∈ post) : a ≠ w.1 ∧ c ≠ w.1 := by
    have hn := hl.ends_perm.nodup_iff.2 hl.nodup_slots
    simp only [List.flatMap_cons, ends, List.nil_append, List.cons_append, List.nodup_cons,
      List.mem_cons, not_or, List.mem_flatMap, not_exists, not_and] at hn
    have := hn.1.2 _ h
    simp only [List.mem_cons, not_or] at this
    exact ⟨Ne.symm this.1, Ne.symm this.2.1⟩
  simp only [List.nodup_cons, List.mem_cons, not_or] at hs
  refine isStable_of_post hann hst (fun w' hw hw' => ?_) (fun a c h h' => ?_) fun u' lu' _ => ?_
  · simp only [List.mem_cons, disc.injEq, reduceCtorEq, false_or] at hw
    rcases hw with rfl | hw
    · simp at hw'
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (disc_mem_besideInterval
        (fun z hz => hann z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) hw))
  · simp only [List.mem_cons, edge.injEq, reduceCtorEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact (h'.elim (fun h => hs.2.1.2 (mem_slots_cons h))
        fun h => hs.2.2.1 (mem_slots_cons h)).elim
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (edge_mem_besideInterval h))
  · simp only [List.mem_cons, edge.injEq, reduceCtorEq, false_or]
    refine ⟨?_, ?_⟩ <;> rintro (⟨h, h'⟩ | h)
    · exact hs.2.1.2 (h ▸ hw)
    · exact (hT (edge_mem_besideInterval h)).1 rfl
    · exact hs.2.2.1 (h' ▸ hw)
    · exact (hT (edge_mem_besideInterval h)).2 rfl

end Stable

section Unit

variable {v x y p q u : ℕ} {lu : Option L} {w : ℕ × Option L} {P B R : List (ℕ × Option L)}
  {T : CellList α (X.union (circleBoundary L))}

/-- A term with a unit at the marked point of the circle, the unit in front. -/
theorem perm_capTerm_unit : (capTerm X b v x y p q w P B R
      (disc [(u, lu)] :: edge w.1 u :: T)).Perm (disc [(u, lu)] :: edge w.1 u ::
        disc (w :: (P ++ (p, some b) :: (q, lastBrane (w :: (P ++ B))) :: R)) ::
          disc ((v, some b) :: (x, lastBrane (w :: P)) :: (B ++ [(y, some b)])) ::
            edge x p :: edge y q :: openOut (capSlot X b) v :: T.map (besideInterval X b)) :=
  (List.perm_append_comm_assoc
    [disc ((v, some b) :: (x, lastBrane (w :: P)) :: (B ++ [(y, some b)])),
      disc (w :: (P ++ (p, some b) :: (q, lastBrane (w :: (P ++ B))) :: R)), edge x p, edge y q,
        openOut (capSlot X b) v] [disc [(u, lu)], edge w.1 u] (T.map (besideInterval X b))).trans
    (((List.Perm.swap _ _ _).cons _).cons _)

omit [CharZero K] in
/-- A unit at a disc with more than three slots gives zero. -/
theorem chainClass_capTerm_unit (hPR : P ++ R ≠ []) :
    chainClass K d (capTerm X b v x y p q w P B R (disc [(u, lu)] :: edge w.1 u :: T)) = 0 := by
  obtain ⟨s, hs⟩ := exists_chainClass_perm (K := K) (d := d) (perm_capTerm_unit (X := X) (b := b)
    (v := v) (x := x) (y := y) (p := p) (q := q) (w := w) (P := P) (B := B) (R := R) (u := u)
    (lu := lu) (T := T)) []
  have h := chainClass_unit_disc_of_mem (K := K) (d := d) (α := α) (β := X.union (capInterval b)) []
    [] (disc ((v, some b) :: (x, lastBrane (w :: P)) :: (B ++ [(y, some b)])) :: edge x p ::
      edge y q :: openOut (capSlot X b) v :: T.map (besideInterval X b)) (a := w.1) (la := w.2)
    (b := u) (lb := lu) (w := w :: (P ++ (p, some b) :: (q, lastBrane (w :: (P ++ B))) :: R))
    List.mem_cons_self (by
      have := List.length_pos_iff.2 hPR
      simp only [List.length_append, List.length_cons] at this ⊢
      omega)
  simp only [List.nil_append] at hs h
  rw [hs, h, chains_smul_zero]

omit [CharZero K] in
/-- **A unit at a triangle** between two edges is absorbed. -/
theorem upToSign_absorb_unit {a : ℕ} {la lp lq : Option L} {D : CellItem L _ _ _ _}
    {T : CellList α β} (h : CellList.IsNodal (disc [(u, lu)] :: edge a u ::
      disc [(a, la), (p, lp), (q, lq)] :: D :: edge x p :: edge y q :: T)) (hxp : x ≠ p) :
    UpToSign K d (disc [(u, lu)] :: edge a u :: disc [(a, la), (p, lp), (q, lq)] :: D ::
      edge x p :: edge y q :: T) (D :: edge x y :: T) := by
  have hlab := h.unit_labels (v := []) (a := a) (la := la) (lb := lu) (b := u)
    (w := [(p, lp), (q, lq)]) (x := disc [(a, la), (p, lp), (q, lq)])
    (by simp) (by simp) (by simp) rfl (by simp)
  have h₁ : UpToSign K d _ (disc [(p, lp), (q, lq)] :: D :: edge x p :: edge y q :: T) :=
    .of_relation (c := 1) h (CellRelation.absorbUnit [] _ a u la lu (p, lp) (q, lq) hlab.1
      (by simpa using hlab.2))
  have h₂ := h₁.trans (UpToSign.absorb (a := q) (b := p) (y := y) (la := lq) (lb := lp)
    (D := disc [(p, lp), (q, lq)]) (E := edge y q) (x := edge x p) (R := D :: T) h₁.1
    (.cons _ (((List.Perm.swap _ _ _).cons _).trans ((List.Perm.swap _ _ _).trans
      ((List.Perm.swap _ _ _).cons _)))) (.inr rfl) (.inl rfl) (by simp [ends]))
  simp only [mapEnds, if_neg hxp, if_true] at h₂
  exact h₂.trans (.of_perm h₂.1 (List.Perm.swap _ _ _))

omit [CharZero K] in
/-- The first term with a unit at the marked point of the circle is one disc around the interval. -/
theorem upToSign_capTerm_unit (hxp : x ≠ p) (h : (capTerm X b v x y p q w [] B []
      (disc [(u, lu)] :: edge w.1 u :: T)).IsNodal) :
    UpToSign K d (capTerm X b v x y p q w [] B [] (disc [(u, lu)] :: edge w.1 u :: T))
      (disc ((v, some b) :: (x, w.2) :: (B ++ [(y, some b)])) :: edge x y ::
        openOut (capSlot X b) v :: T.map (besideInterval X b)) := by
  have h₁ := UpToSign.of_perm (K := K) (d := d) h perm_capTerm_unit
  exact h₁.trans (upToSign_absorb_unit h₁.1 hxp)

end Unit

/-- There are five further slots. -/
theorem exists_fresh_five {l : List ℕ} (hl : l.Nodup) :
    ∃ v x y p q : ℕ, (v :: x :: y :: p :: q :: l).Nodup := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ a ∈ l, a < N := ⟨l.sum + 1, fun a ha => by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) a ha
    omega⟩
  have h (k : ℕ) : N + k ∉ l := fun h => by have := hN _ h; omega
  refine ⟨N, N + 1, N + 2, N + 3, N + 4, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, not_or]
  exact ⟨⟨by omega, by omega, by omega, by omega, h 0⟩, ⟨by omega, by omega, by omega, h 1⟩,
    ⟨by omega, by omega, h 2⟩, ⟨by omega, h 3⟩, h 4, hl⟩

omit [CharZero K] in
/-- **A surface with an outgoing circle**: its annulus is in front, followed by a unit at its marked
point if there is one. -/
theorem exists_annulus_front {l : CellList α (X.union (circleBoundary L))} (hl : l.IsNodal) :
    ∃ (w : ℕ × Option L) (rest : List (ℕ × Option L)) (post : CellList α _),
      IsSame K d l (annulus (capCircle X) (w :: rest) :: post) ∧
        ((∀ u lu, disc [(u, lu)] ∈ post → edge w.1 u ∉ post ∧ edge u w.1 ∉ post) ∨
          ∃ u lu T, post = disc [(u, lu)] :: edge w.1 u :: T) := by
  have hc : capCircle X ∈ l.filterMap annulusIndex :=
    hl.annulus_perm.mem_iff.2 (List.mem_finRange _)
  obtain ⟨z, hz, hzc⟩ := List.mem_filterMap.1 hc
  cases z with
  | annulus c w =>
    obtain rfl : c = capCircle X := by simpa [annulusIndex] using hzc
    obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil (hl.annulus_ne_nil _ w hz)
    obtain ⟨post, hp, -⟩ := exists_perm_cons hz
    have h₁ := IsSame.perm (K := K) (d := d) hl hp
    by_cases hu : ∀ u lu, disc [(u, lu)] ∈ post → edge w.1 u ∉ post ∧ edge u w.1 ∉ post
    · exact ⟨w, rest, post, h₁, .inl hu⟩
    · push Not at hu
      obtain ⟨u, lu, hD, hE⟩ := hu
      obtain ⟨R, hR, hR'⟩ := exists_perm_cons hD
      by_cases he : edge w.1 u ∈ post
      · obtain ⟨T, hT, -⟩ := exists_perm_cons (hR' _ he (by simp))
        exact ⟨w, rest, _, h₁.trans (.perm h₁.right ((hR.trans (hT.cons _)).cons _)),
          .inr ⟨u, lu, T, rfl⟩⟩
      · obtain ⟨T, hT, -⟩ := exists_perm_cons (hR' _ (hE he) (by simp))
        have h₂ := h₁.trans (.perm h₁.right ((hR.trans (hT.cons _)).cons _))
        exact ⟨w, rest, _, h₂.trans (.reverse (pre := [_, _]) h₂.right), .inr ⟨u, lu, T, rfl⟩⟩
  | _ => simp [annulusIndex] at hzc

/-- **The capped surface** is its first term up to sign and stable terms with further slots around
the interval. -/
theorem exists_cap_sub_mem (hX : X.numClosed = 0) {w : ℕ × Option L} {rest : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))}
    (hl : CellList.IsNodal (annulus (capCircle X) (w :: rest) :: post))
    (hst : CellList.IsStable (annulus (capCircle X) (w :: rest) :: post))
    (hu : (∀ u lu, disc [(u, lu)] ∈ post → edge w.1 u ∉ post ∧ edge u w.1 ∉ post) ∨
      ∃ u lu T, post = disc [(u, lu)] :: edge w.1 u :: T) {v x y p q : ℕ}
    (hs : (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: rest) :: post)).Nodup)
    {S : Submodule K (SurfaceChains K d α (X.union (capInterval b)))}
    (hS : ∀ P B R, P ++ R ≠ [] → (capTerm X b v x y p q w P B R post).IsNodal →
      (capTerm X b v x y p q w P B R post).IsStable →
        chainClass K d (capTerm X b v x y p q w P B R post) ∈ S) :
    ∃ u : ℤˣ, cap K d α X b (chainClass K d (annulus (capCircle X) (w :: rest) :: post)) -
      u • chainClass K d (capTerm X b v x y p q w [] rest [] post) ∈ S := by
  refine (cap_annulus hX hl hs).2 _ fun P B R h hPR => ?_
  have h₁ := (cap_annulus (K := K) (d := d) (b := b) hX hl hs).1 P B R h
  subst h
  rcases hu with hu | ⟨u, lu, T, rfl⟩
  · exact hS P B R hPR h₁ (isStable_capTerm hX hl hst hu hs)
  · rw [chainClass_capTerm_unit hPR]
    exact S.zero_mem

omit [CharZero K] in
/-- A submodule with the stable surfaces holds all chains. -/
theorem mem_of_forall_isStable {S : Submodule K (SurfaceChains K d α β)}
    (h : ∀ l : CellList α β, l.IsNodal → l.IsStable → chainClass K d l ∈ S)
    (x : SurfaceChains K d α β) : x ∈ S := by
  have h₀ : S.mkQ = 0 := surfaceChains_ext fun l _ => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rcases cellClass_eq_zero_or_exists_isStable (K := K) (d := d) (m := l.degree d) l with
      h₁ | ⟨l', ⟨⟨hl, hd⟩, hs⟩, u, hu⟩
    · rw [chainClass, h₁, map_zero]
      exact S.zero_mem
    · rw [chainClass, hu, map_smul, ← chainClass_eq_lof hd]
      exact S.smul_mem _ (h l' hl hs)
  rw [← S.ker_mkQ, h₀]
  trivial

omit [CharZero K] in
/-- Submodules are closed under signs. -/
theorem units_smul_mem_iff {M : Type*} [AddCommGroup M] [Module K M] {S : Submodule K M} (u : ℤˣ)
    {x : M} : u • x ∈ S ↔ x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, S.neg_mem_iff]

omit [CharZero K] in
/-- The surfaces in which the edge of the pairing is missing, among the terms of a capped
surface. -/
theorem capTerm_mem {v x y p q : ℕ} {w : ℕ × Option L} {P B R : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))} (hPR : P ++ R ≠ [])
    (h : (capTerm X b v x y p q w P B R post).IsNodal)
    (hst : (capTerm X b v x y p q w P B R post).IsStable) :
    chainClass K d (capTerm X b v x y p q w P B R post) ∈
      pivotChains K d (capSlot X b) fun _ => True := by
  obtain ⟨h₁, -, h₃⟩ := hasRim_pair rfl h hst
  obtain ⟨c, hc⟩ := h₃ hPR
  exact chainClass_mem_chainsOf ⟨⟨h₁, trivial⟩, q, c, hc⟩

/-- A capped surface lies in the chains of the pairing. -/
theorem cap_chainClass_mem (hX : X.numClosed = 0) {l : CellList α (X.union (circleBoundary L))}
    (hl : l.IsNodal) (hst : l.IsStable) : cap K d α X b (chainClass K d l) ∈
      pivotChains K d (capSlot X b) (fun _ => True) ⊔
        criticalChains K d (capSlot X b) fun _ => True := by
  obtain ⟨w, rest, post, h, hu⟩ := exists_annulus_front (K := K) (d := d) hl
  obtain ⟨s, hs⟩ := h.chainClass_eq
  have hl' := h.right
  have hst' := h.isStable_iff.1 hst
  rw [hs, map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨v, x, y, p, q, hn⟩ := exists_fresh_five hl'.nodup_slots
  obtain ⟨u, hu'⟩ := exists_cap_sub_mem (K := K) (d := d) (b := b) hX hl' hst' hu hn
    fun P B R => capTerm_mem
  refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_right ((units_smul_mem_iff u).2 ?_))).1
    (Submodule.mem_sup_left hu')
  have h₁ := (cap_annulus (K := K) (d := d) (b := b) hX hl' hn).1 [] rest [] (by simp)
  rcases hu with hu | ⟨u, lu, T, rfl⟩
  · obtain ⟨h₂, h₃, -⟩ := hasRim_pair rfl h₁ (isStable_capTerm (P := []) (R := []) hX
      (by simpa using hl') (by simpa using hst') hu (by simpa using hn))
    exact chainClass_mem_chainsOf ⟨⟨h₂, trivial⟩, h₃ rfl rfl⟩
  · obtain ⟨h₂, t, ht⟩ := upToSign_capTerm_unit (K := K) (d := d) (fun h => by simp [h] at hn) h₁
    obtain ⟨h₃, h₄⟩ := hasRim_single rfl h₂ (isStable_loop hX hl' hst' (hn.sublist
      (((List.sublist_append_right [p, q] _).cons_cons _).cons_cons _ |>.cons_cons _)))
    rw [ht]
    exact Submodule.smul_mem _ _ (chainClass_mem_chainsOf ⟨⟨h₃, trivial⟩, h₄⟩)

/-- **After capping no edge of the pairing is there.** -/
theorem cap_mem (hX : X.numClosed = 0) (x : SurfaceChains K d α (X.union (circleBoundary L))) :
    cap K d α X b x ∈ pivotChains K d (capSlot X b) (fun _ => True) ⊔
      criticalChains K d (capSlot X b) fun _ => True :=
  Submodule.mem_comap.1 (mem_of_forall_isStable
    (fun _ hl hst => Submodule.mem_comap.2 (cap_chainClass_mem hX hl hst)) x)

end FurtherNotions.CircleCap
