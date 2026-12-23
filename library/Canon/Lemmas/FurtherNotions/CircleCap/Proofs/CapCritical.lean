/-
The surfaces without partner are capped surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Critical
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapBeside
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapUncap

/-!
# Surfaces without partner are capped surfaces

## Main results

* `FurtherNotions.CircleCap.criticalChains_le`: up to surfaces in which the edge of the pairing is
  missing.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {K : Type w} [Field K] [CharZero K] {d : ℤ} {α X : OpenClosedBoundary L}
  {b : L}

/-- The first term of a capped surface is one up to surfaces in which the edge of the pairing is
missing. -/
theorem capTerm_mem_range (hX : X.numClosed = 0) {w : ℕ × Option L} {rest : List (ℕ × Option L)}
    {post : CellList α (X.union (circleBoundary L))}
    (hl : CellList.IsNodal (annulus (capCircle X) (w :: rest) :: post))
    (hst : CellList.IsStable (annulus (capCircle X) (w :: rest) :: post))
    (hu : (∀ u lu, disc [(u, lu)] ∈ post → edge w.1 u ∉ post ∧ edge u w.1 ∉ post) ∨
      ∃ u lu T, post = disc [(u, lu)] :: edge w.1 u :: T) {v x y p q : ℕ}
    (hs : (v :: x :: y :: p :: q ::
      CellList.slots (annulus (capCircle X) (w :: rest) :: post)).Nodup) :
    chainClass K d (capTerm X b v x y p q w [] rest [] post) ∈
      pivotChains K d (capSlot X b) (fun _ => True) ⊔ LinearMap.range (cap K d α X b) := by
  obtain ⟨u, hu'⟩ := exists_cap_sub_mem (K := K) (d := d) (b := b) hX hl hst hu hs
    fun P B R => capTerm_mem
  exact (units_smul_mem_iff u).1 ((Submodule.sub_mem_iff_right _
    (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))).1 (Submodule.mem_sup_left hu'))

/-- **One disc around the interval** is a capped surface with a unit at the marked point. -/
theorem chainClass_mem_of_loop (hα : α.numClosed = 0) (hX : X.numClosed = 0) {s x y : ℕ}
    {lx : Option L} {B : List (ℕ × Option L)} {post : CellList α (X.union (circleBoundary L))}
    (hpost : ∀ z ∈ post, z.annulusIndex = none) {m : CellList α (X.union (capInterval b))}
    (hm : m = disc ((s, some b) :: (x, lx) :: (B ++ [(y, some b)])) :: edge x y ::
      openOut (capSlot X b) s :: post.map (besideInterval X b)) (h : m.IsNodal)
    (hst : m.IsStable) : chainClass K d m ∈
      pivotChains K d (capSlot X b) (fun _ => True) ⊔ LinearMap.range (cap K d α X b) := by
  obtain ⟨w, u, p, q, e, hf⟩ := exists_fresh_five h.nodup_slots
  have hs : (s :: x :: y :: p :: q :: CellList.slots (annulus (capCircle X) ((w, lx) :: B) ::
      disc [(u, lx)] :: edge w u :: post)).Nodup := by
    have h₃ : m.slots = s :: x :: (B.map Prod.fst ++ y :: CellList.slots post) := by
      rw [hm, CellList.slots, CellList.slots, ← flatMap_word_besideInterval (b := b)]
      simp [word]
    have h₄ : CellList.slots (annulus (capCircle X) ((w, lx) :: B) :: disc [(u, lx)] :: edge w u ::
        post) = w :: (B.map Prod.fst ++ u :: CellList.slots post) := by
      simp [CellList.slots, word]
    have h₅ : (w :: u :: p :: q :: m.slots).Nodup := hf.sublist
      ((((List.sublist_cons_self _ _).cons_cons _).cons_cons _).cons_cons _ |>.cons_cons _)
    rw [h₃] at h₅
    rw [h₄]
    refine (List.perm_iff_count.2 fun a => ?_).nodup_iff.1 h₅
    simp only [List.count_cons, List.count_append]
    ring
  simp only [List.nodup_cons, List.mem_cons, not_or] at hf
  have hw : w ≠ u ∧ w ∉ m.slots ∧ u ∉ m.slots := ⟨hf.1.1, hf.1.2.2.2.2, hf.2.1.2.2.2⟩
  have hl := isNodal_uncap_unit (w := w) (u := u) hα hX hpost hm h (by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2, h.nodup_slots⟩)
  have hmem (z) (hz : z ∈ post) : besideInterval X b z ∈ m := by
    simp [hm, List.mem_map_of_mem hz]
  have hends {a c : ℕ} (hac : edge a c ∈ post) : a ∈ m.slots ∧ c ∈ m.slots :=
    ⟨h.end_mem_slots (hmem _ hac) (by simp [besideInterval, ends]),
      h.end_mem_slots (hmem _ hac) (by simp [besideInterval, ends])⟩
  have hst' : CellList.IsStable (annulus (capCircle X) ((w, lx) :: B) ::
      disc [(u, lx)] :: edge w u :: post) := by
    intro w' hw' hl' a c hac hc
    simp only [List.mem_cons, reduceCtorEq, disc.injEq, edge.injEq, false_or] at hw' hac
    rcases hw' with rfl | hw'
    · obtain rfl : c = u := by simpa using hc
      rcases hac with (⟨rfl, -⟩ | h) | ⟨h, -⟩ | h
      · exact .inr ⟨rfl, capCircle X, (a, lx), B, List.mem_cons_self, rfl⟩
      · exact absurd (hends h).2 hw.2.2
      · exact absurd h.symm hw.1
      · exact absurd (hends h).1 hw.2.2
    · have hcm : c ∈ m.slots := mem_slots.2 ⟨_, hmem _ hw', hc⟩
      refine .inl ((hst w' (hmem _ hw') hl' a c ?_ hc).resolve_right
        fun ⟨_, c, _⟩ => (Fin.cast hX c).elim0)
      rcases hac with (⟨-, rfl⟩ | h) | ⟨rfl, -⟩ | h
      · exact absurd hcm hw.2.2
      · exact .inl (hmem _ h)
      · exact absurd hcm hw.2.1
      · exact .inr (hmem _ h)
  have hcap := (cap_annulus (K := K) (d := d) (b := b) hX hl hs).1 [] B [] (by simp)
  obtain ⟨-, t, ht⟩ := (upToSign_capTerm_unit (K := K) (d := d) (w := (w, lx))
    (fun h : x = p => by simp [h] at hs) hcap).symm hcap
  rw [hm, ht]
  exact Submodule.smul_mem _ _ (capTerm_mem_range hX hl hst' (.inr ⟨u, lx, post, rfl⟩) hs)

/-- **Two discs around the interval**, the second one a triangle, are a capped surface. -/
theorem chainClass_mem_of_triangle (hα : α.numClosed = 0) (hX : X.numClosed = 0) {s x y p q : ℕ}
    {w : ℕ × Option L} {B : List (ℕ × Option L)} {post : CellList α (X.union (circleBoundary L))}
    (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (h : (capTerm X b s x y p q w [] B [] post).IsNodal)
    (hst : (capTerm X b s x y p q w [] B [] post).IsStable) :
    chainClass K d (capTerm X b s x y p q w [] B [] post) ∈
      pivotChains K d (capSlot X b) (fun _ => True) ⊔ LinearMap.range (cap K d α X b) := by
  have hl := isNodal_uncap hα hX hpost h
  have hs := (slots_capTerm s x y p q w [] B [] post).nodup_iff.1 h.nodup_slots
  rw [List.nil_append, List.append_nil] at hs
  have hmem (z) (hz : z ∈ post) : besideInterval X b z ∈ capTerm X b s x y p q w [] B [] post := by
    simp [capTerm, List.mem_map_of_mem hz]
  have hst' (w') (hw : disc w' ∈ post) (hw' : w'.length < 3) (a c : ℕ)
      (hac : edge a c ∈ post ∨ edge c a ∈ post) (hc : c ∈ w'.map Prod.fst) : a ∈ w'.map Prod.fst :=
    (hst w' (hmem _ hw) hw' a c (hac.imp (hmem _) (hmem _)) hc).resolve_right
      fun ⟨_, c, _⟩ => (Fin.cast hX c).elim0
  refine capTerm_mem_range hX hl (fun w' hw hw' a c hac hc => .inl ?_) (.inl fun u lu hu => ?_) hs
  · exact hst' w' (by simpa using hw) hw' a c (by simpa using hac) hc
  · have h₂ : w.1 ≠ u := fun e => by
      have hn := hl.nodup_slots
      simp only [CellList.slots, List.flatMap_cons, word, List.cons_append, List.map_cons,
        List.nodup_cons] at hn
      exact hn.1 (List.mem_map.2 ⟨(u, lu), List.mem_append_right _ (List.mem_flatMap.2
        ⟨_, hu, by simp [word]⟩), e.symm⟩)
    exact ⟨fun h => h₂ (by simpa using hst' _ hu (by simp) w.1 u (.inl h) (by simp)),
      fun h => h₂ (by simpa using hst' _ hu (by simp) w.1 u (.inr h) (by simp))⟩

/-- **The surfaces without partner are capped surfaces**, up to surfaces in which the edge of the
pairing is missing. -/
theorem criticalChains_le (hα : α.numClosed = 0) (hX : X.numClosed = 0) :
    criticalChains K d (α := α) (capSlot X b) (fun _ => True) ≤
      pivotChains K d (capSlot X b) (fun _ => True) ⊔ LinearMap.range (cap K d α X b) := by
  refine chainsOf_le_iff.2 fun m s ⟨⟨h, _⟩, hc⟩ => ?_
  obtain ⟨x, y, lx, B, R, e⟩ | ⟨x, p, y, q, w, lw, lq, B, R, e⟩ := exists_isSame_critical (K := K)
    (d := d) (β := X.union (capInterval b)) (Fin.append_right _ _ (0 : Fin 1))
      (Fin.append_right _ _ (0 : Fin 1)) hX h hc
  · obtain ⟨post, rfl, hpost⟩ := exists_eq_map_besideInterval (A := [_, _]) hX e.right
    obtain ⟨t, ht⟩ := e.chainClass_eq
    rw [ht]
    exact Submodule.smul_mem _ _ (chainClass_mem_of_loop hα hX hpost rfl e.right
      (e.isStable_iff.1 h.isStable))
  · obtain ⟨post, rfl, hpost⟩ := exists_eq_map_besideInterval (A := [_, _, _, _]) hX e.right
    have e' := e.trans (.perm e.right (.swap _ _ _))
    have hlq : lq = lastBrane ((w, lw) :: B) := by
      have hn := e'.right.nodup_slots
      have h₁ := (e'.right.edge_labels y q (by simp)).2
      rw [labelAfter_eq hn (x := disc [(w, lw), (p, some b), (q, lq)]) (a := q) (v := lq) (by simp)
        (by simp [word]), labelBefore_of_word hn List.mem_cons_self
          (A := (s, some b) :: (x, lw) :: B) (a := (y, some b)) (C := []) (by simp)
            (by simp [word]), lastBrane_cons_cons _ _ (w, lw)] at h₁
      exact h₁
    subst hlq
    obtain ⟨t, ht⟩ := e'.chainClass_eq
    rw [ht]
    exact Submodule.smul_mem _ _ (chainClass_mem_of_triangle hα hX hpost e'.right
      (e'.isStable_iff.1 h.isStable))

end FurtherNotions.CircleCap
