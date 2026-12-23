/-
Independence of the values on strands of the choice of sites.
-/
import Canon.Lemmas.Jacobi.Resolution.Independence
import Canon.Lemmas.Jacobi.StrandResolution.Value

/-!
# The value of a state on strands does not depend on the choice of sites

Two sites at different vertices commute.  Two sites at one vertex are compared by the four-term
relation when the third edge of the vertex leads to an end and no other vertex is left, and by
moving the block that hangs on this edge past its neighbour otherwise.

## Main results

* `Jacobi.StrandResolution.value_eq_valueAt`: the value is the STU relation at any site.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord Diagram

variable {V L X : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq X] {G : Diagram V L}
variable {k : Type*} [CommRing k]

/-- Two sites at different vertices give the same value. -/
theorem valueAt_eq_of_ne {n : ℕ} (hind : IndependentUpTo X G k n) {col : HalfEdge V L → X}
    {R : Finset V} {ls : List (HalfEdge V L)} (hR : R.card ≤ n + 1) (hS : G.IsState R ls)
    {s t : V × Fin 3} (hs : G.IsSite R ls s) (ht : G.IsSite R ls t) (hne : s.1 ≠ t.1) :
    valueAt G k col R ls s = valueAt G k col R ls t := by
  have hh : G.pair (Sum.inl s) ≠ G.pair (Sum.inl t) := fun e =>
    hne (congrArg Prod.fst (Sum.inl_injective (G.pair_injective e)))
  have hcol : stepCol G (stepCol G col s) t = stepCol G (stepCol G col t) s := by
    simp only [stepCol, vertexCol_of_mem hS hs.1 _ _ ht.2, vertexCol_of_mem hS ht.1 _ _ hs.2]
    exact vertexCol_comm col _ _ hne
  have second : ∀ {a b : V × Fin 3}, G.IsSite R ls a → G.IsSite R ls b → a.1 ≠ b.1 →
      G.pair (Sum.inl a) ≠ G.pair (Sum.inl b) → ∀ l : List (HalfEdge V L),
      G.IsState (R.erase a.1) (replaceEnd (G.pair (Sum.inl a)) l ls) →
      value G k (stepCol G col a) (R.erase a.1) (replaceEnd (G.pair (Sum.inl a)) l ls) =
        valueAt G k (stepCol G col a) (R.erase a.1) (replaceEnd (G.pair (Sum.inl a)) l ls) b := by
    intro a b ha hb hab hab' l hst
    refine hind _ _ _ ?_ hst b ⟨Finset.mem_erase.mpr ⟨Ne.symm hab, hb.1⟩, ?_⟩
    · rw [Finset.card_erase_of_mem ha.1]; omega
    · exact mem_replaceEnd.mpr (Or.inl ⟨hb.2, Ne.symm hab'⟩)
  have hold : ∀ {a b : V × Fin 3}, G.IsSite R ls a → G.IsSite R ls b →
      ∀ l : List (HalfEdge V L), l.Perm (newEnds b) → G.pair (Sum.inl a) ∉ l := by
    intro a b ha hb l hl e
    obtain ⟨j, -, e'⟩ := mem_newEnds.mp (hl.mem_iff.mp e)
    exact hS.notMem (b.1, j) hb.1 (e' ▸ ha.2)
  have hcomm : ∀ l l' : List (HalfEdge V L), l.Perm (newEnds s) → l'.Perm (newEnds t) →
      replaceEnd (G.pair (Sum.inl t)) l' (replaceEnd (G.pair (Sum.inl s)) l ls) =
        replaceEnd (G.pair (Sum.inl s)) l (replaceEnd (G.pair (Sum.inl t)) l' ls) :=
    fun l l' hl hl' => replaceEnd_comm hh (hold ht hs l hl) (hold hs ht l' hl') ls
  rw [valueAt, valueAt,
    second hs ht hne hh _ (hS.resolve hs),
    second hs ht hne hh _ (hS.resolve_reverse hs),
    second ht hs hne.symm hh.symm _ (hS.resolve ht),
    second ht hs hne.symm hh.symm _ (hS.resolve_reverse ht)]
  simp only [valueAt, hcol, Finset.erase_right_comm (a := s.1) (b := t.1),
    hcomm _ _ (List.Perm.refl _) (List.Perm.refl _),
    hcomm _ _ (List.Perm.refl _) (List.reverse_perm _),
    hcomm _ _ (List.reverse_perm _) (List.Perm.refl _),
    hcomm _ _ (List.reverse_perm _) (List.reverse_perm _)]
  abel

/-- Two sites at the slots `i`, `i + 1` of a vertex at which all sites lie, when no other vertex
is left: the four-term relation. -/
theorem valueAt_eq_succ_of_chords {col : HalfEdge V L → X} {R : Finset V}
    {ls : List (HalfEdge V L)} (hS : G.IsState R ls) {v : V} {i : Fin 3} (hR : R.erase v = ∅)
    (hA : G.IsSite R ls (v, i)) (hB : G.IsSite R ls (v, i + 1)) :
    valueAt G k col R ls (v, i) = valueAt G k col R ls (v, i + 1) := by
  obtain ⟨e11, e12, -, -⟩ := fin_three_shift i
  obtain ⟨d1, d2, d3⟩ := fin_three_add_ne i
  set a : HalfEdge V L := Sum.inl (v, i) with ha
  set b : HalfEdge V L := Sum.inl (v, i + 1) with hb
  set c : HalfEdge V L := Sum.inl (v, i + 2) with hc
  set a' := G.pair a with ha'
  set b' := G.pair b with hb'
  have hA' : a' ∈ ls := hA.2
  have hB' : b' ∈ ls := hB.2
  have slot : ∀ j, Sum.inl (v, j) ∉ ls := fun j => hS.notMem (v, j) hA.1
  have na : a ∉ ls := slot _
  have nb : b ∉ ls := slot _
  have nc : c ∉ ls := slot _
  have hab : a ≠ b := by simp [ha, hb, Ne.symm d1]
  have hac : a ≠ c := by simp [ha, hc, Ne.symm d2]
  have hbc : b ≠ c := by simp [hb, hc, Ne.symm d3]
  have hne : a' ≠ b' := fun e => hab (G.pair_injective e)
  -- the list with the chord through `b` in the place of the first site
  set ls₀ := replaceEnd a' [b] ls with hls₀
  set col₀ := stepCol G col (v, i) with hcol₀
  have old : ∀ x ∈ ls, col₀ x = col x := fun x hx => vertexCol_of_mem hS hA.1 _ _ hx
  have cb : col₀ b = col a' := vertexCol_slot _ _ _ _
  have hst : ∀ l : List (HalfEdge V L), l.Perm [c, b] → G.IsState ∅ (replaceEnd a' l ls) := by
    intro l hl
    have h := (hS.resolve hA).perm (replaceEnd_perm_of_perm _ hl.symm _)
    rwa [show R.erase (v, i).1 = ∅ from hR] at h
  have hstB : ∀ l : List (HalfEdge V L), l.Perm [a, c] → G.IsState ∅ (replaceEnd b' l ls) := by
    intro l hl
    have h := hS.resolve hB
    simp only [newEnds, e11, e12, hR] at h
    exact h.perm (replaceEnd_perm_of_perm _ hl.symm _)
  have hmem₀ : ∀ {x}, x ∈ ls₀ ↔ (x ∈ ls ∧ x ≠ a') ∨ x = b := by
    intro x
    simp [hls₀, mem_replaceEnd, hA']
  have hnd₀ : ls₀.Nodup := nodup_replaceEnd hS.nodup (List.nodup_singleton b) (by simpa using nb)
  have hc₀ : c ∉ ls₀ := fun e => by
    rcases hmem₀.mp e with ⟨e, -⟩ | e
    · exact nc e
    · exact hbc e.symm
  have hrep : ∀ l : List (HalfEdge V L),
      replaceEnd b l ls₀ = replaceEnd a' l ls := fun l => by
    rw [hls₀, replaceEnd_replaceEnd nb]
    simp [replaceEnd]
  have hσ : Pairs G.pair (insert c ls₀.toFinset) := by
    have h := pairs_of_isState (hst [c, b] (List.Perm.refl _))
    have e : (replaceEnd a' [c, b] ls).toFinset = insert c ls₀.toFinset := by
      ext x
      simp only [List.mem_toFinset, mem_replaceEnd, Finset.mem_insert, hmem₀, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro (h | ⟨-, h | h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr ⟨hA', Or.inl h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hA', Or.inr h⟩
    rwa [e] at h
  have rel := word_fourTerm (k := k) (col := col₀) hnd₀ hc₀ hσ (hmem₀.mpr (Or.inr rfl))
    (fun e => nc (e ▸ hB'))
  rw [← hb', hrep, hrep, cb, old b' hB'] at rel
  -- the first site
  have colA : ∀ x ∈ ls ++ [b, c], Function.update col₀ c (col a') x = col₀ x := by
    intro x hx
    by_cases e : x = c
    · subst e
      rw [Function.update_self]
      exact (vertexCol_slot _ _ _ _).symm
    · rw [Function.update_of_ne e]
  have valA : ∀ l : List (HalfEdge V L), l.Perm [c, b] →
      value G k col₀ ∅ (replaceEnd a' l ls) =
        word k G.pair (Function.update col₀ c (col a')) (replaceEnd a' l ls) := by
    intro l hl
    rw [value_empty]
    refine (word_congr (pairs_of_isState (hst l hl)) fun x hx => colA x ?_).symm
    rcases mem_replaceEnd.mp hx with ⟨hx, -⟩ | ⟨-, hx⟩
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (((List.Perm.swap b c []).symm.mem_iff).mpr (hl.mem_iff.mp hx))
  -- the second site, with its chord renamed to the chord through `b`
  let φ : HalfEdge V L → HalfEdge V L := fun x => if x = a' then b else if x = a then b' else x
  have φb' : ∀ x, x ≠ a' → x ≠ a → φ x = x := fun x h h' => by simp [φ, h, h']
  have naa : a ≠ a' := fun e => na (by rw [e]; exact hA')
  have fa' : φ a' = b := if_pos rfl
  have fa : φ a = b' := by simp [φ, naa]
  have valB : ∀ l : List (HalfEdge V L), l.Perm [a, c] →
      value G k (stepCol G col (v, i + 1)) ∅ (replaceEnd b' l ls) =
        word k G.pair (Function.update col₀ c (col b')) (replaceEnd b' (l.map φ) ls₀) := by
    intro l hl
    rw [value_empty]
    have hmap : (replaceEnd b' l ls).map φ = replaceEnd b' (l.map φ) ls₀ := by
      have : ∀ m : List (HalfEdge V L), (∀ x ∈ m, x ∈ ls) →
          (replaceEnd b' l m).map φ = replaceEnd b' (l.map φ) (replaceEnd a' [b] m) := by
        intro m hm
        induction m with
        | nil => rfl
        | cons x m ih =>
          obtain ⟨hx, hm⟩ := List.forall_mem_cons.mp hm
          rw [replaceEnd_cons, replaceEnd_cons, List.map_append, replaceEnd_append, ih hm]
          congr 1
          by_cases e : x = b'
          · subst e
            rw [if_pos rfl, if_neg hne.symm]
            simp [replaceEnd]
          · rw [if_neg e]
            by_cases e' : x = a'
            · subst e'
              rw [if_pos rfl, List.map_singleton, replaceEnd_of_notMem _
                (by simpa using fun e : b' = b => nb (e ▸ hB'))]
              simp [φ]
            · rw [if_neg e', List.map_singleton, φb' x e' (fun h => na (h ▸ hx)),
                replaceEnd_of_notMem _ (by simpa using Ne.symm e)]
      exact this ls fun x hx => hx
    have hS2 := hstB l hl
    have hmem2 : ∀ x ∈ replaceEnd b' l ls, (x ∈ ls ∧ x ≠ b') ∨ x = a ∨ x = c := by
      intro x hx
      rcases mem_replaceEnd.mp hx with h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (by simpa using hl.mem_iff.mp h)
    have noB : ∀ x ∈ replaceEnd b' l ls, x ≠ b ∧ x ≠ b' := by
      intro x hx
      rcases hmem2 x hx with ⟨h, h'⟩ | h | h
      · exact ⟨fun e => nb (e ▸ h), h'⟩
      · subst h
        exact ⟨hab, fun e => na (e.symm ▸ hB')⟩
      · subst h
        exact ⟨hbc.symm, fun e => nc (e.symm ▸ hB')⟩
    rw [← hmap, eq_comm]
    refine word_map hS2.nodup (pairs_of_isState hS2) ?_ ?_ ?_
    · intro x hx y hy e
      simp only [φ] at e
      obtain ⟨x1, x2⟩ := noB x hx
      obtain ⟨y1, y2⟩ := noB y hy
      split_ifs at e with h1 h2 h3 h4 h5 h6
      all_goals first
        | (subst_vars; rfl)
        | exact absurd e x1
        | exact absurd e x2
        | exact absurd e.symm y1
        | exact absurd e.symm y2
        | exact absurd e (fun e' => nb (e' ▸ hB'))
    · intro x hx
      obtain ⟨x1, x2⟩ := noB x hx
      by_cases h1 : x = a'
      · subst h1
        rw [fa', ha', G.pair_pair, fa]
      · by_cases h2 : x = a
        · subst h2
          rw [fa, hb', G.pair_pair, ← ha', fa']
        · have h3 : G.pair x ≠ a' := fun e => h2 (G.pair_injective e)
          have h4 : G.pair x ≠ a := fun e => h1 (by rw [ha', ← e, G.pair_pair])
          rw [φb' x h1 h2, φb' _ h3 h4]
    · intro x hx
      rcases hmem2 x hx with ⟨h, h'⟩ | h | h
      · rw [stepCol, vertexCol_of_mem hS hB.1 _ _ h]
        by_cases e : x = a'
        · subst e
          rw [fa', Function.update_of_ne hbc, cb]
        · rw [φb' x e (fun h'' => na (h'' ▸ h)),
            Function.update_of_ne (fun h'' : x = c => nc (h'' ▸ h)), old x h]
      · subst h
        rw [fa, Function.update_of_ne (fun h'' : b' = c => nc (h'' ▸ hB')), old b' hB']
        exact (vertexCol_slot _ _ _ _).symm
      · subst h
        rw [φb' c (fun e => nc (e ▸ hA')) hac.symm, Function.update_self]
        exact (vertexCol_slot _ _ _ _).symm
  simp only [valueAt, newEnds, e11, e12, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, hR, ← ha, ← hb, ← hc, ← ha', ← hb']
  rw [valA [c, b] (List.Perm.refl _), valA [b, c] (List.Perm.swap _ _ _),
    valB [a, c] (List.Perm.refl _), valB [c, a] (List.Perm.swap _ _ _)]
  have fc : φ c = c := φb' c (fun e => nc (e ▸ hA')) hac.symm
  simp only [List.map_cons, List.map_nil, fa, fc]
  rw [← sub_eq_zero] at rel ⊢
  refine Eq.trans ?_ rel
  abel

/-- Two sites at the slots `i`, `i + 1` of a vertex at which all sites lie give the same
value. -/
theorem valueAt_eq_succ {n : ℕ} (hind : IndependentUpTo X G k n) {col : HalfEdge V L → X}
    {R : Finset V} {ls : List (HalfEdge V L)} (hR : R.card ≤ n + 1) (hS : G.IsState R ls) {v : V}
    {i : Fin 3} (hv : ∀ t, G.IsSite R ls t → t.1 = v) (hA : G.IsSite R ls (v, i))
    (hB : G.IsSite R ls (v, i + 1)) :
    valueAt G k col R ls (v, i) = valueAt G k col R ls (v, i + 1) := by
  obtain ⟨e11, e12, -, -⟩ := fin_three_shift i
  have hA' : G.pair (Sum.inl (v, i)) ∈ ls := hA.2
  have hB' : G.pair (Sum.inl (v, i + 1)) ∈ ls := hB.2
  have hcard : (R.erase v).card ≤ n := by
    rw [Finset.card_erase_of_mem hA.1]; omega
  have other : ∀ t : V × Fin 3, t.1 ∈ R.erase v → G.pair (Sum.inl t) ∉ ls :=
    fun t ht e => (Finset.mem_erase.mp ht).1 (hv t ⟨(Finset.mem_erase.mp ht).2, e⟩)
  have nosite : ∀ t : V × Fin 3, t.1 ∈ R.erase v → ∀ j,
      G.pair (Sum.inl (v, j)) ∈ ls → G.pair (Sum.inl t) ≠ Sum.inl (v, j) := by
    intro t ht j hj e
    rw [← e, G.pair_pair] at hj
    exact hS.notMem t (Finset.mem_of_mem_erase ht) hj
  by_cases hC : G.pair (Sum.inl (v, i + 2)) ∈ ls
  · by_cases h0 : R.erase v = ∅
    · exact valueAt_eq_succ_of_chords hS h0 hA hB
    · have hall : ∀ j, G.pair (Sum.inl (v, j)) ∈ ls := fun j => by
        rcases fin_three_cases i j with e | e | e <;> rw [e] <;> assumption
      have zero : ∀ (col' : HalfEdge V L → X) (j : Fin 3) (l : List (HalfEdge V L)),
          l.Perm (newEnds (v, j)) →
          value G k col' (R.erase v) (replaceEnd (G.pair (Sum.inl (v, j))) l ls) = 0 := by
        intro col' j l hl
        refine value_eq_zero G k h0 fun t ⟨ht, htm⟩ => ?_
        rcases mem_replaceEnd.mp htm with ⟨h, -⟩ | ⟨-, h⟩
        · exact other t ht h
        · obtain ⟨j', -, e⟩ := mem_newEnds.mp (hl.mem_iff.mp h)
          exact nosite t ht j' (hall j') e
      simp only [valueAt]
      rw [zero _ i _ (List.Perm.refl _), zero _ i _ (List.reverse_perm _),
        zero _ (i + 1) _ (List.Perm.refl _), zero _ (i + 1) _ (List.reverse_perm _)]
  · obtain ⟨t, ht, et⟩ : ∃ t : V × Fin 3, t.1 ∈ R.erase v ∧
        G.pair (Sum.inl (v, i + 2)) = Sum.inl t := by
      rcases hS.closed _ (Or.inr ⟨(v, i + 2), hA.1, rfl⟩) with e | ⟨t, ht, e⟩
      · exact absurd e hC
      · refine ⟨t, Finset.mem_erase.mpr ⟨fun et => ?_, ht⟩, e⟩
        obtain ⟨u, j⟩ := t
        obtain rfl : u = v := et
        have e' := G.pair_eq_iff.mp e
        rcases fin_three_cases i j with ej | ej | ej <;> rw [ej] at e e'
        · exact hS.notMem (u, i + 2) hA.1 (e'.symm ▸ hA')
        · exact hS.notMem (u, i + 2) hA.1 (e'.symm ▸ hB')
        · exact G.pair_ne _ e
    have hW : G.IsLiveClosed (R.erase v) [Sum.inl (v, i + 2)] := by
      rintro x (hx | ⟨s, hs, rfl⟩)
      · rw [List.mem_singleton.mp hx, et]
        exact Or.inr ⟨t, ht, rfl⟩
      · rcases hS.closed _ (Or.inr ⟨s, Finset.mem_of_mem_erase hs, rfl⟩) with e | ⟨u, hu, e⟩
        · exact absurd e (other s hs)
        · obtain ⟨u, j⟩ := u
          by_cases huv : u = v
          · subst huv
            rcases fin_three_cases i j with ej | ej | ej <;> rw [ej] at e
            · exact absurd e (nosite s hs _ hA')
            · exact absurd e (nosite s hs _ hB')
            · exact Or.inl (by simp [e])
          · exact Or.inr ⟨(u, j), Finset.mem_erase.mpr ⟨huv, hu⟩, e⟩
    have slide : ∀ (j j' : Fin 3), G.IsSite R ls (v, j) →
        ([Sum.inl (v, i + 2), Sum.inl (v, j')] : List (HalfEdge V L)).Perm (newEnds (v, j)) →
        value G k (stepCol G col (v, j)) (R.erase v)
            (replaceEnd (G.pair (Sum.inl (v, j))) [Sum.inl (v, i + 2), Sum.inl (v, j')] ls) =
          value G k (stepCol G col (v, j)) (R.erase v)
            (replaceEnd (G.pair (Sum.inl (v, j))) [Sum.inl (v, j'), Sum.inl (v, i + 2)] ls) := by
      intro j j' hj hq
      obtain ⟨A, B, hls, hA1, hA2⟩ := exists_split_of_mem hS.nodup hj.2
      have hst := (hS.resolve hj).perm (replaceEnd_perm_of_perm _ hq.symm _)
      rw [hls, replaceEnd_eq_append _ hA1 hA2, replaceEnd_eq_append _ hA1 hA2] at *
      have hst' : G.IsState (R.erase v) (A ++ [Sum.inl (v, i + 2)] ++ Sum.inl (v, j') :: B) := by
        simpa using hst
      have hcol : ∀ x ∈ ([Sum.inl (v, i + 2)] : List (HalfEdge V L)),
          stepCol G col (v, j) x = stepCol G col (v, j) (Sum.inl (v, j')) := fun x hx => by
        rw [List.mem_singleton.mp hx, stepCol, vertexCol_slot, vertexCol_slot]
      simpa using value_slide hind hcard hst' (Finset.Subset.refl _) hW hcol
    simp only [valueAt, newEnds, e11, e12, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    rw [slide i (i + 1) hA (List.Perm.refl _),
      slide (i + 1) i hB (by
        simp only [newEnds, e11, e12]
        exact List.Perm.swap _ _ _)]
    abel

/-- The value of a state is the STU relation at any of its sites. -/
theorem independentUpTo : ∀ n, IndependentUpTo X G k n
  | 0 => fun _ R ls hR _ s hs => absurd (Finset.card_pos.mpr ⟨_, hs.1⟩) (by omega)
  | n + 1 => by
    intro col R ls hR hS s hs
    have hind := independentUpTo n
    obtain ⟨t, ht, e⟩ := exists_value_eq_valueAt (X := X) G k ⟨s, hs⟩
    rw [e]
    by_cases hne : t.1 = s.1
    swap
    · exact valueAt_eq_of_ne hind hR hS ht hs hne
    by_cases h3 : ∃ r, G.IsSite R ls r ∧ r.1 ≠ t.1
    · obtain ⟨r, hr, hrt⟩ := h3
      exact (valueAt_eq_of_ne hind hR hS ht hr hrt.symm).trans
        (valueAt_eq_of_ne hind hR hS hr hs fun e => hrt (e.trans hne.symm))
    have hv : ∀ r, G.IsSite R ls r → r.1 = t.1 := fun r hr =>
      by_contra fun e => h3 ⟨r, hr, e⟩
    obtain ⟨v, i⟩ := t
    obtain ⟨u, j⟩ := s
    obtain rfl : v = u := hne
    rcases fin_three_cases i j with ej | ej | ej <;> rw [ej] at hs ⊢
    · exact valueAt_eq_succ hind hR hS hv ht hs
    · have e' : i + 2 + 1 = i := (fin_three_shift i).2.2.1
      have h := valueAt_eq_succ (col := col) hind hR hS hv hs (e'.symm ▸ ht)
      rw [e'] at h
      exact h.symm

/-- **The value of a state is the STU relation at any of its sites.** -/
theorem value_eq_valueAt {col : HalfEdge V L → X} {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) {s : V × Fin 3} (hs : G.IsSite R ls s) :
    value G k col R ls = valueAt G k col R ls s :=
  independentUpTo R.card col R ls le_rfl hS s hs

end Jacobi.StrandResolution

end
