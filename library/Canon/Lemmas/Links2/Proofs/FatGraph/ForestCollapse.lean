import Canon.Lemmas.Links2.FatGraphMoves.BoundaryWalk
import Canon.Lemmas.Links2.Proofs.FatGraph.ForestHeight
import Canon.Lemmas.Links2.Proofs.GraphHomology.Faces
import Canon.Lemmas.Surface.FatGraph.Collapse.Forest
import Canon.Published2.FatGraphMoves.Collapse

/-!
# Collapses of forests

A map of fat graphs that collapses the edges of a forest and keeps the boundary cycles is given in
the proofs with a height on the forest.  Officially such a map contracts the trees of the forest to
different vertices.

## Main results

* `Published2.Links.FatGraph.exists_isForestCollapse_iff`: the collapses of forests agree.
-/

namespace Published2.Links.FatGraph

open FatGraphMap (graph graphMap isEdgePath_iff)
open Links.GraphHomology (fatGraph facePerm_fatGraph)
open Surface.FatGraph (SameVertex Strand)

variable {X Y : Surface.FatGraph} {w : Surface.FatGraph.WalkMap X Y} {φ : X.Dart → ℕ}
  {A : Set X.Dart} {n : ℕ} {d e x y : X.Dart}

/-- The darts of a stretch of a boundary cycle join the ends of the stretch. -/
theorem isJoined_next (hn : 0 < n) (h : ∀ i, 0 < i → i < n → X.next^[i] d ∈ A) :
    IsJoined A (X.τ d) (X.next^[n] d) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[], Surface.FatGraph.sameVertex_τ_next d, by simp⟩
  | succ n hn ih =>
    obtain ⟨l, hl, hlA⟩ := ih fun i h0 hi => h i h0 (hi.trans n.lt_succ_self)
    refine ⟨l ++ [X.next^[n] d], hl.append ⟨SameVertex.refl X _, ?_⟩,
      List.forall_mem_append.2 ⟨hlA, by simpa using h n hn n.lt_succ_self⟩⟩
    rw [Function.iterate_succ_apply']
    exact Surface.FatGraph.sameVertex_τ_next _

/-- The darts that a map of fat graphs contracts. -/
def contracted (w : Surface.FatGraph.WalkMap X Y) : Set X.Dart :=
  {d | w.word d = []}

theorem isSubgraph_contracted : X.IsSubgraph (contracted w) := fun d hd => by
  change w.word _ = []
  rw [w.word_τ, show w.word d = [] from hd]
  rfl

/-- The first dart that is kept, along the boundary cycle. -/
theorem exists_kept (h : ∀ d, w.word d = [] → ∃ n, w.word (X.next^[n] d) ≠ []) (x : X.Dart) :
    ∃ n, w.word (X.next^[n] x) ≠ [] ∧ ∀ i < n, w.word (X.next^[i] x) = [] := by
  classical
  have hex : ∃ n, w.word (X.next^[n] x) ≠ [] := by
    by_cases hx : w.word x = []
    exacts [h x hx, ⟨0, hx⟩]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩

/-- At every tree there is a dart that is kept. -/
theorem exists_kept_isJoined (h : ∀ d, w.word d = [] → ∃ n, w.word (X.next^[n] d) ≠ [])
    (x : X.Dart) : ∃ d, w.word d ≠ [] ∧ IsJoined (contracted w) x d := by
  obtain ⟨n, hn, hi⟩ := exists_kept h x
  rcases n.eq_zero_or_pos with rfl | h0
  · exact ⟨x, hn, [], SameVertex.refl X x, by simp⟩
  · exact ⟨_, hn, IsJoined.trans
      ⟨[x], Surface.FatGraph.isWalk_singleton x, List.forall_mem_singleton.2 (hi 0 h0)⟩
      (isJoined_next h0 fun i _ => hi i)⟩

/-- The vertices of one tree have one image. -/
theorem IsJoined.sameVertex_base (h : IsJoined (contracted w) x y) :
    Y.SameVertex (w.base x) (w.base y) := by
  obtain ⟨l, hl, hlA⟩ := h
  induction l generalizing x with
  | nil => exact w.sameVertex_base hl
  | cons a l ih =>
    have h := w.isWalk a
    rw [show w.word a = [] from hlA a (by simp)] at h
    exact (w.sameVertex_base hl.1).trans
      (SameVertex.trans h (ih hl.2 fun e he => hlA e (.tail _ he)))

/-- Each dart of the target is in one place of one image. -/
theorem existsUnique_place_iff : (∀ k, ∃! p : X.Dart × ℕ, (w.word p.1)[p.2]? = some k) ↔
    Function.Bijective (Strand.over : Strand w.word → Y.Dart) := by
  have hover : ∀ (s : Strand w.word) k,
      s.over = k ↔ (w.word s.1)[(s.2 : ℕ)]? = some k := fun s k => by
    rw [List.getElem?_eq_getElem s.2.2, Option.some_inj]
    rfl
  refine ⟨fun h => ⟨fun s t hst => ?_, fun k => ?_⟩, fun h k => ?_⟩
  · have := (h t.over).unique (y₁ := (s.1, (s.2 : ℕ))) (y₂ := (t.1, (t.2 : ℕ)))
      ((hover s _).1 hst) ((hover t _).1 rfl)
    exact Surface.FatGraph.FatMap.strand_ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  · obtain ⟨⟨d, i⟩, hd, -⟩ := h k
    obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.1 hd
    exact ⟨⟨d, i, hi⟩, hd⟩
  · obtain ⟨⟨d, i⟩, hd⟩ := h.2 k
    refine ⟨(d, i), (hover _ _).1 hd, ?_⟩
    rintro ⟨e, j⟩ he
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.1 he
    have := h.1 (a₁ := ⟨e, j, hj⟩) (a₂ := ⟨d, i⟩) (he.trans hd.symm)
    exact congrArg (fun s : Strand w.word => (s.1, (s.2 : ℕ))) this

/-- The images of the darts that leave a tree start with all darts at the image of the tree. -/
theorem exists_head (hw : w.IsForestCollapse φ) {k k' : Y.Dart} (hd : (w.word d).head? = some k)
    (hk : Y.SameVertex k k') :
    ∃ e, IsJoined (contracted w) d e ∧ (w.word e).head? = some k' := by
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hk
  clear hk
  induction n with
  | zero => exact ⟨d, ⟨[], SameVertex.refl X d, by simp⟩, hd⟩
  | succ n ih =>
    obtain ⟨e, hde, he⟩ := ih
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 he
    have hτ : w.word (X.τ e) = Y.revWalk l ++ [Y.τ ((Y.σ ^ n) k)] := by
      rw [w.word_τ, hl, Surface.FatGraph.revWalk_cons]
    have hne : w.word (X.τ e) ≠ [] := by simp [hτ]
    obtain ⟨m, hm, hmi, hh⟩ := hw.next_last (X.τ e) hne
    refine ⟨X.next^[m] (X.τ e), hde.trans ?_, hh.trans (congrArg some ?_)⟩
    · have := isJoined_next (A := contracted w) hm hmi
      rwa [X.τ_τ] at this
    · simp only [hτ, List.getLast_append_singleton, Surface.FatGraph.next, Y.τ_τ]
      rw [pow_succ', Equiv.Perm.mul_apply]

/-- A dart at the image of a tree starts the image of a dart that leaves this tree. -/
theorem eq_zero_and_isJoined (hw : w.IsForestCollapse φ) {k : Y.Dart}
    (hk : (w.word e)[n]? = some k) (h : Y.SameVertex (w.base x) k) :
    n = 0 ∧ IsJoined (contracted w) x e := by
  obtain ⟨d, hd, hxd⟩ := exists_kept_isJoined (fun d => hw.follows d) x
  obtain ⟨a, l, ha⟩ := List.exists_cons_of_ne_nil hd
  have h₁ : Y.SameVertex (w.base d) a := by
    have := w.isWalk d
    rw [ha] at this
    exact this.1
  obtain ⟨d', hdd', hd'⟩ := exists_head hw (d := d) (k := a) (by rw [ha]; rfl)
    (h₁.symm.trans (hxd.sameVertex_base.symm.trans h))
  have := (existsUnique_place_iff.2 hw.bijective k).unique (y₁ := (d', 0)) (y₂ := (e, n))
    (by rw [← List.head?_eq_getElem?]; exact hd') hk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  exact ⟨rfl, hxd.trans hdd'⟩

/-- The first letter from a place of a boundary cycle on does not depend on choices. -/
theorem head_unique {m n : ℕ} {k k' : Y.Dart} (hm : ∀ i < m, w.word (X.next^[i] d) = [])
    (hk : (w.word (X.next^[m] d)).head? = some k) (hn : ∀ i < n, w.word (X.next^[i] d) = [])
    (hk' : (w.word (X.next^[n] d)).head? = some k') : k = k' := by
  obtain rfl : m = n := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rw [hm n h] at hk'
      cases hk'
    · rw [hn m h] at hk
      cases hk
  exact Option.some_injective _ (hk.symm.trans hk')

/-- The boundary cycles become boundary cycles. -/
theorem isChain_mapPath (hw : w.IsForestCollapse φ) (i : X.Dart) (n : ℕ) :
    ((List.iterate X.next i n).flatMap w.word).IsChain fun k k' => k' = Y.next k := by
  have hex : ∀ i, ∃ k n, (∀ j < n, w.word (X.next^[j] i) = []) ∧
      (w.word (X.next^[n] i)).head? = some k := fun i => by
    obtain ⟨n, hn, hi⟩ := exists_kept (fun d => hw.follows d) i
    exact ⟨_, n, hi, List.head?_eq_some_head hn⟩
  choose h N hN hh using hex
  refine FatGraphMoves.isChain_flatMap_iterate h (fun i => ?_) i n
  by_cases hi : w.word i = []
  · rw [hi]
    refine ⟨congrArg some (head_unique (d := i) (m := N (X.next i) + 1) (fun j hj => ?_)
      (hh (X.next i)) (hN i) (hh i)), .singleton _⟩
    cases j with
    | zero => exact hi
    | succ j => exact hN (X.next i) j (Nat.lt_of_succ_lt_succ hj)
  · obtain ⟨m, hm, hmi, hhm⟩ := hw.next_last i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hlast : h (X.next i) = Y.next ((w.word i).getLast hi) :=
      head_unique (hN (X.next i)) (hh (X.next i)) (m := N (X.next i)) (n := m)
        (fun j hj => hmi (j + 1) j.succ_pos (Nat.succ_lt_succ hj)) hhm
    refine ⟨?_, List.isChain_append.2 ⟨List.isChain_iff_getElem.2 fun j hj =>
      (hw.next_inner i j hj).symm, .singleton _, ?_⟩⟩
    · rw [List.head?_append_of_ne_nil _ hi, List.head?_eq_some_head hi]
      exact congrArg some (head_unique (d := i) (m := 0) (by simp) (List.head?_eq_some_head hi)
        (hN i) (hh i))
    · rw [List.getLast?_eq_some_getLast hi, hlast]
      rintro _ ⟨⟩ _ ⟨⟩
      rfl

/-- A tree of the forest that contains a whole boundary cycle is a component of the graph. -/
theorem exists_iterate_eq (hA : X.IsContractible A) (h : ∀ n, X.next^[n] d ∈ A) {l : List X.Dart}
    (hl : X.IsWalk d l e) : ∃ n, X.next^[n] d = e := by
  have hτ : ∀ n, ∃ m, X.next^[m] d = X.τ (X.next^[n] d) := fun n => by
    obtain ⟨m, hm⟩ := exists_iterate_next_eq_τ hA (e := X.next^[n] d) fun m => by
      rw [← Function.iterate_add_apply]
      exact h _
    exact ⟨m + n, by rw [Function.iterate_add_apply, hm]⟩
  have hσ : ∀ n a, X.SameVertex (X.next^[n] d) a → ∃ m, X.next^[m] d = a := fun n a ha => by
    obtain ⟨i, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ha
    clear ha
    induction i with
    | zero => exact ⟨n, rfl⟩
    | succ i ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := hτ m
      refine ⟨m' + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm', hm, pow_succ', Equiv.Perm.mul_apply]
      exact congrArg X.σ (X.τ_τ _)
  suffices ∀ n u, X.next^[n] d = u → X.IsWalk u l e → ∃ n, X.next^[n] d = e from this 0 d rfl hl
  clear hl
  induction l with
  | nil => exact fun n u hu hl => hσ n e (hu ▸ hl)
  | cons a l ih =>
    intro n u hu hl
    obtain ⟨m, rfl⟩ := hσ n a (hu ▸ hl.1)
    obtain ⟨m', hm'⟩ := hτ m
    exact ih m' _ hm' hl.2

/-- The inner vertices of the image of a dart are those at which its other letters than the first
one start. -/
theorem mem_map_dropLast_iff {c : Y.Dart} :
    Quotient.mk _ c ∈ (w.word d).dropLast.map (graph Y).target ↔
      ∃ n k, (w.word d)[n + 1]? = some k ∧ Y.SameVertex c k := by
  have h := (w.isWalk d).sameVertex_getElem
  constructor
  · intro hc
    obtain ⟨a, ha, hac⟩ := List.mem_map.1 hc
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
    rw [List.length_dropLast] at hn
    rw [List.getElem_dropLast] at hac
    exact ⟨n, _, List.getElem?_eq_getElem (by omega),
      (Quotient.exact hac : Y.SameVertex _ c).symm.trans (h n (by omega))⟩
  · rintro ⟨n, k, hk, hck⟩
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    refine List.mem_map.2 ⟨(w.word d)[n], List.mem_iff_getElem.2 ⟨n, ?_, ?_⟩,
      Quotient.sound ((h n hn).trans hck.symm)⟩
    · rw [List.length_dropLast]
      omega
    · rw [List.getElem_dropLast]

/-- A vertex of the target that is no inner vertex of an image is that of a dart that is kept. -/
theorem exists_sameVertex_base {c : Y.Dart}
    (hc : ∃! p : X.Dart × ℕ, (w.word p.1)[p.2]? = some c)
    (h : ∀ d, Quotient.mk _ c ∉ (w.word d).dropLast.map (graph Y).target) :
    ∃ e, w.word e ≠ [] ∧ Y.SameVertex (w.base e) c := by
  obtain ⟨⟨e, n⟩, he, -⟩ := hc
  cases n with
  | zero =>
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 (List.head?_eq_getElem?.trans he)
    have := w.isWalk e
    rw [hl] at this
    exact ⟨e, by simp [hl], this.1⟩
  | succ n => exact (h e (mem_map_dropLast_iff.2 ⟨n, c, he, SameVertex.refl Y c⟩)).elim

/-- **Collapses of forests agree**: a map of fat graphs collapses a forest in the sense of the
proofs, with some height, exactly if no vertex is marked and the official map of the official fat
graphs contracts the forest of the darts that it sends to vertices. -/
theorem exists_isForestCollapse_iff : (∃ φ, w.IsForestCollapse φ) ↔ X.marked = ∅ ∧
    FatGraphMoves.IsForestCollapse (Γ := fatGraph X) (Δ := fatGraph Y) (graphMap w)
      {d | w.word d = []} := by
  have hS (hX : X.marked = ∅) : FatGraphMoves.IsContractible (graph X) ∅ (contracted w) ↔
      X.IsContractible (contracted w) := by
    rw [← isContractible_iff, markedVertices, hX, Set.image_empty]
  constructor
  · rintro ⟨φ, hw⟩
    have hX : X.marked = ∅ := Set.eq_empty_of_forall_notMem hw.notMem
    refine ⟨hX, (hS hX).2 (isContractible_of_isHeight ⟨fun h => hw.height_eq h,
      fun d => hw.height_ne d, fun c hc d hd => hw.unique c d hc hd⟩ isSubgraph_contracted hX),
      fun i => Iff.rfl,
      existsUnique_place_iff.2 hw.bijective, fun v => ?_, fun x y hxy => ?_, fun i n => ?_⟩
    · obtain ⟨c, rfl⟩ := Quotient.mk_surjective v
      refine ⟨fun ⟨x, hx⟩ i hi => ?_, fun h => ?_⟩
      · obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
        obtain ⟨n, k, hk, hck⟩ := mem_map_dropLast_iff.1 hi
        exact n.succ_ne_zero (eq_zero_and_isJoined hw hk
          ((Quotient.exact hx : Y.SameVertex (w.base a) c).trans hck)).1
      · obtain ⟨e, -, he⟩ := exists_sameVertex_base (existsUnique_place_iff.2 hw.bijective c) h
        exact ⟨Quotient.mk _ e, Quotient.sound he⟩
    · obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
      have hab : Y.SameVertex (w.base a) (w.base b) := Quotient.exact hxy
      obtain ⟨d, hd, hbd⟩ := exists_kept_isJoined (fun d => hw.follows d) b
      have hda : Y.SameVertex (w.base d) ((w.word d).head hd) := (w.isWalk d).sameVertex_head hd
      exact mk_mem_component.2 ((eq_zero_and_isJoined hw
        (List.head?_eq_getElem?.symm.trans (List.head?_eq_some_head hd))
        (hab.trans (hbd.sameVertex_base.trans hda))).2.trans (hbd.symm isSubgraph_contracted))
    · rw [facePerm_fatGraph, facePerm_fatGraph]
      exact isChain_mapPath hw i n
  · rintro ⟨hX, hforest, -, hplace, hvertex, hinj, hchain⟩
    rw [facePerm_fatGraph, facePerm_fatGraph] at hchain
    obtain ⟨φ, hφ⟩ := exists_isHeight ((hS hX).1 hforest)
    refine ⟨φ, fun d => by simp [hX], fun h => hφ.eq h, hφ.ne, fun c d hc hd => hφ.unique c hc d hd,
      existsUnique_place_iff.1 hplace, fun d i hi => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · have h : (w.word d ++ []).IsChain _ := hchain d 1
      rw [List.append_nil] at h
      exact (List.isChain_iff_getElem.1 h i hi).symm
    · classical
      obtain ⟨q, hq, hper⟩ := X.next_injective.mem_periodicPts d
      have hex : ∃ n, w.word (X.next^[n] (X.next d)) ≠ [] := ⟨q - 1, by
        rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hq, hper.eq]⟩
      have hmin : ∀ i < Nat.find hex, w.word (X.next^[i] (X.next d)) = [] := fun i hi =>
        not_not.1 (Nat.find_min hex hi)
      refine ⟨Nat.find hex + 1, Nat.succ_pos _, fun i h0 hi => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        exact hmin i (Nat.lt_of_succ_lt_succ hi)
      · have h : ((List.iterate X.next d (Nat.find hex + 1 + 1)).flatMap w.word).IsChain _ :=
          hchain d _
        have hnil : (List.iterate X.next (X.next d) (Nat.find hex)).flatMap w.word = [] :=
          List.flatMap_eq_nil_iff.2 fun x hx => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hx
            exact hmin i hi
        rw [List.iterate, List.flatMap_cons, List.iterate_add, List.flatMap_append, hnil,
          List.nil_append] at h
        have h' : (w.word d ++ (w.word (X.next^[Nat.find hex] (X.next d)) ++ [])).IsChain _ := h
        rw [List.append_nil] at h'
        rw [Function.iterate_succ_apply, List.head?_eq_some_head (Nat.find_spec hex)]
        exact congrArg some ((List.isChain_append.1 h').2.2 _ (List.getLast?_eq_some_getLast hd) _
          (List.head?_eq_some_head (Nat.find_spec hex)))
    · by_contra! h
      obtain ⟨e, he, hde⟩ := exists_sameVertex_base (hplace (w.base d))
        ((hvertex _).1 ⟨Quotient.mk _ d, rfl⟩)
      obtain ⟨l, hl, -⟩ := mk_mem_component.1
        (hinj (Quotient.mk _ d) (Quotient.mk _ e) (Quotient.sound hde.symm))
      obtain ⟨n, rfl⟩ := exists_iterate_eq ((hS hX).1 hforest) h hl
      exact he (h n)

end Published2.Links.FatGraph
