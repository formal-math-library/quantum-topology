/-
The intervals of the walls between punctures.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PieceUnique

/-!
# Intervals of walls

If there is a puncture on every wall of a decorated sphere, the punctures divide the walls into open
intervals: one comes to a puncture from every edge of a wall in either direction.  So the walls
consist of pieces between punctures.

## Main results

* `FurtherNotions.RTDefect.exists_path`: paths in graphs whose vertices have two neighbours away from
  some marks.
* `FurtherNotions.RTDefect.exists_interval`: the intervals of the walls.
* `FurtherNotions.RTDefect.exists_isPiece`: the piece of wall from a puncture on.
* `FurtherNotions.RTDefect.exists_isPiece_infix`: the piece of wall with a given edge.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

section Graph

variable {R : ℕ → ℕ → Prop}

/-- In a path a vertex between the ends has a vertex before it and one after it. -/
theorem exists_triple {q : List ℕ} {x : ℕ} (hx : x ∈ q) (h₁ : q.head? ≠ some x)
    (h₂ : q.getLast? ≠ some x) : ∃ a b, [a, x, b] <:+: q := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  rcases s.eq_nil_or_concat' with rfl | ⟨s, a, rfl⟩
  · exact (h₁ rfl).elim
  rcases t with _ | ⟨b, t⟩
  · exact (h₂ (by simp)).elim
  · exact ⟨a, b, s, t, by simp⟩

variable (hR : ∀ a b, R a b → a ≠ b ∧ R b a) (hV : {a | ∃ b, R a b}.Finite) {M : Set ℕ}
  (hM : ∀ v ∉ M, ∀ a, R v a → ∃ b, a ≠ b ∧ R v b ∧ ∀ c, R v c → c = a ∨ c = b)
include hR hM

/-- Away from the marks a vertex between the ends of a path has no neighbours but those in the path.
-/
theorem eq_of_triple {q : List ℕ} {a b x c : ℕ} (hq : q.Nodup) (hc : q.IsChain R)
    (h : [a, x, b] <:+: q) (hx : x ∉ M) (hxc : R x c) : c = a ∨ c = b := by
  have h₁ := List.isChain_cons_cons.1 (hc.infix h)
  have h₂ := List.isChain_pair.1 h₁.2
  obtain ⟨b', -, -, hb'⟩ := hM x hx a (hR _ _ h₁.1).2
  have hab : b ≠ a := fun e => by simpa [e] using hq.sublist h.sublist
  obtain rfl := (hb' b h₂).resolve_left hab
  exact hb' c hxc

include hV

/-- If there is a mark in every component of a graph whose other vertices have two neighbours, one
comes to a mark from every edge in its direction. -/
theorem exists_path {u w : ℕ} (h : R u w) (hp : ∃ p ∈ M, Relation.ReflTransGen R u p) :
    ∃ l, [u, w] <+: l ∧ ¬ [u, w, u] <+: l ∧ l.tail.Nodup ∧ l.IsChain R ∧
      ∀ v ∈ l.tail, v ∈ M ↔ l.getLast? = some v := by
  let V := hV.toFinset
  suffices key : ∀ n (q : List ℕ), V.card < q.length + n → q.Nodup → q.IsChain R → [w, u] <:+ q →
      (∀ v ∈ q.tail, v ≠ u → v ∉ M) → ∃ l, [w, u] <:+ l ∧ ¬ [u, w, u] <:+ l ∧ l.dropLast.Nodup ∧
        l.IsChain R ∧ ∀ v ∈ l.dropLast, v ∈ M ↔ l.head? = some v by
    obtain ⟨l, h₁, h₂, h₃, h₄, h₅⟩ := key V.card [w, u] (by simp) (by simpa using (hR _ _ h).1.symm)
      (by simpa using (hR _ _ h).2) List.suffix_rfl (by simp)
    refine ⟨l.reverse, by simpa using List.reverse_prefix.2 h₁, fun h => h₂ (by
      simpa using List.reverse_suffix.2 h), by simpa using h₃, List.isChain_reverse.2 (h₄.imp
        fun _ _ h => (hR _ _ h).2), fun v hv => ?_⟩
    rw [List.tail_reverse, List.mem_reverse] at hv
    rw [h₅ v hv, List.getLast?_reverse]
  intro n
  induction n with
  | zero =>
    intro q hn hq hc hs hm
    have h : ∀ x ∈ q, x ∈ V := fun x hx => by
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      rcases t with _ | ⟨b, t⟩
      · rcases s.eq_nil_or_concat' with rfl | ⟨s, a, rfl⟩
        · exact absurd hs.length_le (by simp)
        · exact hV.mem_toFinset.2 ⟨a, (hR _ _ (List.isChain_pair.1
            (hc.infix (l₁ := [a, x]) ⟨s, [], by simp⟩))).2⟩
      · exact hV.mem_toFinset.2 ⟨b, List.isChain_pair.1 (hc.infix (l₁ := [x, b]) ⟨s, t, by simp⟩)⟩
    have := card_le_card (s := q.toFinset) (t := V) fun x hx => h x (List.mem_toFinset.1 hx)
    rw [List.toFinset_card_of_nodup hq] at this
    omega
  | succ n ih =>
    rintro (_ | ⟨z, _ | ⟨z', r⟩⟩) hn hq hc hs hm
    · exact absurd hs.length_le (by simp)
    · exact absurd hs.length_le (by simp)
    obtain ⟨hzz, hc'⟩ := List.isChain_cons_cons.1 hc
    have hu {v} (hv : v ∈ (z :: z' :: r).dropLast) : v ≠ u := by
      obtain ⟨s, hs⟩ := hs
      rw [← hs] at hv hq
      rintro rfl
      have : s ++ [w, v] = s ++ [w] ++ [v] := by simp
      rw [this, List.dropLast_concat] at hv
      rw [this] at hq
      exact (List.nodup_append.1 hq).2.2 v hv v (by simp) rfl
    have hM' {v} (hv : v ∈ (z :: z' :: r).dropLast) (hz : v ≠ z) : v ∉ M :=
      hm v ((List.mem_cons.1 (List.mem_of_mem_dropLast hv)).resolve_left hz) (hu hv)
    by_cases hz : z ∈ M
    · refine ⟨_, hs, fun h => by simpa using hq.sublist h.sublist,
        hq.sublist (List.dropLast_sublist _), hc, fun v hv => ⟨fun h => ?_, fun h => ?_⟩⟩
      · by_contra e
        exact hM' hv (fun h => e (h ▸ rfl)) h
      · exact Option.some.inj h ▸ hz
    obtain ⟨y, hy, hzy, hz'⟩ := hM z hz z' hzz
    by_cases hyq : y ∈ z :: z' :: r
    swap
    · exact ih (y :: z :: z' :: r) (by simp only [List.length_cons] at hn ⊢; omega)
        (List.nodup_cons.2 ⟨hyq, hq⟩) (List.isChain_cons_cons.2 ⟨(hR _ _ hzy).2, hc⟩)
        (hs.trans (List.suffix_cons _ _)) fun v hv hvu => by
          rcases List.mem_cons.1 hv with rfl | hv
          exacts [hz, hm v hv hvu]
    have hlast : (z :: z' :: r).getLast? = some u := by
      obtain ⟨s, hs⟩ := hs
      rw [← hs]
      simp
    have hyz : y ≠ z := (hR _ _ hzy).1.symm
    by_cases hyu : y = u
    swap
    · obtain ⟨a, b, hab⟩ := exists_triple hyq (fun e => hyz (Option.some.inj e).symm)
        fun e => hyu (Option.some.inj (hlast.symm.trans e)).symm
      have hd := hq.sublist hab.sublist
      have hyM : y ∉ M := hm y ((List.mem_cons.1 hyq).resolve_left hyz) hyu
      rcases List.infix_cons_iff.1 hab with h | h
      · exact (hy (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 h).2).1.symm).elim
      · have hzn := (List.nodup_cons.1 hq).1
        rcases eq_of_triple hR hM hq hc hab hyM (hR _ _ hzy).2 with rfl | rfl <;>
          exact (hzn (h.subset (by simp))).elim
    subst hyu
    have hyr : r ≠ [] := by
      rintro rfl
      simp [hyz, hy.symm] at hyq
    by_cases hyM : y ∈ M
    · have hdl : (y :: z :: z' :: r).dropLast = y :: (z :: z' :: r).dropLast := rfl
      refine ⟨y :: z :: z' :: r, hs.trans (List.suffix_cons _ _), fun h => ?_, ?_,
        List.isChain_cons_cons.2 ⟨(hR _ _ hzy).2, hc⟩, fun v hv => ?_⟩
      · rcases List.suffix_cons_iff.1 h with h | h
        · exact hyr (by simpa using (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2.symm)
        · simpa using hq.sublist h.sublist
      · exact hdl ▸ List.nodup_cons.2 ⟨fun h => hu h rfl, hq.sublist (List.dropLast_sublist _)⟩
      · rcases List.mem_cons.1 (hdl ▸ hv) with rfl | hv
        · exact iff_of_true hyM rfl
        · refine iff_of_false (fun h => ?_) fun h => hu hv (Option.some.inj h).symm
          by_cases e : v = z
          exacts [hz (e ▸ h), hM' hv e h]
    · exfalso
      have hqM : ∀ v ∈ z :: z' :: r, v ∉ M := fun v hv h => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hz h
        · by_cases e : v = y
          exacts [hyM (e ▸ h), hm v hv e h]
      have hclosed : ∀ v ∈ z :: z' :: r, ∀ c, R v c → c ∈ z :: z' :: r := fun v hv c hvc => by
        by_cases e : v = z
        · subst e
          rcases hz' c hvc with rfl | rfl
          exacts [by simp, hyq]
        by_cases e' : v = y
        · subst e'
          have hw : w ∈ z :: z' :: r := hs.subset (by simp)
          have hwz : w ≠ z := by
            rintro rfl
            obtain ⟨_ | ⟨x, s⟩, hs⟩ := hs
            · exact hyr (List.cons.inj (List.cons.inj hs).2).2.symm
            · obtain ⟨rfl, hs⟩ := List.cons.inj hs
              exact (List.nodup_cons.1 hq).1 (hs ▸ by simp)
          obtain ⟨b, -, -, hb⟩ := hM v hyM z (hR _ _ hzy).2
          obtain rfl := (hb w h).resolve_left hwz
          rcases hb c hvc with rfl | rfl
          exacts [by simp, hw]
        · obtain ⟨a, b, hab⟩ := exists_triple hv (fun h => e (Option.some.inj h).symm)
            fun h => e' (Option.some.inj (hlast.symm.trans h)).symm
          rcases eq_of_triple hR hM hq hc hab (hqM v hv) hvc with rfl | rfl <;>
            exact hab.subset (by simp)
      obtain ⟨p, hp, hup⟩ := hp
      refine hqM p ?_ hp
      clear hp
      induction hup with
      | refl => exact hyq
      | tail _ h ih => exact hclosed _ ih _ h

end Graph

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The punctures divide the walls into open intervals: from an edge in a wall one comes to a
puncture in its direction. -/
theorem exists_interval (d : SphereDrawing P E) {u w : ℕ} (h : IsWallEdge d.sphere u w) :
    ∃ l, [u, w] <+: l ∧ ¬ [u, w, u] <+: l ∧ l.tail.Nodup ∧ l.IsChain (IsWallEdge d.sphere) ∧
      ∀ v ∈ l.tail, (∃ b, v ∈ d.marks b) ↔ l.getLast? = some v := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  have hS := isModelledAt_of_isDefectSphere hT hT'
  refine exists_path (M := {v | ∃ b, v ∈ d.marks b})
    (fun a b h => ⟨h.1, h.1.symm, pair_comm a b ▸ h.2⟩)
    ((d.sphere.finite_faces.preimage (singleton_injective (α := ℕ)).injOn).subset
      fun a ⟨b, h⟩ => mem_vertices_of_mem (mem_faces.2 (by rw [h.2.choose_spec]; rfl)) (by simp))
    (fun v hv a h => ?_) h ?_
  · obtain ⟨c, hc⟩ := (label_of_isWallEdge hS h).resolve_right fun ⟨x, hx⟩ =>
      hv ⟨_, d.mem_marks v x hx⟩
    obtain ⟨x, y, hxy, hn, -⟩ := exists_wallEdges hS hc
    rcases (hn a).1 h with rfl | rfl
    · exact ⟨y, hxy, (hn y).2 (.inr rfl), fun c hc => (hn c).1 hc⟩
    · exact ⟨x, hxy.symm, (hn x).2 (.inl rfl), fun c hc => ((hn c).1 hc).symm⟩
  · obtain ⟨p, b, hp, h⟩ := d.exists_mark u w h
    exact ⟨p, ⟨b, hp⟩, h⟩

variable (d : SphereDrawing P E)

/-- The piece of wall from a puncture on passes no vertex twice. -/
theorem exists_isPiece_nodup {u w : ℕ} (hu : ∃ b, u ∈ d.marks b) (h : IsWallEdge d.sphere u w) :
    ∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [u, w] <+: l ∧ l.tail.Nodup := by
  obtain ⟨_, ⟨l, rfl⟩, h₁, h₂, h₃, h₄⟩ := exists_interval d h
  refine ⟨_, ⟨h₃, fun a b hab => ?_, fun i hi => ?_⟩, ⟨l, rfl⟩, h₂⟩
  · rcases List.infix_cons_iff.1 hab with h | h
    · obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 h'
      exact h₁ h
    · simpa using h₂.sublist h.sublist
  · rcases i with _ | i
    · simpa using hu
    · have hi' : i < (w :: l).length := Nat.lt_of_succ_lt_succ hi
      refine (h₄ _ (List.getElem_mem hi')).trans ?_
      have hlast : ([u, w] ++ l).getLast? = some ((w :: l)[l.length]'(by simp)) := by
        rw [List.getLast?_eq_getElem?]
        simp
      rw [hlast, Option.some_inj, List.Nodup.getElem_inj_iff (l := w :: l) h₂]
      simp
      omega

/-- A piece of wall begins with every edge in a wall at a puncture. -/
theorem exists_isPiece {u w : ℕ} (hu : ∃ b, u ∈ d.marks b) (h : IsWallEdge d.sphere u w) :
    ∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [u, w] <+: l :=
  (exists_isPiece_nodup d hu h).imp fun _ h => ⟨h.1, h.2.1⟩

variable {d}

/-- Between its ends a piece of wall contains all edges of walls at its vertices. -/
theorem infix_or_infix_of_isWallEdge {l : List ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) {u v : ℕ} (hu : u ∈ l)
    (hM : ¬ ∃ b, u ∈ d.marks b) (h : IsWallEdge d.sphere u v) :
    [v, u] <:+: l ∨ [u, v] <:+: l := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  have hS := isModelledAt_of_isDefectSphere hT hT'
  have hh {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) :
      l.head? ≠ some u := fun h => by
    match l, h with
    | v :: l, h => exact hM (Option.some.inj h ▸ (hl.2.2 0 (by simp)).2 (.inl rfl))
  obtain ⟨a, b, hab⟩ := exists_triple hu (hh hl) (by
    rw [← List.head?_reverse]
    exact hh (isPiece_reverse hl))
  obtain ⟨w, hw⟩ := (label_of_isWallEdge hS h).resolve_right fun ⟨x, hx⟩ =>
    hM ⟨_, d.mem_marks u x hx⟩
  obtain ⟨x, y, -, hn, -⟩ := exists_wallEdges hS hw
  have h₁ := List.isChain_cons_cons.1 (hl.1.infix hab)
  have ha := (hn a).1 ⟨h₁.1.1.symm, pair_comm a u ▸ h₁.1.2⟩
  have hb := (hn b).1 (List.isChain_pair.1 h₁.2)
  have hv := (hn v).1 h
  have hne : a ≠ b := fun e => hl.2.1 a u (e ▸ hab)
  obtain rfl | rfl : v = a ∨ v = b := by omega
  · exact .inl (List.IsInfix.trans ⟨[], [b], rfl⟩ hab)
  · exact .inr (List.IsInfix.trans ⟨[a], [], rfl⟩ hab)

/-- Every edge of a wall is on a piece of wall. -/
theorem exists_isPiece_infix {u w : ℕ} (h : IsWallEdge d.sphere u w) :
    ∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [u, w] <:+: l := by
  obtain ⟨_, ⟨l, rfl⟩, -, h₂, h₃, h₄⟩ := exists_interval d h
  clear h
  induction l generalizing u w with
  | nil =>
    obtain ⟨l, hl, hp⟩ := exists_isPiece d ((h₄ w (by simp)).2 (by simp))
      (List.isChain_pair.1 h₃).symm
    exact ⟨_, isPiece_reverse hl, by simpa using List.reverse_infix.2 hp.isInfix⟩
  | cons c l ih =>
    have hd : (w :: c :: l).Nodup := h₂
    obtain ⟨h₅, h₆⟩ := List.isChain_cons_cons.1 h₃
    obtain ⟨l', hl', h⟩ := ih (u := w) (w := c) hd.tail h₆ fun v hv => by
      simpa using h₄ v (List.mem_cons_of_mem w hv)
    have hw : ¬ ∃ b, w ∈ d.marks b := fun h => (List.nodup_cons.1 hd).1 (List.mem_of_getLast? (by
      simpa using (h₄ w (by simp)).1 h))
    rcases infix_or_infix_of_isWallEdge hl' (h.subset (by simp)) hw h₅.symm with h | h
    · exact ⟨_, hl', h⟩
    · exact ⟨_, isPiece_reverse hl', by simpa using List.reverse_infix.2 h⟩

end FurtherNotions.RTDefect

end
