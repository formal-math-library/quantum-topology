/-
Morse moves of link diagrams change the number of circles by one.
-/
import Canon.Topology.Knot.Khovanov.Cobordism
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The number of circles in a Morse move

A Morse move attaches a handle to a surface, so it changes the number of components of the link by
one.  For a saddle this rests on the orientation: the two arcs across the disc, before and after, and
the two arcs outside it all lead from points where the link leaves something to points where it
enters it, and two points can be matched with two others in two ways only.

## Main results

* `Khovanov.PlaneDiagram.IsMorseMove.off`: off the interior of the disc the links are the same, with
  the same directions.
* `Khovanov.PlaneDiagram.IsMorseMove.symm`: a move of index `h`, read backwards, has index `2 - h`.
* `Khovanov.PlaneDiagram.IsMorseMove.n_eq_of_birth`, `n_eq_of_death`, `n_eq_of_saddle`: the number of
  circles before and after the move.
-/

open Set

namespace Khovanov.MorseMove

section Pieces

variable {X ι κ : Type*} [TopologicalSpace X]

/-- A closed connected set inside finitely many disjoint closed sets is inside one of them. -/
theorem exists_subset_piece [Finite κ] {S : Set X} {G : κ → Set X} (hS : IsClosed S)
    (cS : IsConnected S) (hG : ∀ j, IsClosed (G j))
    (dG : Pairwise fun i j => Disjoint (G i) (G j)) (h : S ⊆ ⋃ j, G j) : ∃ j, S ⊆ G j := by
  obtain ⟨x, hx⟩ := cS.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
  refine ⟨j, ((isPreconnected_iff_subset_of_fully_disjoint_closed hS).1 cS.isPreconnected (G j)
    (⋃ l : {l // l ≠ j}, G l) (hG j) (isClosed_iUnion_of_finite fun l => hG l) ?_ ?_).resolve_right
    fun h' => ?_⟩
  · intro y hy
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h hy)
    by_cases e : l = j
    · exact Or.inl (e ▸ hl)
    · exact Or.inr (mem_iUnion.2 ⟨⟨l, e⟩, hl⟩)
  · exact disjoint_iUnion_right.2 fun l => dG l.2.symm
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (h' hx)
    exact disjoint_left.1 (dG l.2) hl hj

/-- Two partitions of one set into finitely many closed connected pieces have the same pieces. -/
theorem exists_equiv_pieces [Finite ι] [Finite κ] {F : ι → Set X} {G : κ → Set X}
    (hF : ∀ i, IsClosed (F i) ∧ IsConnected (F i)) (hG : ∀ j, IsClosed (G j) ∧ IsConnected (G j))
    (dF : Pairwise fun i j => Disjoint (F i) (F j)) (dG : Pairwise fun i j => Disjoint (G i) (G j))
    (h : ⋃ i, F i = ⋃ j, G j) : ∃ e : ι ≃ κ, ∀ i, F i = G (e i) := by
  have inj : ∀ {i i'}, F i ⊆ F i' → i = i' := fun {i i'} hs => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hF i).2.nonempty
    exact disjoint_left.1 (dF hne) hx (hs hx)
  have inj' : ∀ {i i'}, G i ⊆ G i' → i = i' := fun {i i'} hs => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hG i).2.nonempty
    exact disjoint_left.1 (dG hne) hx (hs hx)
  have a : ∀ i, ∃ j, F i ⊆ G j := fun i => exists_subset_piece (hF i).1 (hF i).2
    (fun j => (hG j).1) dG (h ▸ subset_iUnion F i)
  have b : ∀ j, ∃ i, G j ⊆ F i := fun j => exists_subset_piece (hG j).1 (hG j).2
    (fun i => (hF i).1) dF (h ▸ subset_iUnion G j)
  choose f hf using a
  choose g hg using b
  have gf : ∀ i, g (f i) = i := fun i => (inj ((hf i).trans (hg _))).symm
  have fg : ∀ j, f (g j) = j := fun j => (inj' ((hg j).trans (hf _))).symm
  exact ⟨⟨f, g, gf, fg⟩, fun i => (hf i).antisymm (by simpa [gf] using hg (f i))⟩

end Pieces

variable {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)} {p q : Fin 2 → (ℝ × ℝ) × ℝ}

/-- The components of a diagram have every integer as a period. -/
theorem toFun_add_int (D : PlaneDiagram) (i : Fin D.n) (s : ℝ) (m : ℤ) :
    D.toFun i (s + m) = D.toFun i s := by
  simpa using (D.periodic i).int_mul m s

/-- The components of a diagram are continuous. -/
theorem toFun_continuous (D : PlaneDiagram) (i : Fin D.n) : Continuous (D.toFun i) :=
  (D.smooth i).continuous

/-- A circle of a diagram is closed and connected. -/
theorem isClosed_and_isConnected_range (D : PlaneDiagram) (i : Fin D.n) :
    IsClosed (range (D.toFun i)) ∧ IsConnected (range (D.toFun i)) :=
  ⟨((D.periodic i).compact_of_continuous one_ne_zero (toFun_continuous D i)).isClosed,
    isConnected_range (toFun_continuous D i)⟩

/-- The circles of a diagram are disjoint. -/
theorem disjoint_range (D : PlaneDiagram) {i j : Fin D.n} (hij : i ≠ j) :
    Disjoint (range (D.toFun i)) (range (D.toFun j)) := by
  rw [disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, e⟩
  exact hij (D.eq _ _ _ _ e).1.symm

/-- A negative integer is at most `-1`. -/
theorem le_neg_one_of_neg {m : ℤ} (h : (m : ℝ) < 0) : (m : ℝ) ≤ -1 := by
  have h : m < 0 := by exact_mod_cast h
  exact_mod_cast (by omega : m ≤ -1)

/-- A positive integer is at least `1`. -/
theorem one_le_of_pos {m : ℤ} (h : 0 < (m : ℝ)) : 1 ≤ (m : ℝ) := by
  have h : 0 < m := by exact_mod_cast h
  exact_mod_cast (by omega : 1 ≤ m)

/-- Within a period, disjoint sets of times are sent to disjoint sets. -/
theorem disjoint_image (D : PlaneDiagram) (i : Fin D.n) {S T : Set ℝ} {u : ℝ}
    (hS : S ⊆ Ico u (u + 1)) (hT : T ⊆ Ico u (u + 1)) (h : Disjoint S T) :
    Disjoint (D.toFun i '' S) (D.toFun i '' T) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  obtain ⟨-, m, hm⟩ := D.eq i i t s e
  have h1 := hS hs
  have h2 := hT ht
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h0
    · have := le_neg_one_of_neg (m := m) (by exact_mod_cast h0)
      linarith [h1.1, h2.2]
    · have := one_le_of_pos (m := m) (by exact_mod_cast h0)
      linarith [h1.2, h2.1]
  subst hm0
  simp only [Int.cast_zero, add_zero] at hm
  exact disjoint_left.1 h hs (hm ▸ ht)

/-- The set `A` consists of circles, one for each `i : ι`, and of two arcs, the arc `k` joining
`q k` to `p (τ k)`. -/
def IsCut (A : Set ((ℝ × ℝ) × ℝ)) (p q : Fin 2 → (ℝ × ℝ) × ℝ) (ι : Type)
    (τ : Equiv.Perm (Fin 2)) : Prop :=
  ∃ F : ι ⊕ Fin 2 → Set ((ℝ × ℝ) × ℝ), (∀ x, IsClosed (F x) ∧ IsConnected (F x)) ∧
    (Pairwise fun x y => Disjoint (F x) (F y)) ∧ ⋃ x, F x = A ∧
    ∀ k, q k ∈ F (.inr k) ∧ p (τ k) ∈ F (.inr k)

/-- If the names of the ends `q k` are exchanged, so are the two ways of joining. -/
theorem IsCut.eq {A : Set ((ℝ × ℝ) × ℝ)} {ι κ : Type} [Finite ι] [Finite κ]
    {σ τ : Equiv.Perm (Fin 2)} (h : IsCut A p q ι σ) (h' : IsCut A p (q ∘ Fin.rev) κ τ) :
    Nat.card ι = Nat.card κ ∧ σ ≠ τ := by
  obtain ⟨F, hF, dF, uF, eF⟩ := h
  obtain ⟨G, hG, dG, uG, eG⟩ := h'
  obtain ⟨e, he⟩ := exists_equiv_pieces hF hG dF dG (uF.trans uG.symm)
  refine ⟨?_, ?_⟩
  · have := Nat.card_congr e
    simpa [Nat.card_sum] using this
  · rintro rfl
    have uniq : ∀ {x y z}, z ∈ G x → z ∈ G y → x = y := fun {x y z} hx hy => by
      by_contra hne
      exact disjoint_left.1 (dG hne) hx hy
    have h0 := eF 0
    rw [he] at h0
    have e1 : e (.inr 0) = .inr 1 := uniq h0.1 (by simpa using (eG 1).1)
    have e2 : e (.inr 0) = .inr 0 := uniq h0.2 (eG 0).2
    rw [e1] at e2
    simp at e2

/-- The times at which a component is over the interior of `K`. -/
theorem mem_interior_iff (hc : D.crossings ∩ K = ∅) {c : Fin 2 → Fin D.n} {a b : Fin 2 → ℝ}
    (hcov : D.image ∩ K = ⋃ k, (fun t => (D.toFun (c k) t).1) '' Icc (a k) (b k))
    (harc : ∀ k, D.IsArcIn K (c k) (a k) (b k)) (i : Fin D.n) (s : ℝ) :
    (D.toFun i s).1 ∈ interior K ↔ ∃ k, i = c k ∧ ∃ m : ℤ, s + m ∈ Ioo (a k) (b k) := by
  constructor
  · intro h
    have h1 : (D.toFun i s).1 ∈ D.image ∩ K :=
      ⟨mem_iUnion.2 ⟨i, s, rfl⟩, interior_subset h⟩
    rw [hcov] at h1
    obtain ⟨k, t, ht, e⟩ := mem_iUnion.1 h1
    have e' : D.toFun i s = D.toFun (c k) t := by
      by_contra hne
      have : (D.toFun i s).1 ∈ D.crossings ∩ K := ⟨⟨i, c k, s, t, rfl, e, hne⟩, interior_subset h⟩
      rw [hc] at this
      exact this
    obtain ⟨hi, m, hm⟩ := D.eq _ _ _ _ e'
    rw [← e] at h
    have hf : ∀ {y}, y ∈ frontier K → y ∈ interior K → False := fun h h' => h.2 h'
    refine ⟨k, hi, m, hm ▸ ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩⟩
    · rintro rfl
      exact hf (harc k).2.2.1 h
    · rintro rfl
      exact hf (harc k).2.2.2.1 h
  · rintro ⟨k, rfl, m, hm⟩
    rw [← toFun_add_int D _ s m]
    exact (harc k).2.2.2.2.1 _ hm

/-- The four ends of the two arcs are different points. -/
theorem ends_injective {c : Fin 2 → Fin D.n} {a b : Fin 2 → ℝ}
    (h4 : (D.image ∩ frontier K).ncard = 4)
    (hcov : D.image ∩ K = ⋃ k, (fun t => (D.toFun (c k) t).1) '' Icc (a k) (b k))
    (harc : ∀ k, D.IsArcIn K (c k) (a k) (b k)) (hK : IsClosed K) :
    Function.Injective fun x : Fin 2 × Bool =>
      D.toFun (c x.1) (if x.2 then b x.1 else a x.1) := by
  classical
  have hsub : D.image ∩ frontier K ⊆ ((Finset.univ.image fun x : Fin 2 × Bool =>
      (D.toFun (c x.1) (if x.2 then b x.1 else a x.1)).1 : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    rintro y ⟨hy, hf⟩
    have h1 : y ∈ D.image ∩ K := ⟨hy, hK.frontier_subset hf⟩
    rw [hcov] at h1
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 h1
    have hn : t ∉ Ioo (a k) (b k) := fun h => hf.2 ((harc k).2.2.2.2.1 t h)
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact ⟨(k, false), by simp [h]⟩
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · exact ⟨(k, true), by simp [h']⟩
      · exact (hn ⟨h, h'⟩).elim
  have hcard := ncard_le_ncard hsub
  rw [h4, ncard_coe_finset] at hcard
  have hu : (Finset.univ : Finset (Fin 2 × Bool)).card = 4 := rfl
  have := Finset.card_image_iff.1 (le_antisymm Finset.card_image_le (hu.trans_le hcard))
  intro x y hxy
  exact this (by simp) (by simp) (congrArg Prod.fst hxy)

/-- Off the interior of a disc that the link crosses in two arcs, it consists of whole circles and of
two arcs.  These lead from `q k` to `p k` when the arcs over the disc are on different circles, and to
the other point when they are on one circle. -/
theorem exists_isCut (h : D.HasTwoArcsIn K p q) (hK : IsClosed K) (hc : D.crossings ∩ K = ∅) :
    ∃ (ι : Type) (_ : Finite ι) (τ : Equiv.Perm (Fin 2)),
      IsCut {x ∈ D.link | x.1 ∉ interior K} p q ι τ ∧
        D.n = Nat.card ι + if τ = 1 then 2 else 1 := by
  classical
  obtain ⟨h4, c, a, b, hcov, harc⟩ := h
  have hint := mem_interior_iff hc hcov fun k => (harc k).1
  have hinj := ends_injective h4 hcov (fun k => (harc k).1) hK
  have hn : D.n = Nat.card {i // i ∉ ({c 0, c 1} : Finset (Fin D.n))} +
      ({c 0, c 1} : Finset (Fin D.n)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin,
      Nat.sub_add_cancel ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))]
  have hcirc := isClosed_and_isConnected_range D
  have harc' : ∀ (i : Fin D.n) (u v : ℝ), u ≤ v →
      IsClosed (D.toFun i '' Icc u v) ∧ IsConnected (D.toFun i '' Icc u v) := fun i u v huv =>
    ⟨(isCompact_Icc.image (toFun_continuous D i)).isClosed,
      (isConnected_Icc huv).image _ (toFun_continuous D i).continuousOn⟩
  have off : ∀ i, i ∉ ({c 0, c 1} : Finset (Fin D.n)) → ∀ k, i ≠ c k := fun i hi k => by
    rintro rfl
    fin_cases k <;> simp at hi
  have shift : ∀ s u : ℝ, ∃ m : ℤ, s + m ∈ Ico u (u + 1) := fun s u =>
    ⟨-⌊s - u⌋, by
      push_cast
      constructor <;> linarith [Int.floor_le (s - u), Int.lt_floor_add_one (s - u)]⟩
  by_cases h01 : c 0 = c 1
  · -- both arcs are on one circle, on which their ends alternate
    obtain ⟨m₀, hA⟩ := shift (a 1) (a 0)
    have rim : ∀ k, (D.toFun (c k) (a k)).1 ∉ interior K := fun k h => (harc k).1.2.2.1.2 h
    have key : ∀ s, (D.toFun (c 0) s).1 ∈ interior K ↔ (∃ m : ℤ, s + m ∈ Ioo (a 0) (b 0)) ∨
        ∃ m : ℤ, s + m ∈ Ioo (a 1 + m₀) (b 1 + m₀) := fun s => by
      rw [hint, Fin.exists_fin_two]
      refine or_congr (and_iff_right rfl) ((and_iff_right h01).trans
        ⟨fun ⟨m, hm⟩ => ⟨m + m₀, ?_⟩, fun ⟨m, hm⟩ => ⟨m - m₀, ?_⟩⟩) <;>
      · push_cast
        constructor <;> linarith [hm.1, hm.2]
    have e1 : D.toFun (c 1) (a 1) = D.toFun (c 0) (a 1 + m₀) := by rw [h01, toFun_add_int]
    have e2 : D.toFun (c 1) (b 1) = D.toFun (c 0) (b 1 + m₀) := by rw [h01, toFun_add_int]
    have e3 : D.toFun (c 0) (a 0) = D.toFun (c 0) (a 0 + 1) := (D.periodic _ _).symm
    have l1 : a 0 < a 1 + m₀ := lt_of_le_of_ne hA.1 fun h => by
      have := @hinj (0, false) (1, false) (by simp [e1, ← h])
      simp at this
    have l2 : b 0 < a 1 + m₀ := by
      refine lt_of_le_of_ne (not_lt.1 fun h => rim 1 ?_) fun h => ?_
      · rw [e1]
        exact (key _).2 (Or.inl ⟨0, by simpa using ⟨l1, h⟩⟩)
      · have := @hinj (0, true) (1, false) (by simp [e1, ← h])
        simp at this
    have l3 : a 1 + m₀ < b 1 + m₀ := by linarith [(harc 1).1.1]
    have l4 : b 1 + m₀ < a 0 + 1 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => rim 0 ?_) fun h => ?_
      · exact (key _).2 (Or.inr ⟨1, by simpa using ⟨hA.2, h⟩⟩)
      · have := @hinj (0, false) (1, true) (by simp [e2, h, e3])
        simp at this
    have l0 := (harc 0).1.1
    refine ⟨{i // i ∉ ({c 0, c 1} : Finset (Fin D.n))}, inferInstance, Equiv.swap 0 1,
      ⟨Sum.elim (fun i => range (D.toFun i)) fun k => D.toFun (c 0) ''
        Icc (![b 0, b 1 + m₀] k) (![a 1 + m₀, a 0 + 1] k), ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro (i | k)
      · exact hcirc i
      · refine harc' _ _ _ ?_
        fin_cases k
        exacts [l2.le, l4.le]
    · have hd : Disjoint (D.toFun (c 0) '' Icc (b 0) (a 1 + m₀))
          (D.toFun (c 0) '' Icc (b 1 + m₀) (a 0 + 1)) := by
        refine disjoint_image D _ (u := b 0) (fun t ht => ?_) (fun t ht => ?_)
          (disjoint_left.2 fun t ht ht' => ?_)
        · constructor <;> linarith [ht.1, ht.2]
        · constructor <;> linarith [ht.1, ht.2]
        · linarith [ht.2, ht'.1]
      rintro (i | k) (j | l) hne
      · exact disjoint_range D fun h => hne (congrArg Sum.inl (Subtype.ext h))
      · exact (disjoint_range D (off _ i.2 0)).mono_right (image_subset_range _ _)
      · exact (disjoint_range D (off _ j.2 0).symm).mono_left (image_subset_range _ _)
      · fin_cases k <;> fin_cases l
        exacts [(hne rfl).elim, hd, hd.symm, (hne rfl).elim]
    · ext x
      simp only [mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, PlaneDiagram.link,
        mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro (⟨i, s, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨⟨i, s, rfl⟩, fun h => ?_⟩
          obtain ⟨k, hk, -⟩ := (hint _ _).1 h
          exact off _ i.2 k hk
        · refine ⟨⟨c 0, s, rfl⟩, fun h => ?_⟩
          rcases (key _).1 h with ⟨m, hm⟩ | ⟨m, hm⟩
          · have := le_neg_one_of_neg (m := m) (by linarith [hm.2, hs.1])
            linarith [hm.1, hs.2]
          · have := one_le_of_pos (m := m) (by linarith [hm.1, hs.2])
            linarith [hm.2, hs.1]
        · refine ⟨⟨c 0, s, rfl⟩, fun h => ?_⟩
          rcases (key _).1 h with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
          · have := le_neg_one_of_neg (m := m) (by linarith [hm.2, hs.1])
            linarith [hm.1, hs.2]
      · rintro ⟨⟨i, s, rfl⟩, h⟩
        by_cases hi : i ∈ ({c 0, c 1} : Finset (Fin D.n))
        · right
          obtain rfl : i = c 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            exact hi.elim id fun h => h.trans h01.symm
          obtain ⟨m, hm⟩ := shift s (b 0)
          have n1 : ¬ s + m ∈ Ioo (a 1 + m₀) (b 1 + m₀) := fun h' => h ((key _).2 (Or.inr ⟨m, h'⟩))
          have n2 : s + m ≤ a 0 + 1 := not_lt.1 fun hlt => h ((key _).2 (Or.inl ⟨m - 1, by
            push_cast
            constructor <;> linarith [hm.2]⟩))
          rcases le_or_gt (s + m) (a 1 + m₀) with h' | h'
          · exact Or.inl ⟨s + m, ⟨hm.1, h'⟩, toFun_add_int D _ _ _⟩
          · exact Or.inr ⟨s + m, ⟨not_lt.1 fun h'' => n1 ⟨h', h''⟩, n2⟩, toFun_add_int D _ _ _⟩
        · exact Or.inl ⟨⟨i, hi⟩, s, rfl⟩
    · intro k
      fin_cases k
      · exact ⟨⟨b 0, ⟨le_rfl, l2.le⟩, (harc 0).2.2⟩, a 1 + m₀, ⟨l2.le, le_rfl⟩, by
          simpa [← e1] using (harc 1).2.1⟩
      · exact ⟨⟨b 1 + m₀, ⟨le_rfl, l4.le⟩, by simpa [← e2] using (harc 1).2.2⟩, a 0 + 1,
          ⟨l4.le, le_rfl⟩, by simpa [← e3] using (harc 0).2.1⟩
    · rw [if_neg (by decide)]
      exact hn.trans (congrArg (_ + ·) (by rw [← h01, Finset.pair_eq_singleton,
        Finset.card_singleton]))
  · -- the arcs are on different circles
    have hc1 : ∀ k l, c k = c l → k = l := by
      intro k l h
      fin_cases k <;> fin_cases l
      exacts [rfl, (h01 h).elim, (h01 h.symm).elim, rfl]
    refine ⟨{i // i ∉ ({c 0, c 1} : Finset (Fin D.n))}, inferInstance, 1,
      ⟨Sum.elim (fun i => range (D.toFun i)) fun k => D.toFun (c k) '' Icc (b k) (a k + 1),
        ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro (i | k)
      · exact hcirc i
      · exact harc' _ _ _ (harc k).1.2.1.le
    · rintro (i | k) (j | l) hne
      · exact disjoint_range D fun h => hne (congrArg Sum.inl (Subtype.ext h))
      · exact (disjoint_range D (off _ i.2 l)).mono_right (image_subset_range _ _)
      · exact (disjoint_range D (off _ j.2 k).symm).mono_left (image_subset_range _ _)
      · exact (disjoint_range D fun h => hne (congrArg Sum.inr (hc1 _ _ h))).mono
          (image_subset_range _ _) (image_subset_range _ _)
    · ext x
      simp only [mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, PlaneDiagram.link,
        mem_ofPred_eq]
      constructor
      · rintro (⟨i, s, rfl⟩ | ⟨k, s, hs, rfl⟩)
        · refine ⟨⟨i, s, rfl⟩, fun h => ?_⟩
          obtain ⟨k, hk, -⟩ := (hint _ _).1 h
          exact off _ i.2 k hk
        · refine ⟨⟨c k, s, rfl⟩, fun h => ?_⟩
          obtain ⟨l, hl, m, hm⟩ := (hint _ _).1 h
          obtain rfl := hc1 _ _ hl
          have := le_neg_one_of_neg (m := m) (by linarith [hm.2, hs.1])
          linarith [hm.1, hs.2]
      · rintro ⟨⟨i, s, rfl⟩, h⟩
        by_cases hi : i ∈ ({c 0, c 1} : Finset (Fin D.n))
        · right
          obtain ⟨k, rfl⟩ : ∃ k, i = c k := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            exact hi.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
          obtain ⟨m, hm⟩ := shift s (b k)
          refine ⟨k, s + m, ⟨hm.1, not_lt.1 fun hlt => h ((hint _ _).2 ⟨k, rfl, m - 1, ?_⟩)⟩,
            toFun_add_int D _ _ _⟩
          push_cast
          constructor <;> linarith [hm.2]
        · exact Or.inl ⟨⟨i, hi⟩, s, rfl⟩
    · intro k
      refine ⟨⟨b k, ⟨le_rfl, (harc k).1.2.1.le⟩, (harc k).2.2⟩,
        a k + 1, ⟨(harc k).1.2.1.le, le_rfl⟩, ?_⟩
      rw [Equiv.Perm.one_apply, ← (harc k).2.1]
      exact D.periodic _ _
    · rw [if_pos rfl]
      exact hn.trans (congrArg (_ + ·) (Finset.card_pair h01))

end Khovanov.MorseMove

namespace Khovanov.PlaneDiagram.IsMorseMove

open MorseMove

variable {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)} {h : Fin 3}

/-- Off the interior of the disc the links have the same points and the same directions. -/
theorem off (H : D.IsMorseMove h K D') {x : (ℝ × ℝ) × ℝ} (hx : x.1 ∉ interior K) :
    (x ∈ D.link ↔ x ∈ D'.link) ∧ D.SameDirectionAt D' x := by
  have hout := Set.ext_iff.1 H.2.2.2.1 x
  simp only [mem_ofPred_eq] at hout
  by_cases h' : x ∈ D'.link
  · have := hout.2 ⟨h', hx⟩
    exact ⟨iff_of_true this.1 h', this.2.2⟩
  · have hd : D.SameDirectionAt D' x := fun i j s t _ e => (h' (mem_iUnion.2 ⟨j, t, e⟩)).elim
    exact ⟨iff_of_false (fun h => h' (hout.1 ⟨h, hx, hd⟩).1) h', hd⟩

/-- A move read backwards: births become deaths, and saddles remain saddles. -/
theorem symm (H : D.IsMorseMove h K D') : D'.IsMorseMove h.rev K D := by
  have hoff := fun x hx => H.off (x := x) hx
  obtain ⟨hK, hc, hc', -, H⟩ := H
  refine ⟨hK, hc', hc, Set.ext fun x => ⟨fun hx => ⟨((hoff x hx.2.1).1).2 hx.1, hx.2.1⟩, fun hx =>
    ⟨((hoff x hx.2).1).1 hx.1, hx.2, fun i j s t e e' => ?_⟩⟩, ?_⟩
  · obtain ⟨r, hr, hv⟩ := (hoff x hx.2).2 j i t s e' e
    exact ⟨r⁻¹, inv_pos.2 hr, by rw [hv, inv_smul_smul₀ hr.ne']⟩
  · fin_cases h
    · exact H
    · obtain ⟨p, q, hD, hD'⟩ := H
      refine ⟨p, q ∘ Fin.rev, hD', ?_⟩
      rwa [Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id]
    · exact H

/-- The birth of a circle adds one to the number of circles. -/
theorem n_eq_of_birth (H : D.IsMorseMove 0 K D') : D'.n = D.n + 1 := by
  classical
  have hoff := fun x hx => (H.off (x := x) hx).1
  obtain ⟨⟨f, hf, hK⟩, hc, hc', -, hD, hfr, hcon⟩ := H
  have hK : IsClosed K := hK ▸ (isCompact_range hf.continuous).isClosed
  have hpc : ∀ j, Continuous fun t => (D'.toFun j t).1 :=
    fun j => continuous_fst.comp (toFun_continuous D' j)
  -- a circle of `D'` is inside the disc or off it
  have side : ∀ j s t, (D'.toFun j s).1 ∈ K → (D'.toFun j t).1 ∈ K := by
    intro j s t hs
    have hsub : range (fun t => (D'.toFun j t).1) ⊆ interior K ∪ Kᶜ := by
      rintro _ ⟨u, rfl⟩
      by_cases hu : (D'.toFun j u).1 ∈ K
      · refine Or.inl (by_contra fun hu' => ?_)
        have : (D'.toFun j u).1 ∈ D'.image ∩ frontier K :=
          ⟨mem_iUnion.2 ⟨j, u, rfl⟩, hK.frontier_eq ▸ ⟨hu, hu'⟩⟩
        rw [hfr] at this
        exact this
      · exact Or.inr hu
    have := (isPreconnected_range (hpc j)).subset_left_of_subset_union isOpen_interior
      hK.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsub
      ⟨_, ⟨s, rfl⟩, (hsub ⟨s, rfl⟩).resolve_right fun h => h hs⟩
    exact interior_subset (this ⟨t, rfl⟩)
  obtain ⟨e, -⟩ := exists_equiv_pieces (F := fun i => range (D.toFun i))
    (G := fun j : {j // (D'.toFun j 0).1 ∉ K} => range (D'.toFun j))
    (isClosed_and_isConnected_range D) (fun j => isClosed_and_isConnected_range D' j)
    (fun i j hij => disjoint_range D hij)
    (fun i j hij => disjoint_range D' fun h => hij (Subtype.ext h)) (by
      ext x
      have hx : x ∈ D.link → x.1 ∉ K := fun hx hxK => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        exact (hD ▸ ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hxK⟩ : (D.toFun i t).1 ∈ (∅ : Set (ℝ × ℝ)))
      constructor
      · intro h
        have h1 := hx h
        obtain ⟨j, t, rfl⟩ := mem_iUnion.1 ((hoff x fun h => h1 (interior_subset h)).1 h)
        exact mem_iUnion.2 ⟨⟨j, fun h => h1 (side j 0 t h)⟩, t, rfl⟩
      · intro h
        obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
        have h1 : (D'.toFun j t).1 ∉ K := fun h => j.2 (side j t 0 h)
        exact (hoff _ fun h => h1 (interior_subset h)).2 (mem_iUnion.2 ⟨j, t, rfl⟩))
  have h1 : Nat.card {j // ¬ (D'.toFun j 0).1 ∉ K} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · let G : {j // ¬ (D'.toFun j 0).1 ∉ K} → Set (ℝ × ℝ) := fun j => range fun t => (D'.toFun j t).1
      have hG : ∀ j, IsClosed (G j) := fun j =>
        ((show Function.Periodic (fun t => (D'.toFun j t).1) 1 from fun t =>
          congrArg Prod.fst (D'.periodic j t)).compact_of_continuous one_ne_zero (hpc j)).isClosed
      have dG : Pairwise fun i j => Disjoint (G i) (G j) := fun i j hij => by
        refine disjoint_left.2 ?_
        rintro _ ⟨s, rfl⟩ ⟨t, e⟩
        have hs : (D'.toFun i s).1 ∈ K := side i 0 s (not_not.1 i.2)
        refine hij (Subtype.ext (D'.eq i j s t (by_contra fun hne => ?_)).1)
        exact (hc' ▸ ⟨⟨i, j, s, t, rfl, e, hne⟩, hs⟩ : (D'.toFun i s).1 ∈ (∅ : Set (ℝ × ℝ)))
      have hS : D'.image ∩ K = ⋃ j, G j := by
        ext x
        constructor
        · rintro ⟨hx, hxK⟩
          obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
          exact mem_iUnion.2 ⟨⟨j, not_not.2 (side j t 0 hxK)⟩, t, rfl⟩
        · intro hx
          obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
          exact ⟨mem_iUnion.2 ⟨j, t, rfl⟩, side j 0 t (not_not.1 j.2)⟩
      obtain ⟨l, hl⟩ := exists_subset_piece (hS ▸ isClosed_iUnion_of_finite hG) hcon hG dG hS.subset
      have key : ∀ i, i = l := fun i => by
        by_contra hne
        exact disjoint_left.1 (dG hne) ⟨0, rfl⟩ (hl (hS ▸ mem_iUnion.2 ⟨i, 0, rfl⟩))
      exact ⟨fun i j => (key i).trans (key j).symm⟩
    · obtain ⟨_, hx, hxK⟩ := hcon.nonempty
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨j, not_not.2 (side j t 0 hxK)⟩
  have h2 := Fintype.card_congr (Equiv.sumCompl fun j => (D'.toFun j 0).1 ∉ K)
  have h3 := Nat.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1,
    ← h3, Nat.card_fin] at h2
  exact h2.symm

/-- The death of a circle takes one from the number of circles. -/
theorem n_eq_of_death (H : D.IsMorseMove 2 K D') : D.n = D'.n + 1 :=
  H.symm.n_eq_of_birth

/-- A saddle changes the number of circles by one. -/
theorem n_eq_of_saddle (H : D.IsMorseMove 1 K D') : D'.n = D.n + 1 ∨ D.n = D'.n + 1 := by
  have hA : {x ∈ D.link | x.1 ∉ interior K} = {x ∈ D'.link | x.1 ∉ interior K} :=
    Set.ext fun x => and_congr_left fun hx => (H.off hx).1
  obtain ⟨⟨f, hf, hK⟩, hc, hc', -, p, q, hD, hD'⟩ := H
  have hK : IsClosed K := hK ▸ (isCompact_range hf.continuous).isClosed
  obtain ⟨ι, _, σ, hσ, hn⟩ := exists_isCut hD hK hc
  obtain ⟨κ, _, τ, hτ, hn'⟩ := exists_isCut hD' hK hc'
  rw [hA] at hσ
  obtain ⟨h1, h2⟩ := hσ.eq hτ
  have : ∀ σ τ : Equiv.Perm (Fin 2), σ ≠ τ → (σ = 1 ∧ τ ≠ 1) ∨ (σ ≠ 1 ∧ τ = 1) := by decide
  rcases this σ τ h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [h3, h4, if_true, if_false] at hn hn' <;>
    omega

end Khovanov.PlaneDiagram.IsMorseMove
