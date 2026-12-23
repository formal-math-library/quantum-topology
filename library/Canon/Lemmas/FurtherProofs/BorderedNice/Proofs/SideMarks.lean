/-
Fingers that bring every side of the beta lines to a marked face.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Distance
import Canon.Bridge.Proofs.Sutured.Nice.Walk

/-!
# Sides that meet marked faces

If every side of every beta line of a map meets a marked face, then this stays so after a finger.
If every face is reached from a marked one across alpha edges, then fingers lead there: an edge of a
side without marked faces is pushed across the next alpha edge on the way to a marked face.

## Main definitions

* `FurtherProofs.BorderedNice.IsSided`: every side meets a marked face.

## Main results

* `FurtherProofs.BorderedNice.IsSided.poke`: it stays so.
* `FurtherProofs.BorderedNice.exists_isSided`: fingers lead there.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] SquareMap.push LineMap.poke

/-- Every side of every beta line meets a marked face. -/
def IsSided (M : SquareMap) : Prop :=
  ∀ x, ∃ y ∈ M.side x, M.marked y

variable {M : SquareMap} {t a : M.Dart} (h : M.CanPush t fun _ : Fin 1 => a)

/-- A side goes on at the other end of the beta edge. -/
theorem sB_mem_side (x : M.Dart) : M.sB x ∈ M.side x := .single (.inl rfl)

/-- A side goes on across the alpha axis. -/
theorem fA_mem_side (x : M.Dart) : M.fA x ∈ M.side x := .single (.inr rfl)

/-- The new crossings of the pushed line are on its sides. -/
theorem betaEnd_mem_side (i : Fin 1) (e f k : Bool) :
    (.inl (betaEnd t (e, k)) : (poked h).Dart) ∈ (poked h).side (.inr (i, e, f, k)) := by
  obtain rfl := Fin.fin_one_eq_zero i
  have h0 : (.inl (betaEnd t (e, k)) : (poked h).Dart) ∈
      (poked h).side (.inr (0, e, false, k)) := push_sB_zero h e k ▸ sB_mem_side _
  cases f
  · exact h0
  · exact Relation.ReflTransGen.trans (fA_mem_side (M := poked h) (.inr (0, e, true, k))) h0

/-- The pushed line goes through the new crossings. -/
theorem mem_side_betaEnd (e f k : Bool) :
    (.inr (0, e, f, k) : (poked h).Dart) ∈ (poked h).side (.inl (betaEnd t (e, k))) := by
  have h0 : (.inr (0, e, false, k) : (poked h).Dart) ∈ (poked h).side (.inl (betaEnd t (e, k))) :=
    push_sB_betaEnd h e k ▸ sB_mem_side _
  cases f
  · exact h0
  · exact Relation.ReflTransGen.trans h0 (fA_mem_side (M := poked h) (.inr (0, e, false, k)))

/-- The old sides are in the new ones. -/
theorem inl_mem_side {x y : M.Dart} (hxy : y ∈ M.side x) :
    (.inl y : (poked h).Dart) ∈ (poked h).side (.inl x) := by
  induction hxy with
  | refl => exact .refl
  | @tail y z _ s ih =>
    refine Relation.ReflTransGen.trans ih ?_
    rcases s with rfl | rfl
    · by_cases hy : ∃ q, betaEnd t q = y
      · obtain ⟨⟨e, k⟩, rfl⟩ := hy
        rw [sB_betaEnd]
        exact ((mem_side_betaEnd h e true k).tail (.inl (sB_tipDart h e k).symm)).trans
          (betaEnd_mem_side h 0 (!e) true k)
      · exact push_sB_inl h hy ▸ sB_mem_side _
    · exact fA_mem_side (M := poked h) (.inl y)

/-- **After a finger every side still meets a marked face.** -/
theorem IsSided.poke (hM : IsSided M) : IsSided (poked h) := by
  have key : ∀ x : M.Dart, ∃ y ∈ (poked h).side (.inl x), (poked h).marked y := fun x => by
    obtain ⟨y, hy, hm⟩ := hM x
    exact ⟨.inl y, inl_mem_side h hy, hm⟩
  rintro (x | ⟨i, e, f, k⟩)
  · exact key x
  · obtain ⟨y, hy, hm⟩ := key (betaEnd t (e, k))
    exact ⟨y, (betaEnd_mem_side h i e f k).trans hy, hm⟩

/-- Nearer to the marked faces than the pushed edge, the finger changes no distance across alpha
edges. -/
theorem reach_swapMap_poked (hs : M.SameFace t a) {d : ℕ} {x : (swapMap M).Dart}
    (hx : (swapMap M).Reach d x) (hd : d < (swapMap M).dist t) :
    (swapMap (poked h)).Reach d (.inl x) := by
  induction hx with
  | marked hm => exact .marked hm
  | @face d x y hx s ih =>
    refine (ih hd).of_sameFace (sameFace_swapMap.2 (sameFace_inl_of_not_sameFace h hs (fun hf => ?_)
      (sameFace_swapMap.1 (.single s))))
    have h1 := (sameFace_swapMap.2 hf).dist_eq
    have h2 := Reach.dist_le (M := swapMap M) hx
    omega
  | cross _ ih => exact (ih (by omega)).cross

/-- **An edge is pushed towards the marked faces.**  If the face of `t` is unmarked, then beyond one
of its alpha edges is a face that is nearer to a marked one across alpha edges, and a finger brings
the side of `t` there. -/
theorem exists_canPush (hcov : (swapMap M).IsCovered) (ht : ¬ M.marked t) :
    ∃ (a : M.Dart) (h : M.CanPush t fun _ : Fin 1 => a), M.SameFace t a ∧
      (swapMap M).dist (M.fA a) < (swapMap M).dist t ∧ ∃ z, .inr z ∈ (poked h).side (.inl t) ∧
        (swapMap (poked h)).dist (.inr z) < (swapMap M).dist t := by
  obtain ⟨a₀, hs₀, hd₀⟩ := hcov.exists_dist_fB (x := t) ht
  obtain ⟨a, hs, hp, hd⟩ : ∃ a, M.SameFace t a ∧ M.parity a = !M.parity t ∧
      (swapMap M).dist (M.fA a) + 1 = (swapMap M).dist t := by
    have hs := sameFace_swapMap.1 hs₀
    by_cases hp : M.parity a₀ = !M.parity t
    · exact ⟨a₀, hs, hp, hd₀⟩
    · refine ⟨M.sA a₀, sameFace_sA_right.2 hs, ?_, ?_⟩
      · rw [M.parity_sA]
        exact congrArg (!·) (Bool.not_eq_not.1 hp)
      · rw [← hd₀, ← M.sA_fA]
        exact congrArg (· + 1) (SameFace.dist_eq (M := swapMap M)
          (sameFace_swapMap.2 (sameFace_sA (M.fA a₀))))
  have h : M.CanPush t fun _ : Fin 1 => a :=
    { parity_eq := fun _ => hp
      separated := fun i j hij => absurd (Fin.ext (by omega)) hij
      not_marked := ht
      not_marked_near := fun _ hm => ht (hs.marked_iff.2 hm)
      not_marked_far := fun i => i.elim0 }
  refine ⟨a, h, hs, by omega, (0, false, true, false),
    (inl_mem_side h (sB_mem_side t)).trans (mem_side_betaEnd h false true false), ?_⟩
  have h1 := reach_swapMap_poked h hs (hcov.reach_dist (M.fA a)) (by omega)
  have h2 := (h1.of_sameFace (sameFace_swapMap.2
    (sameFace_sA (M := poked h) (tipDart h false false)).symm)).dist_le
  exact h2.trans_lt (by omega)

/-- The darts of a map in a later one: each side stays in one side, every side is one of these, and
marked faces stay marked. -/
structure KeepsSides (M M' : SquareMap) (g : M.Dart → M'.Dart) : Prop where
  /-- A side stays in one side. -/
  side : ∀ {x y}, y ∈ M.side x → g y ∈ M'.side (g x)
  /-- Every side is one of these. -/
  cover : ∀ z, ∃ x, g x ∈ M'.side z
  /-- Marked faces stay marked. -/
  marked : ∀ {x}, M.marked x → M'.marked (g x)

/-- One map in a third one through a second. -/
theorem KeepsSides.comp {M M' M'' : SquareMap} {g : M.Dart → M'.Dart} {g' : M'.Dart → M''.Dart}
    (hg' : KeepsSides M' M'' g') (hg : KeepsSides M M' g) : KeepsSides M M'' (g' ∘ g) where
  side hy := hg'.side (hg.side hy)
  cover z := by
    obtain ⟨y, hy⟩ := hg'.cover z
    obtain ⟨x, hx⟩ := hg.cover y
    exact ⟨x, Relation.ReflTransGen.trans hy (hg'.side hx)⟩
  marked hx := hg'.marked (hg.marked hx)

/-- The map before a finger in the map after it. -/
theorem keepsSides_poked : KeepsSides M (poked h) Sum.inl where
  side := inl_mem_side h
  cover := by
    rintro (x | ⟨i, e, f, k⟩)
    exacts [⟨x, .refl⟩, ⟨_, betaEnd_mem_side h i e f k⟩]
  marked hx := hx

/-- **Fingers bring every side to a marked face**, in a class of maps closed under fingers of free
beta edges, if every face is reached from a marked one across alpha edges and each side meets a
marked face or has a free edge. -/
theorem exists_isSided {P : LineMap → Prop}
    (hpoke : ∀ {L : LineMap}, P L → ∀ {t a : L.toMap.Dart}
      (h : L.toMap.CanPush t fun _ : Fin 1 => a), L.toMap.SameFace t a → ¬ L.fixedB t →
        P (L.poke h))
    (hcov : ∀ {L}, P L → (swapMap L.toMap).IsCovered)
    (hfix : ∀ {L}, P L → ∀ x, L.fixedB x → ∃ y ∈ L.toMap.side x, L.toMap.marked y ∨ ¬ L.fixedB y)
    {L : LineMap} (hL : P L) : ∃ L', P L' ∧ IsSided L'.toMap := by
  -- one side, from a free edge
  have free : ∀ d, ∀ {L : LineMap}, P L → ∀ x : L.toMap.Dart, ¬ L.fixedB x →
      (swapMap L.toMap).dist x < d →
      ∃ (L' : LineMap) (g : L.toMap.Dart → L'.toMap.Dart), P L' ∧ KeepsSides L.toMap L'.toMap g ∧
        ∃ y ∈ L'.toMap.side (g x), L'.toMap.marked y := by
    intro d
    induction d with
    | zero => exact fun _ _ _ hd => absurd hd (Nat.not_lt_zero _)
    | succ d ih =>
      intro L hL x hfree hd
      by_cases hm : L.toMap.marked x
      · exact ⟨L, id, hL, ⟨id, fun z => ⟨z, .refl⟩, id⟩, x, .refl, hm⟩
      obtain ⟨a, h, hs, -, z, hz, hzd⟩ := exists_canPush (hcov hL) hm
      obtain ⟨L', g, hL', hg, y, hy, hym⟩ :=
        ih (hpoke hL h hs hfree) (.inr z) id (hzd.trans_le (Nat.le_of_lt_succ hd))
      exact ⟨L', _, hL', hg.comp (keepsSides_poked h), y,
        Relation.ReflTransGen.trans (hg.side hz) hy, hym⟩
  have one : ∀ {L : LineMap}, P L → ∀ x : L.toMap.Dart,
      ∃ (L' : LineMap) (g : L.toMap.Dart → L'.toMap.Dart), P L' ∧ KeepsSides L.toMap L'.toMap g ∧
        ∃ y ∈ L'.toMap.side (g x), L'.toMap.marked y := by
    intro L hL x
    obtain ⟨y, hy, hm | hy'⟩ : ∃ y ∈ L.toMap.side x, L.toMap.marked y ∨ ¬ L.fixedB y := by
      by_cases hx : L.fixedB x
      exacts [hfix hL x hx, ⟨x, .refl, .inr hx⟩]
    · exact ⟨L, id, hL, ⟨id, fun z => ⟨z, .refl⟩, id⟩, y, hy, hm⟩
    · obtain ⟨L', g, hL', hg, z, hz, hm⟩ := free _ hL y hy' (Nat.lt_succ_self _)
      exact ⟨L', g, hL', hg, z, Relation.ReflTransGen.trans (hg.side hy) hz, hm⟩
  -- all sides one after the other
  have all : ∀ s : Set L.toMap.Dart, s.Finite →
      ∃ (L' : LineMap) (g : L.toMap.Dart → L'.toMap.Dart), P L' ∧ KeepsSides L.toMap L'.toMap g ∧
        ∀ x ∈ s, ∃ y ∈ L'.toMap.side (g x), L'.toMap.marked y := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨L, id, hL, ⟨id, fun z => ⟨z, .refl⟩, id⟩, fun x hx => absurd hx (by simp)⟩
    | @insert x s _ _ ih =>
      obtain ⟨L', g, hL', hg, hgood⟩ := ih
      obtain ⟨L'', g', hL'', hg', hx⟩ := one hL' (g x)
      refine ⟨L'', _, hL'', hg'.comp hg, ?_⟩
      rintro y (rfl | hy)
      · exact hx
      · obtain ⟨z, hz, hzm⟩ := hgood y hy
        exact ⟨g' z, hg'.side hz, hg'.marked hzm⟩
  obtain ⟨L', g, hL', hg, hgood⟩ := all Set.univ Set.finite_univ
  refine ⟨L', hL', fun z => ?_⟩
  obtain ⟨x, hx⟩ := hg.cover z
  obtain ⟨y, hy, hm⟩ := hgood x trivial
  exact ⟨y, Relation.ReflTransGen.trans hx hy, hm⟩

end FurtherProofs.BorderedNice
