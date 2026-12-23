/-
The hook and the corner at the origin of a full knot complex with three levels.
-/
import Canon.Lemmas.KnotFloer.HatCone.OuterHook

/-!
# The hook and the corner of a complex with three levels

Let the points `(0, a)` of a full knot complex be acyclic for `|a| > 1`.  The hook `max i j = 0` is
the origin with the two points below it, the corner `min i j = 0` the origin with the two points
above it, up to acyclic parts.  So together they have at least twice the homology of the levels `1`
and `-1`; and the hook has at most that of the next hook and twice that of the level `1`.

## Main results

* `FloerAnalysis.regionRank_eq_of_points`: acyclic points below or above a part can be dropped.
* `FloerAnalysis.two_mul_regionRank_le_hook_add_corner`: the lower bound.
* `FloerAnalysis.regionRank_hook_zero_le`: the upper bound.
-/

open HeegaardFloer KnotFloer Finsupp Module

noncomputable section

namespace FloerAnalysis

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A : G → ℤ}
  (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

include hD hfil in
/-- A convex region all of whose points are acyclic is acyclic. -/
theorem regionRank_eq_zero_of_points {S : Set (ℤ × ℤ)} (hS : S.OrdConnected)
    (hfin : (regionBasis A S : Set (G × ℤ)).Finite) (h0 : ∀ p ∈ S, regionRank D A {p} = 0) :
    regionRank D A S = 0 := by
  induction hn : (regionBasis A S : Set (G × ℤ)).ncard using Nat.strong_induction_on
    generalizing S with
  | _ n ih =>
  rcases (regionBasis A S : Set (G × ℤ)).eq_empty_or_nonempty with he | hne
  · exact regionRank_eq_zero_of_isEmpty fun x a h => he.subset (show (x, a) ∈ _ from h)
  obtain ⟨p₀, hp₀, hmin⟩ := Set.exists_min_image _
    (fun p : G × ℤ => toLex (p.2, p.2 + A p.1)) hfin hne
  set s₀ : ℤ × ℤ := (p₀.2, p₀.2 + A p₀.1) with hs₀
  have hlex : ∀ {p q : ℤ × ℤ}, p ≤ q → toLex p ≤ toLex q := fun h => Prod.Lex.toLex_mono h
  have hL : (regionBasis A {p ∈ S | toLex p ≤ toLex s₀} : Set (G × ℤ)) = regionBasis A {s₀} := by
    ext q
    refine ⟨fun h => toLex.injective (le_antisymm h.2 (hmin q h.1)), fun h => ?_⟩
    have h' : (q.2, q.2 + A q.1) = s₀ := h
    exact ⟨h' ▸ hp₀, (congrArg toLex h').le⟩
  have hQ : (regionBasis A {p ∈ S | toLex s₀ < toLex p} : Set (G × ℤ)) ⊂ regionBasis A S :=
    ⟨fun q h => h.1, fun h => (h hp₀).2.ne rfl⟩
  have := (hfin.subset hQ.subset).to_subtype
  have : Finite (regionBasis A {p ∈ S | toLex p ≤ toLex s₀} : Set (G × ℤ)) :=
    (hfin.subset fun q h => h.1).to_subtype
  have hrank : regionRank D A {p ∈ S | toLex p ≤ toLex s₀} = 0 := by
    rw [regionRank, hL]
    exact h0 s₀ hp₀
  rw [regionRank_union_eq_add hD hfil (U := S) (S := {p ∈ S | toLex p ≤ toLex s₀})
    (Q := {p ∈ S | toLex s₀ < toLex p}) ?_ ?_ ?_ ?_ (Or.inl hrank), hrank, zero_add]
  · refine ih _ ?_ ⟨fun p hp q hq t ht => ⟨hS.out hp.1 hq.1 ht, hp.2.trans_le (hlex ht.1)⟩⟩
      (hfin.subset hQ.subset) (fun p hp => h0 p hp.1) rfl
    rw [← hn]
    exact Set.ncard_lt_ncard hQ hfin
  · ext p
    exact ⟨fun h => (le_or_gt (toLex p) (toLex s₀)).imp (⟨h, ·⟩) (⟨h, ·⟩),
      fun h => h.elim And.left And.left⟩
  · exact Set.disjoint_left.2 fun p h h' => h.2.not_gt h'.2
  · exact fun s hs q hq h => ((hlex (show q ≤ s from h)).trans hs.2).not_gt hq.2
  · intro q hq s hs t h1 h2 h3 h4
    have ht : t ∈ S := hS.out hs.1 hq.1 ⟨⟨h1, h2⟩, h3, h4⟩
    exact (le_or_gt (toLex t) (toLex s₀)).imp (⟨ht, ·⟩) (⟨ht, ·⟩)

include hD hfil in
/-- Acyclic points can be dropped from a convex region if all of them are below the rest or all
are above it. -/
theorem regionRank_eq_of_points {S T : Set (ℤ × ℤ)} (hS : S.OrdConnected) (hT : T ⊆ S)
    [Finite (regionBasis A S : Set (G × ℤ))] (h0 : ∀ p ∈ S \ T, regionRank D A {p} = 0)
    (hor : (∀ p ∈ S \ T, ∀ t ∈ T, ¬t ≤ p) ∨ ∀ p ∈ S \ T, ∀ t ∈ T, ¬p ≤ t) :
    regionRank D A S = regionRank D A T := by
  have hfin := Set.toFinite (regionBasis A S : Set (G × ℤ))
  have : Finite (regionBasis A T : Set (G × ℤ)) := (hfin.subset fun q h => hT h).to_subtype
  have hdiff : (regionBasis A (S \ T) : Set (G × ℤ)).Finite := hfin.subset fun q h => h.1
  have := hdiff.to_subtype
  have hconv : (S \ T).OrdConnected := ⟨fun p hp q hq t ht => ⟨hS.out hp.1 hq.1 ht, fun h =>
    hor.elim (fun h' => h' q hq t h ht.2) fun h' => h' p hp t h ht.1⟩⟩
  have hz := regionRank_eq_zero_of_points hD hfil hconv hdiff h0
  rcases hor with hor | hor
  · rw [regionRank_union_eq_add hD hfil (U := S) (S := S \ T) (Q := T)
      (Set.sdiff_union_of_subset hT).symm Set.disjoint_sdiff_left hor
      (fun q hq s hs t h1 h2 h3 h4 => by
        rw [Set.sdiff_union_of_subset hT]
        exact hS.out hs.1 (hT hq) ⟨⟨h1, h2⟩, h3, h4⟩) (Or.inl hz), hz, zero_add]
  · rw [regionRank_union_eq_add hD hfil (U := S) (S := T) (Q := S \ T)
      (Set.union_sdiff_cancel hT).symm Set.disjoint_sdiff_right (fun s hs q hq => hor q hq s hs)
      (fun q hq s hs t h1 h2 h3 h4 => by
        rw [Set.union_sdiff_cancel hT]
        exact hS.out (hT hs) hq.1 ⟨⟨h1, h2⟩, h3, h4⟩) (Or.inr hz), hz, add_zero]

include hD hfil in
/-- The homology of two parts that are not joined in either direction. -/
theorem regionRank_union_of_incomparable {S Q : Set (ℤ × ℤ)}
    [Finite (regionBasis A S : Set (G × ℤ))] [Finite (regionBasis A Q : Set (G × ℤ))]
    (h1 : ∀ s ∈ S, ∀ q ∈ Q, ¬q ≤ s) (h2 : ∀ s ∈ S, ∀ q ∈ Q, ¬s ≤ q) :
    regionRank D A (S ∪ Q) = regionRank D A S + regionRank D A Q := by
  obtain ⟨h, e⟩ := regionRank_union hD hfil rfl
    (Set.disjoint_left.2 fun p hp hp' => h1 p hp p hp' le_rfl) h1
    fun q hq s hs t a b c d => (h2 s hs q hq ⟨a.trans c, b.trans d⟩).elim
  have h0 : projection D (regionBasis A Q) (regionBasis A S) = 0 := by
    ext q s
    rw [LinearMap.comp_apply, lsingle_apply, projection_apply_single]
    by_contra hne
    exact h2 _ s.2 _ q.2 (hfil _ _ hne)
  have hz : homologyMap (projection D (regionBasis A Q) (regionBasis A S)) h = 0 :=
    homologyMap_eq_zero_of_homotopic h 0 (by simp [h0])
  rw [hz, LinearMap.range_zero, finrank_bot, mul_zero, add_zero] at e
  exact e

variable [Finite G]

include hU in
/-- The homology of a point is that of its level. -/
theorem regionRank_singleton (p : ℤ × ℤ) :
    regionRank D A {p} = regionRank D A {q : ℤ × ℤ | q.1 = 0 ∧ q.2 = p.2 - p.1} := by
  rw [← regionRank_point_translate hU p.1]
  congr 1
  ext q
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff]
  omega

variable (hpt : ∀ a, 1 < |a| → regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0)

include hD hfil hU hpt

/-- The part `T` of the region `S` has all its homology if the rest of `S` is on levels beyond one
and on one side of `T`. -/
theorem regionRank_eq_of_levels {P Q : ℤ → ℤ → Prop}
    (hP : ∀ a b c d i j, P a b → P c d → a ≤ i → b ≤ j → i ≤ c → j ≤ d → P i j)
    (hQP : ∀ i j, Q i j → P i j) (hfin : ∀ a b l, P a (a + l) → P b (b + l) → a = b)
    (h : ∀ i j, P i j → ¬Q i j → 1 < j - i ∨ 1 < i - j)
    (hor : (∀ a b i j, P i j → ¬Q i j → Q a b → a ≤ i → b ≤ j → False) ∨
      ∀ a b i j, P i j → ¬Q i j → Q a b → i ≤ a → j ≤ b → False) :
    regionRank D A {p : ℤ × ℤ | P p.1 p.2} = regionRank D A {p : ℤ × ℤ | Q p.1 p.2} :=
  have := finite_region (A := A) (G := G) (S := {p : ℤ × ℤ | P p.1 p.2})
    fun x a b => hfin a b (A x)
  regionRank_eq_of_points hD hfil
    ⟨fun _ hp _ hq _ ht => hP _ _ _ _ _ _ hp hq ht.1.1 ht.1.2 ht.2.1 ht.2.2⟩ (fun _ => hQP _ _)
    (fun p hp => (regionRank_singleton hU p).trans (hpt _ (lt_abs.2 ((h _ _ hp.1 hp.2).imp_right
      fun h => h.trans_eq (neg_sub _ _).symm))))
    (hor.imp (fun h _ hp _ ht hle => h _ _ _ _ hp.1 hp.2 ht hle.1 hle.2)
      fun h _ hp _ ht hle => h _ _ _ _ hp.1 hp.2 ht hle.1 hle.2)

/-- **The hook and the corner at the origin** have together at least twice the homology of the two
outer levels. -/
theorem two_mul_regionRank_le_hook_add_corner :
    2 * (regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1} +
        regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = -1}) ≤
      regionRank D A {p : ℤ × ℤ | max p.1 p.2 = 0} +
        regionRank D A {p : ℤ × ℤ | min p.1 p.2 = 0} := by
  let W : ℤ → ℤ → ℤ → ℤ → Prop := fun m n i j =>
    -1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1 ∧ m ≤ i + j ∧ i + j ≤ n
  have := fun m => finite_region (A := A) (G := G) (S := {p : ℤ × ℤ | W m m p.1 p.2})
    fun x a b ha hb => by
      simp only [W, Set.mem_ofPred_eq] at ha hb
      omega
  have key := regionRank_add_le hD hfil (S := {p : ℤ × ℤ | W (-1) (-1) p.1 p.2})
    (Q := {p : ℤ × ℤ | W 0 0 p.1 p.2}) (R := {p : ℤ × ℤ | W 1 1 p.1 p.2})
    (U := {p : ℤ × ℤ | W (-1) 0 p.1 p.2}) (V := {p : ℤ × ℤ | W 0 1 p.1 p.2})
  simp only [W, Set.ext_iff, Set.disjoint_left, Set.mem_union, Set.mem_ofPred_eq] at key
  have key := key (fun p => by omega) (fun p => by omega) (fun p hp q hq => by omega)
    (fun p hp q hq => by omega) (fun p hp hq => by omega) (fun p hp q hq t => by omega)
    (fun p hp q hq t => by omega) (fun p hp q hq t => by omega)
  have hpair : ∀ i : ℤ, regionRank D A {p : ℤ × ℤ | (p.1 = i ∧ p.2 = i + 1) ∨
      (p.1 = i + 1 ∧ p.2 = i + 1 + -1)} =
        regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1} +
          regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = -1} := fun i => by
    have := finite_point (A := A) (G := G) i (i + 1)
    have := finite_point (A := A) (G := G) (i + 1) (i + 1 + -1)
    rw [← regionRank_point_translate hU i 1, ← regionRank_point_translate hU (i + 1) (-1)]
    refine regionRank_union_of_incomparable hD hfil (S := {p : ℤ × ℤ | p.1 = i ∧ p.2 = i + 1})
      (Q := {p : ℤ × ℤ | p.1 = i + 1 ∧ p.2 = i + 1 + -1}) ?_ ?_
    all_goals
      intro s hs q hq h
      simp only [Set.mem_ofPred_eq, Prod.le_def] at hs hq h
      omega
  have e₁ := regionRank_eq_of_levels hD hfil hU hpt (P := fun i j => max i j = 0)
    (Q := fun i j => max i j = 0 ∧ -1 ≤ i + j) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega))
  have e₂ := regionRank_eq_of_levels hD hfil hU hpt (P := W (-1) 0)
    (Q := fun i j => max i j = 0 ∧ -1 ≤ i + j) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega))
  have e₃ := regionRank_eq_of_levels hD hfil hU hpt (P := fun i j => min i j = 0)
    (Q := fun i j => min i j = 0 ∧ i + j ≤ 1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega))
  have e₄ := regionRank_eq_of_levels hD hfil hU hpt (P := W 0 1)
    (Q := fun i j => min i j = 0 ∧ i + j ≤ 1) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega))
  have e₅ : ({p | W (-1) (-1) p.1 p.2} : Set (ℤ × ℤ)) =
      {p | (p.1 = -1 ∧ p.2 = -1 + 1) ∨ (p.1 = -1 + 1 ∧ p.2 = -1 + 1 + -1)} :=
    Set.ext fun p => by simp only [W, Set.mem_ofPred_eq]; omega
  have e₆ : ({p | W 1 1 p.1 p.2} : Set (ℤ × ℤ)) =
      {p | (p.1 = 0 ∧ p.2 = 0 + 1) ∨ (p.1 = 0 + 1 ∧ p.2 = 0 + 1 + -1)} :=
    Set.ext fun p => by simp only [W, Set.mem_ofPred_eq]; omega
  have h₁ := hpair (-1)
  have h₂ := hpair 0
  rw [← e₅] at h₁
  rw [← e₆] at h₂
  simp only [W] at *
  omega

/-- **The hook at the origin** has at most the homology of the next hook and twice that of the
highest level. -/
theorem regionRank_hook_zero_le :
    regionRank D A {p : ℤ × ℤ | max p.1 p.2 = 0} ≤
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - 1) = 0} +
        2 * regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1} := by
  have := finite_row (A := A) (G := G) 0
  have := finite_column (A := A) (G := G) 0 1
  have := finite_point (A := A) (G := G) 0 1
  have e₁ := regionRank_eq_of_levels hD hfil hU hpt (P := fun i j => i < 0 ∧ j = 0)
    (Q := fun i j => i = -1 ∧ j = -1 + 1) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega))
  have e₂ := regionRank_eq_of_levels hD hfil hU hpt (P := fun i j => max i (j - 1) = 0)
    (Q := fun i j => i = 0 ∧ j < 2) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨_, h₁⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | max p.1 p.2 = 0})
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = 0}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < 1})
    (Set.ext fun p => by simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p => by simp only [Set.mem_ofPred_eq]; omega)
    (fun p hp q hq => by simp only [Set.mem_ofPred_eq] at hp hq; omega)
    (fun p hp q hq t => by simp only [Set.mem_union, Set.mem_ofPred_eq] at hp hq ⊢; omega)
  obtain ⟨h, h₂⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < 2})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < 1}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1})
    (Set.ext fun p => by simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p => by simp only [Set.mem_ofPred_eq]; omega)
    (fun p hp q hq => by simp only [Set.mem_ofPred_eq] at hp hq; omega)
    (fun p hp q hq t => by simp only [Set.mem_union, Set.mem_ofPred_eq] at hp hq ⊢; omega)
  have := finite_differentialHomology (projection D
    (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1}) (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1}))
  have h₃ := LinearMap.finrank_range_le (homologyMap (projection D
    (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1}) (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < 1}))
      h)
  have e₃ := regionRank_point_translate (A := A) hU (-1) 1
  simp only [regionRank] at *
  omega

end FloerAnalysis

end
