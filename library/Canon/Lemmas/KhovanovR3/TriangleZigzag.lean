/-
The reduced matrix of the matchings of a triangle in a cube of circles.
-/
import Canon.Lemmas.KhovanovR3.TriangleCube

/-!
# The zig-zag of a triangle in a cube of circles

Cancelling the matched pairs of generators of a cube with a triangle
(`Canon.Lemmas.KhovanovR3.TriangleCube`) replaces the incidence number between two remaining
generators `w`, `w'` by the incidence number minus the sum, over the matched pairs `u → v`, of the
products of the incidence numbers of `w → v`, `u → v` and `u → w'` (`KhovanovR3.redMatrix`,
`KhovanovR3.zig`).  This file shows that the sum has at most one nonzero term, describes the
pairs of states of `w`, `w'` at which it can be nonzero, and evaluates it there.

## Main results

* `KhovanovR3.zig_ne_zero`: the states at which the sum does not vanish;
* `KhovanovR3.zig_eq_of_kept_false`, `KhovanovR3.zig_eq_of_kept_true`: its value, for the two
  values of the resolution `b₃`.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

variable {Λ : Type*} [CommRing Λ]

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}

section Zig

variable {K R : Type*} [Fintype K]

/-- The correction to the incidence number from `w` to `w'` caused by cancelling the matched
pairs `e (inl k) → e (inr (inl k))`: the sum over the pairs of the products of the incidence
numbers along the zig-zag from `w` to the target of the pair, back to its source, and on to
`w'`. -/
def zig (inc : Gen Circ → Gen Circ → Λ) (e : K ⊕ K ⊕ R ≃ Gen Circ) (w w' : Gen Circ) : Λ :=
  ∑ k, inc w (e (Sum.inr (Sum.inl k))) * inc (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) *
    inc (e (Sum.inl k)) w'

/-- The matrix left after cancelling the matched pairs, for matched pairs with incidence
numbers `1` or `-1`. -/
def redMatrix (inc : Gen Circ → Gen Circ → Λ) (e : K ⊕ K ⊕ R ≃ Gen Circ) (w w' : Gen Circ) : Λ :=
  inc w w' - zig inc e w w'

end Zig

/-- The states of the generators that the matchings of a triangle leave over. -/
def RestState (k₁ k₂ k₃ : ι) (b₃ : Bool) (s : ι → Bool) : Prop :=
  s k₃ ≠ b₃ ∨ (s k₁ = false ∧ s k₂ = true)

/-- The value of the target state of an edge at a crossing. -/
theorem edge_apply {s t : ι → Bool} {c : ι} (h : t = update s c true) (k : ι) :
    t k = if k = c then true else s k := by
  rw [h, update_apply]

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}
  {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {inc : Gen Circ → Gen Circ → Λ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}

/-- The sum over the matched pairs, split into the two matchings. -/
theorem zig_eq [Fintype (Gen Circ)] (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (w w' : Gen Circ) :
    zig inc e w w' =
      (∑ T : Src Circ k₁ k₂ k₃ b₃, inc w (e (Sum.inr (Sum.inl (Sum.inl T)))) *
        inc T.1 (e (Sum.inr (Sum.inl (Sum.inl T)))) * inc T.1 w') +
      ∑ T : Tgt Circ k₁ k₂ k₃ b₃, inc w T.1 * inc (e (Sum.inl (Sum.inr T))) T.1 *
        inc (e (Sum.inl (Sum.inr T))) w' := by
  unfold zig
  rw [Fintype.sum_sum_type]
  simp only [hM.src, hM.tgt]

/-- A zig-zag through a pair of the first matching between two remaining generators: the states
of the two generators. -/
theorem src_term (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (T : Src Circ k₁ k₂ k₃ b₃) {w w' : Gen Circ} (hw : RestState k₁ k₂ k₃ b₃ w.1)
    (hw' : RestState k₁ k₂ k₃ b₃ w'.1) (h : inc w (e (Sum.inr (Sum.inl (Sum.inl T)))) ≠ 0)
    (h' : inc T.1 w' ≠ 0) :
    b₃ = true ∧ w.1 = update (update T.1.1 k₁ true) k₃ false ∧ w'.1 = update T.1.1 k₂ true := by
  obtain ⟨c, hc, hy⟩ := hI.support _ _ h
  obtain ⟨c', hc', hy'⟩ := hI.support _ _ h'
  obtain ⟨hV1, hV2, hV3⟩ := hM.srcLift_state hT T
  have hVs := (hM.srcLift T).1
  have e2 := edge_apply hy k₂
  have e3 := edge_apply hy k₃
  rw [hV2] at e2
  rw [hV3] at e3
  have hck₂ : k₂ ≠ c := by
    rintro rfl
    rw [if_pos rfl] at e2
    exact Bool.noConfusion e2
  rw [if_neg hck₂] at e2
  have hck₃ : k₃ = c := by
    by_contra hne
    rw [if_neg hne] at e3
    rcases hw with h3 | ⟨-, h2⟩
    · exact h3 e3.symm
    · rw [h2] at e2
      exact Bool.noConfusion e2
  subst hck₃
  rw [if_pos rfl] at e3
  have hw1 : w.1 = update (update T.1.1 k₁ true) k₃ false := by
    rw [← hVs, hy]
    exact (update_update_of_eq hc true).symm
  refine ⟨e3, hw1, ?_⟩
  -- the edge out of `T`
  have f2 := edge_apply hy' k₂
  have f3 := edge_apply hy' k₃
  rw [T.2.2.1] at f2
  rw [T.2.2.2, e3] at f3
  have hw3 : w'.1 k₃ = true := by
    rw [f3]
    split_ifs <;> rfl
  have hck₂' : k₂ = c' := by
    by_contra hne
    rw [if_neg hne] at f2
    rcases hw' with h3 | ⟨-, h2⟩
    · exact h3 (hw3.trans e3.symm)
    · rw [h2] at f2
      exact Bool.noConfusion f2
  subst hck₂'
  exact hy'

/-- A zig-zag through a pair of the second matching between two remaining generators: the states
of the two generators. -/
theorem tgt_term (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (T : Tgt Circ k₁ k₂ k₃ b₃) {w w' : Gen Circ} (hw : RestState k₁ k₂ k₃ b₃ w.1)
    (hw' : RestState k₁ k₂ k₃ b₃ w'.1) (h : inc w T.1 ≠ 0)
    (h' : inc (e (Sum.inl (Sum.inr T))) w' ≠ 0) :
    b₃ = false ∧ w.1 = update T.1.1 k₁ false ∧
      w'.1 = update (update T.1.1 k₂ false) k₃ true := by
  obtain ⟨c, hc, hy⟩ := hI.support _ _ h
  obtain ⟨c', hc', hy'⟩ := hI.support _ _ h'
  obtain ⟨hU1, hU2, hU3⟩ := hM.tgtLift_state hT T
  have hUs := (hM.tgtLift T).1
  -- the edge out of the source of the pair
  have f1 := edge_apply hy' k₁
  have f2 := edge_apply hy' k₂
  have f3 := edge_apply hy' k₃
  rw [hU1] at f1
  rw [hU2] at f2
  rw [hU3] at f3
  have hw1 : w'.1 k₁ = true := by
    rw [f1]
    split_ifs <;> rfl
  have hck₃' : k₃ = c' := by
    by_contra hne
    rw [if_neg hne] at f3
    rcases hw' with h3 | ⟨h1, -⟩
    · exact h3 f3
    · rw [h1] at hw1
      exact Bool.noConfusion hw1
  subst hck₃'
  have hb : b₃ = false := hU3.symm.trans hc'
  have hw'1 : w'.1 = update (update T.1.1 k₂ false) k₃ true := by
    rw [← hUs]
    exact hy'
  refine ⟨hb, ?_, hw'1⟩
  -- the edge into `T`
  have g1 := edge_apply hy k₁
  have g2 := edge_apply hy k₂
  have g3 := edge_apply hy k₃
  rw [T.2.1] at g1
  rw [T.2.2.1] at g2
  rw [T.2.2.2, hb] at g3
  have hck₃ : k₃ ≠ c := by
    rintro rfl
    rw [if_pos rfl] at g3
    exact Bool.noConfusion g3
  rw [if_neg hck₃] at g3
  have hck₁ : k₁ = c := by
    by_contra hne
    rw [if_neg hne] at g1
    rcases hw with h3 | ⟨h1, -⟩
    · exact h3 (g3.symm.trans hb.symm)
    · rw [h1] at g1
      exact Bool.noConfusion g1
  subst hck₁
  rw [hy]
  exact (update_update_of_eq hc true).symm

/-- **Where the zig-zag term can be nonzero.**  Between two remaining generators the sum over
the matched pairs vanishes unless, for `b₃ = false`, the first lies over a state `(0, 1, 0)` and
the second over the state `(1, 0, 1)` with the same other resolutions, or, for `b₃ = true`, the
second lies over a state `(0, 1, 1)` and the first over the state `(1, 0, 0)` with the same other
resolutions. -/
theorem zig_ne_zero [Fintype (Gen Circ)] (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    {w w' : Gen Circ} (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (h : zig inc e w w' ≠ 0) :
    (b₃ = false ∧ w.1 k₁ = false ∧ w.1 k₂ = true ∧ w.1 k₃ = false ∧
        w'.1 = update (update (update w.1 k₁ true) k₂ false) k₃ true) ∨
      (b₃ = true ∧ w'.1 k₁ = false ∧ w'.1 k₂ = true ∧ w'.1 k₃ = true ∧
        w.1 = update (update (update w'.1 k₂ false) k₁ true) k₃ false) := by
  rw [zig_eq hM] at h
  by_cases hS : (∑ T : Src Circ k₁ k₂ k₃ b₃, inc w (e (Sum.inr (Sum.inl (Sum.inl T)))) *
      inc T.1 (e (Sum.inr (Sum.inl (Sum.inl T)))) * inc T.1 w') = 0
  · rw [hS, zero_add] at h
    obtain ⟨T, -, hTne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hb, hw1, hw'1⟩ := tgt_term hT hI hM T hw hw'
      (left_ne_zero_of_mul (left_ne_zero_of_mul hTne)) (right_ne_zero_of_mul hTne)
    refine Or.inl ⟨hb, ?_, ?_, ?_, ?_⟩
    · rw [hw1, update_self]
    · rw [hw1, update_of_ne hT.ne₁₂.symm, T.2.2.1]
    · rw [hw1, update_of_ne hT.ne₁₃.symm, T.2.2.2, hb]
    · rw [hw'1, hw1, update_update_of_eq T.2.1 false]
  · obtain ⟨T, -, hTne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨hb, hw1, hw'1⟩ := src_term hT hI hM T hw hw'
      (left_ne_zero_of_mul (left_ne_zero_of_mul hTne)) (right_ne_zero_of_mul hTne)
    refine Or.inr ⟨hb, ?_, ?_, ?_, ?_⟩
    · rw [hw'1, update_of_ne hT.ne₁₂, T.2.1]
    · rw [hw'1, update_self]
    · rw [hw'1, update_of_ne hT.ne₂₃.symm, T.2.2.2, hb]
    · rw [hw1, hw'1, update_update_of_eq T.2.2.1 true]

/-- **The zig-zag term for `b₃ = false`.**  Let `w` lie over a state `(0, 1, 0)` and `w'` over
the state `(1, 0, 1)` with the same other resolutions.  Then the sum over the matched pairs has
the single term of the pair whose target `T₀` lies over `(1, 1, 0)` and agrees with `w'` away from
the small circle: it is the incidence number from `w` to `T₀` times the signs of the edges at `k₂`
and at `k₃` out of the state `(1, 0, 0)`. -/
theorem zig_eq_of_kept_false [Fintype (Gen Circ)] (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e) (hb : b₃ = false) {w w' : Gen Circ}
    (h1 : w.1 k₁ = false) (h2 : w.1 k₂ = true) (h3 : w.1 k₃ = false)
    (hw' : w'.1 = update (update (update w.1 k₁ true) k₂ false) k₃ true) :
    ∃ T₀ : Gen Circ, T₀.1 = update w.1 k₁ true ∧
      (∀ x, x ∉ W → T₀.2 (circ T₀.1 x) = w'.2 (circ w'.1 x)) ∧
      zig inc e w w' = inc w T₀ * sgn (update (update w.1 k₁ true) k₂ false) k₂ *
        sgn (update (update w.1 k₁ true) k₂ false) k₃ := by
  classical
  -- the states
  have hV2 : update w.1 k₁ true k₂ = true := by rw [update_of_ne hT.ne₁₂.symm, h2]
  have hc1 : update (update w.1 k₁ true) k₂ false k₁ = true := by
    rw [update_of_ne hT.ne₁₂, update_self]
  have hc2 : update (update w.1 k₁ true) k₂ false k₂ = false :=
    update_self k₂ false (update w.1 k₁ true)
  have hc3 : update (update w.1 k₁ true) k₂ false k₃ = false := by
    rw [update_of_ne hT.ne₂₃.symm, update_of_ne hT.ne₁₃.symm, h3]
  have hc3' : update (update w.1 k₁ true) k₂ false k₃ = b₃ := hc3.trans hb.symm
  have hsm := hT.small _ hc1 hc2 hc3'
  -- the lift of `w'` and the generator below it
  have hA3 : Absorbs (circ (update (update w.1 k₁ true) k₂ false)) (circ w'.1) W :=
    (hT.absorbs₃_merge hc1 hc2 hc3 hb).congr_coarse hw'.symm
  obtain ⟨U₀, hU₀s, hU₀L⟩ := exists_smallLift hT.surj w' hA3 false
  have hA2 : Absorbs (circ U₀.1) (circ (update w.1 k₁ true)) W := by
    rw [hU₀s]
    exact (hT.absorbs₂ hc1 hc2 hc3').congr_coarse (update_update_of_eq hV2 false)
  obtain ⟨T₀, hT₀s, hT₀⟩ := exists_coarse hT.surj U₀ hA2
  have hT₀mem : T₀.1 k₁ = true ∧ T₀.1 k₂ = true ∧ T₀.1 k₃ = b₃ := by
    rw [hT₀s]
    exact ⟨update_self k₁ true w.1, hV2, by rw [update_of_ne hT.ne₁₃.symm, h3, hb]⟩
  have hlift : SmallLift circ W false T₀ U₀ := ⟨hU₀L.1, hT₀⟩
  have hUeq : e (Sum.inl (Sum.inr ⟨T₀, hT₀mem⟩)) = U₀ := by
    refine (hM.tgtLift ⟨T₀, hT₀mem⟩).2.unique_fine hT.surj hlift ?_
    rw [(hM.tgtLift ⟨T₀, hT₀mem⟩).1, hU₀s]
    show update T₀.1 k₂ false = _
    rw [hT₀s]
  refine ⟨T₀, hT₀s, fun x hx => (hT₀ x hx).symm.trans (hU₀L.2 x hx), ?_⟩
  rw [zig_eq hM]
  -- the first matching does not contribute
  have hS : (∑ T : Src Circ k₁ k₂ k₃ b₃, inc w (e (Sum.inr (Sum.inl (Sum.inl T)))) *
      inc T.1 (e (Sum.inr (Sum.inl (Sum.inl T)))) * inc T.1 w') = 0 := by
    refine Finset.sum_eq_zero fun T _ => ?_
    by_contra hne
    have hw : RestState k₁ k₂ k₃ b₃ w.1 := Or.inr ⟨h1, h2⟩
    have hw'R : RestState k₁ k₂ k₃ b₃ w'.1 := Or.inl (by
      rw [hw', update_self, hb]
      decide)
    have := (src_term hT hI hM T hw hw'R (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      (right_ne_zero_of_mul hne)).1
    rw [hb] at this
    exact Bool.noConfusion this
  rw [hS, zero_add]
  -- the second matching contributes the pair of `T₀`
  have hκ : U₀.1 k₃ = false := by rw [hU₀s, hc3]
  have hwU : w'.1 = update U₀.1 k₃ true := by rw [hU₀s, hw']
  have hincU : inc U₀ w' = sgn U₀.1 k₃ :=
    inc_merge_of_smallLift hI hU hκ hwU (hT.ms _ _ hκ) (by rw [hU₀s]; exact hsm) hT.pq₃ hU₀L
  rw [Finset.sum_eq_single (⟨T₀, hT₀mem⟩ : Tgt Circ k₁ k₂ k₃ b₃)]
  · have hmat := hM.inc_matched hT hI hU (Sum.inr ⟨T₀, hT₀mem⟩)
    rw [hM.tgt] at hmat
    rw [hmat, hUeq, hincU, hU₀s]
    show inc w T₀ * sgn (update T₀.1 k₂ false) k₂ * _ = _
    rw [hT₀s]
  · intro T _ hTne
    by_contra hne
    apply hTne
    have hinc : inc (e (Sum.inl (Sum.inr T))) w' ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨hx1, hx2, hx3⟩ := hM.tgtLift_state hT T
    -- the state of the source of the pair of `T`
    obtain ⟨c', hc', hy'⟩ := hI.support _ _ hinc
    have hck : c' = k₃ := by
      by_contra hne'
      have f3 := edge_apply hy' k₃
      rw [if_neg (Ne.symm hne'), hx3, hw', update_self, hb] at f3
      exact Bool.noConfusion f3
    subst hck
    have hst : (e (Sum.inl (Sum.inr T))).1 = U₀.1 := by
      rw [hU₀s]
      have h4 : update (e (Sum.inl (Sum.inr T))).1 c' true =
          update (update (update w.1 k₁ true) k₂ false) c' true := by rw [← hy', hw']
      exact eq_of_update_eq h4 (hc'.trans hc3.symm)
    have hL : SmallLift circ W false w' (e (Sum.inl (Sum.inr T))) := by
      by_contra hnL
      exact hinc (inc_merge_eq_zero hI hU hc' hy' (hT.ms _ _ hc') (hT.small _ hx1 hx2 hx3)
        hT.pq₃ hK.1 hnL)
    have hEq : e (Sum.inl (Sum.inr T)) = U₀ := hL.unique_fine hT.surj hU₀L hst
    have hTs : T.1.1 = T₀.1 := by
      rw [hT₀s]
      have h5 : update T.1.1 k₂ false = update (update w.1 k₁ true) k₂ false := by
        rw [← hG, hst, hU₀s]
      exact eq_of_update_eq h5 (T.2.2.1.trans hV2.symm)
    have hA : Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := by
      rw [hst, hTs, hT₀s]
      exact hA2
    exact Subtype.ext (hK.unique_coarse hT.surj hA (hEq ▸ hlift) hTs)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The zig-zag term for `b₃ = true`.**  Let `w'` lie over a state `(0, 1, 1)` and `w` over
the state `(1, 0, 0)` with the same other resolutions.  Then the sum over the matched pairs has
the single term of the pair whose source `T₀` lies over `(0, 0, 1)` and agrees with `w` away from
the small circle: it is the sign of the edge at `k₃` out of the state of `w` times the sign of
the edge at `k₁` out of the state `(0, 0, 1)` times the incidence number from `T₀` to `w'`. -/
theorem zig_eq_of_kept_true [Fintype (Gen Circ)] (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hU : IsUnital m Δ)
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e) (hb : b₃ = true) {w w' : Gen Circ}
    (h1 : w'.1 k₁ = false) (h2 : w'.1 k₂ = true) (h3 : w'.1 k₃ = true)
    (hw : w.1 = update (update (update w'.1 k₂ false) k₁ true) k₃ false) :
    ∃ T₀ : Gen Circ, T₀.1 = update w'.1 k₂ false ∧
      (∀ x, x ∉ W → T₀.2 (circ T₀.1 x) = w.2 (circ w.1 x)) ∧
      zig inc e w w' = sgn w.1 k₃ * sgn (update w'.1 k₂ false) k₁ * inc T₀ w' := by
  classical
  -- the states
  have hN1 : update w'.1 k₂ false k₁ = false := by rw [update_of_ne hT.ne₁₂, h1]
  have hN2 : update w'.1 k₂ false k₂ = false := update_self k₂ false w'.1
  have hN3 : update w'.1 k₂ false k₃ = b₃ := by rw [update_of_ne hT.ne₂₃.symm, h3, hb]
  have hc1 : update (update w'.1 k₂ false) k₁ true k₁ = true :=
    update_self k₁ true (update w'.1 k₂ false)
  have hc2 : update (update w'.1 k₂ false) k₁ true k₂ = false := by
    rw [update_of_ne hT.ne₁₂.symm, hN2]
  have hc3 : update (update w'.1 k₂ false) k₁ true k₃ = b₃ := by
    rw [update_of_ne hT.ne₁₃.symm, hN3]
  have hsm := hT.small _ hc1 hc2 hc3
  have hw1 : w.1 k₁ = true := by rw [hw, update_of_ne hT.ne₁₃, hc1]
  have hw2 : w.1 k₂ = false := by rw [hw, update_of_ne hT.ne₂₃, hc2]
  have hw3 : w.1 k₃ = false := by rw [hw, update_self]
  have hwcl : update w.1 k₃ true = update (update w'.1 k₂ false) k₁ true := by
    rw [hw]
    exact update_update_of_eq (hc3.trans hb) false
  -- the lift of `w` and the generator below it
  have hA3 : Absorbs (circ (update (update w'.1 k₂ false) k₁ true)) (circ w.1) W := by
    rw [← hwcl]
    exact hT.absorbs₃_split hw1 hw2 hw3 hb
  obtain ⟨V₀, hV₀s, hV₀L⟩ := exists_smallLift hT.surj w hA3 true
  have hA1 : Absorbs (circ V₀.1) (circ (update w'.1 k₂ false)) W := by
    rw [hV₀s]
    exact hT.absorbs₁ hN1 hN2 hN3
  obtain ⟨T₀, hT₀s, hT₀⟩ := exists_coarse hT.surj V₀ hA1
  have hT₀mem : T₀.1 k₁ = false ∧ T₀.1 k₂ = false ∧ T₀.1 k₃ = b₃ := by
    rw [hT₀s]
    exact ⟨hN1, hN2, hN3⟩
  have hlift : SmallLift circ W true T₀ V₀ := ⟨hV₀L.1, hT₀⟩
  have hVeq : e (Sum.inr (Sum.inl (Sum.inl ⟨T₀, hT₀mem⟩))) = V₀ := by
    refine (hM.srcLift ⟨T₀, hT₀mem⟩).2.unique_fine hT.surj hlift ?_
    rw [(hM.srcLift ⟨T₀, hT₀mem⟩).1, hV₀s]
    show update T₀.1 k₁ true = _
    rw [hT₀s]
  refine ⟨T₀, hT₀s, fun x hx => (hT₀ x hx).symm.trans (hV₀L.2 x hx), ?_⟩
  rw [zig_eq hM]
  -- the second matching does not contribute
  have hS : (∑ T : Tgt Circ k₁ k₂ k₃ b₃, inc w T.1 * inc (e (Sum.inl (Sum.inr T))) T.1 *
      inc (e (Sum.inl (Sum.inr T))) w') = 0 := by
    refine Finset.sum_eq_zero fun T _ => ?_
    by_contra hne
    have hwR : RestState k₁ k₂ k₃ b₃ w.1 := Or.inl (by
      rw [hw3, hb]
      decide)
    have hw'R : RestState k₁ k₂ k₃ b₃ w'.1 := Or.inr ⟨h1, h2⟩
    have := (tgt_term hT hI hM T hwR hw'R (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      (right_ne_zero_of_mul hne)).1
    rw [hb] at this
    exact Bool.noConfusion this
  rw [hS, add_zero]
  -- the first matching contributes the pair of `T₀`
  have hVw : V₀.1 = update w.1 k₃ true := by rw [hV₀s, hwcl]
  have hincV : inc w V₀ = sgn w.1 k₃ :=
    inc_split_of_smallLift hI hU hw3 hVw (hT.ms _ _ hw3) (by rw [hwcl]; exact hsm) hT.pq₃ hV₀L
  rw [Finset.sum_eq_single (⟨T₀, hT₀mem⟩ : Src Circ k₁ k₂ k₃ b₃)]
  · have hmat := hM.inc_matched hT hI hU (Sum.inl ⟨T₀, hT₀mem⟩)
    rw [hM.src] at hmat
    rw [hmat, hVeq, hincV]
    show sgn w.1 k₃ * sgn T₀.1 k₁ * _ = _
    rw [hT₀s]
  · intro T _ hTne
    by_contra hne
    apply hTne
    have hinc : inc w (e (Sum.inr (Sum.inl (Sum.inl T)))) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨hF, hL⟩ := hM.srcLift T
    obtain ⟨hy1, hy2, hy3⟩ := hM.srcLift_state hT T
    obtain ⟨c, hc, hy⟩ := hI.support _ _ hinc
    have hck : c = k₃ := by
      by_contra hne'
      have f3 := edge_apply hy k₃
      rw [if_neg (Ne.symm hne'), hy3, hw3, hb] at f3
      exact Bool.noConfusion f3
    subst hck
    have hst : (e (Sum.inr (Sum.inl (Sum.inl T)))).1 = V₀.1 := by rw [hy, hVw]
    have hLw : SmallLift circ W true w (e (Sum.inr (Sum.inl (Sum.inl T)))) := by
      by_contra hnL
      exact hinc (inc_split_eq_zero hI hU hc hy (hT.ms _ _ hc) (by rw [hwcl]; exact hsm)
        hT.pq₃ hL.1 hnL)
    have hEq : e (Sum.inr (Sum.inl (Sum.inl T))) = V₀ := hLw.unique_fine hT.surj hV₀L hst
    have hTs : T.1.1 = T₀.1 := by
      rw [hT₀s]
      have h5 : update T.1.1 k₁ true = update (update w'.1 k₂ false) k₁ true := by
        rw [← hF, hst, hV₀s]
      exact eq_of_update_eq h5 (T.2.1.trans hN1.symm)
    have hA : Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T)))).1) (circ T.1.1) W := by
      rw [hst, hTs, hT₀s]
      exact hA1
    exact Subtype.ext (hL.unique_coarse hT.surj hA (hEq ▸ hlift) hTs)
  · intro h
    exact absurd (Finset.mem_univ _) h

end KhovanovR3
