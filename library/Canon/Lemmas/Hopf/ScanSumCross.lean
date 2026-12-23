/-
The state sum of a scan state under a vertical strand and under a crossing.
-/
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Hopf.ScanSum

/-!
# The state sum of a scan state under a strand and under a crossing

The scan of a sliced diagram (`Diagram.Sliced.scan`) reads the diagram piece by piece, and the
state sum `Hopf.scanSum` of the part read so far is a function of the states of the places of
its lower boundary. This file proves that the action `Hopf.pieceOp` of a vertical strand or of a
crossing on that function is the state sum after the piece has been read
(`Diagram.Sliced.pieceStep`): a strand prolongs the arc that ends at its place, and a crossing
prolongs the two arcs that end at its two places, exchanges these places, and adds one summation
index, that of the legs of the R-matrix or of its inverse.

## Main results

* `Hopf.pieceOp_scanSum_id`: a vertical strand.
* `Hopf.pieceOp_scanSum_cross`: a crossing.
-/

namespace Hopf

open Diagram Diagram.Sliced TensorProduct

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ} {J : Type*}

/-- The list of one value of a sequence. -/
theorem seg_one {α : Type*} (l : ℕ → α) (b : ℕ) : seg l b 1 = [l b] := by
  simp [seg]

/-- The list of two consecutive values of a sequence. -/
theorem seg_two {α : Type*} (l : ℕ → α) (b : ℕ) : seg l b 2 = [l b, l (b + 1)] := by
  simp [seg, List.ofFn_succ]

/-- Replacing one value of a sequence by one value. -/
theorem splice_one {α : Type*} (b : ℕ) (u : Fin 1 → α) (l : ℕ → α) :
    splice b 1 u l = Function.update l b (u 0) := by
  funext x
  by_cases h1 : x < b
  · rw [splice_of_lt _ _ _ _ h1, Function.update_of_ne (by omega)]
  · by_cases h2 : x = b
    · subst h2
      rw [splice_of_mid _ _ _ _ le_rfl (by omega), Function.update_self]
      congr 1
      ext
      simp
    · rw [splice_of_ge _ _ _ _ (by omega), Function.update_of_ne h2]
      congr 1
      omega

/-- Replacing two consecutive values of a sequence by two values. -/
theorem splice_two {α : Type*} (b : ℕ) (u : Fin 2 → α) (l : ℕ → α) :
    splice b 2 u l = Function.update (Function.update l b (u 0)) (b + 1) (u 1) := by
  funext x
  by_cases h1 : x < b
  · rw [splice_of_lt _ _ _ _ h1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · by_cases h2 : x = b
    · subst h2
      rw [splice_of_mid _ _ _ _ le_rfl (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      congr 1
      ext
      simp
    · by_cases h3 : x = b + 1
      · subst h3
        rw [splice_of_mid _ _ _ _ (by omega) (by omega), Function.update_self]
        congr 1
        ext
        simp
      · rw [splice_of_ge _ _ _ _ (by omega), Function.update_of_ne h3, Function.update_of_ne h2]
        congr 1
        omega

/-- An index added for a new crossing does not change the legs of the earlier crossings. -/
theorem legAt_snoc_of_lt (x : J → A) {cnt : ℕ} (f : Fin cnt → J) (j : J) {c : ℕ} (h : c < cnt) :
    legAt x (Fin.snoc f j : Fin (cnt + 1) → J) c = legAt x f c := by
  unfold legAt
  rw [dif_pos h, dif_pos (by omega)]
  congr 1
  exact Fin.snoc_castSucc (α := fun _ => J) j f ⟨c, h⟩

/-- The leg of the new crossing, for the index added for it. -/
theorem legAt_snoc_self (x : J → A) {cnt : ℕ} (f : Fin cnt → J) (j : J) :
    legAt x (Fin.snoc f j : Fin (cnt + 1) → J) cnt = x j := by
  unfold legAt
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.snoc_last (α := fun _ => J) j f

/-- An index added for a new crossing does not change the elements of the events of the
earlier crossings, nor those of the events that are not crossings. -/
theorem litOf_snoc_of_lt (κ : A) (aP bP aN bN : J → A) {cnt : ℕ} (f : Fin cnt → J) (j : J)
    {ev : Event} (h : ev.2.1.isCross = true → ev.2.2.2 < cnt) :
    litOf k κ aP bP aN bN (Fin.snoc f j : Fin (cnt + 1) → J) ev = litOf k κ aP bP aN bN f ev := by
  rcases ev with ⟨⟨r, d, x⟩, e, m, c⟩
  cases e <;> cases d <;> cases m <;>
    first
    | rfl
    | (have hc : c < cnt := h rfl
       simp [litOf, evLit, legAt_snoc_of_lt _ f j hc])

/-- An event of a vertical strand carries the unit. -/
theorem litOf_id (κ : A) (aP bP aN bN : J → A) {cnt : ℕ} (f : Fin cnt → J) (g : ℕ × Bool × ℕ)
    (m c : ℕ) : litOf k κ aP bP aN bN f (g, Elementary.id, m, c) = 1 := rfl

variable [Fintype J]

/-- Reading a vertical strand at the place `b`: the action of the strand on the state sum of a
scan state is the state sum of the scan state after the strand has been read. -/
theorem pieceOp_scanSum_id (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (i a b : ℕ) (st : ScanState) (N : ℕ) (hst : ScanOK st N) (hb : b < N)
    (l : ℕ → Bool × Fin n) :
    pieceOp ρ R κ Elementary.id b (scanSum ρ κ aP bP aN bN st) l =
      scanSum ρ κ aP bP aN bN (pieceStep i a b Elementary.id st) l := by
  have hp : b ∈ arcEnds st.1 := (hst.2.1 b).2 hb
  have h1 : pieceOp ρ R κ Elementary.id b (scanSum ρ κ aP bP aN bN st) l =
      ∑ y : Bool × Fin n, strandWeight ρ (l b) y 1 *
        scanSum ρ κ aP bP aN bN st (Function.update l b y) := by
    change ∑ u : Fin 1 → Bool × Fin n, pieceWeight ρ R κ Elementary.id (seg l b 1) (List.ofFn u) *
      scanSum ρ κ aP bP aN bN st (splice b 1 u l) = _
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Bool × Fin n)) _ _ fun u => ?_
    rw [splice_one, seg_one]
    rfl
  have h2 : scanSum ρ κ aP bP aN bN (pieceStep i a b Elementary.id st) l =
      ∑ f : Fin st.2.2 → J, (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod *
        arcsWeight ρ (litOf k κ aP bP aN bN f)
          (st.1.map (threadAt b ((i, true, a), Elementary.id, 0, st.2.2)
            ((i, false, b), Elementary.id, 0, st.2.2))) l := rfl
  rw [h1, h2]
  unfold scanSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have key := sum_strandWeight_mul_arcsWeight ρ (litOf k κ aP bP aN bN f) st.1 hst.1 b hp
    ((i, true, a), Elementary.id, 0, st.2.2) ((i, false, b), Elementary.id, 0, st.2.2)
    (by rw [litOf_id, litOf_id, HopfAlgebra.antipode_one]) l (l b)
  rw [litOf_id, Function.update_eq_self] at key
  rw [← key, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The weight of a list of arcs only depends on the elements of the events on the arcs. -/
theorem arcsWeight_congr_lit (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) {lit lit' : Event → A}
    {arcs : List Arc}
    (h : ∀ c ∈ arcs, (∀ ev ∈ c.2.2.1, lit ev = lit' ev) ∧ (∀ ev ∈ c.2.2.2, lit ev = lit' ev))
    (l : ℕ → Bool × Fin n) : arcsWeight ρ lit arcs l = arcsWeight ρ lit' arcs l := by
  unfold arcsWeight
  congr 1
  exact List.map_congr_left fun c hc => arcWeight_congr_lit ρ (h c hc).1 (h c hc).2 l

/-- The weight of a closed component only depends on the elements of its events. -/
theorem loopWeight_congr_lit (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) {lit lit' : Event → A}
    {L : List Event × List Event} (h1 : ∀ ev ∈ L.1, lit ev = lit' ev)
    (h2 : ∀ ev ∈ L.2, lit ev = lit' ev) : loopWeight ρ lit L = loopWeight ρ lit' L := by
  unfold loopWeight
  rw [wordOf_congr h1, wordOf_congr h2]

/-- Threading arcs through the two strands of a crossing at the places `b` and `b + 1` is
threading them through one strand after the other, followed by the exchange of the two
places. -/
theorem thread_cross_eq (b : ℕ) (evT₀ evT₁ evB₀ evB₁ : Event) (c : Arc) :
    Arc.thread (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
        (fun x => if x = b then [evT₀] else if x = b + 1 then [evT₁] else [])
        (fun x => if x = b then [evB₀] else if x = b + 1 then [evB₁] else []) c =
      Arc.move (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
        (threadAt b evT₀ evB₀ (threadAt (b + 1) evT₁ evB₁ c)) := by
  have h : ∀ (x : ℕ) (u v : List Event),
      (if x = b then u else if x = b + 1 then v else []) =
        (if x = b then u else []) ++ (if x = b + 1 then v else []) := by
    intro x u v
    by_cases hx : x = b
    · simp [hx]
    · simp [hx]
  have h' : ∀ (x : ℕ) (u v : List Event),
      (if x = b then u else if x = b + 1 then v else []) =
        (if x = b + 1 then v else []) ++ (if x = b then u else []) := by
    intro x u v
    by_cases hx : x = b
    · simp [hx]
    · simp [hx]
  rcases c with ⟨p, q, F, B⟩
  simp only [Arc.thread, Arc.move, threadAt, Prod.mk.injEq]
  rw [h p [evB₀] [evB₁], h' q [evT₀] [evT₁], h q [evB₀] [evB₁], h' p [evT₀] [evT₁]]
  simp only [List.append_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Reading a piece with two lower and two upper ends at the places `b`, `b + 1`, whose strand
from the lower left to the upper right carries `c₁ j` and whose other strand carries `c₂ j`,
summed over `j`: its action on the state sum of a scan state is the state sum over one more
index, with the two arcs at `b` and `b + 1` prolonged and their ends exchanged. -/
theorem sum_cross_scanSum (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (e : Elementary) (c₁ c₂ : J → A)
    (hW : ∀ x₀ x₁ y₀ y₁ : Bool × Fin n, pieceWeight ρ R κ e [x₀, x₁] [y₀, y₁] =
      ∑ j, strandWeight ρ x₀ y₁ (c₁ j) * strandWeight ρ x₁ y₀ (c₂ j))
    (i a b : ℕ) (st : ScanState) (N : ℕ) (hst : ScanOK st N) (hb : b + 1 < N)
    (h1 : ∀ (f : Fin st.2.2 → J) (j : J),
      litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J)
        ((i, false, b), e, 0, st.2.2) = c₁ j)
    (h1' : ∀ (f : Fin st.2.2 → J) (j : J),
      litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J)
        ((i, true, a + 1), e, 1, st.2.2) = HopfAlgebra.antipode k (c₁ j))
    (h2 : ∀ (f : Fin st.2.2 → J) (j : J),
      litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J)
        ((i, false, b + 1), e, 1, st.2.2) = c₂ j)
    (h2' : ∀ (f : Fin st.2.2 → J) (j : J),
      litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J)
        ((i, true, a), e, 0, st.2.2) = HopfAlgebra.antipode k (c₂ j))
    (l : ℕ → Bool × Fin n) :
    ∑ u : Fin 2 → Bool × Fin n, pieceWeight ρ R κ e (seg l b 2) (List.ofFn u) *
        scanSum ρ κ aP bP aN bN st (splice b 2 u l) =
      ∑ f' : Fin (st.2.2 + 1) → J,
        (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f'))).prod *
          arcsWeight ρ (litOf k κ aP bP aN bN f')
            (st.1.map (Arc.thread (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
              (fun x => if x = b then [((i, true, a), e, 0, st.2.2)]
                else if x = b + 1 then [((i, true, a + 1), e, 1, st.2.2)] else [])
              (fun x => if x = b then [((i, false, b + 1), e, 1, st.2.2)]
                else if x = b + 1 then [((i, false, b), e, 0, st.2.2)] else []))) l := by
  have hpb : b ∈ arcEnds st.1 := (hst.2.1 b).2 (by omega)
  have hpb1 : b + 1 ∈ arcEnds st.1 := (hst.2.1 (b + 1)).2 hb
  -- the contribution of one index `j` and one choice `f`
  have key : ∀ (j : J) (f : Fin st.2.2 → J),
      ∑ y₀ : Bool × Fin n, ∑ y₁ : Bool × Fin n,
        strandWeight ρ (l b) y₁ (c₁ j) * strandWeight ρ (l (b + 1)) y₀ (c₂ j) *
          ((st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod *
            arcsWeight ρ (litOf k κ aP bP aN bN f) st.1
              (Function.update (Function.update l b y₀) (b + 1) y₁)) =
        (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN
            (Fin.snoc f j : Fin (st.2.2 + 1) → J)))).prod *
          arcsWeight ρ (litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J))
            (st.1.map (Arc.thread (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
              (fun x => if x = b then [((i, true, a), e, 0, st.2.2)]
                else if x = b + 1 then [((i, true, a + 1), e, 1, st.2.2)] else [])
              (fun x => if x = b then [((i, false, b + 1), e, 1, st.2.2)]
                else if x = b + 1 then [((i, false, b), e, 0, st.2.2)] else []))) l := by
    intro j f
    have hold : ∀ ev : Event, (ev.2.1.isCross = true → ev.2.2.2 < st.2.2) →
        litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J) ev =
          litOf k κ aP bP aN bN f ev :=
      fun ev h => litOf_snoc_of_lt κ aP bP aN bN f j h
    have hloops : (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod =
        (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN
          (Fin.snoc f j : Fin (st.2.2 + 1) → J)))).prod := by
      congr 1
      exact List.map_congr_left fun L hL => (loopWeight_congr_lit ρ
        (fun ev hev => hold ev ((hst.2.2.2 L hL).1 ev hev))
        (fun ev hev => hold ev ((hst.2.2.2 L hL).2 ev hev))).symm
    have harcs : ∀ l', arcsWeight ρ (litOf k κ aP bP aN bN f) st.1 l' =
        arcsWeight ρ (litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J)) st.1 l' :=
      fun l' => (arcsWeight_congr_lit ρ (fun c hc =>
        ⟨fun ev hev => hold ev ((hst.2.2.1 c hc).1 ev hev),
          fun ev hev => hold ev ((hst.2.2.1 c hc).2 ev hev)⟩) l').symm
    simp only [hloops, harcs]
    have e1 := h1 f j
    have e1' := h1' f j
    have e2 := h2 f j
    have e2' := h2' f j
    generalize litOf k κ aP bP aN bN (Fin.snoc f j : Fin (st.2.2 + 1) → J) = lit'
      at e1 e1' e2 e2' ⊢
    have k1 : ∀ y₀ : Bool × Fin n, ∑ y₁ : Bool × Fin n, strandWeight ρ (l b) y₁ (c₁ j) *
        arcsWeight ρ lit' st.1 (Function.update (Function.update l b y₀) (b + 1) y₁) =
        arcsWeight ρ lit'
          (st.1.map (threadAt (b + 1) ((i, true, a + 1), e, 1, st.2.2)
            ((i, false, b), e, 0, st.2.2)))
          (Function.update (Function.update l (b + 1) (l b)) b y₀) := by
      intro y₀
      have h := sum_strandWeight_mul_arcsWeight ρ lit' st.1 hst.1 (b + 1) hpb1
        ((i, true, a + 1), e, 1, st.2.2) ((i, false, b), e, 0, st.2.2) (by rw [e1', e1])
        (Function.update l b y₀) (l b)
      rw [e1] at h
      rw [h, Function.update_comm (by omega)]
    have k2 : ∑ y₀ : Bool × Fin n, strandWeight ρ (l (b + 1)) y₀ (c₂ j) *
        arcsWeight ρ lit'
          (st.1.map (threadAt (b + 1) ((i, true, a + 1), e, 1, st.2.2)
            ((i, false, b), e, 0, st.2.2)))
          (Function.update (Function.update l (b + 1) (l b)) b y₀) =
        arcsWeight ρ lit'
          ((st.1.map (threadAt (b + 1) ((i, true, a + 1), e, 1, st.2.2)
            ((i, false, b), e, 0, st.2.2))).map
              (threadAt b ((i, true, a), e, 0, st.2.2) ((i, false, b + 1), e, 1, st.2.2)))
          (Function.update (Function.update l (b + 1) (l b)) b (l (b + 1))) := by
      have h := sum_strandWeight_mul_arcsWeight ρ lit'
        (st.1.map (threadAt (b + 1) ((i, true, a + 1), e, 1, st.2.2)
          ((i, false, b), e, 0, st.2.2)))
        (by rw [arcEnds_map_threadAt]; exact hst.1) b (by rw [arcEnds_map_threadAt]; exact hpb)
        ((i, true, a), e, 0, st.2.2) ((i, false, b + 1), e, 1, st.2.2) (by rw [e2', e2])
        (Function.update l (b + 1) (l b)) (l (b + 1))
      rw [e2] at h
      exact h
    have hσ : Function.update (Function.update l (b + 1) (l b)) b (l (b + 1)) =
        l ∘ fun x => if x = b then b + 1 else if x = b + 1 then b else x := by
      funext x
      by_cases hx : x = b
      · subst hx
        simp
      · by_cases hx1 : x = b + 1
        · subst hx1
          simp
        · simp [hx, hx1]
    have hthread : st.1.map
        (Arc.thread (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
          (fun x => if x = b then [((i, true, a), e, 0, st.2.2)]
            else if x = b + 1 then [((i, true, a + 1), e, 1, st.2.2)] else [])
          (fun x => if x = b then [((i, false, b + 1), e, 1, st.2.2)]
            else if x = b + 1 then [((i, false, b), e, 0, st.2.2)] else [])) =
        (((st.1.map (threadAt (b + 1) ((i, true, a + 1), e, 1, st.2.2)
          ((i, false, b), e, 0, st.2.2))).map
            (threadAt b ((i, true, a), e, 0, st.2.2) ((i, false, b + 1), e, 1, st.2.2))).map
              (Arc.move fun x => if x = b then b + 1 else if x = b + 1 then b else x)) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun c _ => thread_cross_eq b _ _ _ _ c
    rw [hthread, arcsWeight_map_move, ← hσ, ← k2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₀ _ => ?_
    rw [← k1 y₀, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y₁ _ => by ring
  have hL : ∑ u : Fin 2 → Bool × Fin n, pieceWeight ρ R κ e (seg l b 2) (List.ofFn u) *
        scanSum ρ κ aP bP aN bN st (splice b 2 u l) =
      ∑ y : (Bool × Fin n) × (Bool × Fin n),
        (∑ j, strandWeight ρ (l b) y.2 (c₁ j) * strandWeight ρ (l (b + 1)) y.1 (c₂ j)) *
          scanSum ρ κ aP bP aN bN st (Function.update (Function.update l b y.1) (b + 1) y.2) := by
    refine Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun u => ?_
    rw [splice_two, seg_two, ← hW]
    simp [List.ofFn_succ]
  have hR : ∀ T : (Fin (st.2.2 + 1) → J) → k,
      ∑ f', T f' = ∑ j, ∑ f : Fin st.2.2 → J, T (Fin.snoc f j) := by
    intro T
    rw [← Fintype.sum_prod_type (f := fun q : J × (Fin st.2.2 → J) => T (Fin.snoc q.2 q.1))]
    exact (Fintype.sum_equiv (Fin.snocEquiv fun _ => J) _ _ fun q => rfl).symm
  rw [hL, hR]
  unfold scanSum
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]
  exact key j f

/-- Reading a crossing at the places `b`, `b + 1`, where the R-matrix is `∑ j, aP j ⊗ bP j` and
its inverse is `∑ j, aN j ⊗ bN j`: the action of the crossing on the state sum of a scan state
is the state sum of the scan state after the crossing has been read. -/
theorem pieceOp_scanSum_cross (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (hR : R = ∑ j, aP j ⊗ₜ[k] bP j)
    (hRinv : Ring.inverse R = ∑ j, aN j ⊗ₜ[k] bN j) (i a b : ℕ) (e : Elementary)
    (he : e.isCross = true) (st : ScanState) (N : ℕ) (hst : ScanOK st N) (hb : b + 1 < N)
    (l : ℕ → Bool × Fin n) :
    pieceOp ρ R κ e b (scanSum ρ κ aP bP aN bN st) l =
      scanSum ρ κ aP bP aN bN (pieceStep i a b e st) l := by
  cases e with
  | id => simp [Elementary.isCross] at he
  | max => simp [Elementary.isCross] at he
  | min => simp [Elementary.isCross] at he
  | crossPos =>
    exact sum_cross_scanSum ρ R κ aP bP aN bN Elementary.crossPos aP bP
      (fun x₀ x₁ y₀ y₁ => by simp [pieceWeight, legPair, hR, map_sum]) i a b st N hst hb
      (fun f j => by simp [litOf, evLit, legAt_snoc_self])
      (fun f j => by simp [litOf, evLit, legAt_snoc_self])
      (fun f j => by simp [litOf, evLit, legAt_snoc_self])
      (fun f j => by simp [litOf, evLit, legAt_snoc_self]) l
  | crossNeg =>
    exact sum_cross_scanSum ρ R κ aP bP aN bN Elementary.crossNeg bN aN
      (fun x₀ x₁ y₀ y₁ => by simp [pieceWeight, legPair, hRinv, map_sum, mul_comm]) i a b st N
      hst hb
      (fun f j => by simp [litOf, evLit, legAt_snoc_self])
      (fun f j => by simp [litOf, evLit, legAt_snoc_self])
      (fun f j => by simp [litOf, evLit, legAt_snoc_self])
      (fun f j => by simp [litOf, evLit, legAt_snoc_self]) l

end Hopf
