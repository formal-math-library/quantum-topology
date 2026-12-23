/-
Words of halves which lead outwards from the ends of a part of a net.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetParts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordExchange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordSigns

/-!
# Words outwards from a part

A half has two ends in each neck, and in the necks there are words of halves with two ends each.
The half consists of several parts, and one of them is singled out.  Then the words are read
outwards from the ends of this part: if a neck runs from this part to itself, its word is cut into
two, and if it runs to this part from another one, its word is read backwards.

## Main result

* `FurtherProofs.PropertyP.HasNetSign.outward`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points between the letters of a word. -/
private theorem IsWalk.exists_points {Q C : Type*} {start stop : C → Q} {w : List C} {p q : Q}
    (h : IsWalk start stop p w q) : ∃ P : ℕ → Q, P 0 = p ∧ P w.length = q ∧
      ∀ k (hk : k < w.length), start w[k] = P k ∧ stop w[k] = P (k + 1) := by
  induction w generalizing p with
  | nil => exact ⟨fun _ => p, rfl, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | cons c w ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨P, h1, h2, h3⟩ := ih h
    refine ⟨fun k => k.casesOn (start c) P, rfl, h2, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨rfl, h1.symm⟩
    | succ k => exact h3 k (Nat.lt_of_succ_lt_succ hk)

variable {ϑ N Λ C Q E' H' ι : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

namespace LabelledHalf

section

variable {h : C → LabelledHalf ϑ N ℤˣ J} {s : ℤˣ} {P : ℤ → Λ} {w : List C}

/-- The halves of a word which is read backwards. -/
theorem ofWord_reverse : ofWord h s P w.reverse =
    ofWord h (-s) (fun n => P (2 * w.length - 1 - n)) w := by
  induction w generalizing P with
  | nil => rfl
  | cons c w ih =>
    rw [List.reverse_cons, ofWord_append, ih, ofWord_cons, ofWord_cons, ofWord_nil, add_comm,
      Multiset.cons_add, zero_add, List.length_reverse, List.length_cons, Nat.cast_succ]
    congr 2
    · ext1 t
      by_cases ht : t = s
      · have h1 : t ≠ -s := by
          rw [ht]
          exact Int.units_ne_iff_eq_neg.2 (neg_neg s).symm
        rw [if_pos ht, if_neg h1]
        congr 1
        ring
      · rw [if_neg ht, if_pos (Int.units_ne_iff_eq_neg.1 ht)]
        congr 1
        ring
    · ext1 n
      congr 1
      ring

/-- The tubes before all letters and the last tube are the first tube and those after all
letters. -/
theorem ofWord_add_singleton {start stop : C → Q} {t : Q → LabelledHalf ϑ N ℤˣ J} {p q : Q}
    (hw : IsWalk start stop p w q) :
    ofWord (fun c => t (start c)) s P w +
        {(t q).map fun r => P (2 * w.length + if r = s then 0 else 1)} =
      {(t p).map fun r => P (if r = s then 0 else 1)} +
        ofWord (fun c => t (stop c)) s (fun n => P (n + 2)) w := by
  induction w generalizing P p with
  | nil =>
    obtain rfl : p = q := hw
    simp
  | cons c w ih =>
    obtain ⟨rfl, hw⟩ := hw
    rw [ofWord_cons, ofWord_cons, Multiset.cons_add, Multiset.singleton_add]
    congr 1
    have h1 := ih (P := fun n => P (n + 2)) hw
    rw [Multiset.singleton_add] at h1
    rw [← h1]
    refine congrArg (_ + {·}) (congrArg (map · (t q)) (funext fun r => congrArg P ?_))
    rw [List.length_cons, Nat.cast_succ]
    ring

end

/-- The label at a place in a word with the points `P`. -/
private def placeLabel (P : ι → ℕ → Q) (i : ι) (n : ℤ) : (Q × ℤˣ) × ι × ℕ :=
  wordLabel i (n / 2).toNat (P i (n / 2).toNat) (if n % 2 = 0 then 1 else -1)

variable {P : ι → ℕ → Q} {i : ι}

private theorem placeLabel_eq (k : ℕ) (s : ℤˣ) :
    placeLabel P i (2 * k + if s = 1 then 0 else 1) = wordLabel i k (P i k) s := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [if_pos rfl, placeLabel, add_zero, Int.mul_ediv_cancel_left _ two_ne_zero, Int.toNat_natCast,
      if_pos (Int.mul_emod_right 2 _)]
  · rw [if_neg h1, placeLabel, if_neg (by omega), show (2 * (k : ℤ) + 1) / 2 = k by omega,
      Int.toNat_natCast]

variable {h : C → LabelledHalf ϑ N ℤˣ J} {t : Q → LabelledHalf ϑ N ℤˣ J} {point : C → ℤˣ → Q}
  {w : List C} {p q : Q}

/-- The halves and the tubes of a word in a neck, with labels which depend only on the place. -/
private theorem exists_ofWord (hw : Leads point p w q) : ∃ P : ℤ → (Q × ℤˣ) × ι × ℕ,
    (∀ s, P (if s = 1 then 0 else 1) = wordLabel i 0 p s) ∧
    P (2 * w.length + 1) = wordLabel i w.length q (-1) ∧
    letters h point (wordLabel i) w = ofWord h 1 (fun n => P (n + 1)) w ∧
    allTubes t point (wordLabel i) p w = ofWord (fun c => t (point c 1)) 1 P w +
      {(t q).map fun r => P (2 * w.length + if r = 1 then 0 else 1)} := by
  obtain ⟨P, rfl, rfl, hP⟩ := hw.exists_points
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have h0 : ∀ s, placeLabel (fun _ : ι => P) i (if s = 1 then 0 else 1) = wordLabel i 0 (P 0) s :=
    fun s => (by simpa using placeLabel_eq (P := fun _ : ι => P) (i := i) 0 s)
  refine ⟨placeLabel (fun _ => P) i, h0, ?_, ?_, ?_⟩
  · have h2 := placeLabel_eq (P := fun _ : ι => P) (i := i) w.length (-1)
    rwa [if_neg h1] at h2
  · rw [letters, ofWord, List.mapIdx_eq_mapIdx_iff.2 fun k hk => ?_]
    refine congrArg (map · (h w[k])) (funext fun s => ?_)
    rcases Int.units_eq_one_or s with rfl | rfl
    · have h2 := placeLabel_eq (P := fun _ : ι => P) (i := i) k (-1)
      rw [if_neg h1] at h2
      rw [if_pos rfl, if_pos rfl, add_zero, h2, (hP k hk).1]
    · have h2 := placeLabel_eq (P := fun _ : ι => P) (i := i) (k + 1) 1
      rw [if_pos rfl] at h2
      rw [if_neg h1, if_neg h1, neg_neg, (hP k hk).2, ← h2]
      congr 1
  · rw [ofWord_add_singleton hw, allTubes]
    refine congrArg₂ _ (congrArg ({map · (t (P 0))}) (funext fun s => (h0 s).symm)) ?_
    rw [tubes, ofWord, List.mapIdx_eq_mapIdx_iff.2 fun k hk => ?_]
    refine congrArg (map · (t _)) (funext fun s => ?_)
    rw [(hP k hk).2, ← placeLabel_eq (P := fun _ : ι => P)]
    congr 1
    push_cast
    ring

private theorem map_sum_multiset {ι X Y : Type*} [Fintype ι] (g : X → Y) (m : ι → Multiset X) :
    (∑ k, m k).map g = ∑ k, (m k).map g :=
  map_sum (Multiset.mapAddMonoidHom g) m Finset.univ

end LabelledHalf

open LabelledHalf

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {U : Ultrafilter ℝ} {κ ι : Type} [Fintype κ] [Fintype ι] {h : C → LabelledHalf ϑ N ℤˣ J}
  {point : C → ℤˣ → Q} {t : Q → LabelledHalf ϑ N ℤˣ J} {V : LabelledHalf ϑ N κ J}
  {E : Type} {M : Multiset (LabelledHalf ϑ N E J)} {j : κ → ι × ℤˣ} {e : E → ι × ℤˣ}
  {l : ι × ℤˣ → κ ⊕ E} {x : κ → List C} {p : ι × ℤˣ → Q} {r : ι → Q}

/-- A net of words with labels `P` is a net of words outwards from the part `V`. -/
private theorem HasNetSign.of_chain (hl : ∀ k, l (j k) = .inl k)
    (hl' : ∀ i, Sum.elim j e (l i) = i) {y : ι × ℤˣ → List C} (hy : y = extend j x fun _ => [])
    {z : ι → List C}
    (hz : ∀ i, z i = y (i, 1) ++ (y (i, -1)).reverse)
    (hr : ∀ i, IsWalk (point · 1) (point · (-1)) (r i) (y (i, -1)).reverse (p (i, -1))) {s : ℤ}
    {P : ι → ℤ → Λ} (hs : HasNetSign U
      ((V.map j ::ₘ M.map (map e)).map
          (map fun i => P i.1 (if i.2 = 1 then 0 else 2 * (z i.1).length + 1)) +
        ∑ i, ofWord h 1 (fun n => P i (n + 1)) (z i))
      (∑ i, (ofWord (fun c => t (point c 1)) 1 (P i) (z i) +
        {(t (p (i, -1))).map fun r => P i (2 * (z i).length + if r = 1 then 0 else 1)})) s) :
    HasNetSign U (wordHalves (fun k => (j k).2) h V M x) (wordTubes (fun k => (j k).2)
      (fun s c => t (point c s)) (∑ i, {(t (r i)).map fun s => l (i, s)}) x)
      s := by
  let u₀ : (ι × ℤˣ) × ℤ → Λ := fun a =>
    P a.1.1 (if a.1.2 = 1 then a.2 else 2 * (z a.1.1).length + 1 - a.2)
  let u : κ × ℤ ⊕ E → Λ := Sum.elim (fun a => u₀ (j a.1, a.2)) fun c => u₀ (e c, 0)
  have hj : Injective j := fun k k' hk => Sum.inl_injective ((hl k).symm.trans (hk ▸ hl k'))
  refine HasNetSign.of_map (u := u) ?_
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  have h1 : ∀ {F : ι × ℤˣ → List C → Multiset (LabelledHalf ϑ N Λ J)}, (∀ e, F e [] = 0) →
      ∑ k, F (j k) (x k) = ∑ i, (F (i, 1) (y (i, 1)) + F (i, -1) (y (i, -1))) := fun {F} hF => by
    have h2 : ∀ f : ℤˣ → Multiset (LabelledHalf ϑ N Λ J), ∑ s, f s = f 1 + f (-1) :=
      fun f => by simp [UnitsInt.univ]
    rw [← Finset.sum_congr rfl fun i _ => h2 fun s => F (i, s) (y (i, s)),
      ← Fintype.sum_prod_type fun e => F e (y e)]
    refine Fintype.sum_of_injective j hj _ _ (fun e he => ?_) fun k => ?_
    · rw [hy, extend_apply' _ _ _ he, hF]
    · rw [hy, hj.extend_apply]
  have hzl : ∀ i, ((z i).length : ℤ) = (y (i, 1)).length + (y (i, -1)).length := fun i => by
    rw [hz, List.length_append, List.length_reverse, Nat.cast_add]
  refine (iff_of_eq (congrArg₂ (fun m n => HasNetSign U m n s) ?_ ?_)).2 hs
  · simp only [wordHalves, Multiset.map_add, Multiset.map_cons, map_sum_multiset, map_ofWord,
      Multiset.map_map, Multiset.cons_add]
    have h2 : ∀ e, u₀ (e, 0) = P e.1 (if e.2 = 1 then 0 else 2 * (z e.1).length + 1) :=
      fun e => by simp [u₀]
    refine congrArg₂ _ (congrArg (map · V) (funext fun k => h2 (j k))) ?_
    rw [add_comm]
    refine congrArg₂ _ (Multiset.map_congr rfl fun q _ =>
      congrArg (map · q) (funext fun c => h2 (e c))) ?_
    refine (h1 (F := fun e w => ofWord h e.2 (fun n => u₀ (e, n + 1)) w) fun e => rfl).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hz, ofWord_append, ofWord_reverse]
    refine congrArg₂ _ (congrArg (ofWord h 1 · _) (funext fun n => ?_))
      (congrArg (ofWord h (-1) · _) (funext fun n => ?_))
    · simp [u₀]
    · simp only [u₀, if_neg h0, hzl]
      congr 1
      ring
  · simp only [wordTubes, Multiset.map_add, map_sum_multiset, map_ofWord, Multiset.map_singleton]
    refine (congrArg₂ _ (h1 (F := fun e w => ofWord (fun c => t (point c e.2)) e.2
      (fun n => u₀ (e, n)) w) fun e => rfl) rfl).trans (Finset.sum_add_distrib.symm.trans
        (Finset.sum_congr rfl fun i _ => ?_))
    have h2 := ofWord_add_singleton (t := t) (s := 1)
      (P := fun n => P i (n + 2 * (y (i, 1)).length)) (hr i)
    rw [ofWord_reverse, ofWord_reverse] at h2
    rw [hz i, ofWord_append, ofWord_reverse, add_assoc, add_assoc]
    refine congrArg₂ _ (congrArg (ofWord _ 1 · _) (funext fun n => by simp [u₀])) ?_
    have h3 : ∀ s, u (Sum.map (fun k => (k, 2 * ((x k).length : ℤ))) id (l (i, s))) =
        u₀ ((i, s), 2 * (y (i, s)).length) := fun s => by
      have h4 := hl' (i, s)
      rcases h5 : l (i, s) with k | c
      · rw [h5] at h4
        rw [← h4, hy, Sum.elim_inl, hj.extend_apply]
        rfl
      · rw [h5] at h4
        rw [← h4, hy, Sum.elim_inr, extend_apply']
        · rfl
        · rintro ⟨k, hk⟩
          exact Sum.inl_ne_inr ((hl k).symm.trans ((hk.trans h4) ▸ h5))
    refine Eq.trans ?_ (h2.symm.trans (congrArg (_ + {map · (t _)}) (funext fun s => ?_)))
    · rw [add_comm]
      refine congrArg₂ _ (congrArg ({map · (t _)}) (funext fun s => (h3 s).trans ?_))
        (congrArg (ofWord _ (-1) · _) (funext fun n => ?_))
      · rcases Int.units_eq_one_or s with rfl | rfl
        · simp [u₀]
        · simp only [u₀, if_neg h0, hzl]
          congr 1
          ring
      · simp only [u₀, if_neg h0, hzl]
        congr 1
        ring
    · rw [List.length_append, List.length_reverse, Nat.cast_add]
      congr 1
      ring

/-- **A net of words is a net of words outwards from a part** `V` of its first half `O`.  The end
`k` of `V` is the end `j k` of `O`, where the word `x k` begins.  At the other ends of `O` there are
the other parts `M`.  In the neck `i` there is the word `z i`, and the outward words meet at the
point `r i`. -/
theorem HasNetSign.outward (hl : ∀ k, l (j k) = .inl k) (hl' : ∀ i, Sum.elim j e (l i) = i)
    {O : LabelledHalf ϑ N (ι × ℤˣ) J} {β : Type} [Fintype β]
    {q : β → LabelledHalf ϑ N (ι × ℤˣ) J} {φ : ∀ b, (q b).slices → O.slices}
    {m : ∀ b, (q b).half.toPiece → O.half.toPiece} {g : _}
    (hO : O.half.IsSum (fun b => (q b).half) φ m g)
    (hq : ∀ b x, ∃ x', O.label x' = (q b).label x ∧ ∀ y, φ b ((q b).copy x y) = O.copy x' y)
    (hqV : Finset.univ.val.map q = V.map j ::ₘ M.map (map e)) {y : ι × ℤˣ → List C}
    (hy : y = extend j x fun _ => []) {z : ι → List C}
    (hz : ∀ i, z i = y (i, 1) ++ (y (i, -1)).reverse)
    (hr : ∀ i, Leads point (p (i, 1)) (y (i, 1)) (r i))
    (hr' : ∀ i, Leads point (r i) (y (i, -1)).reverse (p (i, -1))) {s : ℤ}
    (hs : HasNetSign U (wordLeft h point O p wordLabel z) (wordRight t point p wordLabel z) s) :
    HasNetSign U (wordHalves (fun k => (j k).2) h V M x) (wordTubes (fun k => (j k).2)
      (fun s c => t (point c s)) (∑ i, {(t (r i)).map fun s => l (i, s)}) x)
      s := by
  have h0 : (-1 : ℤˣ) ≠ 1 := by decide
  have hw : ∀ i, Leads point (p (i, 1)) (z i) (p (i, -1)) := fun i => hz i ▸ (hr i).append (hr' i)
  choose P h1 h2 h3 h4 using fun i => exists_ofWord (ι := ι) (i := i) (h := h) (t := t) (hw i)
  let u : ι × ℤˣ → (Q × ℤˣ) × ι × ℕ := fun e =>
    P e.1 (if e.2 = 1 then 0 else 2 * (z e.1).length + 1)
  have h5 : (fun e : ι × ℤˣ => wordLabel e.1 (if e.2 = 1 then 0 else (z e.1).length) (p e) e.2) =
      u := funext fun ⟨i, s⟩ => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [u] using (h1 i 1).symm
    · simpa [u, h0] using (h2 i).symm
  rw [wordLeft, wordRight, h5, Multiset.singleton_add] at hs
  simp only [h3, h4] at hs
  have h6 := hs.of_isSum (q := fun b => (q b).map u) hO fun b x => by
    obtain ⟨x', hx, hx'⟩ := hq b x
    exact ⟨x', congrArg u hx, hx'⟩
  refine HasNetSign.of_chain hl hl' hy hz hr' (P := P) ?_
  rwa [← hqV, Multiset.map_map]

end FurtherProofs.PropertyP
