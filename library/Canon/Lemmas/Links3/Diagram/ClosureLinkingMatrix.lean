/-
The linking matrix of the closure of a bottom tangle.
-/
import Canon.Diagram.BottomClosure
import Canon.Lemmas.Diagram.BottomTangleScan
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord
import Canon.Lemmas.Hopf.TangleBeads
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The linking matrix of the closure of a bottom tangle

The linking matrix of a bottom tangle is counted from the crossings of a sliced diagram.  It is the
linking matrix of the closure of the tangle, a framed link in the 3-sphere.

## Main results

* `Diagram.Sliced.nodup_orbit`: a walk along a strand enters every piece at most once.
* `Diagram.Sliced.IsClosureLink.linkingMatrix_eq`: the two linking matrices agree.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace Sliced

/-- A walk along a strand of a sliced diagram never comes to the same end of a piece twice. -/
theorem nodup_orbit {w : List (List Elementary)} {b t : ℕ} (hw : IsSliced w b t)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) : (orbit w g).Nodup := by
  obtain ⟨m, -, -, heq, hmid, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  replace heq : orbit w g = List.iterate (next w) g m := heq
  have hend : ∀ i, i < m → IsEnd w ((next w)^[i] g) := fun i hi =>
    (hg.orbit_strand hw).1 _ (by rw [heq]; exact List.mem_iterate.2 ⟨i, hi, rfl⟩)
  have hback : ∀ i, i + 1 < m → exit w (cross ((next w)^[i + 1] g)) = (next w)^[i] g := by
    intro i hi
    rw [Function.iterate_succ_apply', next, cross_cross_of_isOuter_eq_false (hmid i hi).1,
      (hend i (by omega)).exit_exit]
  have key : ∀ i d, i + (d + 1) < m → (next w)^[i] g ≠ (next w)^[i + (d + 1)] g := by
    intro i d hi h
    induction i with
    | zero =>
      rw [Nat.zero_add] at h hi
      exact (hmid d hi).2 h.symm
    | succ i ih =>
      refine ih (by omega) ?_
      rw [← hback i (by omega), h, show i + 1 + (d + 1) = i + (d + 1) + 1 by omega,
        hback _ (by omega)]
  rw [heq, List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.length_iterate] at hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  simpa using key i d hj

/-- The walk along the `i`-th component of a bottom tangle starts at an end of a piece. -/
theorem IsBottomTangle.isEnd_left {w : List (List Elementary)} {n : ℕ} (hw : IsBottomTangle w n)
    (i : Fin n) : IsEnd w (w.length - 1, false, 2 * i.val) := by
  have hlen : w.length - 1 + 1 = w.length := by
    cases w with
    | nil =>
      have h0 : 2 * n = 0 := hw.1
      have := i.isLt
      omega
    | cons s w => simp
  unfold IsEnd
  rw [simpleEnds_layer_last_eq hw.1 hlen]
  show 2 * i.val < 2 * n
  have := i.isLt
  omega

/-- The beads of a crossing: the one on the strand between the bottom left and the top right end is
the second leg at a `crossPos` and the first one at a `crossNeg`. -/
theorem beadAt_crossing {w : List (List Elementary)} {j : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[j]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) (side : Bool)
    {loc : ℕ} (hloc : loc < 2) :
    beadAt w (j, side, simpleEnds s₁ side + loc) =
      [Sum.inl ((j, s₁.length), (side == decide (loc = 1)) == decide (e = .crossPos),
        decide (e = .crossNeg), side)] := by
  rw [beadAt, pieceAt_eq w j s₁ s₂ e hrow side loc (by
    cases e <;> cases side <;> simp_all [Elementary.isCross, Elementary.ends])]
  cases e <;> cases side <;> by_cases h : loc = 1 <;> simp_all [Elementary.isCross]

/-- The sign with which two ends of a `crossPos` are counted: `0` if they lie on one strand, `1` if
they lie on two strands that leave on the same side, and `-1` on different sides. -/
def pairSign (a a' : ZMod 4) : ℤ :=
  if decide (a = 0 ∨ a = 2) = decide (a' = 0 ∨ a' = 2) then 0
  else if decide (a = 2 ∨ a = 3) = decide (a' = 2 ∨ a' = 3) then 1 else -1

/-- The bottom left end of a crossing belongs to a `crossNeg` when the crossing is one. -/
theorem isNegEnd_crossing {w : List (List Elementary)} {j : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[j]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true) :
    isNegEnd w (j, false, simpleEnds s₁ false) = decide (e = .crossNeg) := by
  have h := pieceAt_eq w j s₁ s₂ e hrow false 0 (by
    cases e <;> simp_all [Elementary.isCross, Elementary.ends])
  rw [Nat.add_zero] at h
  rw [isNegEnd, h]
  cases e <;> simp_all [Elementary.isCross]

/-- The bead of a component of a bottom tangle where it leaves a crossing of the code of its closure
through the dart `d`; the crossing `c` is the piece at the place `place c` of the word. -/
def dartBead (D : PD) (place : D.Crossing → ℕ × ℕ) (d : D.Dart) : Bead :=
  Sum.inl (place d.1, D.isOver d, D.oddOver d.1, decide (d.2 = 2 ∨ d.2 = 3))

/-- A sum over the pairs of beads on two components of a bottom tangle to which only the pairs at
one crossing contribute is a sum over the crossings of the code of the closure: at each crossing it
is a sum over the darts through which the two components leave the crossing. -/
theorem exists_sum_beads_eq {w : List (List Elementary)} {n : ℕ} (hw : IsBottomTangle w n) {D : PD}
    (hD : toPD (closure w n) = D) (o : D.Orientation) (comp : D.Dart → Fin n)
    (hcomp : ∀ (d : D.Dart) (i : Fin n),
      (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i →
        comp d = i)
    (hout : ∀ d : D.Dart, o.out d = true ↔ ∃ i : Fin n,
      (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i) :
    ∃ place : D.Crossing → ℕ × ℕ, ∀ F : Bead → Bead → ℤ, (∀ m b, F (Sum.inr m) b = 0) →
      (∀ b m, F b (Sum.inr m) = 0) →
      (∀ c c' x x', c ≠ c' → F (Sum.inl (c, x)) (Sum.inl (c', x')) = 0) → ∀ i j : Fin n,
        (((bottomPath w i).flatMap (beadAt w)).map fun b =>
            (((bottomPath w j).flatMap (beadAt w)).map (F b)).sum).sum =
          ∑ c, ∑ a, if o.out (c, a) = true ∧ comp (c, a) = i then
            ∑ a', if o.out (c, a') = true ∧ comp (c, a') = j then
              F (dartBead D place (c, a)) (dartBead D place (c, a')) else 0 else 0 := by
  classical
  have hW := isSliced_closure_of_isSliced hw.1
  obtain rfl : D = FoamCat.wordPD _ hW := hD.symm.trans (FoamCat.toPD_eq_wordPD hW)
  have hA : ∀ (d : Fin ((dartEnds (closure w n)).length / 4) × ZMod 4) (i : Fin n),
      dartEnd (closure w n) d ∈ bottomPath w i ↔ o.out d = true ∧ comp d = i := fun d i =>
    ⟨fun h => ⟨(hout d).2 ⟨i, h⟩, hcomp d i h⟩, fun ⟨h, h'⟩ => by
      obtain ⟨i', h''⟩ := (hout d).1 h
      obtain rfl : i' = i := (hcomp d i' h'').symm.trans h'
      exact h''⟩
  choose r s₁ e s₂ hrow he h0 h1 h2 h3 using exists_piece_dartEnd (w := closure w n)
  have hrow' : ∀ c, w[r c]? = some (s₁ c ++ e c :: s₂ c) := fun c => by
    have hlen : r c < (closure w n).length := (List.getElem?_eq_some_iff.1 (hrow c)).1
    rw [closure, List.length_append, List.length_singleton] at hlen
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlen with h | h
    · rw [← closure_getElem?_of_lt w n h, hrow c]
    · have h4 := hrow c
      rw [h, closure_getElem?_length, Option.some.injEq] at h4
      have h5 : e c ∈ List.replicate n Elementary.min := h4 ▸ by simp
      have h6 := he c
      rw [List.eq_of_mem_replicate h5] at h6
      exact absurd h6 (by decide)
  -- the bead of a dart
  let place : Fin ((dartEnds (closure w n)).length / 4) → ℕ × ℕ := fun c => (r c, (s₁ c).length)
  let bead : Fin ((dartEnds (closure w n)).length / 4) × ZMod 4 → Bead :=
    dartBead (FoamCat.wordPD (closure w n) hW) place
  have hbead : ∀ d, beadAt w (dartEnd (closure w n) d) = [bead d] := by
    rintro ⟨c, a⟩
    have hodd : (FoamCat.wordPD (closure w n) hW).oddOver c = decide (e c = .crossNeg) := by
      have h : isNegEnd (closure w n) (dartEnd (closure w n) (c, 0)) =
          decide (e c = .crossNeg) := by
        rw [h0, isNegEnd_crossing (hrow c) (he c)]
      have hone : ∀ b : Bool, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) = b := by decide
      exact (hone _).trans h
    have hx : bead (c, a) = Sum.inl ((r c, (s₁ c).length),
        decide (a = 0 ∨ a = 2) == decide (e c = .crossPos), decide (e c = .crossNeg),
        decide (a = 2 ∨ a = 3)) := by
      have h : ∀ (a : ZMod 4) (b : Bool), (decide (a = 1 ∨ a = 3) == b) =
          (decide (a = 0 ∨ a = 2) == !b) := by decide
      have h' : (!decide (e c = .crossNeg)) = decide (e c = .crossPos) := by
        have := he c
        cases h : e c <;> simp_all [Elementary.isCross]
      rw [← h', ← h, ← hodd, ← PD.isOver_eq]
      rfl
    have key : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rw [hx]
    rcases key a with rfl | rfl | rfl | rfl
    · rw [h0, ← Nat.add_zero (simpleEnds (s₁ c) false), beadAt_crossing (hrow' c) (he c) _ two_pos]
      rfl
    · rw [h1, beadAt_crossing (hrow' c) (he c) _ one_lt_two]
      rfl
    · rw [h2, beadAt_crossing (hrow' c) (he c) _ one_lt_two]
      rfl
    · rw [h3, ← Nat.add_zero (simpleEnds (s₁ c) true), beadAt_crossing (hrow' c) (he c) _ two_pos]
      rfl
  have hsum : ∀ (i : Fin n) (F : Bead → ℤ), (∀ b, F (Sum.inr b) = 0) →
      (((bottomPath w i).flatMap (beadAt w)).map F).sum =
        ∑ d, if o.out d = true ∧ comp d = i then F (bead d) else 0 := by
    intro i F hF
    have hend : ∀ z ∈ bottomPath w i, IsEnd w z := ((hw.isEnd_left i).orbit_strand hw.1).1
    have hnd : (bottomPath w i).Nodup := nodup_orbit hw.1 (hw.isEnd_left i)
    have h4 : ∀ l : List (ℕ × Bool × ℕ), ((l.flatMap (beadAt w)).map F).sum =
        (l.map fun x => ((beadAt w x).map F).sum).sum := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    rw [h4, ← List.sum_toFinset _ hnd, ← Finset.sum_filter]
    refine (Finset.sum_of_injOn (dartEnd (closure w n)) dartEnd_injective.injOn (fun d hd => ?_)
      (fun x hx hx' => ?_) fun d _ => ?_).symm
    · exact List.mem_toFinset.2 ((hA d i).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)
    · obtain ⟨t₁, e', t₂, loc, hrow₁, hloc, ha⟩ := (hend x (List.mem_toFinset.1 hx)).exists_piece
      obtain ⟨m, side, a⟩ := x
      dsimp only at hrow₁ hloc ha
      subst ha
      by_cases hc : e'.isCross = true
      · have hmem : (m, side, simpleEnds t₁ side + loc) ∈ dartEnds (closure w n) := by
          have hrow₂ : (closure w n)[m]? = some (t₁ ++ e' :: t₂) :=
            (closure_getElem?_of_lt w n (List.getElem?_eq_some_iff.1 hrow₁).1).trans hrow₁
          exact mem_dartEnds_iff.2 ⟨isEnd_of_piece hrow₂ side hloc,
            (isCrossEnd_of_piece hrow₂ side hloc).trans hc⟩
        obtain ⟨d, hd⟩ := exists_dartEnd_eq hmem
        refine absurd ⟨d, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ d, ?_⟩), hd⟩ hx'
        exact (hA d i).1 (hd ▸ List.mem_toFinset.1 hx)
      · rw [beadAt, pieceAt_eq w m t₁ t₂ e' hrow₁ side loc hloc]
        cases e' <;> simp [Elementary.isCross] at hc <;> rcases loc with _ | _ | loc <;> simp [hF]
    · rw [hbead]
      simp
  refine ⟨place, fun F h₁ h₂ h₃ i j => ?_⟩
  rw [hsum i _ fun m => by simp [show F (Sum.inr m) = fun _ => 0 from funext (h₁ m)],
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [hsum j _ (h₂ _), Fintype.sum_prod_type]
  refine Finset.sum_eq_single c (fun c' _ hc' => Finset.sum_eq_zero fun a' _ => ?_)
    fun h => absurd (Finset.mem_univ c) h
  have hne : (r c, (s₁ c).length) ≠ (r c', (s₁ c').length) := fun h => by
    obtain ⟨h4, h5⟩ := Prod.mk.inj h
    have h6 := hrow' c
    rw [h4, hrow' c', Option.some.injEq] at h6
    have h7 := (List.append_inj h6 h5.symm).1
    have h8 := dartEnd_injective ((h0 c').trans (by rw [h7, ← h4, h0 c]))
    exact hc' (Prod.mk.inj h8).1
  exact ite_eq_right_iff.2 fun _ => h₃ _ _ _ _ hne

/-- The contribution of two legs of one crossing. -/
theorem beadPairSign_eq (c : ℕ × ℕ) (b neg : Bool) (a a' : ZMod 4) :
    beadPairSign (Sum.inl (c, decide (a = 1 ∨ a = 3) == b, neg, decide (a = 2 ∨ a = 3)))
        (Sum.inl (c, decide (a' = 1 ∨ a' = 3) == b, neg, decide (a' = 2 ∨ a' = 3))) =
      (if neg then -1 else 1) * pairSign a a' := by
  simp only [beadPairSign, true_and, pairSign]
  revert b neg a a'
  decide

/-- The sum of the signs of the pairs of ends at which the strands leave a crossing. -/
theorem sum_pairSign {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) (out : ZMod 4 → Bool)
    (comp : ZMod 4 → ι) (ho2 : out 2 = !out 0) (ho3 : out 3 = !out 1) (hc2 : comp 2 = comp 0)
    (hc3 : comp 3 = comp 1) :
    (∑ a, if out a = true ∧ comp a = i then
        ∑ a', if out a' = true ∧ comp a' = j then pairSign a a' else 0 else 0) =
      if (comp 0 = i ∧ comp 1 = j) ∨ (comp 0 = j ∧ comp 1 = i) then
        if out 0 = out 1 then 1 else -1 else 0 := by
  have hfour : ∀ f : ZMod 4 → ℤ, ∑ a, f a = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have h : pairSign 0 0 = 0 ∧ pairSign 0 1 = 1 ∧ pairSign 0 2 = 0 ∧ pairSign 0 3 = -1 ∧
      pairSign 1 0 = 1 ∧ pairSign 1 1 = 0 ∧ pairSign 1 2 = -1 ∧ pairSign 1 3 = 0 ∧
      pairSign 2 0 = 0 ∧ pairSign 2 1 = -1 ∧ pairSign 2 2 = 0 ∧ pairSign 2 3 = 1 ∧
      pairSign 3 0 = -1 ∧ pairSign 3 1 = 0 ∧ pairSign 3 2 = 1 ∧ pairSign 3 3 = 0 := by decide
  simp only [hfour, ho2, ho3, hc2, hc3, h]
  generalize comp 0 = x
  generalize comp 1 = y
  rcases eq_or_ne x i with rfl | hx
  · rcases eq_or_ne y j with rfl | hy
    · cases out 0 <;> cases out 1 <;> simp [hij, hij.symm]
    · cases out 0 <;> cases out 1 <;> simp [hij, hy]
  · rcases eq_or_ne y i with rfl | hy
    · rcases eq_or_ne x j with rfl | hx'
      · cases out 0 <;> cases out 1 <;> simp [hij, hij.symm]
      · cases out 0 <;> cases out 1 <;> simp [hij, hx, hx']
    · simp [hx, hy]

/-- The signed count of the crossings between two components of a bottom tangle, read off the beads
on them, is the count of the signs of the crossings of the code of its closure between the two
components. -/
theorem sum_beadPairSign_eq {w : List (List Elementary)} {n : ℕ} (hw : IsBottomTangle w n) {D : PD}
    (hD : toPD (closure w n) = D) (o : D.Orientation) (comp : D.Dart → Fin n)
    (hopp : ∀ d, comp (D.opp d) = comp d)
    (hcomp : ∀ (d : D.Dart) (i : Fin n),
      (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i →
        comp d = i)
    (hout : ∀ d : D.Dart, o.out d = true ↔ ∃ i : Fin n,
      (dartEnds (closure w n)).getD (4 * d.1.val + d.2.val) (0, false, 0) ∈ bottomPath w i)
    {i j : Fin n} (hij : i ≠ j) :
    (((bottomPath w i).flatMap (beadAt w)).map fun b =>
        (((bottomPath w j).flatMap (beadAt w)).map fun b' => beadPairSign b b').sum).sum =
      ∑ c with (comp (c, 0) = i ∧ comp (c, 1) = j) ∨ (comp (c, 0) = j ∧ comp (c, 1) = i),
        D.sign o c := by
  obtain ⟨place, hplace⟩ := exists_sum_beads_eq hw hD o comp hcomp hout
  rw [hplace beadPairSign (fun _ _ => rfl) (fun b m => by rcases b with ⟨_, _, _, _⟩ | _ <;> rfl)
    (fun c c' x x' h => by simp [beadPairSign, h]), Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpair : ∀ a a' : ZMod 4, beadPairSign (dartBead D place (c, a)) (dartBead D place (c, a')) =
      (if D.oddOver c = true then -1 else 1) * pairSign a a' := fun a a' => by
    rw [dartBead, dartBead, PD.isOver_eq, PD.isOver_eq]
    exact beadPairSign_eq _ _ _ _ _
  rw [PD.sign]
  simp only [hpair, ← mul_ite_zero, ← Finset.mul_sum]
  rw [sum_pairSign hij (fun a => o.out (c, a)) (fun a => comp (c, a))
    (o.out_opp (c, 0)) (o.out_opp (c, 1)) (hopp (c, 0)) (hopp (c, 1))]
  have hlast : ∀ (p q neg : Bool) (P : Prop) [Decidable P],
      (if neg = true then (-1 : ℤ) else 1) * (if P then if p = q then 1 else -1 else 0) =
        if P then if ((p == q) != neg) = true then 1 else -1 else 0 := by
    intro p q neg P _
    by_cases h : P <;> cases p <;> cases q <;> cases neg <;> simp [h]
  exact hlast _ _ _ _

/-- **The linking matrix of a bottom tangle is that of its closure.**  The framings of the closure
are the entries on the diagonal, and the linking numbers of its components the other ones. -/
theorem IsClosureLink.linkingMatrix_eq {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) : K.toLink.linkingMatrix K.framing = bottomLinkingMatrix w n := by
  obtain ⟨hw, hfr, o, D, comp, par, L', hm, ⟨L'', hiso', hD'⟩, hiso, hd⟩ := h
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Knot.Link.linkingMatrix_apply_self, hfr]
  · have h1 := hD'.two_mul_linkingNumber_eq hij
    rw [← hm.sum_sign_pair hij, ← sum_beadPairSign_eq hw rfl o comp (fun d => (hm.1 d).1)
      (fun d i hi => (hd d).1 i (Or.inl hi)) (fun d => (hd d).2) hij] at h1
    rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq]
    have h2 : ∀ i : Fin n, (bottomBeads w n).getD i [] = (bottomPath w i).flatMap (beadAt w) :=
      fun i => by simp [bottomBeads]
    rw [bottomLinkingMatrix, h2, h2, ← h1, Int.mul_ediv_cancel_left _ two_ne_zero]

end Sliced

end Diagram
