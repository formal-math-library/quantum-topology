/-
A dot carried from the mark once around its component.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointTurn
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# Dots around the mark

In a configuration a parallel that leaves the mark of a component and runs through all the other
points of it comes back to the mark.  The dot where it leaves and the dot where it arrives are the
same map, whatever it crosses on the way and whatever place it has among the parallels there.

## Main results

* `FoamCat.slidesPlaces_straightPoint`, `FoamCat.slidesPlaces_pointStrand`: a parallel through a
  straight point and through any point.
* `FoamCat.TangleMarking.levelDot_eq_around`: around the component from the mark.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {k : Type} [CommRing k] {u v : List Bool}

/-- Half a turn of the empty word. -/
theorem pointPiece_nil (up : Bool) (A B : ℕ) : pointPiece up A B [] = (A, []) := by
  cases up <;> simp [pointPiece, turnWord]

/-- **A parallel through a straight point.** -/
theorem slidesPlaces_straightPoint {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} (hW : IsConfig u ls base ν W) {Q : ℕ × ℕ}
    (hj : Q.1 ≤ ls.length) {A a : ℕ}
    (hA : (belowMultiplicities u ls base ν Q.1)[Q.2]? = some A) (hQ : W Q = []) (ha : a < A) :
    SlidesPlaces
      (wordComplex k (sideBottoms (configPieces u ls base ν W Q.1)).sum
        (sideWord (configPieces u ls base ν W Q.1)))
      (junctionPlace u ls base ν false Q a) (junctionPlace u ls base ν true Q a) 0 := by
  obtain ⟨j, P⟩ := Q
  have hlev := hW j hj
  have hP : P < (levelWord u ls j).length := hlev.1 ▸ (List.getElem?_eq_some_iff.1 hA).1
  obtain ⟨x, A', B, hx, hA', hB, e, hw⟩ := hlev.getElem hP
  obtain rfl : A = A' := Option.some_injective _ (hA.symm.trans hA')
  rw [hQ] at hw e
  rw [pointPiece_nil] at e
  obtain rfl : A = B := by
    obtain ⟨-, f, -⟩ := hw
    revert f
    cases x.2 <;> simp [wordAfter, eq_comm]
  have hlt : (if x.2 then a else A - 1 - a) < A := by split_ifs <;> omega
  have h := slidesPlaces_point (k := k) hW.isState hj (i := P) (n := A)
    (x := if x.2 then a else A - 1 - a) (w := []) e hlt (rfl : strandAfter [] _ = _)
  have eA : sideBottoms (configPieces u ls base ν W j) = belowMultiplicities u ls base ν j :=
    hlev.spec.2.1
  have eB : sideTops (configPieces u ls base ν W j) = aboveMultiplicities u ls base ν j :=
    hlev.spec.2.2.1
  simp only [junctionPlace, hx, Option.elim_some, Bool.false_eq_true, if_false, if_true,
    List.getD, hA, hB, Option.getD_some]
  rw [eA, eB] at h
  rw [eA]
  exact h

/-- **A parallel through a point**: a strand of its word, read along the component. -/
theorem slidesPlaces_pointStrand {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} (hW : IsConfig u ls base ν W) {Q : ℕ × ℕ}
    (hj : Q.1 ≤ ls.length) {c : Option (Fin r)} {up : Bool}
    (hQ : (levelWord u ls Q.1)[Q.2]? = some (c, up)) {a b : ℕ}
    (hlt : a < (if up then belowMultiplicities u ls base ν Q.1
      else aboveMultiplicities u ls base ν Q.1).getD Q.2 0)
    (h : strandAfter (W Q) a = some b) :
    SlidesPlaces
      (wordComplex k (sideBottoms (configPieces u ls base ν W Q.1)).sum
        (sideWord (configPieces u ls base ν W Q.1)))
      (junctionPlace u ls base ν (!up) Q a) (junctionPlace u ls base ν up Q b) 0 := by
  obtain ⟨j, P⟩ := Q
  have hlev := hW j hj
  obtain ⟨x, A, B, hx, hA, hB, e, hw⟩ := hlev.getElem (List.getElem?_eq_some_iff.1 hQ).1
  obtain rfl := Option.some_injective _ (hx.symm.trans hQ)
  have eA : sideBottoms (configPieces u ls base ν W j) = belowMultiplicities u ls base ν j :=
    hlev.spec.2.1
  have eB : sideTops (configPieces u ls base ν W j) = aboveMultiplicities u ls base ν j :=
    hlev.spec.2.2.1
  obtain ⟨f, f', -⟩ := hw
  cases up <;>
    simp only [junctionPlace, hQ, Option.elim_some, List.getD, Bool.false_eq_true, Bool.not_false,
      Bool.not_true, if_false, if_true] at hlt f f' ⊢ <;>
    simp only [hA, hB, Option.getD_some] at hlt ⊢
  · have hb := strandAfter_lt f hlt h
    rw [f'] at hb
    have h' := strandAfter_turnWord f hlt h
    rw [f'] at h'
    have hs := slidesPlaces_point (k := k) hW.isState hj e (show A - 1 - b < A by omega) h'
    rw [eA, eB] at hs
    rw [eA]
    exact hs.symm
  · have hs := slidesPlaces_point (k := k) hW.isState hj e hlt h
    rw [eA, eB] at hs
    rw [eA]
    exact hs

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) (i : Fin r)

/-- **Around a component from the mark**: the dot where a parallel leaves the mark is the dot
where it comes back. -/
theorem levelDot_eq_around {base : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ}
    {W : ℕ × ℕ → List PlanarPiece} {q : ℕ → ℤ} {b : ℕ} {A : ℕ → ℕ}
    (hW : IsConfig u T.layers base ν W) (hbase : base none = 1) {B : Option (Fin r) → ℕ}
    (hB : ∀ s ρ, segmentAt T.layers s = some ρ → ν s % 2 = B ρ.strand.1 % 2)
    (hthrough : ∀ x, x + 1 < (M.path i).length →
      strandAfter (W (M.pathPoint i (x + 1))) (A x) = some (A (x + 1)))
    (ha : ∀ x (hx : x < (M.path i).length), A x < ν (M.path i)[x])
    {first last : ℕ × ℕ} (hfirst : (M.path i).head? = some first)
    (hlast : (M.path i).getLast? = some last)
    {hS : towerAfter u.length
      (stateTower T.layers base ν (configPieces u T.layers base ν W) q) = b}
    {h' : towerAfter u.length (stateTower T.layers base ν (configPieces u T.layers base ν W)
      (bumpShift q (M.point i).1)) = b}
    {f g : towerArrow k u.length
        (stateTower T.layers base ν (configPieces u T.layers base ν W) q) hS ⟶
      towerArrow k u.length (stateTower T.layers base ν (configPieces u T.layers base ν W)
        (bumpShift q (M.point i).1)) h'}
    (hf : IsLevelDot (M.point i).1 (junctionPlace u T.layers base ν
      (decide ((M.point i).1 = first.1)) (M.point i) (A 0)) f)
    (hg : IsLevelDot (M.point i).1 (junctionPlace u T.layers base ν
      (decide ((M.point i).1 = last.1)) (M.point i) (A ((M.path i).length - 1))) g) : f = g := by
  have h : ∀ j, towerAfter u.length (stateTower T.layers base ν
      (configPieces u T.layers base ν W) (bumpShift q j)) = b := fun j =>
    (towerAfter_stateTower hW.isState hbase).trans
      ((towerAfter_stateTower hW.isState hbase).symm.trans hS)
  obtain ⟨Φ, hΦ, -, hiso⟩ := exists_isLevelPotential (k := k) hW.isState hbase hS h
  have hL := M.one_lt_length_path i
  -- the segments and their ends
  let τ : ℕ → Segment r := fun c =>
    (segmentAt T.layers ((M.path i).getD c (0, 0))).getD ((none, true), (0, 0), (0, 0))
  have hτ : ∀ c (hc : c < (M.path i).length), segmentAt T.layers (M.path i)[c] = some (τ c) ∧
      (τ c).tail = M.pathPoint i c ∧ (τ c).head = M.pathPoint i (c + 1) := fun c hc => by
    obtain ⟨σ, hσ, -, ht, hh⟩ := M.exists_pathSegment i hc
    have e : τ c = σ := by simp [τ, List.getD, List.getElem?_eq_getElem hc, hσ]
    rw [e]
    exact ⟨hσ, ht, hh⟩
  have hlev : ∀ {c : ℕ} (hc : c < (M.path i).length) {Q : ℕ × ℕ},
      (τ c).tail = Q ∨ (τ c).head = Q → ∃ l, T.layers[(M.path i)[c].1]? = some l ∧
        (Q.1 = (M.path i)[c].1 ∧ (bottomSlots l)[Q.2]? = some (M.path i)[c].2 ∨
          Q.1 = (M.path i)[c].1 + 1 ∧ (topSlots l)[Q.2]? = some (M.path i)[c].2) := by
    intro c hc Q hQ
    obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 (hτ c hc).1
    exact ⟨l, hl, ((isEnd_layerSegments hs).1 Q).1 hQ⟩
  have hnd := (M.isCircuit i).1.2.1
  have hj : ∀ c (hc : c + 1 < (M.path i).length), (τ c).head = (τ (c + 1)).tail ∧
      SlidesPlaces (wordComplex k
          (sideBottoms (configPieces u T.layers base ν W (τ c).head.1)).sum
          (sideWord (configPieces u T.layers base ν W (τ c).head.1)))
        (junctionPlace u T.layers base ν (decide ((τ c).head.1 = (M.path i)[c].1)) (τ c).head
          (A c))
        (junctionPlace u T.layers base ν (decide ((τ c).head.1 = (M.path i)[c + 1].1)) (τ c).head
          (A (c + 1))) 0 := fun c hc => by
    obtain ⟨hσ, -, hh⟩ := hτ c (Nat.lt_of_succ_lt hc)
    obtain ⟨hσ', ht, -⟩ := hτ (c + 1) hc
    have e : (τ c).head = (τ (c + 1)).tail := hh.trans ht.symm
    refine ⟨e, ?_⟩
    obtain ⟨l, hl, c₁⟩ := hlev (Nat.lt_of_succ_lt hc) (Or.inr rfl)
    obtain ⟨_, _, -, -, hside⟩ := exists_slots_of_sharedEnd (P := (τ c).head)
      (fun e' => absurd ((hnd.getElem_inj_iff).1 e') (by omega)) hσ hσ' (Or.inr rfl)
      (Or.inl e.symm)
    have hlt := ha c (Nat.lt_of_succ_lt hc)
    have hne : ¬ (τ c).tail = (τ c).head := by
      obtain ⟨_, -, hs⟩ := segmentAt_eq_some.1 hσ
      exact (isEnd_layerSegments hs).2
    have hle : (τ c).head.1 ≤ T.layers.length := by
      have := (List.getElem?_eq_some_iff.1 hl).1
      omega
    have hw := strand_of_end T.isPath hσ (Or.inr rfl)
    have hA := hthrough c hc
    rw [← hh] at hA
    rcases hside with ⟨e₁, e₂, -, -⟩ | ⟨e₁, e₂, -, -⟩
    · rw [if_pos e₁, decide_eq_false hne] at hw
      have := slidesPlaces_pointStrand (k := k) hW hle hw (a := A c) (b := A (c + 1)) ?_ hA
      · rw [decide_eq_true e₁, decide_eq_false (by omega)]
        exact this
      · rcases c₁ with ⟨e₃, h₃⟩ | ⟨e₃, h₃⟩
        · simpa [e₃, aboveMultiplicities, hl, List.getD, h₃] using hlt
        · omega
    · rw [if_neg (by omega), decide_eq_true rfl] at hw
      have := slidesPlaces_pointStrand (k := k) hW hle hw (a := A c) (b := A (c + 1)) ?_ hA
      · rw [decide_eq_false (by omega), decide_eq_true (by omega)]
        exact this
      · rcases c₁ with ⟨e₃, h₃⟩ | ⟨e₃, h₃⟩
        · omega
        · simpa [e₃, belowMultiplicities, hl, List.getD, h₃] using hlt
  have e₀ : (τ 0).tail = M.point i := by rw [(hτ 0 (by omega)).2.1, M.pathPoint_zero]
  have eL : (τ ((M.path i).length - 1)).head = M.point i := by
    rw [(hτ _ (by omega)).2.2, Nat.sub_add_cancel (by omega), M.pathPoint_length,
      M.pathPoint_zero]
  have hf' : first = (M.path i)[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hfirst
    exact (Option.some_injective _ hfirst).symm
  have hg' : last = (M.path i)[(M.path i).length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact (Option.some_injective _ hlast).symm
  subst hf' hg'
  have key : ∀ {Q Q' : ℕ × ℕ}, Q = (τ 0).tail → Q' = (τ ((M.path i).length - 1)).head →
      ∀ {f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ (h Q.1)}
        {g : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ (h Q'.1)},
        IsLevelDot Q.1 (junctionPlace u T.layers base ν (decide (Q.1 = (M.path i)[0].1)) Q (A 0))
          f →
        IsLevelDot Q'.1 (junctionPlace u T.layers base ν
          (decide (Q'.1 = (M.path i)[(M.path i).length - 1].1)) Q' (A ((M.path i).length - 1)))
          g →
        f ≫ Φ Q.1 = (((M.path i).map (segmentSign k T.layers B)).prod) • (g ≫ Φ Q'.1) := by
    rintro _ _ rfl rfl f g hf hg
    have := hΦ.path (τ := τ) (A := A) (B := B) (path := M.path i) T.isPath hW.isState
      hbase (fun c hc => ⟨(hτ c hc).1, ha c hc⟩) hB hj (by omega) hf
      ((M.path i).length - 1) (by omega) hg
    rwa [Nat.sub_add_cancel (by omega), List.take_length] at this
  obtain ⟨l, hl, c₀⟩ := hlev (show 0 < (M.path i).length by omega) (Or.inl e₀)
  have := hiso (M.point i).1 (by have := (List.getElem?_eq_some_iff.1 hl).1; omega)
  exact eq_of_circuit (T := T) rfl (M.isCircuit i) (key e₀.symm eL.symm hf hg)

end TangleMarking

end FoamCat

end
