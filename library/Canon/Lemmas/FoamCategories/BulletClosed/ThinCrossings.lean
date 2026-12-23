/-
Strands of label one that cross blocks of rungs.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.ThickPassAtUp
import Canon.Lemmas.FoamCategories.BulletClosed.TravelWord

/-!
# A strand of label one crosses a block of rungs

* `FoamCat.wordAct_append_comm`: two words lead to the same weight in either order.
* `FoamCat.fromDiagram_cross`: a crossing of two upward strands.
* `FoamCat.fromDiagram_crossPass`: a strand of the
  neighbouring node crosses a block.
* `FoamCat.fromDiagram_farBlock`, `FoamCat.fromDiagram_farMove`: a distant strand through zeros
  crosses a block by the identity foam.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {lam : Fin m → ℤ} {R : List ℕ}

/-- Two words lead to the same weight in either order. -/
theorem wordAct_append_comm (x y : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) :
    wordAct (act (glRoot m)) (x ++ y) lam = wordAct (act (glRoot m)) (y ++ x) lam := by
  have key : ∀ (w : List (Letter (Fin (m - 1)))) (μ : Fin m → ℤ),
      wordAct (act (glRoot m)) w μ = μ + wordAct (act (glRoot m)) w 0 := fun w μ => by
    induction w with
    | nil => simp
    | cons l w ih => rw [wordAct_cons, wordAct_cons, ih]; simp [act]; abel
  rw [wordAct_append, wordAct_append, key x, key y lam, key y (wordAct _ x lam), key x lam]
  abel

/-- **A crossing of two upward strands** comes from a diagram. -/
theorem fromDiagram_cross {i j : Fin (m - 1)} (hij : WordBounded n [(1, i), (1, j)] lam)
    (hji : WordBounded n [(1, j), (1, i)] lam) :
    FromDiagram k n lam [(1, i), (1, j)] [(1, j), (1, i)] (generatorFoam k (Gen.cross i j lam)) := by
  refine (FromDiagram.of_mem (n := n) (KacMoody.gen_cross_mem_cells (k := k) (α := glRoot m)
    lam [] i j [])).congr ?_
  rw [gen, diagramFoam_ι, wordAct_nil, if_pos ⟨by simpa [Gen.cross, Gen.dom] using hij,
    by simpa [Gen.cross, Gen.cod] using hji⟩]
  simp [rungWord, FoamEq.refl]

/-- The weights at two neighbouring nodes where two rungs commute. -/
theorem cross_weights {i j : Fin (m - 1)} {L : List ℕ} {a b c : ℕ} (hi : L.length = i)
    (hj : (j : ℕ) = i + 1) (h : IsBounded n lam)
    (hd : labels lam = L ++ a :: (b + 1) :: (c + 1) :: R) (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    WordBounded n [(1, i), (1, j)] lam ∧ WordBounded n [(1, j), (1, i)] lam ∧
      rungWord n [(1, i)] lam = eRung L a b 1 ∧
      rungWord n [(1, j)] lam = eRung (L ++ [a]) (b + 1) c 1 := by
  obtain ⟨-, hu, hlu, hru⟩ := rungWord_replicate_of_cut (i := i) hi (r := 1) (f := b) (A := a)
    (R := (c + 1) :: R) h (by rw [hd, Nat.add_comm 1 b]) (by omega)
  obtain ⟨-, hv, hlv, hrv⟩ := rungWord_replicate_of_cut (i := j) (L := L ++ [a]) (by simp; omega)
    (r := 1) (f := c) (A := b + 1) (R := R) h (by rw [hd, Nat.add_comm 1 c]; simp)
    (by omega)
  simp only [List.replicate_one] at hu hv hlu hlv hru hrv
  exact ⟨⟨⟨h, hv⟩, (rungWord_replicate_of_cut (i := i) hi (r := 1) (f := b + 1) (A := a)
      (R := c :: R) hv (by rw [hlv, Nat.add_comm 1 (b + 1)]; simp) (by omega)).2.1⟩,
    ⟨⟨h, hu⟩, (rungWord_replicate_of_cut (i := j) (L := L ++ [a + 1]) (by simp; omega) (r := 1)
      (f := c) (A := b) (R := R) hu (by rw [hlu, Nat.add_comm 1 c]; simp) (by omega)).2.1⟩,
    by simpa [ladder] using hru, by simpa [ladder] using hrv⟩

/-- **A strand of the node to the right crosses a block**, both ways. -/
theorem fromDiagram_crossPass {i j : Fin (m - 1)} {L : List ℕ} {A : ℕ} (hi : L.length = i)
    (hj : (j : ℕ) = i + 1) : ∀ {r f : ℕ}, IsBounded n lam →
    labels lam = L ++ A :: (r + f) :: 1 :: R → A + r ≤ n → r + f + 1 ≤ n →
    FromDiagram k n lam ([((1 : ℤˣ), j)] ++ List.replicate r (1, i))
        (List.replicate r (1, i) ++ [((1 : ℤˣ), j)]) (crossDownPassAt k L A R r f) ∧
      FromDiagram k n lam (List.replicate r (1, i) ++ [((1 : ℤˣ), j)])
        ([((1 : ℤˣ), j)] ++ List.replicate r (1, i)) (crossUpPassAt k L A R r f)
  | 0, f, _, _, _, _ => by
    simp only [crossDownPassAt, crossUpPassAt, List.replicate_zero, List.append_nil,
      List.nil_append]
    exact ⟨.one, .one⟩
  | r + 1, f, h, hd, hA, hf => by
    obtain ⟨ihd, ihu⟩ := fromDiagram_crossPass hi hj (r := r) (f := 1 + f) h
      (by rw [hd, Nat.add_assoc]) (by omega) (by omega)
    obtain ⟨hw, hb, hl, hr⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
      (A := A) (R := 1 :: R) (by rw [hd, Nat.add_assoc]) (by omega)
    set nu := wordAct (act (glRoot m)) (List.replicate r ((1 : ℤˣ), i)) lam with hnu
    have hl' : labels nu = L ++ (A + r) :: (f + 1) :: (0 + 1) :: R := by
      rw [hl, Nat.add_comm 1 f]
    obtain ⟨cij, cji, -, -⟩ := cross_weights hi hj hb hl' (by omega) (by omega)
    obtain ⟨g₁, g₂⟩ := crossFoam_adjacent_of_cut k hj hi hl'
    have d₁ := fromDiagram_cross (k := k) cji cij
    have d₂ := fromDiagram_cross (k := k) cij cji
    rw [g₂] at d₁
    rw [g₁] at d₂
    have w₁ := d₁.whisk [] (List.replicate r ((1 : ℤˣ), i)) hw
      (wordAct_append_comm [((1 : ℤˣ), j)] [((1 : ℤˣ), i)] _)
    have w₂ := d₂.whisk [] (List.replicate r ((1 : ℤˣ), i)) hw
      (wordAct_append_comm [((1 : ℤˣ), i)] [((1 : ℤˣ), j)] _)
    have hb₁ : IsBounded n (wordAct (act (glRoot m))
        ([((1 : ℤˣ), j)] ++ List.replicate r (1, i)) lam) := by
      rw [wordAct_append, wordAct_cons, wordAct_nil]
      exact cij.1.2
    obtain ⟨v, -⟩ := rungWord_of_cut hi (a := A + r) (b := f + 1) (R := 0 :: R)
      (lam := act (glRoot m) (1, j) nu)
      (by
        rw [labels_rung_of_cut (n := n) (i := j) (L := L ++ [A + r]) (a := f + 1) (b := 0 + 1)
          (R := R) (by simp; omega) (by rw [hl']; simp) 1 hb]
        simp)
      cij.1.2 cij.2
    have u₁ := ihd.whisk [((1 : ℤˣ), i)] [] h (wordAct_append_comm _ _ _)
    have u₂ := ihu.whisk [((1 : ℤˣ), i)] [] h (wordAct_append_comm _ _ _)
    have hv : wordAct (act (glRoot m)) (List.replicate r ((1 : ℤˣ), i) ++ [((1 : ℤˣ), j)]) lam =
        act (glRoot m) (1, j) nu := by
      rw [wordAct_append_comm, wordAct_append, wordAct_cons, wordAct_nil]
    simp only [List.append_nil, List.nil_append, rungWord, wordAct_nil] at u₁ u₂ w₁ w₂
    simp only [List.cons_append, List.nil_append, wordAct_cons, ← hnu, hr] at u₁ u₂ w₁ w₂
    rw [hv] at u₂
    rw [rungWord, rungWord, wordAct_nil, List.append_nil] at v
    simp only [crossDownPassAt, crossUpPassAt, List.replicate_succ, List.cons_append,
      List.nil_append]
    rw [v, Nat.add_comm f 1] at u₁ u₂
    exact ⟨w₁.mul u₁, u₂.mul w₂⟩

/-- A distant strand through zeros crosses a block by the identity foam, both ways. -/
theorem fromDiagram_farBlock {i q : Fin (m - 1)} {L K : List ℕ} {A : ℕ} (hi : L.length = i) :
    ∀ {r f : ℕ}, IsBounded n lam →
    labels lam = L ++ A :: (r + f) :: (K ++ 0 :: 1 :: R) → (q : ℕ) = i + 2 + K.length →
    A + r ≤ n →
    FromDiagram k n lam ([((1 : ℤˣ), q)] ++ List.replicate r (1, i))
        (List.replicate r (1, i) ++ [((1 : ℤˣ), q)]) 1 ∧
      FromDiagram k n lam (List.replicate r (1, i) ++ [((1 : ℤˣ), q)])
        ([((1 : ℤˣ), q)] ++ List.replicate r (1, i)) 1
  | 0, _, _, _, _, _ => by
    simp only [List.replicate_zero, List.append_nil, List.nil_append]
    exact ⟨.one, .one⟩
  | r + 1, f, h, hd, hq, hA => by
    obtain ⟨ihd, ihu⟩ := fromDiagram_farBlock hi (r := r) (f := 1 + f) h
      (by rw [hd, Nat.add_assoc]) hq (by omega)
    obtain ⟨hw, hb, hl, -⟩ := rungWord_replicate_of_cut hi (r := r) (f := 1 + f) h
      (A := A) (R := K ++ 0 :: 1 :: R) (by rw [hd, Nat.add_assoc]) (by omega)
    set nu := wordAct (act (glRoot m)) (List.replicate r ((1 : ℤˣ), i)) lam with hnu
    have hl' : labels nu = L ++ (A + r) :: (f + 1) :: (K ++ 0 :: (0 + 1) :: R) := by
      rw [hl, Nat.add_comm 1 f]
    have hn : 1 ≤ n := by
      have h₁ := hb (leftUpright i)
      have h₂ := hb (rightUpright i)
      obtain ⟨-, -, e, -⟩ := toNat_of_cut hi hl'
      omega
    obtain ⟨-, bu, lu, -⟩ := rungWord_replicate_of_cut (i := i) hi (r := 1) (f := f) (A := A + r)
      (R := K ++ 0 :: (0 + 1) :: R) hb (by rw [hl', Nat.add_comm f 1]) (by omega)
    obtain ⟨-, bv, lv, -⟩ := rungWord_replicate_of_cut (i := q)
      (L := L ++ (A + r) :: (f + 1) :: K) (by simp; omega) (r := 1) (f := 0) (A := 0) (R := R) hb
      (by rw [hl']; simp) (by omega)
    simp only [List.replicate_one, wordAct_cons, wordAct_nil] at bu bv lu lv
    have cqi : WordBounded n [((1 : ℤˣ), q), (1, i)] nu :=
      ⟨⟨hb, bu⟩, (rungWord_replicate_of_cut (i := q) (L := L ++ (A + r + 1) :: f :: K)
        (by simp; omega) (r := 1) (f := 0) (A := 0) (R := R) bu (by rw [lu]; simp) (by omega)).2.1⟩
    have ciq : WordBounded n [((1 : ℤˣ), i), (1, q)] nu :=
      ⟨⟨hb, bv⟩, (rungWord_replicate_of_cut (i := i) hi (r := 1) (f := f) (A := A + r)
        (R := K ++ 1 :: 0 :: R) bv (by rw [lv, Nat.add_comm f 1]; simp) (by omega)).2.1⟩
    have d₁ := fromDiagram_cross (k := k) cqi ciq
    have d₂ := fromDiagram_cross (k := k) ciq cqi
    have one₁ : crossFarInvFoam k L (A + r) f 0 0 R K = 1 := by
      simp [crossFarInvFoam, placed, pieceCell, FoamPiece.labels, Vertex.labels]
    have one₂ : crossFarFoam k L (A + r) f 0 0 R K = 1 := by
      simp [crossFarFoam, placed, pieceCell, FoamPiece.labels, Vertex.labels]
    rw [crossFoam_farInv_of_cut k hi (by simp; omega) hl', one₁] at d₁
    rw [crossFoam_far_of_cut k hi (by simp; omega) hl', one₂] at d₂
    have w₁ := d₁.whisk [] (List.replicate r ((1 : ℤˣ), i)) hw
      (wordAct_append_comm [((1 : ℤˣ), q)] [((1 : ℤˣ), i)] _)
    have w₂ := d₂.whisk [] (List.replicate r ((1 : ℤˣ), i)) hw
      (wordAct_append_comm [((1 : ℤˣ), i)] [((1 : ℤˣ), q)] _)
    have u₁ := ihd.whisk [((1 : ℤˣ), i)] [] h (wordAct_append_comm _ _ _)
    have u₂ := ihu.whisk [((1 : ℤˣ), i)] [] h (wordAct_append_comm _ _ _)
    simp only [List.append_nil, List.nil_append, List.cons_append, map_one] at u₁ u₂ w₁ w₂
    simp only [List.replicate_succ, List.cons_append, List.nil_append]
    exact ⟨by simpa using w₁.mul u₁, by simpa using u₂.mul w₂⟩

/-- A distant strand that moves through zeros crosses a block by the identity foam. -/
theorem fromDiagram_farMove {i : Fin (m - 1)} {L : List ℕ} {A : ℕ} (hi : L.length = i) :
    ∀ {j : ℕ} {K : List ℕ} {r f : ℕ}, IsBounded n lam →
    labels lam = L ++ A :: (r + f) :: (K ++ 0 :: (List.replicate j 0 ++ 1 :: R)) → A + r ≤ n →
    1 ≤ n →
    FromDiagram k n lam (travelWord m ((i : ℕ) + 2 + K.length) 1 j ++ List.replicate r (1, i))
        (List.replicate r (1, i) ++ travelWord m ((i : ℕ) + 2 + K.length) 1 j) 1 ∧
      FromDiagram k n lam (List.replicate r (1, i) ++ travelWord m ((i : ℕ) + 2 + K.length) 1 j)
        (travelWord m ((i : ℕ) + 2 + K.length) 1 j ++ List.replicate r (1, i)) 1
  | 0, K, r, f, h, hd, hA, _ => by
    have hlt : (i : ℕ) + 2 + K.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    rw [show travelWord m ((i : ℕ) + 2 + K.length) 1 0 =
      [((1 : ℤˣ), (⟨(i : ℕ) + 2 + K.length, hlt⟩ : Fin (m - 1)))] by
        simp [travelWord, blockAt, hlt]]
    exact fromDiagram_farBlock hi h (by simpa using hd) rfl hA
  | j + 1, K, r, f, h, hd, hA, hn => by
    have hlt : (i : ℕ) + 2 + K.length < m - 1 := by
      have e := congrArg List.length hd
      simp [labels] at e
      omega
    set q : Fin (m - 1) := ⟨(i : ℕ) + 2 + K.length, hlt⟩
    obtain ⟨ihd, ihu⟩ := fromDiagram_farMove hi (j := j) (K := K ++ [0]) (r := r) (f := f) h
      (by rw [hd]; simp [List.replicate_succ]) hA hn
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at ihd ihu
    obtain ⟨-, hw, hl, -⟩ := travelWord_spec (n := n) (j := j)
      (P := L ++ A :: (r + f) :: (K ++ [0])) (A := 0) (b := 1) (R := R) h
      (by rw [hd]; simp [List.replicate_succ]) (by omega)
    have e : (L ++ A :: (r + f) :: (K ++ [0])).length = (i : ℕ) + 2 + K.length + 1 := by
      simp
      omega
    rw [e] at hw hl
    set t := travelWord m ((i : ℕ) + 2 + K.length + 1) 1 j with ht
    obtain ⟨fd, fu⟩ := fromDiagram_farBlock (k := k) (q := q) (L := L) (K := K) (A := A)
      (R := List.replicate (j + 1) 0 ++ R) hi (r := r) (f := f) hw.target (by rw [hl]; simp) rfl hA
    have hx : travelWord m ((i : ℕ) + 2 + K.length) 1 (j + 1) = ((1 : ℤˣ), q) :: t := by
      simp [travelWord, blockAt, hlt, q, ht]
    have u₁ := ihd.whisk [((1 : ℤˣ), q)] [] h (wordAct_append_comm _ _ _)
    have u₂ := ihu.whisk [((1 : ℤˣ), q)] [] h (wordAct_append_comm _ _ _)
    have w₁ := fd.whisk [] t hw (wordAct_append_comm _ _ _)
    have w₂ := fu.whisk [] t hw (wordAct_append_comm _ _ _)
    simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc, map_one]
      at u₁ u₂ w₁ w₂
    rw [hx]
    simp only [List.cons_append]
    exact ⟨by simpa using u₁.mul w₁, by simpa using w₂.mul u₂⟩

end FoamCat
