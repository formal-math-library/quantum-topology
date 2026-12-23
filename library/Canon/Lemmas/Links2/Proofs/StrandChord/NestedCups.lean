import Canon.Lemmas.Links2.BracketedBraid.Value
import Canon.Lemmas.Links2.Proofs.Kontsevich.LevelSteps
import Canon.Lemmas.Links2.Proofs.StrandChord.Associator
import Canon.Lemmas.Links2.Proofs.StrandChord.Clusters
import Canon.Lemmas.StrandChord.AssociatorIdentities

/-!
# The values of braids closed by nested cups

The proofs close a braid by nested cups and give it a series of chord diagrams on all strands, the
returning ones and the braided ones, from an associator.  This is the official integral of every
diagram of the braid with the brackets of nested cups above and below: `x ((x ((x x) x)) x)` for
three cups.  The proofs count the braided strands from the right, write the letters of a word from
the bottom to the top and number the strands at the bottom.

## Main statements

* `Published2.Links.NestedCups.integral_eq_letterValue`: the series of a letter.
* `Published2.Links.NestedCups.integral_eq_braidValue`: the series of a word.
-/

open StrandChord StrandChord.CompletedChordAlgebra StrandChord.SlicedPlat
open Published2.Links.BracketedBraid (up braid braid_append IsBraid strandSeries inr_sw_mul_inl
  inr_mul_inl_mul)
open Canon.FiniteType (ChordSeries)
open Canon.FiniteType.CupTree (leftStrand rightStrand innerEmb blockMap outerValue rightPerm
  letterValue)
open Kontsevich.Level.Shape (cabling pair)
open NonAssocWord (substAt)
open Published2.Links.StrandWords
open SemidirectProduct (inl inr)
open StandardForms.AssociatorIndependence (TangleDiagram)
open StrandChord.MonomialCoherence

namespace Published2.Links.NestedCups

/-- The brackets of `n + 1` nested cups. -/
def nest : ℕ → FreeMagma Unit
  | 0 => .of () * .of ()
  | n + 1 => .of () * (nest n * .of ())

theorem length_nest (n : ℕ) : (nest n).length = 2 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 1 + ((nest n).length + 1) = _
    omega

/-- The strands of `n` nested cups from left to right, beginning with the strand `o`: the returning
ones, then the braided ones in the opposite order. -/
def strandAt (N o n : ℕ) (c : Fin N) : Option (Fin (n + n)) :=
  if h : o ≤ c.val ∧ c.val < o + n then some (leftStrand ⟨c - o, by omega⟩)
  else if h : o + n ≤ c.val ∧ c.val < o + 2 * n then
    some (rightStrand ⟨o + 2 * n - 1 - c, by omega⟩)
  else none

/-- The number of a cluster, and none for bare strands. -/
def slot : Fin 4 → Option (Fin 3) := ![some 0, some 1, some 2, none]

/-- The clusters of the strands of nested cups. -/
theorem strandAt_bind_blockMap {N o m : ℕ} (l₀ l₁ r₀ r₁ rest : Fin 4) (c : Fin N) :
    (strandAt N o (m + 2) c).bind (StrandClusters.cluster (blockMap l₀ l₁ r₀ r₁ rest)) =
      if c.val < o then none else if c.val = o then slot l₀ else if c.val = o + 1 then slot l₁
        else if c.val < o + 2 * m + 2 then slot rest else if c.val = o + 2 * m + 2 then slot r₁
        else if c.val = o + 2 * m + 3 then slot r₀ else none := by
  have hs : ∀ x : Fin 4, (Fin.lastCases none some x : Option (Fin 3)) = slot x := by decide
  have hq : ∀ (a b : Fin 4) (q : Fin (m + 2)),
      (Fin.cases a (Fin.cases b fun _ => rest) q : Fin 4) =
        if q.val = 0 then a else if q.val = 1 then b else rest := fun a b q =>
    Fin.cases rfl (fun q => Fin.cases rfl (fun q => by simp) q) q
  unfold strandAt
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;>
    first
    | omega
    | rfl
    | (simp only [Option.bind_some, StrandClusters.cluster, blockMap, leftStrand, rightStrand,
        Fin.addCases_left, Fin.addCases_right, hq, hs]
       congr 1
       split_ifs <;> first | rfl | omega)

theorem strandAt_eq_left {N o n : ℕ} {c : Fin N} {q : Fin n} :
    strandAt N o n c = some (leftStrand q) ↔ c.val = o + q := by
  unfold strandAt
  split_ifs <;> simp [leftStrand, rightStrand, Fin.ext_iff] <;> omega

theorem strandAt_eq_right {N o n : ℕ} {c : Fin N} {q : Fin n} :
    strandAt N o n c = some (rightStrand q) ↔ c.val + q + 1 = o + 2 * n := by
  unfold strandAt
  split_ifs <;> simp [leftStrand, rightStrand, Fin.ext_iff] <;> omega

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Letter

variable {Ψ : ChordSeries R 3} (hΨ : IsAssociator R (chordSeriesEquiv R 3 Ψ))

/-- An associator on clusters of the strands of nested cups. -/
theorem pull_onClusters {N n : ℕ} (s : Fin N → Option (Fin n)) (f : Fin n → Fin 4) :
    pull R s (chordSeriesEquiv R n (ChordSeries.onClusters f Ψ)) =
      (pullU R (fun c => (s c).bind (StrandClusters.cluster f)) hΨ.unit).val := by
  rw [StrandClusters.chordSeriesEquiv_onClusters]
  exact pull_pull R _ _ _

/-- The three words that are moved first, with the two braided strands exchanged. -/
theorem bind_cabling_sw_one {N o m : ℕ} (hN : o + 2 * m + 4 ≤ N) (c : Fin N) :
    (cabling (o + 1) 1 (2 * m + 1) 1 ((sw N (o + 2 * m + 2)).symm c)).bind
        (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) =
      (strandAt N o (m + 2) c).bind (StrandClusters.cluster (blockMap 3 2 1 0 1)) := by
  rw [strandAt_bind_blockMap, sw_symm, cabling, sw_apply (by omega)]
  simp only [slot]
  split_ifs <;> first | omega | rfl

/-- The three words that are moved next, with the two braided strands exchanged. -/
theorem bind_cabling_sw_two {N o m : ℕ} (hN : o + 2 * m + 4 ≤ N) (c : Fin N) :
    (cabling (o + 2) (2 * m) 1 1 ((sw N (o + 2 * m + 2)).symm c)).bind
        (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) =
      (strandAt N o (m + 2) c).bind (StrandClusters.cluster (blockMap 3 3 1 0 2)) := by
  rw [strandAt_bind_blockMap, sw_symm, cabling, sw_apply (by omega)]
  simp only [slot]
  split_ifs <;> first | omega | rfl

theorem bind_blockMap_one {N o m : ℕ} (c : Fin N) :
    (strandAt N o (m + 2) c).bind (StrandClusters.cluster (blockMap 3 0 2 1 1)) =
      cabling (o + 1) 1 (2 * m + 1) 1 c := by
  rw [strandAt_bind_blockMap, cabling]
  simp only [slot]
  split_ifs <;> first | omega | rfl

theorem bind_blockMap_two {N o m : ℕ} (c : Fin N) :
    (strandAt N o (m + 2) c).bind (StrandClusters.cluster (blockMap 3 3 2 1 0)) =
      cabling (o + 2) (2 * m) 1 1 c := by
  rw [strandAt_bind_blockMap, cabling]
  simp only [slot]
  split_ifs <;> first | omega | rfl

/-- The chord between the two outer braided strands. -/
theorem pull_rMatrix_outer {N o m : ℕ} (hN : o + 2 * m + 4 ≤ N) :
    pullU R (strandAt N o (m + 2)) (rMatrix R (rightStrand (0 : Fin (m + 2))) (rightStrand 1)) =
      rPair N (o + 2 * m + 2) := by
  have hs : ∀ (q : Fin (m + 2)) (c : Fin N), strandAt N o (m + 2) c = some (rightStrand q) ↔
      c.val + q.val = o + 2 * m + 3 := fun q c => by
    unfold strandAt
    split_ifs <;> simp [leftStrand, rightStrand, Fin.ext_iff] <;> omega
  have h₀ : ∀ (q : Fin (m + 2)) (a : Fin N), a.val + q.val = o + 2 * m + 3 →
      Finset.univ.filter (fun c => strandAt N o (m + 2) c = some (rightStrand q)) = {a} := by
    intro q a ha
    ext c
    rw [Finset.mem_filter_univ, hs, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : rightStrand (1 : Fin (m + 2)) ≠ rightStrand 0 := by simp [rightStrand]
  rw [LevelSteps.rPair_eq (by omega), ← rMatrix_comm R hne]
  exact pullU_rMatrix_of_filter R _ hne (h₀ 1 ⟨o + 2 * m + 2, by omega⟩ (by simp))
    (h₀ 0 ⟨o + 2 * m + 2 + 1, by omega⟩ (by simp))

/-- The moves of brackets that make a pair of the two outer braided strands. -/
theorem exists_pair_outer {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) (N o m : ℕ) :
    ∃ t v : FreeMagma Unit, t.length = 2 * m + 3 ∧ v.length = 2 * m + 4 ∧
      (v : NonAssocWord Unit) = substAt pair t (2 * m + 2) ∧
      comb h N o (nest (m + 1)) 0 * (comb h N o v 0)⁻¹ =
        (assocAt h N (o + 1) 1 (2 * m + 1) 1)⁻¹ * (assocAt h N (o + 2) (2 * m) 1 1)⁻¹ := by
  let x : FreeMagma Unit := .of ()
  have hx : x.length = 1 := rfl
  have hmul : ∀ a b : FreeMagma Unit, (a * b).length = a.length + b.length := fun _ _ => rfl
  have hs : ∀ (a b : FreeMagma Unit) (i : ℕ),
      substAt pair (a * b) (a.length + i) = a * substAt pair b i := fun a b i =>
    (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
  cases m with
  | zero =>
    refine ⟨x * (x * x), x * (x * (x * x)), rfl, rfl, rfl,
      (comb_mul_left h o x (x * x * x) (x * (x * x)) rfl).trans ?_⟩
    rw [comb_mul_mul, mul_inv_rev, mul_inv_cancel_left, Nat.mul_zero, assocAt_zero, inv_one,
      mul_one]
    rfl
  | succ m =>
    have hl := length_nest m
    refine ⟨x * (x * (nest m * x)), x * (x * (nest m * (x * x))), ?_, ?_, ?_, ?_⟩
    · simp only [hmul, hx]
      omega
    · simp only [hmul, hx]
      omega
    · have e : 2 * (m + 1) + 2 = x.length + (x.length + ((nest m).length + 0)) := by
        omega
      rw [e, hs, hs, hs]
      rfl
    · have h1 : (nest m * x).length = 2 * (m + 1) + 1 := by rw [hmul]; omega
      have h2 : (nest m).length = 2 * (m + 1) := by omega
      refine (comb_mul_left h o x (x * (nest m * x) * x) (x * (nest m * (x * x))) ?_).trans ?_
      · simp only [hmul]
        omega
      rw [← inv_mul_eq_iff_eq_mul.2 (comb_mul_mul h (o + x.length) x (nest m * x) x), mul_assoc,
        comb_mul_left h (o + x.length) x (nest m * x * x) (nest m * (x * x)) (by
          simp only [hmul]; omega), comb_mul_mul, mul_inv_rev, mul_inv_cancel_left, h1, h2]
      rfl

/-- The series of the letter that exchanges the two outer braided strands. -/
theorem pull_outerValue (N o m : ℕ) (hN : o + 2 * m + 4 ≤ N) (b : Bool)
    {g : (CompletedChordAlgebra R (Fin N))ˣ}
    (hg : g = (assocAt hΨ N (o + 1) 1 (2 * m + 1) 1)⁻¹ * (assocAt hΨ N (o + 2) (2 * m) 1 1)⁻¹) :
    pull R (strandAt N o (m + 2)) (chordSeriesEquiv R _ (outerValue (m := m) Ψ b)) =
      (permAut R (Fin N) (sw N (o + 2 * m + 2)) g *
        (if b then rPair N (o + 2 * m + 2) else (rPair N (o + 2 * m + 2))⁻¹) * g⁻¹).val := by
  have h₁ : pullU R (fun c => (strandAt N o (m + 2) c).bind
      (StrandClusters.cluster (blockMap 3 2 1 0 1))) hΨ.unit = permAut R (Fin N)
        (sw N (o + 2 * m + 2)) (assocAt hΨ N (o + 1) 1 (2 * m + 1) 1)⁻¹ := by
    rw [map_inv, assocAt, permAut_pullU]
    exact hΨ.pullU_skew _ _ fun c => bind_cabling_sw_one hN c
  have h₂ : pullU R (fun c => (strandAt N o (m + 2) c).bind
      (StrandClusters.cluster (blockMap 3 3 1 0 2))) hΨ.unit = permAut R (Fin N)
        (sw N (o + 2 * m + 2)) (assocAt hΨ N (o + 2) (2 * m) 1 1)⁻¹ := by
    rw [map_inv, assocAt, permAut_pullU]
    exact hΨ.pullU_skew _ _ fun c => bind_cabling_sw_two hN c
  have hr : pull R (strandAt N o (m + 2)) (chordSeriesEquiv R _
      (if b then ChordSeries.expHalfChord (rightStrand (0 : Fin (m + 2))) (rightStrand 1)
        else ChordSeries.expNegHalfChord (rightStrand 0) (rightStrand 1))) =
      (if b then rPair N (o + 2 * m + 2) else (rPair N (o + 2 * m + 2))⁻¹ :
        (CompletedChordAlgebra R (Fin N))ˣ).val := by
    cases b
    · rw [← pull_rMatrix_outer hN, ← map_inv]
      exact congrArg _ (chordSeriesEquiv_expNegHalfChord _ _)
    · rw [← pull_rMatrix_outer hN]
      exact congrArg _ (chordSeriesEquiv_expHalfChord _ _)
  rw [outerValue, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    pull_onClusters hΨ, pull_onClusters hΨ, pull_onClusters hΨ, pull_onClusters hΨ, hr, h₁, h₂,
    funext bind_blockMap_one, funext bind_blockMap_two, hg, mul_inv_rev, inv_inv, inv_inv, map_mul]
  simp only [← Units.val_mul, mul_assoc]
  rfl

/-- The strands of the inner cups. -/
theorem strandAt_bind_innerEmb (N o n : ℕ) (c : Fin N) :
    (strandAt N o (n + 1) c).bind (Function.partialInv (innerEmb n)) = strandAt N (o + 1) n c := by
  ext x
  have hx : ∀ s, Function.partialInv (innerEmb n) s = some x ↔ innerEmb n x = s := fun s =>
    (innerEmb n).injective.isPartialInv x s
  simp only [Option.bind_eq_some_iff, hx]
  induction x using Fin.addCases with
  | left q =>
    show (∃ s, _ ∧ innerEmb n (leftStrand q) = s) ↔ _ = some (leftStrand q)
    rw [Canon.FiniteType.CupTree.innerEmb_leftStrand, strandAt_eq_left]
    simp only [exists_eq_right', strandAt_eq_left, Fin.val_succ]
    omega
  | right q =>
    show (∃ s, _ ∧ innerEmb n (rightStrand q) = s) ↔ _ = some (rightStrand q)
    rw [Canon.FiniteType.CupTree.innerEmb_rightStrand, strandAt_eq_right]
    simp only [exists_eq_right', strandAt_eq_right, Fin.val_succ]
    omega

/-- The series of a letter for strands among `N`: the brackets are moved to others `v` in which the
two strands form a pair, the strands cross, and the brackets are moved back. -/
theorem exists_pull_letterValue (N : ℕ) (b : Bool) (m : ℕ) : ∀ (o : ℕ) (_ : o + 2 * m + 4 ≤ N)
    (i : Fin (m + 1)), ∃ t v : FreeMagma Unit, t.length = 2 * m + 3 ∧ v.length = 2 * m + 4 ∧
      (v : NonAssocWord Unit) = substAt pair t (2 * m + 2 - i) ∧
      ∀ g, g = comb hΨ N o (nest (m + 1)) 0 * (comb hΨ N o v 0)⁻¹ →
        pull R (strandAt N o (m + 2)) (chordSeriesEquiv R _ (letterValue (n := m + 2) Ψ i b)) =
          (permAut R (Fin N) (sw N (o + 2 * m + 2 - i)) g *
            (if b then rPair N (o + 2 * m + 2 - i) else (rPair N (o + 2 * m + 2 - i))⁻¹) *
            g⁻¹).val := by
  induction m with
  | zero =>
    intro o hN i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨t, v, ht, hv, hp, h⟩ := exists_pair_outer hΨ N o 0
    exact ⟨t, v, ht, hv, hp, fun g hg => pull_outerValue hΨ N o 0 hN b (hg.trans h)⟩
  | succ m ih =>
    intro o hN i
    induction i using Fin.cases with
    | zero =>
      obtain ⟨t, v, ht, hv, hp, h⟩ := exists_pair_outer hΨ N o (m + 1)
      exact ⟨t, v, ht, hv, hp, fun g hg => pull_outerValue hΨ N o (m + 1) hN b (hg.trans h)⟩
    | succ i =>
      obtain ⟨t, v, ht, hv, hp, h⟩ := ih (o + 1) (by omega) i
      refine ⟨.of () * (t * .of ()), .of () * (v * .of ()), ?_, ?_, ?_, fun g hg => ?_⟩
      · show 1 + (t.length + 1) = _
        omega
      · show 1 + (v.length + 1) = _
        omega
      · have hi : 2 * (m + 1) + 2 - i.succ.val = 1 + (2 * m + 2 - i) := by
          rw [Fin.val_succ]
          omega
        rw [hi]
        refine Eq.trans ?_ (if_neg (by simp)).symm
        rw [show 1 + (2 * m + 2 - i.val) - (FreeMagma.of () : FreeMagma Unit).length = 2 * m + 2 - i
          from Nat.add_sub_cancel_left ..]
        refine (congrArg (fun w => NonAssocWord.of () * (w * NonAssocWord.of ())) hp).trans
          (congrArg (NonAssocWord.of () * ·) (if_pos (by omega)).symm)
      · have hj : o + 2 * (m + 1) + 2 - i.succ.val = o + 1 + 2 * m + 2 - i := by
          rw [Fin.val_succ]
          omega
        have he := h g <| hg.trans <| (comb_mul_left hΨ o (.of ()) (nest (m + 1) * .of ())
          (v * .of ()) (congrArg (· + 1) (by rw [length_nest, hv]; omega))).trans
          (comb_mul_right hΨ _ _ _ _ (by rw [length_nest, hv]; omega))
        rw [hj, ← he, ← funext (strandAt_bind_innerEmb N o (m + 2)), ← pull_pull]
        exact congrArg _ (chordSeriesEquiv_extendStrands (innerEmb (m + 2))
          (Function.partialInv_left (innerEmb (m + 2)).injective)
          (fun j s => ((innerEmb (m + 2)).injective.isPartialInv s j).1) _)

variable (m : ℕ)

/-- The strands of `m + 1` nested cups from left to right. -/
def strandEquiv : Fin (nest m).length ≃ Fin ((m + 1) + (m + 1)) :=
  (finCongr ((length_nest m).trans (by omega))).trans
    (finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr Fin.revPerm).trans finSumFinEquiv))

theorem strandAt_zero :
    strandAt (nest m).length 0 (m + 1) = fun c => some (strandEquiv m c) := by
  ext1 c
  obtain ⟨x, rfl⟩ := (strandEquiv m).symm.surjective c
  rw [Equiv.apply_symm_apply]
  induction x using Fin.addCases with
  | left q =>
    refine strandAt_eq_left.2 ?_
    simp [strandEquiv]
  | right q =>
    refine strandAt_eq_right.2 ?_
    simp [strandEquiv, -Fin.natAdd_eq_addNat]
    omega

variable {m}

/-- The letters of the proofs count the braided strands from the right. -/
def letter (m : ℕ) (a : Fin (m + 1 - 1) × Bool) : ℕ × Bool := (2 * m - a.1, a.2)

/-- **The series of a letter**, with the exchange of its strands, is the value of the letter under
the official representation of the braid group, up to the brackets. -/
theorem exists_letterValue (a : Fin (m + 1 - 1) × Bool) :
    ∃ y : (CompletedChordAlgebra R (Fin (nest m).length))ˣ,
      pull R (fun c => some (strandEquiv m c)) (chordSeriesEquiv R _ (letterValue Ψ a.1 a.2)) =
        y.val ∧
      inr (sw _ (2 * m - a.1)) * inl y = inl (comb hΨ _ 0 (nest m) 0) *
        braidRep hΨ _ (braid _ [letter m a]) * (inl (comb hΨ _ 0 (nest m) 0))⁻¹ := by
  obtain _ | m := m
  · exact a.1.elim0
  have hl := length_nest (m + 1)
  obtain ⟨t, v, ht, -, hp, h⟩ :=
    exists_pull_letterValue hΨ (nest (m + 1)).length a.2 m 0 (by omega) a.1
  have hj : 0 + 2 * m + 2 - a.1.val = 2 * (m + 1) - a.1 := by omega
  rw [← strandAt_zero]
  refine ⟨_, h _ rfl, ?_⟩
  rw [hj]
  refine inr_sw_mul_inl hΨ a.2 (t := t) (by omega) (by omega) ?_
  rw [show 2 * (m + 1) - a.1.val = 2 * m + 2 - a.1 by omega, ← hp]
  exact inv_mul_cancel_right _ _

/-- The renaming of the braided strands of a letter. -/
theorem strandAt_bind_rightPerm (a : Fin (m + 1 - 1) × Bool) (c : Fin (nest m).length) :
    ((strandAt (nest m).length 0 (m + 1) c).bind fun s => some ((rightPerm
        (Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1))).symm s)) =
      strandAt (nest m).length 0 (m + 1) ((sw (nest m).length (2 * m - a.1)).symm c) := by
  have hl := length_nest m
  have hj := sw_apply (N := (nest m).length) (i := 2 * m - a.1) (by omega) c
  rw [sw_symm]
  ext x
  simp only [Option.bind_eq_some_iff, Option.some_inj, Equiv.symm_apply_eq, exists_eq_right]
  induction x using Fin.addCases with
  | left q =>
    show _ = some (rightPerm _ (leftStrand q)) ↔ _ = some (leftStrand q)
    rw [Canon.FiniteType.CupTree.rightPerm_leftStrand, strandAt_eq_left, strandAt_eq_left, hj]
    split_ifs <;> omega
  | right q =>
    show _ = some (rightPerm _ (rightStrand q)) ↔ _ = some (rightStrand q)
    have hq : (Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1) q).val =
        if q.val = a.1.val then a.1.val + 1 else
          if q.val = a.1.val + 1 then a.1.val else q.val := by
      rw [Equiv.swap_apply_def]
      simp only [Fin.ext_iff, apply_ite Fin.val]
      rfl
    rw [Canon.FiniteType.CupTree.rightPerm_rightStrand, strandAt_eq_right, strandAt_eq_right, hj,
      hq]
    split_ifs <;> omega

omit [Algebra ℚ R] in
/-- A renaming of the braided strands. -/
theorem pull_permuteStrands (a : Fin (m + 1 - 1) × Bool)
    (x : ChordSeries R ((m + 1) + (m + 1))) :
    pull R (fun c => some (strandEquiv m c)) (chordSeriesEquiv R _ (ChordSeries.permuteStrands
        (rightPerm (Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1))) x)) =
      permute R (sw (nest m).length (2 * m - a.1))
        (pull R (fun c => some (strandEquiv m c)) (chordSeriesEquiv R _ x)) := by
  rw [← strandAt_zero, chordSeriesEquiv_permuteStrands, permute, permute, pull_pull, pull_pull]
  exact congrArg (fun g => pull R g _) (funext (strandAt_bind_rightPerm a))

/-- **The series of a word**, with the permutation of its strands, is the value of the word under
the official representation of the braid group, up to the brackets. -/
theorem exists_braidValue (l : List (Fin (m + 1 - 1) × Bool)) :
    ∃ (s : Equiv.Perm (Fin (nest m).length))
      (y : (CompletedChordAlgebra R (Fin (nest m).length))ˣ),
      pull R (fun c => some (strandEquiv m c))
        (chordSeriesEquiv R _ (Canon.FiniteType.CupTree.braidValue Ψ l)) = y.val ∧
      inr s * inl y = inl (comb hΨ _ 0 (nest m) 0) *
        braidRep hΨ _ (braid _ (l.map (letter m)).reverse) * (inl (comb hΨ _ 0 (nest m) 0))⁻¹ := by
  induction l with
  | nil =>
    refine ⟨1, 1, ?_, by simp [braid]⟩
    show pull R _ (chordSeriesEquiv R _ 1) = 1
    rw [map_one, map_one]
  | cons a l ih =>
    obtain ⟨s, y, hy, hs⟩ := ih
    obtain ⟨z, hz, hz'⟩ := exists_letterValue hΨ a
    refine ⟨_, _, ?_, (inr_mul_inl_mul hs hz').trans ?_⟩
    · rw [Canon.FiniteType.CupTree.braidValue, map_mul, map_mul, pull_permuteStrands, hy, hz,
        Equiv.Perm.inv_def, sw_symm]
      rfl
    · rw [← map_mul, ← braid_append]
      simp

include hΨ in
/-- **The series of a letter** in nested cups is the official integral of every diagram of the
letter with the brackets of the cups above and below. -/
theorem integral_eq_letterValue (a : Fin (m + 1 - 1) × Bool)
    {T : TangleDiagram (up (nest m)) (up (nest m)) (nest m).length 0}
    (hT : IsBraid T [letter m a]) :
    T.integral (chordSeriesEquiv R 3 Ψ) =
      strandSeries R _ (pull R (fun c => some (strandEquiv m c))
        (chordSeriesEquiv R _ (letterValue Ψ a.1 a.2))) := by
  obtain ⟨y, hy, hs⟩ := exists_letterValue hΨ a
  rw [hy]
  exact hT.integral_eq rfl hΨ hs

include hΨ in
/-- **The series of a braid** closed by nested cups is the official integral of every diagram of the
braid with the brackets of the cups above and below. -/
theorem integral_eq_braidValue (l : List (Fin (m + 1 - 1) × Bool))
    {T : TangleDiagram (up (nest m)) (up (nest m)) (nest m).length 0}
    (hT : IsBraid T (l.map (letter m)).reverse) :
    T.integral (chordSeriesEquiv R 3 Ψ) =
      strandSeries R _ (pull R (fun c => some (strandEquiv m c))
        (chordSeriesEquiv R _ (Canon.FiniteType.CupTree.braidValue Ψ l))) := by
  obtain ⟨s, y, hy, hs⟩ := exists_braidValue hΨ l
  rw [hy]
  exact hT.integral_eq rfl hΨ hs

end Letter

end Published2.Links.NestedCups
