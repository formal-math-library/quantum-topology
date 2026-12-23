/-
Every combinatorial defect data of dimension three is the data of a reading.
-/
import Canon.DefectTQFT.Gray.Reading
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.DefectTQFT.Gray.Realise.PairChart
import Canon.Lemmas.FurtherTheory.DefectTQFT.CircleFold

/-!
# Realising combinatorial defect data by spheres

Three label sets with source, target and folding maps determine spheres: a negative and a positive
point around every surface and a circle with the word of the folding map around every line. The
defect data with these spheres are read with the given maps.

## Main definitions

* `FurtherTheory.GrayRealise.data E`: the defect data with the spheres of `E`.
* `FurtherTheory.GrayRealise.reading E`: their reading.

## Main results

* `FurtherTheory.GrayRealise.reading_data`: the data of that reading are `E`.
* `FurtherTheory.GrayRealise.data_eq`: all readings of defect data have the same data.
-/

noncomputable section

universe u

namespace FurtherTheory.GrayRealise

open DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory.DefectFold (circleOrder word_circleOrder)

variable {L : Fin 4 → Type u}

section Circle

variable {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3)

/-- A circle whose walls separate its regions is coloured. -/
theorem isColoured_circleOrder (src tgt : L 2 → L 3)
    (hside : ∀ i : Fin n,
      region ((i + n - 1) % n) =
          (if (wall i).2 = 1 then src (wall i).1 else tgt (wall i).1) ∧
        region i = (if (wall i).2 = 1 then tgt (wall i).1 else src (wall i).1)) :
    (circleOrder wall region).IsColoured src tgt := fun i => by
  have hN : circleSize n = 3 * max n 1 := rfl
  have h3 := three_le_circleSize n
  have hpos : 0 < circleSize n := by omega
  set v := (i + 1) % circleSize n with hv
  have hvlt : v < circleSize n := Nat.mod_lt _ hpos
  have hprev : i % circleSize n = (v + circleSize n - 1) % circleSize n := by
    rw [show v + circleSize n - 1 = v + (circleSize n - 1) by omega, hv, Nat.mod_add_mod,
      show i + 1 + (circleSize n - 1) = i + circleSize n by omega, Nat.add_mod_right]
  have hlab := circleLabel_singleton wall region hvlt
  have e1 : circleLabel wall region {i % circleSize n, v} =
      some ⟨3, region (i % circleSize n / 3)⟩ := by
    have := circleLabel_edge wall region (Nat.mod_lt i hpos)
    rwa [Nat.mod_add_mod] at this
  have e2 : circleLabel wall region {v, (i + 2) % circleSize n} = some ⟨3, region (v / 3)⟩ := by
    have := circleLabel_edge wall region hvlt
    rwa [hv, Nat.mod_add_mod] at this
  by_cases hw : v / 3 < n ∧ v % 3 = 0
  · obtain ⟨hs1, hs2⟩ := hside ⟨v / 3, hw.1⟩
    have hbefore : i % circleSize n / 3 = (v / 3 + n - 1) % n := by
      rw [hprev, hN, max_eq_left (by omega)]
      rw [hN, max_eq_left (by omega)] at hvlt
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · rw [h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show v + 3 * n - 1 = v - 1 + 3 * n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show v / 3 + n - 1 = (v - 1) / 3 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine .inr ⟨(wall ⟨v / 3, hw.1⟩).1,
      hlab.trans (by rw [circleVertexLabel, dif_pos hw]), e1.trans ?_, e2.trans ?_⟩ <;>
        simp only [circleOrder, ← hv, isTop_circleSphere_wall wall region hvlt hw]
    · rw [hbefore]
      exact congrArg (fun r => some (⟨3, r⟩ : Σ j, L j)) hs1
    · exact congrArg (fun r => some (⟨3, r⟩ : Σ j, L j)) hs2
  · have hsame : i % circleSize n / 3 = v / 3 := by
      rw [hprev, hN]
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · have hn : n = 0 := by
          by_contra hne
          exact hw ⟨by rw [h0]; omega, by rw [h0]⟩
        subst hn
        simp [h0]
      · have hv3 : v % 3 ≠ 0 := fun h => by
          rw [hN] at hvlt
          exact hw ⟨by omega, h⟩
        rw [hN] at hvlt
        rw [show v + 3 * max n 1 - 1 = v - 1 + 3 * max n 1 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
    exact .inl ⟨region (v / 3), hlab.trans (by rw [circleVertexLabel, dif_neg hw]),
      e1.trans (by rw [hsame]), e2⟩

end Circle

section Word

variable (src tgt : L 2 → L 3) (a : L 3) (l : List (L 2 × ℤˣ))

/-- The walls of the circle with the word `l`. -/
def wordWall (i : Fin l.length) : L 2 × ℤˣ :=
  ((l[i.rev.val]).1, -(l[i.rev.val]).2)

/-- The regions of the circle with the word `l`, and `a` without letters. -/
def wordRegion (j : ℕ) : L 3 :=
  if h : 0 < l.length then
    DefectData₃.signedEnd src tgt (l[l.length - 1 - j % l.length]'(by omega))
  else a

/-- The circle around a line with the word `l`. -/
def wordCircle : StratifiedComplex L 2 :=
  circleSphere (wordWall l) (wordRegion src tgt a l)

variable {src tgt a l}
  (hl : ∀ (j : ℕ) (hj : j < l.length),
    DefectData₃.signedEnd src tgt (l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))) =
      DefectData₃.signedEnd tgt src l[j])

include hl in
/-- The walls separate the regions of a composable word. -/
theorem wordWall_sides (i : Fin l.length) :
    wordRegion src tgt a l ((i + l.length - 1) % l.length) =
        (if (wordWall l i).2 = 1 then src (wordWall l i).1 else tgt (wordWall l i).1) ∧
      wordRegion src tgt a l i =
        (if (wordWall l i).2 = 1 then tgt (wordWall l i).1 else src (wordWall l i).1) := by
  have hn : 0 < l.length := i.pos
  have hi := i.isLt
  have hidx : l.length - 1 - (i + l.length - 1) % l.length % l.length =
      (l.length - 1 - i + 1) % l.length := by
    rw [Nat.mod_mod]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
        show l.length - 1 - 0 + 1 = l.length by omega, Nat.mod_self, Nat.sub_self]
    · rw [show (i : ℕ) + l.length - 1 = i - 1 + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  constructor
  · simp only [wordRegion, dif_pos hn, hidx]
    rw [hl _ (by omega)]
    simp only [wordWall, Fin.val_rev, show l.length - ((i : ℕ) + 1) = l.length - 1 - i by omega]
    generalize l[l.length - 1 - (i : ℕ)] = w
    rcases Int.units_eq_one_or w.2 with h | h <;> simp [DefectData₃.signedEnd, h]
  · simp only [wordRegion, dif_pos hn, Nat.mod_eq_of_lt hi, wordWall, Fin.val_rev,
      show l.length - ((i : ℕ) + 1) = l.length - 1 - i by omega]
    generalize l[l.length - 1 - (i : ℕ)] = w
    rcases Int.units_eq_one_or w.2 with h | h <;> simp [DefectData₃.signedEnd, h]

include hl in
/-- The circle of a composable word has a chart on the picture of that word. -/
theorem nonempty_chart_wordCircle :
    Nonempty ((wordCircle src tgt a l).PictureIso middleSquare (circleMark src tgt a l)
      fun q => [cubeOutward q, Pi.single 2 1]) := by
  obtain ⟨a', ha', -, hc⟩ := (circleOrder (wordWall l) (wordRegion src tgt a l)).exists_chart
    (isColoured_circleOrder _ _ src tgt (wordWall_sides hl))
  have hword : (circleOrder (wordWall l) (wordRegion src tgt a l)).word = l := by
    rw [word_circleOrder]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, wordWall, Fin.val_rev,
      neg_neg, show l.length - (l.length - 1 - j + 1) = j by omega]
  rw [hword] at hc
  rwa [circleMark_congr (a := a) (a' := a')]
  rintro rfl
  simpa [circleOrder, circleSphere, circleLabel, circleSize, wordRegion, Finset.pair_comm]
    using ha'

end Word

section Data

variable (E : DefectData₃.{u})

/-- Every line has a bulk and a composable word giving its fold. -/
theorem exists_word (X : E.D1) :
    ∃ p : E.D3 × List (E.D2 × ℤˣ), E.fold X = (if p.2 = [] then .inl p.1 else .inr ↑p.2) ∧
      ∀ (j : ℕ) (hj : j < p.2.length),
        DefectData₃.signedEnd E.source E.target (p.2[(j + 1) % p.2.length]'(Nat.mod_lt _
          (by omega))) = DefectData₃.signedEnd E.target E.source p.2[j] := by
  rcases hX : E.fold X with a | c
  · exact ⟨(a, []), by simp, fun j hj => absurd hj (by simp)⟩
  obtain ⟨hne, hch⟩ := E.fold_chain X c hX
  induction c using Cycle.induction_on with
  | nil => exact absurd rfl hne
  | cons x m _ =>
    refine ⟨(E.source x.1, x :: m), by simp, fun j hj => ?_⟩
    rw [Cycle.chain_coe_cons, List.isChain_iff_getElem] at hch
    have hj' : j < m.length + 1 := by simpa using hj
    have h := hch j (by simp; omega)
    have hcat : ∀ k (hk : k < (x :: (m ++ [x])).length) (hk' : k < (x :: m).length),
        (x :: (m ++ [x]))[k] = (x :: m)[k] := fun k hk hk' => by
      simp only [← List.cons_append]
      exact List.getElem_append_left _
    rw [hcat j _ hj] at h
    simp only [List.length_cons]
    rcases Nat.lt_or_ge (j + 1) (m.length + 1) with hlt | hge
    · simp only [Nat.mod_eq_of_lt hlt]
      rw [← hcat (j + 1) (by simp; omega) (by simpa using hlt)]
      exact h
    · obtain rfl : j = m.length := by omega
      simp only [Nat.mod_self, List.getElem_cons_zero]
      simpa using h

/-- The bulk beside a line. -/
def bulk (X : E.D1) : E.D3 :=
  (exists_word E X).choose.1

/-- The word around a line. -/
def word (X : E.D1) : List (E.D2 × ℤˣ) :=
  (exists_word E X).choose.2

/-- The labels of `E` by dimension, without points. -/
abbrev Labels : Fin 4 → Type u
  | 3 => E.D3
  | 2 => E.D2
  | 1 => E.D1
  | _ => PEmpty

/-- The spheres of `E`. -/
def sphere : ∀ i : Fin 3, Labels E i.castSucc → ℤˣ → Class (Labels E) (i + 1)
  | 2, y, ε => if ε = 1 then Class.mk (twoPointSphere (E.source y) (E.target y))
      else (Class.mk (twoPointSphere (E.source y) (E.target y))).reverse
  | 1, X, ε =>
      if ε = 1 then Class.mk (wordCircle (L := Labels E) E.source E.target (bulk E X) (word E X))
      else
        (Class.mk (wordCircle (L := Labels E) E.source E.target (bulk E X) (word E X))).reverse
  | 0, x, _ => x.elim

/-- The circle around a line of `E` is a decorated sphere. -/
theorem isDefectSphere_wordCircle (X : E.D1) :
    IsDefectSphere (sphere E) (i := 1)
      (wordCircle (L := Labels E) E.source E.target (bulk E X) (word E X)) :=
  isDefectSphere_circleSphere (L := Labels E) (sphere E) E.source E.target (fun _ => rfl)
    (wordWall_sides (L := Labels E) (exists_word E X).choose_spec.2)

/-- The defect data with the spheres of `E`. -/
def data : DefectTQFT.DefectData.{u} 3 where
  Label := Labels E
  adjacency := sphere E
  adjacency_neg
    | 1, _ => rfl
    | 2, _ => rfl
    | 0, x => x.elim
  exists_isDefectSphere
    | 1, X, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_wordCircle E X⟩
      · exact ⟨_, rfl, (isDefectSphere_wordCircle E X).reverse⟩
    | 2, y, ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_twoPointSphere (sphere E) (E.source y) (E.target y)⟩
      · exact ⟨_, rfl,
          (isDefectSphere_twoPointSphere (sphere E) (E.source y) (E.target y)).reverse⟩
    | 0, x, _ => x.elim

/-- The reading of the spheres of `E` by its own maps. -/
def reading : AdjacencyReading (data E) where
  source := E.source
  target := E.target
  fold := E.fold
  fold_chain := E.fold_chain
  surface_sphere y := ⟨twoPointSphere (E.source y) (E.target y), rfl,
    (isSignedPair_twoPointSphere _ _).nonempty_chart⟩
  line_sphere X := ⟨wordCircle (L := Labels E) E.source E.target (bulk E X) (word E X), rfl,
    bulk E X, word E X, (exists_word E X).choose_spec.1,
    nonempty_chart_wordCircle (L := Labels E) (exists_word E X).choose_spec.2⟩

/-- Combinatorial defect data are the data of the reading of their spheres. -/
theorem reading_data : (reading E).data = E :=
  rfl

end Data

/-- A pair of points determines which region is at its negative and which at its positive point. -/
theorem twoPointSphere_inj {a b a' b' : L 3}
    (h : Class.mk (twoPointSphere a b) = Class.mk (twoPointSphere a' b')) : a = a' ∧ b = b' := by
  have h₁ := (isSignedPair_twoPointSphere a b).of_equivalent (class_mk_eq_mk_iff.1 h)
  have key : ∀ σ : ℤˣ, (if σ = 1 then b else a) = (if σ = 1 then b' else a') := fun σ => by
    obtain ⟨v, hv, ho, -⟩ := h₁ σ
    have hmem : v ∈ (twoPointSphere a' b').vertices :=
      mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hv⟩)
    have := (isSignedPair_twoPointSphere a' b').label_eq hmem
    rw [hv, ho] at this
    simpa using this
  exact ⟨by simpa using key (-1), by simpa using key 1⟩

/-- All readings of defect data have the same data. -/
theorem data_eq {D : DefectTQFT.DefectData.{u} 3} (A B : AdjacencyReading D) :
    A.data = B.data := by
  have h := fun y => twoPointSphere_inj
    ((A.adjacency_surface y).symm.trans (B.adjacency_surface y))
  have hs : A.source = B.source := funext fun y => (h y).1
  have ht : A.target = B.target := funext fun y => (h y).2
  have hf : A.fold = B.fold := funext fun X => A.fold_eq B X
  cases A
  cases B
  cases hs
  cases ht
  cases hf
  rfl

end FurtherTheory.GrayRealise

end
