/-
The weights along the layers of a coloured diagram at a stage that fits it.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Link.LadderWord

/-!
# The weights along the layers of a diagram

At a stage that fits a layer the weight after the layer is the weight before it changed by the
letters of the word of the layer, and reflected at a crossing.

* `FoamCat.stageWeight_cup`, `FoamCat.stageWeight_cap`: cups and caps.
* `FoamCat.stageWeight_cross`: crossings.
-/

namespace FoamCat

variable {n s m : ℕ}

/-- A letter that is defined on a sequence of `m` labels changes their weight by its root. -/
theorem weight_of_rungLabels {e : ℤˣ × ℕ × ℕ} {l l' : List ℕ} (hl : l.length = m)
    (h : rungLabels n e l = some l') :
    (fun i : Fin m => ((l'.getD i 0 : ℕ) : ℤ)) =
        (fun i : Fin m => ((l.getD i 0 : ℕ) : ℤ)) +
          QuantumGroup.Udot.wtDiv (glRoot m) (nodeWord m [e]) ∧
      l'.length = m := by
  obtain ⟨σ, j, r⟩ := e
  unfold rungLabels at h
  split at h
  · rename_i a b ha hb
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hb
    simp only at hj hj' h
    have hjm : j < m - 1 := by omega
    simp only [nodeWord, List.filterMap_cons, List.filterMap_nil, dif_pos hjm,
      QuantumGroup.Udot.wtDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp only [if_true, show ¬ (-1 : ℤˣ) = 1 by decide, if_false] at h <;>
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      (subst h; refine ⟨funext fun i => ?_, by simp [hl]⟩) <;>
      (have hi : (i : ℕ) < l.length := hl ▸ i.isLt
       rcases eq_or_ne (i : ℕ) j with rfl | hij
       · simp [QuantumGroup.ReductiveDatum.gl, glRoot, List.getD_eq_getElem?_getD,
           Fin.ext_iff, hi] <;> omega
       rcases eq_or_ne (i : ℕ) (j + 1) with hij' | hij'
       · simp [QuantumGroup.ReductiveDatum.gl, glRoot, List.getD_eq_getElem?_getD, Pi.single_apply,
           Fin.ext_iff, hij', hj'] <;> omega
       · simp [QuantumGroup.ReductiveDatum.gl, glRoot, List.getD_eq_getElem?_getD, 
           Fin.ext_iff, hij, hij', hij.symm, hij'.symm])
  · exact absurd h (by simp)

/-- A word that is defined on a sequence of `m` labels changes their weight by its roots. -/
theorem weight_of_wordLabels : ∀ {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}, l.length = m →
    wordLabels n w l = some l' →
    (fun i : Fin m => ((l'.getD i 0 : ℕ) : ℤ)) =
        (fun i : Fin m => ((l.getD i 0 : ℕ) : ℤ)) +
          QuantumGroup.Udot.wtDiv (glRoot m) (nodeWord m w) ∧
      l'.length = m
  | [], l, l', hl, h => by
    obtain rfl : l = l' := by simpa using h
    simp [nodeWord, QuantumGroup.Udot.wtDiv, hl]
  | e :: w, l, l', hl, h => by
    rw [wordLabels_cons] at h
    obtain ⟨l₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e₁, hl₁⟩ := weight_of_wordLabels hl h₁
    obtain ⟨e₂, hl₂⟩ := weight_of_rungLabels hl₁ h₂
    refine ⟨?_, hl₂⟩
    have : nodeWord m (e :: w) = nodeWord m [e] ++ nodeWord m w := by
      rw [nodeWord, nodeWord, nodeWord, ← List.filterMap_append]
      rfl
    rw [e₂, e₁, this]
    simp [QuantumGroup.Udot.wtDiv]
    abel

/-- At a stage that fits a word of even length its object has `2 * s` labels. -/
theorem length_stageObject {u : List (Strand n)} (he : Even u.length) (hu : u.length ≤ 2 * s) :
    (stageObject s u).length = 2 * s := by
  obtain ⟨t, ht⟩ := he
  simp [stageObject]
  omega

/-- The weight after a cup is that before it changed by the roots of its word. -/
theorem stageWeight_cup (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 2 ≤ 2 * s) :
    stageWeight s (p ++ q) +
        QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (cupWord s p x q)) =
      stageWeight s (p ++ [x, x.reverse] ++ q) :=
  (weight_of_wordLabels (length_stageObject (by simpa using he) (by simp; omega))
    (wordLabels_cupWord s p x q (by omega))).1.symm

/-- The weight after a cap is that before it changed by the roots of its word. -/
theorem stageWeight_cap (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 2 ≤ 2 * s) :
    stageWeight s (p ++ [x.reverse, x] ++ q) +
        QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (capWord s p x q)) =
      stageWeight s (p ++ q) :=
  (weight_of_wordLabels (length_stageObject
    (by obtain ⟨t, ht⟩ := he; exact ⟨t + 1, by simp; omega⟩) (by simp; omega))
    (wordLabels_capWord s p x q (by omega))).1.symm

/-- The weight after a crossing is the reflection of that before it. -/
theorem stageWeight_cross (p : List (Strand n)) (x y : Strand n) (q : List (Strand n))
    (hp : p.length < 2 * s - 1) :
    stageWeight s (p ++ [x, y] ++ q) -
        (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot ⟨p.length, hp⟩
            (stageWeight s (p ++ [x, y] ++ q)) • glRoot (2 * s) ⟨p.length, hp⟩ =
      stageWeight s (p ++ [y, x] ++ q) := by
  funext i
  rcases lt_trichotomy (i : ℕ) p.length with hi | hi | hi
  · simp [stageWeight, stageObject, QuantumGroup.ReductiveDatum.gl, glRoot, Fin.ext_iff,
      List.getD_eq_getElem?_getD, List.getElem?_append, hi, hi.ne,
      show (i : ℕ) ≠ p.length + 1 by omega]
  · simp [stageWeight, stageObject, QuantumGroup.ReductiveDatum.gl, glRoot, Pi.single_apply,
      Fin.ext_iff, List.getD_eq_getElem?_getD, hi]
  · rcases eq_or_ne (i : ℕ) (p.length + 1) with hi' | hi'
    · simp [stageWeight, stageObject, QuantumGroup.ReductiveDatum.gl, glRoot, Pi.single_apply,
        Fin.ext_iff, List.getD_eq_getElem?_getD, hi']
    · obtain ⟨t, ht⟩ : ∃ t, (i : ℕ) = p.length + (t + 2) := ⟨i - p.length - 2, by omega⟩
      simp [stageWeight, stageObject, QuantumGroup.ReductiveDatum.gl, glRoot, Fin.ext_iff,
        List.getD_eq_getElem?_getD, List.getElem?_append, ht]

end FoamCat
