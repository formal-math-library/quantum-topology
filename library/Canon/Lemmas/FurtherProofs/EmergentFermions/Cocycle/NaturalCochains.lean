import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Cochains
import Canon.StatementNotions.SupercohomologySpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Defs

/-!
# Natural cochains of a symmetric cocycle of degree two

A cochain of degree four on simplices whose values are functions of a symmetric cocycle of degree
two with values in `ℤ/2` is given by a function of six bits.  If it is closed, it is a multiple of
one such cocycle, of order four, up to the coboundary of a function of three bits.
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions.Supercocycle

variable {A : Type} [AddCommGroup A]

/-- The symmetric matrix with zero first row and zero diagonal whose other entries are the digits of
a number. -/
def hexateron (n : ℕ) : Fin 6 → Fin 6 → ZMod 2 :=
  let w (i : ℕ) : ZMod 2 := (n / 2 ^ i : ℕ)
  ![![0, 0, 0, 0, 0, 0], ![0, 0, w 0, w 1, w 2, w 3], ![0, w 0, 0, w 4, w 5, w 6],
    ![0, w 1, w 4, 0, w 7, w 8], ![0, w 2, w 5, w 7, 0, w 9], ![0, w 3, w 6, w 8, w 9, 0]]

/-- The values of a cochain of degree two on the triangles at the first vertex of a simplex of
dimension four. -/
def edges {ι : Type} (t : ι → ι → ι → ZMod 2) (a b c d e : ι) : Fin 6 → ZMod 2 :=
  ![t a b c, t a b d, t a b e, t a c d, t a c e, t a d e]

/-- The number with given binary digits. -/
def code (w : Fin 6 → ZMod 2) : ℕ := Nat.ofDigits 2 (List.ofFn fun i => (w i).val)

/-- The values of the twist on the faces of a simplex of dimension five, as numbers. -/
def faceCode (n : ℕ) (i : Fin 6) : ℕ :=
  code (edges (twist (hexateron n)) (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)
    (i.succAbove 4))

/-- Every simplex of dimension five in a list determines the value of a cocycle on one of its faces
from known ones. -/
def determines (m : ℕ → ℤ) : List ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | K, (n, w) :: L =>
    (∀ i, faceCode n i = w ∨ faceCode n i ∈ K) ∧
      (∑ i : Fin 6, if faceCode n i = w then (-1 : ℤ) ^ (i : ℕ) else 0) ^ 2 = 1 ∧
      ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) * m (faceCode n i) = 0 ∧ determines m (w :: K) L

theorem eq_smul_of_determines {m : ℕ → ℤ} {T : ℕ → A} {u : A}
    (hT : ∀ n, ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • T (faceCode n i) = 0) {L : List (ℕ × ℕ)}
    {K : List ℕ} (hL : determines m K L = true) (hK : ∀ w ∈ K, T w = m w • u) {w : ℕ}
    (hw : w ∈ K ∨ w ∈ L.map Prod.snd) : T w = m w • u := by
  induction L generalizing K with
  | nil => exact hK w (by simpa using hw)
  | cons x L ih =>
    obtain ⟨n, v⟩ := x
    simp only [determines, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨h1, h2, h3, h4⟩ := hL
    have hv : T v = m v • u := by
      have h5 : ∑ i : Fin 6,
          (-1 : ℤ) ^ (i : ℕ) • (T (faceCode n i) - m (faceCode n i) • u) = 0 := by
        simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, hT, ← Finset.sum_smul, h3,
          zero_smul, sub_zero]
      have h6 : (∑ i : Fin 6, if faceCode n i = v then (-1 : ℤ) ^ (i : ℕ) else 0) •
          (T v - m v • u) = 0 := by
        rw [← h5, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [h]
        · rw [zero_smul, hK _ ((h1 i).resolve_left h), sub_self, smul_zero]
      have h7 := congrArg (fun z => (∑ i : Fin 6,
        if faceCode n i = v then (-1 : ℤ) ^ (i : ℕ) else 0) • z) h6
      simp only [smul_smul, ← sq, h2, one_smul, smul_zero] at h7
      exact sub_eq_zero.1 h7
    refine ih h4 (fun w hw => ?_) ?_
    · rcases List.mem_cons.1 hw with rfl | h
      exacts [hv, hK w h]
    · rcases hw with hw | hw
      · exact .inl (List.mem_cons_of_mem v hw)
      · rcases List.mem_cons.1 hw with rfl | hw
        exacts [.inl List.mem_cons_self, .inr hw]

/-- The multiples of a generator in a natural cocycle. -/
def multiple (n : ℕ) : ℤ :=
  [0, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 2, -3, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1, -2, 2, 3,
    0, 0, 0, 0, 3, 2, 2, -3, 0, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, -3, 2, 0, 0, 0, 1, 0, 0, 0, -1, 0,
    0, 1, 0, 0].getD n 0

/-- Simplices of dimension five that determine a natural cocycle, each with the face that it
determines. -/
def relations : List (ℕ × ℕ) :=
  [(256, 16), (768, 48), (128, 8), (640, 40), (384, 24), (896, 56), (8, 4), (136, 60),
    (328, 20), (40, 54), (344, 21), (824, 51), (4, 42), (36, 10), (180, 11), (876, 62),
    (492, 30), (1020, 63), (514, 57), (14, 6), (910, 38), (846, 55), (974, 59), (1, 1),
    (513, 39), (257, 23), (129, 15), (641, 47), (385, 31), (113, 25), (329, 53), (677, 43),
    (757, 61), (861, 13), (331, 3), (203, 35), (715, 45), (971, 22), (939, 58), (747, 46),
    (827, 27), (955, 17), (635, 37), (379, 29), (763, 5), (647, 28), (711, 19), (551, 34),
    (295, 18), (807, 50), (423, 26), (935, 14), (791, 49), (151, 9), (663, 41), (648, 36)]

theorem determines_relations :
    determines multiple [0, 32, 52, 7, 12, 44, 2, 33] relations = true := by
  decide +kernel

/-- A cochain of degree three whose values are functions of the values of a cochain of degree
two. -/
def natural {ι : Type} (g : ZMod 2 → ZMod 2 → ZMod 2 → A) (t : ι → ι → ι → ZMod 2) (a b c d : ι) :
    A :=
  g (t a b c) (t a b d) (t a c d)

/-- The coboundary of such a cochain, as a function of the values at the first vertex. -/
def naturalCoboundary (g : ZMod 2 → ZMod 2 → ZMod 2 → A) (w : Fin 6 → ZMod 2) : A :=
  g (w 3 + w 1 + w 0) (w 4 + w 2 + w 0) (w 5 + w 2 + w 1) - g (w 3) (w 4) (w 5) +
    g (w 1) (w 2) (w 5) - g (w 0) (w 2) (w 4) + g (w 0) (w 1) (w 3)

theorem deltaThree_natural {ι : Type} (g : ZMod 2 → ZMod 2 → ZMod 2 → A) {t : ι → ι → ι → ZMod 2}
    (ht : ∀ a b c d, t b c d = t a c d + t a b d + t a b c) (a b c d e : ι) :
    deltaThree (natural g t) a b c d e = naturalCoboundary g (edges t a b c d e) := by
  simp only [deltaThree, natural]
  rw [ht a b c d, ht a b c e, ht a b d e]
  rfl

theorem code_digits : ∀ w : Fin 6 → ZMod 2,
    (fun i : Fin 6 => ((code w / 2 ^ (i : ℕ) : ℕ) : ZMod 2)) = w := by
  decide +kernel

/-- A closed function of the values at the first vertex is a multiple of one cocycle up to a
coboundary. -/
theorem exists_eq_naturalCoboundary {f : (Fin 6 → ZMod 2) → A}
    (hf : ∀ n, deltaFour (fun a b c d e => f (edges (twist (hexateron n)) a b c d e)) 0 1 2 3 4 5 =
      0) : ∃ (g : ZMod 2 → ZMod 2 → ZMod 2 → A) (u : A), (4 : ℤ) • u = 0 ∧
        ∀ w, f w = naturalCoboundary g w + multiple (code w) • u := by
  let d (n : ℕ) (i : Fin 6) : ZMod 2 := (n / 2 ^ (i : ℕ) : ℕ)
  let F (n : ℕ) := f (d n)
  let x := (2 : ℤ) • F 0 - F 52
  let y := F 32 + x + F 7 - F 44
  let z := F 32 + F 33 - F 12
  let g : ZMod 2 → ZMod 2 → ZMod 2 → A :=
    (![![![F 0, F 32], ![y, x]], ![![z, 0], ![F 7, F 33]]] : Fin 2 → Fin 2 → Fin 2 → A)
  let T (n : ℕ) := F n - naturalCoboundary g (d n)
  have hT (n : ℕ) : ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • T (faceCode n i) = 0 := by
    let t := twist (hexateron n)
    have ht (a b c d) : t b c d = t a c d + t a b d + t a b c := by
      have h3 : (2 : ZMod 2) = 0 := rfl
      simp only [t, twist]
      linear_combination -(hexateron n a b + hexateron n a c + hexateron n a d) * h3
    have h1 (a b c d e) : T (code (edges t a b c d e)) =
        f (edges t a b c d e) - deltaThree (natural g t) a b c d e := by
      rw [deltaThree_natural g ht]
      exact congrArg (fun w => f w - naturalCoboundary g w) (code_digits _)
    have h2 := hf n
    let S a b c d e := T (code (edges t a b c d e))
    have h3 : ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • T (faceCode n i) = (1 : ℤ) • S 1 2 3 4 5 +
        (-1 : ℤ) • S 0 2 3 4 5 + (1 : ℤ) • S 0 1 3 4 5 + (-1 : ℤ) • S 0 1 2 4 5 +
        (1 : ℤ) • S 0 1 2 3 5 + (-1 : ℤ) • S 0 1 2 3 4 := Fin.sum_univ_six _
    simp only [h3, S, h1, deltaThree]
    simp only [deltaFour] at h2
    linear_combination (norm := module) h2
  have h (w : Fin 6 → ZMod 2) : T (code w) = multiple (code w) • T 2 := by
    refine eq_smul_of_determines hT determines_relations (fun w hw => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change F 0 - (F 0 - F 0 + F 0 - F 0 + F 0) = (0 : ℤ) • T 2
        module
      · change F 32 - (F 32 - F 32 + F 32 - F 0 + F 0) = (0 : ℤ) • T 2
        module
      · change F 52 - (F 0 - x + x - x + F 0) = (0 : ℤ) • T 2
        module
      · change F 7 - (F 0 - F 0 + F 7 - F 7 + F 7) = (0 : ℤ) • T 2
        module
      · change F 12 - (F 33 - z + y - y + F 32) = (0 : ℤ) • T 2
        module
      · change F 44 - (F 7 - 0 + x - y + F 32) = (0 : ℤ) • T 2
        module
      · exact (one_smul ℤ _).symm
      · change F 33 - (F 33 - F 32 + F 32 - z + z) = (0 : ℤ) • T 2
        module
    · revert w
      decide +kernel
  refine ⟨g, T 2, ?_, fun w => ?_⟩
  · have h1 := hT 264
    have h2 (i : Fin 6) : T (faceCode 264 i) = multiple (faceCode 264 i) • T 2 := h _
    have h3 : ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) * multiple (faceCode 264 i) = 4 := by decide +kernel
    simpa only [h2, smul_smul, ← Finset.sum_smul, h3] using h1
  · rw [← h w]
    change f w = naturalCoboundary g w + (f (d (code w)) - naturalCoboundary g (d (code w)))
    rw [show d (code w) = w from code_digits w, add_sub_cancel]

end FurtherProofs.EmergentFermions
