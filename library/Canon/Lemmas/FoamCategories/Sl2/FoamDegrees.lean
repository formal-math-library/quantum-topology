/-
Degrees of sl2 foams.
-/
import Canon.FoamCategories.Sl2.Foam
import Mathlib.Tactic.LinearCombination

/-!
# Degrees of foams

A placed elementary foam is homogeneous. The degree of a creation or annihilation depends on the
difference of two labels, which a ladder below it changes by a sum over its rungs. The relations of
isotopy and the local relations are homogeneous.

* `FoamCat.Sl2.degreePart`: the integral combinations of foams of one degree.
* `FoamCat.Sl2.Step.gap_eq`: the label difference above a ladder.
* `FoamCat.Sl2.IsotopyRelation.homogeneous`, `FoamCat.Sl2.LocalRelation.homogeneous`.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {k : Type} [CommRing k]

/-- The change of the label difference at the step `a` under a rung. -/
def Step.gapChange (a : Step m) (l : Rung m) : ℤ :=
  (l.label : ℤ) *
    (((if a.left = l.step.target then 1 else 0) - if a.left = l.step.source then 1 else 0) -
      ((if a.right = l.step.target then 1 else 0) - if a.right = l.step.source then 1 else 0))

/-- Under a rung the label difference at a step changes by `gapChange`. -/
theorem Step.gap_act {a : Step m} {l : Rung m} {ℓ ℓ' : Labels m}
    (h : l.act (some ℓ) = some ℓ') : a.gap ℓ' = a.gap ℓ + a.gapChange l := by
  simp only [Rung.act] at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  have hne := l.step.source_ne_target
  simp only [Step.gap, Step.gapChange, Function.update_apply]
  split_ifs <;> simp_all <;> omega

/-- Under a word the label difference at a step changes by the sum of the changes. -/
theorem Step.gap_wordAct {a : Step m} {ℓ : Labels m} : ∀ {v : List (Rung m)} {ℓ' : Labels m},
    wordAct Rung.act v (some ℓ) = some ℓ' → a.gap ℓ' = a.gap ℓ + (v.map a.gapChange).sum
  | [], ℓ', h => by
    obtain rfl := Option.some.inj h
    simp
  | l :: v, ℓ', h => by
    rw [wordAct_cons] at h
    rcases hv : wordAct Rung.act v (some ℓ) with _ | μ
    · simp [hv] at h
    · rw [hv] at h
      rw [Step.gap_act h, Step.gap_wordAct hv]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- The change of the label difference under a rung labelled `1`, by the Cartan matrix. -/
theorem Step.gapChange_single (a b : Step m) :
    a.gapChange (.single b) = (b.1 : ℤ) *
      if (a.2 : ℕ) = b.2 then 2
      else if (a.2 : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = a.2 + 1 then -1 else 0 := by
  rcases Int.units_eq_one_or b.1 with h | h <;>
    simp [Step.gapChange, Rung.label, Rung.step, Step.source, Step.target, Step.left, Step.right,
      Fin.ext_iff, h, show (-1 : ℤˣ) ≠ 1 by decide] <;>
    split_ifs <;> omega

/-- The integral combinations of foams of degree `d`. -/
abbrev degreePart (d : ℤ) : Submodule ℤ (Cell m) :=
  PreCell.homogeneousPart ℤ Gen.degree d

variable {x : Option (Labels m)}

/-- A foam cell is homogeneous of the degree that its generator has wherever it exists. -/
theorem foamCell_mem {u v : List (Rung m)} {lo hi : List (Rung m)} {p : Piece m lo hi} {d : ℤ}
    (h : ∀ ℓ, wordAct Rung.act v x = some ℓ → p.degree ℓ = d) :
    foamCell x u p v k ∈ PreCell.homogeneousPart k Gen.degree d := by
  simp only [foamCell]
  rcases hv : wordAct Rung.act v x with _ | ℓ
  · exact Submodule.zero_mem _
  · dsimp only
    split_ifs with hp
    · exact mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (h ℓ hv)
    · exact Submodule.zero_mem _

/-- The label difference at a step over `x`, read as `0` at the zero object. -/
def Step.gapAt (a : Step m) (x : Option (Labels m)) : ℤ := x.elim 0 a.gap

/-- The label difference after a word, from that before it. -/
theorem Step.gap_eq {a : Step m} {v : List (Rung m)} {ℓ' : Labels m}
    (h : wordAct Rung.act v x = some ℓ') : a.gap ℓ' = a.gapAt x + (v.map a.gapChange).sum := by
  rcases x with _ | ℓ
  · exfalso
    revert ℓ'
    induction v with
    | nil => simp
    | cons l v ih =>
      intro ℓ' h
      rw [wordAct_cons] at h
      rcases hv : wordAct Rung.act v none with _ | μ
      · simp [hv] at h
      · exact ih hv
  · exact Step.gap_wordAct h

/-- The degree of a creation. -/
theorem create_mem {u : List (Rung m)} {a : Step m} {v : List (Rung m)} :
    foamCell x u (.create a) v k ∈ PreCell.homogeneousPart k Gen.degree
      (1 - (a.1 : ℤ) * (a.gapAt x + (v.map a.gapChange).sum)) :=
  foamCell_mem fun _ h => by simp [Piece.degree, Step.gap_eq h]

/-- The degree of an annihilation. -/
theorem annihilate_mem {u : List (Rung m)} {a : Step m} {v : List (Rung m)} :
    foamCell x u (.annihilate a) v k ∈ PreCell.homogeneousPart k Gen.degree
      (1 - (a.1 : ℤ) * (a.gapAt x + (v.map a.gapChange).sum)) :=
  foamCell_mem fun _ h => by simp [Piece.degree, Step.gap_eq h]

/-- The degree of a dot on a rung. -/
theorem rungDot_mem {u : List (Rung m)} {a : Step m} {v : List (Rung m)} :
    foamCell x u (.rungDot a) v k ∈ PreCell.homogeneousPart k Gen.degree 2 :=
  foamCell_mem fun _ _ => rfl

/-- The degree of a dot on an upright. -/
theorem dot_mem {u : List (Rung m)} {j : Fin m} {v : List (Rung m)} :
    foamCell x u (.dot j) v k ∈ PreCell.homogeneousPart k Gen.degree 2 :=
  foamCell_mem fun _ _ => rfl

/-- The degree of the parameter. -/
theorem param_mem {u v : List (Rung m)} :
    foamCell x u .param v k ∈ PreCell.homogeneousPart k Gen.degree 4 :=
  foamCell_mem fun _ _ => rfl

/-- The degree of an exchange. -/
theorem exchange_mem {u : List (Rung m)} {a b : Step m} {v : List (Rung m)} :
    foamCell x u (.exchange a b) v k ∈
      PreCell.homogeneousPart k Gen.degree (if Adjacent a b then 1 else 0) :=
  foamCell_mem fun _ _ => if_congr Iff.rfl rfl rfl

/-- The degree of closing and opening a rung labelled `2`. -/
theorem mergeSplit_mem {u : List (Rung m)} {a : Step m} {v : List (Rung m)} :
    mergeSplit x u a v k ∈ PreCell.homogeneousPart k Gen.degree (-2) :=
  mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (p := -1) (q := -1)
    (foamCell_mem fun _ _ => rfl) (foamCell_mem fun _ _ => rfl)) rfl

/-- The degree of passing two rungs past each other. -/
theorem pass_mem {u : List (Rung m)} {a b : Step m} {v : List (Rung m)} :
    pass x u a b v k ∈ PreCell.homogeneousPart k Gen.degree
      (if a = b then -2 else if Adjacent a b then 1 else 0) := by
  unfold pass
  split_ifs with h h' <;>
    first
      | exact mergeSplit_mem
      | (refine mem_homogeneousPart_of_eq exchange_mem ?_; simp [h'])

/-- An integer has degree zero. -/
theorem smul_one_mem (c : ℤ) : (c • 1 : Cell m k) ∈ PreCell.homogeneousPart k Gen.degree 0 :=
  zsmul_mem one_mem_homogeneousPart c

/-- At labels with given values at the two uprights of a step, the signed label difference is
the label of the target less that of the source. -/
theorem Step.gap_signed (a : Step m) (ℓ : Labels m) :
    (a.1 : ℤ) * a.gap ℓ = (ℓ a.target : ℤ) - ℓ a.source := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.gap, Step.source, Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- A step and the opposite step have the same label difference. -/
theorem Step.gapAt_reverse (a : Step m) (x : Option (Labels m)) :
    a.reverse.gapAt x = a.gapAt x := rfl

/-- The signed change of the label difference at a step under the same rung is `2`. -/
theorem Step.gapChange_self (a : Step m) :
    a.gapChange (.single a) = 2 * (a.1 : ℤ) ∧
      a.gapChange (.single a.reverse) = -2 * (a.1 : ℤ) ∧
      a.reverse.gapChange (.single a) = 2 * (a.1 : ℤ) ∧
      a.reverse.gapChange (.single a.reverse) = -2 * (a.1 : ℤ) := by
  simp [Step.gapChange_single, Step.reverse, mul_comm]

/-- The sign of a direction squares to `1`. -/
theorem Step.sign_sq (a : Step m) : (a.1 : ℤ) * a.1 = 1 := by
  rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]

/-- Two elementary foams side by side have the same degree in either order. -/
theorem interchange_mem {lo hi lo' hi' : List (Rung m)} (p : Piece m lo hi) (q : Piece m lo' hi')
    (mid : List (Rung m)) :
    ∃ n, foamCell x [] p (mid ++ q.dom) k * foamCell x (p.cod ++ mid) q [] k -
      foamCell x (p.dom ++ mid) q [] k * foamCell x [] p (mid ++ q.cod) k ∈
        PreCell.homogeneousPart k Gen.degree n := by
  rcases x with _ | ℓ
  · exact ⟨0, by simp [foamCell]⟩
  by_cases hq : q.IsFoam ℓ
  swap
  · exact ⟨0, by simp [foamCell, hq]⟩
  have e : wordAct Rung.act (mid ++ q.cod) (some ℓ) =
      wordAct Rung.act (mid ++ q.dom) (some ℓ) := by
    rw [wordAct_append, wordAct_append, hq.2.1]
  refine ⟨(wordAct Rung.act (mid ++ q.dom) (some ℓ)).elim 0 p.degree + q.degree ℓ, sub_mem
    (mul_mem_homogeneousPart (foamCell_mem fun μ h => by rw [h]; rfl)
      (foamCell_mem fun μ h => by rw [← Option.some.inj h]))
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (foamCell_mem (d := q.degree ℓ) fun μ h => by rw [← Option.some.inj h])
      (foamCell_mem fun μ h => by rw [← e, h]; rfl)) (add_comm _ _))⟩

/-- The relations of isotopy are homogeneous. -/
theorem IsotopyRelation.homogeneous {u v : List (Rung m)} {ρ : Cell m k}
    (h : IsotopyRelation x u v ρ) : ∃ n, ρ ∈ PreCell.homogeneousPart k Gen.degree n := by
  cases h with
  | interchange p q mid => exact interchange_mem p q mid
  | zigzag_left a =>
    refine ⟨0, sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart create_mem annihilate_mem) ?_) one_mem_homogeneousPart⟩
    obtain ⟨h1, h2, h3, h4⟩ := a.gapChange_self
    simp [Step.gapAt_reverse, h1]
    simp [Step.reverse]
    linear_combination (-2 : ℤ) * a.sign_sq
  | zigzag_right a =>
    refine ⟨0, sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart create_mem annihilate_mem) ?_) one_mem_homogeneousPart⟩
    obtain ⟨h1, h2, h3, h4⟩ := a.gapChange_self
    simp [Step.gapAt_reverse, h1]
    simp [Step.reverse]
    linear_combination (-2 : ℤ) * a.sign_sq
  | param_past r => exact ⟨4, sub_mem param_mem param_mem⟩
  | rungDot_create a =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart create_mem rungDot_mem)
      (mul_mem_homogeneousPart create_mem rungDot_mem)⟩
  | dot_past r j _ _ => exact ⟨2, sub_mem dot_mem dot_mem⟩
  | dot_source a _ _ _ => exact ⟨2, sub_mem rungDot_mem dot_mem⟩
  | dot_target a _ _ _ => exact ⟨2, sub_mem rungDot_mem dot_mem⟩
  | exchange_rotate a b hab =>
    refine ⟨_, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart create_mem exchange_mem) annihilate_mem) ?_)
      exchange_mem⟩
    have hn : (a.2 : ℕ) ≠ b.2 := fun e => hab (Fin.ext e)
    obtain ⟨h1, h2, h3, h4⟩ := a.gapChange_self
    simp [Step.gapAt_reverse, h4, Adjacent]
    rcases Int.units_eq_one_or a.1 with h | h <;> rcases Int.units_eq_one_or b.1 with h' | h' <;>
      simp [Step.gapChange_single, Step.reverse, h, h', hn, show (-1 : ℤˣ) ≠ 1 by decide,
        show (1 : ℤˣ) ≠ -1 by decide] <;> split_ifs <;> omega
  | mergeSplit_rotate a =>
    refine ⟨-2, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        create_mem create_mem) mergeSplit_mem) annihilate_mem)
      annihilate_mem) ?_) mergeSplit_mem⟩
    obtain ⟨h1, h2, h3, h4⟩ := a.gapChange_self
    simp [Step.gapAt_reverse, h2, h3, h4]
    simp [Step.reverse]
    linear_combination (-4 : ℤ) * a.sign_sq
  | exchange_inverse a b hab h' =>
    have h'' : ¬Adjacent b a := fun e => h' ⟨e.1.symm, e.2.symm⟩
    exact ⟨0, sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart exchange_mem exchange_mem) (by simp [h', h'']))
      one_mem_homogeneousPart⟩
  | pass_triple a b c _ _ _ _ =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart pass_mem pass_mem) pass_mem)
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart pass_mem pass_mem) pass_mem) (by ring))⟩
  | detour a ℓ hx hs ht =>
    refine ⟨0, sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart create_mem annihilate_mem) ?_) one_mem_homogeneousPart⟩
    simp [Step.gapAt, Step.gap_signed, hx, hs, ht]
  | detour_inverse a ℓ hx hs ht =>
    refine ⟨0, sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart annihilate_mem create_mem) ?_) one_mem_homogeneousPart⟩
    simp [Step.gapAt, Step.gap_signed, hx, hs, ht]
  | dot_exchange_left a b _ =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart rungDot_mem exchange_mem)
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart exchange_mem rungDot_mem)
        (add_comm _ _))⟩
  | dot_exchange_right a b _ =>
    exact ⟨_, sub_mem (mul_mem_homogeneousPart rungDot_mem exchange_mem)
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart exchange_mem rungDot_mem)
        (add_comm _ _))⟩

/-- The local relations are homogeneous. -/
theorem LocalRelation.homogeneous {u v : List (Rung m)} {ρ : Cell m k}
    (h : LocalRelation x u v ρ) : ∃ n, ρ ∈ PreCell.homogeneousPart k Gen.degree n := by
  obtain ⟨σ, -, ⟨n, hn⟩, -, rfl⟩ := h
  exact ⟨n, FurtherTheory.PresentedBaseChange.toRing_mem_homogeneousPart hn⟩

end FoamCat.Sl2
