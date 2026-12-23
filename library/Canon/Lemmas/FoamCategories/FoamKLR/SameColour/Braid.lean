/-
The braid relation of three rungs of the same colour.
-/
import Mathlib.RingTheory.Congruence.Basic
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungAssoc
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungDigon

/-!
# The braid relation of three rungs of the same colour

* `FoamCat.eeeWeb`, `FoamCat.eeeLower`, `FoamCat.eeeUpper`: three rungs `E_i E_i E_i` and their
  two crossings.
* `FoamCat.eeeUpper_lower_sq`: the square of the product of the crossings is zero, as merging all
  three rungs does not depend on the bracketing.
* `FoamCat.eq_of_sq_eq_zero_of_dot_slides`: in a ring, this, the dot slides and the vanishing of
  the squares of the crossings give the braid relation.
* `FoamCat.eeeBraid`: the braid relation in foams.
-/

universe u

open PresentedBicategory

namespace FoamCat

/-- Crossings with dot slides whose product squares to zero braid. -/
theorem eq_of_sq_eq_zero_of_dot_slides {S : Type*} [Ring S] {t₁ t₂ x₁ x₂ x₃ : S}
    (h₁ : x₂ * t₁ - t₁ * x₁ = 1) (h₂ : t₁ * x₂ - x₁ * t₁ = 1)
    (h₃ : x₃ * t₂ - t₂ * x₂ = 1) (h₄ : t₂ * x₃ - x₂ * t₂ = 1)
    (c₁ : x₁ * t₂ = t₂ * x₁) (c₃ : x₃ * t₁ = t₁ * x₃) (s₂ : t₂ * t₂ = 0)
    (z : t₂ * t₁ * (t₂ * t₁) = 0) :
    t₁ * t₂ * t₁ = t₂ * t₁ * t₂ := by
  rw [sub_eq_iff_eq_add] at h₁ h₂ h₃ h₄
  have hc : x₂ * (t₁ * t₂ * t₁ - t₂ * t₁ * t₂) = (t₁ * t₂ * t₁ - t₂ * t₁ * t₂) * x₂ := by
    calc x₂ * (t₁ * t₂ * t₁ - t₂ * t₁ * t₂)
        = (x₂ * t₁) * t₂ * t₁ - (x₂ * t₂) * t₁ * t₂ := by noncomm_ring
      _ = t₁ * (x₁ * t₂) * t₁ + t₂ * t₁ - (t₂ * (x₃ * t₁) * t₂ - t₁ * t₂) := by
        rw [h₁, show x₂ * t₂ = t₂ * x₃ - 1 by rw [h₄]; abel]
        noncomm_ring
      _ = t₁ * t₂ * (x₁ * t₁) + t₂ * t₁ - (t₂ * t₁ * (x₃ * t₂) - t₁ * t₂) := by
        rw [c₁, c₃]
        noncomm_ring
      _ = (t₁ * t₂ * t₁ - t₂ * t₁ * t₂) * x₂ := by
        rw [h₃, show x₁ * t₁ = t₁ * x₂ - 1 by rw [h₂]; abel]
        noncomm_ring
  have hz : t₂ * (t₁ * t₂ * t₁ - t₂ * t₁ * t₂) = 0 := by
    rw [mul_sub, show t₂ * (t₁ * t₂ * t₁) = t₂ * t₁ * (t₂ * t₁) by simp [mul_assoc], z,
      show t₂ * (t₂ * t₁ * t₂) = t₂ * t₂ * (t₁ * t₂) by simp [mul_assoc], s₂]
    simp
  refine sub_eq_zero.1 ?_
  calc t₁ * t₂ * t₁ - t₂ * t₁ * t₂
      = (x₃ * t₂ - t₂ * x₂) * (t₁ * t₂ * t₁ - t₂ * t₁ * t₂) := by rw [h₃]; simp
    _ = 0 := by rw [sub_mul, mul_assoc, hz, mul_assoc, hc, ← mul_assoc t₂, hz]; simp

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The combinations of foams from a web to itself. -/
def endFoams (o : Option (List ℕ)) (x : List WebStep) : Subring (FoamCell k) where
  carrier := foamCells k n o x x
  mul_mem' := mul_mem_cells
  one_mem' := one_mem_cells o x
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

/-- Equality of foams from a web to itself modulo the relations, as a congruence. -/
def endFoamCon (o : Option (List ℕ)) (x : List WebStep) : RingCon (endFoams k n o x) where
  r a b := FoamEq k n o x x a b
  iseqv := ⟨fun _ => FoamEq.refl _, FoamEq.symm, FoamEq.trans⟩
  mul' h h' := h.mul (Subtype.prop _) h' (Subtype.prop _)
  add' h h' := h.add h'

variable {n} {L : List ℕ} {A f : ℕ} {R : List ℕ}

/-- The webs of three rungs `E_i E_i E_i` out of the labels `A`, `f + 3`. -/
def eeeWeb (L : List ℕ) (A f : ℕ) : List WebStep :=
  eRung L (A + 2) f 1 ++ (eRung L (A + 1) (1 + f) 1 ++ eRung L A (2 + f) 1)

/-- The crossing of the two rungs met last. -/
noncomputable def eeeUpper (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (eRung L A (2 + f) 1) (eeCrossing k L (A + 1) f R)

/-- The crossing of the two rungs met first. -/
noncomputable def eeeLower (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (eRung L (A + 2) f 1) [] (eeCrossing k L A (1 + f) R)

/-- A dot on the rung that is met first of three. -/
noncomputable def eeeFirstDot (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (eRung L (A + 2) f 1) [] (eeFirstDot k L A (1 + f) R)

/-- A dot on the middle rung of three. -/
noncomputable def eeeMiddleDot (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (eRung L (A + 2) f 1) [] (eeLastDot k L A (1 + f) R)

/-- A dot on the rung that is met last of three. -/
noncomputable def eeeLastDot (L : List ℕ) (A f : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (eRung L A (2 + f) 1) (eeLastDot k L (A + 1) f R)

variable {k}

/-- The middle dot is the first dot of the two rungs met last. -/
theorem eeeMiddleDot_eq :
    eeeMiddleDot k L A f R =
      whisk k [] (eRung L A (2 + f) 1) (eeFirstDot k L (A + 1) f R) := by
  simp [eeeMiddleDot, eeLastDot, eeFirstDot, placed, eRung, whisk_whisk, Nat.add_assoc,
    show 1 + (1 + f) = 2 + f by omega]

/-- The labels below the two rungs met last. -/
theorem wordAct_eee (h : A + 1 ≤ n) :
    wordAct (webAct n) (eRung L A (2 + f) 1) (some (eraseZeros (L ++ [A, f + 3] ++ R))) =
      some (eraseZeros (L ++ [A + 1, f + 2] ++ R)) := by
  rw [show f + 3 = 1 + (2 + f) by omega, wordAct_eRung L A (2 + f) 1 R h,
    Nat.add_comm 2 f]

/-- The crossings and dots are foams. -/
theorem eee_mem (h : A + 3 ≤ n) :
    eeeUpper k L A f R ∈ endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) ∧
      eeeLower k L A f R ∈
        endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) ∧
      eeeFirstDot k L A f R ∈
        endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) ∧
      eeeMiddleDot k L A f R ∈
        endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) ∧
      eeeLastDot k L A f R ∈
        endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) := by
  have e : f + 3 = 1 + f + 2 := by omega
  have lower : ∀ {m : FoamCell k}, m ∈ foamCells k n (some (eraseZeros (L ++ [A, 1 + f + 2] ++ R)))
      (eeWeb L A (1 + f)) (eeWeb L A (1 + f)) →
      whisk k (eRung L (A + 2) f 1) [] m ∈
        endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) := fun hm =>
    whisk_mem _ _ hm (by rw [e]; rfl) (by simp [eeWeb, eeeWeb, show 1 + (1 + f) = 2 + f by omega])
      (by simp [eeWeb, eeeWeb, show 1 + (1 + f) = 2 + f by omega])
  have upper : ∀ {m : FoamCell k}, m ∈ foamCells k n (some (eraseZeros (L ++ [A + 1, f + 2] ++ R)))
      (eeWeb L (A + 1) f) (eeWeb L (A + 1) f) →
      whisk k [] (eRung L A (2 + f) 1) m ∈
        endFoams k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) := fun hm =>
    whisk_mem _ _ hm (wordAct_eee (by omega)) (by simp [eeWeb, eeeWeb, Nat.add_assoc])
      (by simp [eeWeb, eeeWeb, Nat.add_assoc])
  exact ⟨upper (eeCrossing_mem (by omega)), lower (eeCrossing_mem (by omega)),
    lower eeFirstDot_mem, lower (eeLastDot_mem (by omega)), upper (eeLastDot_mem (by omega))⟩

/-- The dot slides, the squares and the far commutations of three rungs. -/
theorem eee_relations (h : A + 3 ≤ n) (hf : f + 3 ≤ n) :
    let o : Option (List ℕ) := some (eraseZeros (L ++ [A, f + 3] ++ R))
    let W := eeeWeb L A f
    let u := eeeUpper k L A f R
    let l := eeeLower k L A f R
    let p₁ := eeeFirstDot k L A f R
    let p₂ := eeeMiddleDot k L A f R
    let p₃ := eeeLastDot k L A f R
    FoamEq k n o W W (p₂ * l - l * p₁) 1 ∧ FoamEq k n o W W (l * p₂ - p₁ * l) 1 ∧
      FoamEq k n o W W (p₃ * u - u * p₂) 1 ∧ FoamEq k n o W W (u * p₃ - p₂ * u) 1 ∧
      FoamEq k n o W W (p₁ * u) (u * p₁) ∧ FoamEq k n o W W (p₃ * l) (l * p₃) ∧
      FoamEq k n o W W (u * u) 0 ∧ FoamEq k n o W W (l * l) 0 := by
  intro o W u l p₁ p₂ p₃
  have lower : ∀ {m m' : FoamCell k},
      FoamEq k n (some (eraseZeros (L ++ [A, 1 + f + 2] ++ R))) (eeWeb L A (1 + f))
        (eeWeb L A (1 + f)) m m' →
      FoamEq k n o W W (whisk k (eRung L (A + 2) f 1) [] m)
        (whisk k (eRung L (A + 2) f 1) [] m') := fun hm =>
    hm.whisk _ _ (by rw [show 1 + f + 2 = f + 3 by omega]; rfl)
      (by simp [W, eeWeb, eeeWeb, show 1 + (1 + f) = 2 + f by omega])
      (by simp [W, eeWeb, eeeWeb, show 1 + (1 + f) = 2 + f by omega])
  have upper : ∀ {m m' : FoamCell k},
      FoamEq k n (some (eraseZeros (L ++ [A + 1, f + 2] ++ R))) (eeWeb L (A + 1) f)
        (eeWeb L (A + 1) f) m m' →
      FoamEq k n o W W (whisk k [] (eRung L A (2 + f) 1) m)
        (whisk k [] (eRung L A (2 + f) 1) m') := fun hm =>
    hm.whisk _ _ (wordAct_eee (by omega)) (by simp [W, eeWeb, eeeWeb, Nat.add_assoc])
      (by simp [W, eeWeb, eeeWeb, Nat.add_assoc])
  have hX₀ : eeFirstDot k L A (1 + f) R =
      whisk k (eRung L (A + 1) (1 + f) 1) [] (whisk k (mergeWord L A 1)
        (splitWord (L ++ [A]) 1 (2 + f)) (pieceCell k (L ++ [A]) (.dot 1 0) ((2 + f) :: R))) := by
    simp [eeFirstDot, placed, whisk_whisk, show 1 + (1 + f) = 2 + f by omega]
  have hD₁ : whisk k (mergeWord L A 1) (splitWord (L ++ [A]) 1 (2 + f))
      (pieceCell k (L ++ [A]) (.dot 1 0) ((2 + f) :: R)) ∈
      foamCells k n o (eRung L A (2 + f) 1) (eRung L A (2 + f) 1) :=
    whisk_mem _ _ (pieceCell_dot_mem (L ++ [A]) 1 0 ((2 + f) :: R))
      ((wordAct_splitWord' (L ++ [A]) 1 (2 + f) R (by simp [o, show 1 + (2 + f) = f + 3 by omega])
        ).trans (by simp)) (by simp [eRung]) (by simp [eRung])
  have hD₃ : whisk k (mergeWord L (A + 2) 1) (splitWord (L ++ [A + 2]) 1 f)
      (pieceCell k (L ++ [A + 2]) (.dot 1 0) (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A + 2, 1 + f] ++ R))) (eRung L (A + 2) f 1)
        (eRung L (A + 2) f 1) :=
    whisk_mem _ _ (pieceCell_dot_mem (L ++ [A + 2]) 1 0 (f :: R))
      ((wordAct_splitWord' (L ++ [A + 2]) 1 f R (by simp)).trans (by simp))
      (by simp [eRung]) (by simp [eRung])
  have hl : eeCrossing k L A (1 + f) R ∈ foamCells k n o (eeWeb L A (1 + f))
      (eeWeb L A (1 + f)) := by
    simpa [o, show 1 + f + 2 = f + 3 by omega] using
      eeCrossing_mem (k := k) (n := n) (L := L) (A := A) (f := 1 + f) (R := R) (by omega)
  have c₁ := FoamEq.exchange hD₁ (wordAct_eee (f := f) (R := R) (n := n) (L := L) (by omega))
    (eeCrossing_mem (k := k) (n := n) (L := L) (A := A + 1) (f := f) (R := R) (by omega))
  have c₃ := FoamEq.exchange (p := whisk k (mergeWord L (A + 2) 1) (splitWord (L ++ [A + 2]) 1 f)
    (pieceCell k (L ++ [A + 2]) (.dot 1 0) (f :: R))) hl (o' := some (eraseZeros
      (L ++ [A + 2, 1 + f] ++ R))) (by
      rw [eeWeb, wordAct_append, show 1 + (1 + f) = 2 + f by omega, wordAct_eee (by omega),
        show f + 2 = 1 + (1 + f) by omega, wordAct_eRung L (A + 1) (1 + f) 1 R (by omega)]) hD₃
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p₁, p₂, l, eeeMiddleDot, eeeFirstDot, eeeLower] using
      lower (eeCrossing_dot (k := k) (n := n) (L := L) (A := A) (f := 1 + f) (R := R) (by omega)
        (by omega))
  · simpa [p₁, p₂, l, eeeMiddleDot, eeeFirstDot, eeeLower] using
      lower (eeCrossing_dot' (k := k) (n := n) (L := L) (A := A) (f := 1 + f) (R := R) (by omega)
        (by omega))
  · simpa [p₂, p₃, u, eeeMiddleDot_eq, eeeLastDot, eeeUpper] using
      upper (eeCrossing_dot (k := k) (n := n) (L := L) (A := A + 1) (f := f) (R := R) (by omega)
        (by omega))
  · simpa [p₂, p₃, u, eeeMiddleDot_eq, eeeLastDot, eeeUpper] using
      upper (eeCrossing_dot' (k := k) (n := n) (L := L) (A := A + 1) (f := f) (R := R) (by omega)
        (by omega))
  · simpa [p₁, u, W, eeeFirstDot, eeeUpper, hX₀, eeWeb, eeeWeb, whisk_whisk, Nat.add_assoc]
      using c₁.symm
  · simpa [p₃, l, W, eeeLastDot, eeLastDot, eeeLower, eeWeb, eeeWeb, placed, whisk_whisk,
      Nat.add_assoc, show 1 + (1 + f) = 2 + f by omega] using c₃
  · simpa [u, eeeUpper] using
      upper (eeCrossing_mul_self (k := k) (n := n) (L := L) (A := A + 1) (f := f) (R := R)
      (by omega) (by omega))
  · simpa [l, eeeLower] using
      lower (eeCrossing_mul_self (k := k) (n := n) (L := L) (A := A) (f := 1 + f) (R := R)
      (by omega) (by omega))

/-- The square of the product of the upper and the lower crossing is zero. -/
theorem eeeUpper_lower_sq (h : A + 3 ≤ n) (hf : f + 3 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) (eeeWeb L A f)
      (eeeUpper k L A f R * eeeLower k L A f R * (eeeUpper k L A f R * eeeLower k L A f R)) 0 := by
  let o : Option (List ℕ) := some (eraseZeros (L ++ [A, f + 3] ++ R))
  let W := eeeWeb L A f
  let V := eRung L (A + 2) f 1 ++ eRung L A (1 + f) 2
  let T := eRung L A f 3
  let a := whisk k (eRung L (A + 2) f 1) [] (rungsMerge k L A 1 1 (1 + f) R)
  let b := whisk k (eRung L (A + 2) f 1) [] (eeSplit k L A (1 + f) R)
  let a' := whisk k [] (eRung L A (2 + f) 1) (rungsMerge k L (A + 1) 1 1 f R)
  let m := rungsMerge k L A 2 1 f R
  let M := a * m
  let q := rungDot k L A 2 f R
  let u := eeeUpper k L A f R
  let p₂ := eeeMiddleDot k L A f R
  let p₃ := eeeLastDot k L A f R
  have e₁ : 1 + (1 + f) = 2 + f := by omega
  have e₂ : 1 + f + 2 = f + 3 := by omega
  have ho : wordAct (webAct n) [] o = some (eraseZeros (L ++ [A, 1 + f + 2] ++ R)) := by
    rw [e₂]; rfl
  have hWu : eeWeb L (A + 1) f ++ eRung L A (2 + f) 1 = W := by
    simp [W, eeWeb, eeeWeb, Nat.add_assoc]
  have hWl : eRung L (A + 2) f 1 ++ eeWeb L A (1 + f) = W := by
    simp [W, eeWeb, eeeWeb, e₁]
  have hr₁ : rungsMerge k L A 1 1 (1 + f) R ∈ foamCells k n
      (some (eraseZeros (L ++ [A, 1 + f + 2] ++ R))) (eeWeb L A (1 + f)) (eRung L A (1 + f) 2) := by
    have e := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := 1) (s := 1) (f := 1 + f)
      (R := R) (by omega) (by omega)
    rwa [show 1 + 1 + (1 + f) = 1 + f + 2 by omega] at e
  have hs₁ : eeSplit k L A (1 + f) R ∈ foamCells k n
      (some (eraseZeros (L ++ [A, 1 + f + 2] ++ R))) (eRung L A (1 + f) 2) (eeWeb L A (1 + f)) :=
    eeSplit_mem (by omega)
  have ha : a ∈ foamCells k n o W V := whisk_mem _ _ hr₁ ho (by simp [← hWl]) (by simp [V])
  have hb : b ∈ foamCells k n o V W := whisk_mem _ _ hs₁ ho (by simp [V]) (by simp [← hWl])
  have hm : m ∈ foamCells k n o V T := by
    have e := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := 2) (s := 1) (f := f)
      (R := R) (by omega) (by omega)
    simpa [o, V, T, m, show 3 + f = f + 3 by omega] using e
  have hM : M ∈ foamCells k n o W T := mul_mem_cells ha hm
  obtain ⟨hu', -, -, hp₂', hp₃'⟩ := eee_mem (k := k) (L := L) (f := f) (R := R) h
  have hu : u ∈ foamCells k n o W W := hu'
  have hp₂ : p₂ ∈ foamCells k n o W W := hp₂'
  have hp₃ : p₃ ∈ foamCells k n o W W := hp₃'
  obtain ⟨-, -, -, hd, -, -, -, -⟩ := eee_relations (k := k) (L := L) (R := R) h hf
  have hld : eeeLower k L A f R = a * b := by
    simp [eeeLower, eeCrossing_eq_rungsMerge, a, b]
  -- the merge of all three is killed by the upper crossing
  have F₁ : FoamEq k n o W T (u * M) 0 := by
    have ea : FoamEq k n o W T M (a' * rungsMerge k L A 1 2 f R) := by
      have e := rungsMerge_assoc (k := k) (n := n) L A 1 1 1 f R (by omega) (by omega)
      simpa [o, W, T, M, a, a', m, eeeWeb, e₁, show 1 + (1 + (1 + f)) = f + 3 by omega,
        show 1 + (2 + f) = f + 3 by omega] using e
    have hz : FoamEq k n (some (eraseZeros (L ++ [A + 1, f + 2] ++ R))) (eeWeb L (A + 1) f)
        (eRung L (A + 1) f 2) (eeCrossing k L (A + 1) f R * rungsMerge k L (A + 1) 1 1 f R) 0 := by
      have hr := rungsMerge_mem (k := k) (n := n) (L := L) (A := A + 1) (r := 1) (s := 1) (f := f)
        (R := R) (by omega) (by omega)
      rw [show 1 + 1 + f = f + 2 by omega] at hr
      have e := FoamEq.mul_left hr (eeSplit_mul_rungsMerge (k := k) (n := n) (L := L) (A := A + 1)
        (f := f) (R := R) (by omega) (by omega))
      simpa [eeCrossing_eq_rungsMerge, mul_assoc, eeWeb, Nat.add_assoc] using e
    have h₁₂ : rungsMerge k L A 1 2 f R ∈ foamCells k n o
        (eRung L (A + 1) f 2 ++ eRung L A (2 + f) 1) T := by
      have e := rungsMerge_mem (k := k) (n := n) (L := L) (A := A) (r := 1) (s := 2) (f := f)
        (R := R) (by omega) (by omega)
      simpa [o, T, show 3 + f = f + 3 by omega] using e
    have s₁ := (hz.whisk (o := o) [] (eRung L A (2 + f) 1) (wordAct_eee (by omega))
      (X := W) (Y := eRung L (A + 1) f 2 ++ eRung L A (2 + f) 1) (by simp [← hWu]) (by simp)
      ).mul_right h₁₂
    have s₂ := FoamEq.mul_left hu ea
    simp only [eeeUpper, a', u, map_mul, map_zero, zero_mul, mul_assoc] at s₁ s₂ ⊢
    exact s₂.trans s₁
  have hba : FoamEq k n o V V (b * a) 0 := by
    simpa [b, a] using ((eeSplit_mul_rungsMerge (k := k) (n := n) (L := L) (A := A) (f := 1 + f)
      (R := R) (by omega) (by omega)).whisk (eRung L (A + 2) f 1) [] ho (X := V) (Y := V)
        (by simp [V]) (by simp [V]))
  have hbpa : FoamEq k n o V V (b * p₂ * a) 1 := by
    simpa [b, a, p₂, eeeMiddleDot] using ((eeSplit_mul_dot_mul_rungsMerge (k := k) (n := n)
      (L := L) (A := A) (f := 1 + f) (R := R) (by omega) (by omega)).whisk (eRung L (A + 2) f 1) []
      ho (X := V) (Y := V) (by simp [V]) (by simp [V]))
  -- the dot of the last rung passes merge and split
  have hD : whisk k (mergeWord L (A + 2) 1) (splitWord (L ++ [A + 2]) 1 f)
      (pieceCell k (L ++ [A + 2]) (.dot 1 0) (f :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [A + 2, 1 + f] ++ R))) (eRung L (A + 2) f 1)
        (eRung L (A + 2) f 1) :=
    whisk_mem _ _ (pieceCell_dot_mem (L ++ [A + 2]) 1 0 (f :: R))
      ((wordAct_splitWord' (L ++ [A + 2]) 1 f R (by simp)).trans (by simp))
      (by simp [eRung]) (by simp [eRung])
  have hsV : wordAct (webAct n) (eRung L A (1 + f) 2) o =
      some (eraseZeros (L ++ [A + 2, 1 + f] ++ R)) := by
    simp only [o]
    rw [show f + 3 = 2 + (1 + f) by omega, wordAct_eRung L A (1 + f) 2 R (by omega)]
  have hq : q ∈ foamCells k n o V V := by
    simpa [o, q, V, show 2 + (1 + f) = f + 3 by omega] using rungDot_mem (k := k) (n := n) (L := L)
      (A := A) (r := 2) (f := f) (R := R) (by omega)
  have eQ : whisk k [] (eRung L A (1 + f) 2) (whisk k (mergeWord L (A + 2) 1)
      (splitWord (L ++ [A + 2]) 1 f) (pieceCell k (L ++ [A + 2]) (.dot 1 0) (f :: R))) = q := by
    simp [q, rungDot, whisk_whisk]
  have eP : whisk k [] (eeWeb L A (1 + f)) (whisk k (mergeWord L (A + 2) 1)
      (splitWord (L ++ [A + 2]) 1 f) (pieceCell k (L ++ [A + 2]) (.dot 1 0) (f :: R))) = p₃ := by
    simp [p₃, eeeLastDot, eeLastDot, placed, eeWeb, whisk_whisk, Nat.add_assoc, e₁]
  have hsW : wordAct (webAct n) (eeWeb L A (1 + f)) o =
      some (eraseZeros (L ++ [A + 2, 1 + f] ++ R)) := by
    simp only [o]
    rw [eeWeb, wordAct_append, e₁, wordAct_eee (by omega), show f + 2 = 1 + (1 + f) by omega,
      wordAct_eRung L (A + 1) (1 + f) 1 R (by omega)]
  have hpa : FoamEq k n o W V (p₃ * a) (a * q) := by
    have e := FoamEq.exchange (o := o) (by simpa [o, e₂] using hr₁) hsW hD
    simpa [← hWl, V, eQ, eP, a] using e
  have hqb : FoamEq k n o V W (q * b) (b * p₃) := by
    have e := FoamEq.exchange (o := o) (by simpa [o, e₂] using hs₁) hsV hD
    simpa [← hWl, V, eQ, eP, b] using e
  -- the crossing after the lower merge
  obtain ⟨r₀, r₁, r₂, hr₀, hr₁', hr₂, hone⟩ :=
    twoOne_eq (k := k) (n := n) (L := L) (A := A) (f := f) (R := R) (by omega) (by omega)
  rw [show 2 + (1 + f) = f + 3 by omega] at hr₀ hr₁' hr₂ hone
  have hUP : FoamEq k n o W W (u * p₃) (p₂ * u + 1) := by
    have e := hd.add (FoamEq.refl (k := k) (n := n) (o := o) (x := W) (y := W) (p₂ * u))
    simp only [u, p₂, p₃, sub_add_cancel] at e ⊢
    rwa [add_comm (1 : FoamCell k)] at e
  have F₂ : FoamEq k n o W T (u * p₃ * M) M := by
    refine (hUP.mul_right hM).trans ?_
    simpa [add_mul, mul_assoc] using (FoamEq.mul_left hp₂ F₁).add (FoamEq.refl M)
  have F₃ : FoamEq k n o W T (u * p₃ * (p₃ * M)) (p₂ * M + p₃ * M) := by
    refine (hUP.mul_right (mul_mem_cells hp₃ hM)).trans ?_
    have e := (FoamEq.mul_left hp₂ F₂).add (FoamEq.refl (p₃ * M))
    simpa [add_mul, mul_assoc] using e
  have t₁ := ((FoamEq.mul_left hu hpa).mul_right (mul_mem_cells hm hr₁')).symm
  have t₂ := ((FoamEq.mul_left hu hpa).mul_right
    (mul_mem_cells hq (mul_mem_cells hm hr₂))).symm
  have t₃ := ((FoamEq.mul_left (mul_mem_cells hu hp₃) hpa).mul_right (mul_mem_cells hm hr₂)).symm
  have s₀ := FoamEq.mul_left (mul_mem_cells hu ha) hone
  have k₀ := F₁.mul_right hr₀
  have k₁ := F₂.mul_right hr₁'
  have k₂ := F₃.mul_right hr₂
  simp only [M, mul_add, mul_one, mul_assoc, zero_mul] at s₀ t₁ t₂ t₃ k₀ k₁ k₂
  have hua : FoamEq k n o W V (u * a) (M * r₁ + (p₂ * M + p₃ * M) * r₂) := by
    have e := s₀.trans ((k₀.add (t₁.trans k₁)).add (t₂.trans (t₃.trans k₂)))
    simpa [M, mul_assoc] using e
  have hcup : FoamEq k n o V V (b * (u * a)) (m * r₂) := by
    refine (FoamEq.mul_left hb hua).trans ?_
    have g₁ := hba.mul_right (mul_mem_cells hm hr₁')
    have g₂ := hbpa.mul_right (mul_mem_cells hm hr₂)
    have g₃ := hqb.symm.mul_right (mul_mem_cells ha (mul_mem_cells hm hr₂))
    have g₄ := FoamEq.mul_left hq (hba.mul_right (mul_mem_cells hm hr₂))
    simp only [mul_assoc, zero_mul, one_mul, mul_zero] at g₁ g₂ g₃ g₄
    have e := g₁.add (g₂.add (g₃.trans g₄))
    simpa [M, mul_add, add_mul, mul_assoc] using e
  have z₁ := (FoamEq.mul_left (mul_mem_cells hu ha) hcup).mul_right hb
  have z₂ := (F₁.mul_right hr₂).mul_right hb
  rw [hld]
  simp only [M, u, mul_assoc, zero_mul] at z₁ z₂ ⊢
  exact z₁.trans z₂

/-- The crossings of three rungs of the same colour satisfy the braid relation. -/
theorem eeeBraid (h : A + 3 ≤ n) (hf : f + 3 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f) (eeeWeb L A f)
      (eeeLower k L A f R * eeeUpper k L A f R * eeeLower k L A f R)
      (eeeUpper k L A f R * eeeLower k L A f R * eeeUpper k L A f R) := by
  obtain ⟨hu, hl, hp₁, hp₂, hp₃⟩ := eee_mem (k := k) (L := L) (f := f) (R := R) h
  obtain ⟨h₁, h₂, h₃, h₄, c₁, c₃, s, -⟩ := eee_relations (k := k) (L := L) (R := R) h hf
  let C := endFoamCon k n (some (eraseZeros (L ++ [A, f + 3] ++ R))) (eeeWeb L A f)
  let t₁ : endFoams k n _ _ := ⟨_, hl⟩
  let t₂ : endFoams k n _ _ := ⟨_, hu⟩
  let x₁ : endFoams k n _ _ := ⟨_, hp₁⟩
  let x₂ : endFoams k n _ _ := ⟨_, hp₂⟩
  let x₃ : endFoams k n _ _ := ⟨_, hp₃⟩
  have e := eq_of_sq_eq_zero_of_dot_slides (S := C.Quotient) (t₁ := (t₁ : C.Quotient))
    (t₂ := (t₂ : C.Quotient)) (x₁ := (x₁ : C.Quotient)) (x₂ := (x₂ : C.Quotient))
    (x₃ := (x₃ : C.Quotient)) (C.eq.2 h₁) (C.eq.2 h₂) (C.eq.2 h₃) (C.eq.2 h₄) (C.eq.2 c₁)
    (C.eq.2 c₃) (C.eq.2 s) (C.eq.2 (eeeUpper_lower_sq h hf))
  exact C.eq.1 (show ((t₁ * t₂ * t₁ : endFoams k n _ _) : C.Quotient) =
    ((t₂ * t₁ * t₂ : endFoams k n _ _) : C.Quotient) from e)

end FoamCat
