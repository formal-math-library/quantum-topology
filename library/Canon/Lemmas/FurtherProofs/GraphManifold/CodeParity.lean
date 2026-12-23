/-
The parity of the generators of a bordered code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.StructureEquation
import Canon.Lemmas.FloerAnalysis.BDC.SignedCrossings
import Canon.Lemmas.FurtherProofs.GraphManifold.Graded

/-!
# The parity of a bordered code

A generator of a bordered code together with a side in its idempotent is a generator of the code
closed by the peripheral circle.  An orientation of the circles of the closed code gives it a sign,
and the coefficients of the structure matrix count polygons of the closed code, which change the
signs.  So the signs are a grading of the type D structure by parity.

## Main definitions

* `FurtherProofs.GraphManifold.generatorSign`: the sign of a generator of a closed code.
* `FurtherProofs.GraphManifold.codeParity`: the parity of a generator of a bordered code on a
  side.

## Main results

* `FurtherProofs.GraphManifold.isGraded_codeParity`: the parity is a grading.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open Finset Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.CurveClassification BorderedFloer.CurvePairing BorderedFloer.CurveTwist
  FloerAnalysis FloerAnalysis.BDC FloerTheory.BorderedUniqueness
  FloerTheory.BorderedUniqueness.CodeSquare

section closed

variable {m g : ℕ} {circ : Fin m × Bool → Fin g} {ε : Fin m → ℤˣ} {x : Finset (Fin m)}

/-- The sign of a generator of a closed code with the signs `ε` at the crossings. -/
def generatorSign (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) :
    {x : Finset (Fin m) // IsGenerator circ x} → ℤˣ :=
  (exists_generatorSign circ ε).choose

/-- The sign is that of the permutation of the circles times those at the crossings. -/
theorem generatorSign_eq (x : {x : Finset (Fin m) // IsGenerator circ x}) {c : Fin g → Fin m}
    {σ : Equiv.Perm (Fin g)}
    (h : ∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) :
    generatorSign circ ε x = Equiv.Perm.sign σ * ∏ p ∈ x.1, ε p :=
  (exists_generatorSign circ ε).choose_spec.1 x c σ h

/-- The signs add up to the determinant of the crossing matrix. -/
theorem det_crossingMatrix (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) :
    (crossingMatrix circ ε).det = ∑ x, (generatorSign circ ε x : ℤ) :=
  (exists_generatorSign circ ε).choose_spec.2

/-- Moving one point of a generator to another crossing of the same two circles. -/
theorem generatorSign_insert_erase (hx : IsGenerator circ x) {p q : Fin m} (hp : p ∈ x)
    (hq : q ∉ x) (hpq : ∀ b, circ (q, b) = circ (p, b)) :
    ∃ hx' : IsGenerator circ (insert q (x.erase p)),
      generatorSign circ ε ⟨_, hx'⟩ * ε p = generatorSign circ ε ⟨x, hx⟩ * ε q := by
  obtain ⟨⟨c, σ⟩, h, -⟩ := existsUnique_tuple hx
  simp only at h
  have hcp : c (circ (p, true)) = p := CodeDarts.eq_of_circ_eq hx hp (h _).1 (h _).2.1
  have h' : ∀ i, update c (circ (p, true)) q i ∈ insert q (x.erase p) ∧
      circ (update c (circ (p, true)) q i, true) = i ∧
        circ (update c (circ (p, true)) q i, false) = σ i := fun i => by
    by_cases hi : i = circ (p, true)
    · subst hi
      rw [update_self]
      exact ⟨mem_insert_self _ _, hpq true, by rw [hpq, ← (h _).2.2, hcp]⟩
    · rw [update_of_ne hi]
      refine ⟨mem_insert_of_mem (mem_erase.2 ⟨fun e => hi ?_, (h i).1⟩), (h i).2⟩
      rw [← e, (h i).2.1]
  have hx' : IsGenerator circ (insert q (x.erase p)) := by
    have hcard : (univ.image c).card = x.card := by
      rw [image_tuple hx fun i => ⟨(h i).1, (h i).2.1⟩]
    rw [card_image_of_injective _ (injective_tuple fun i => (h i).2.1)] at hcard
    have hsub : univ.image (update c (circ (p, true)) q) ⊆ insert q (x.erase p) :=
      image_subset_iff.2 fun i _ => (h' i).1
    rw [← eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ (injective_tuple fun i => (h' i).2.1), hcard,
        card_insert_of_notMem fun hq' => hq (mem_of_mem_erase hq'), card_erase_add_one hp])]
    exact isGenerator_image fun i => (h' i).2
  refine ⟨hx', ?_⟩
  rw [generatorSign_eq ⟨_, hx'⟩ h', generatorSign_eq ⟨x, hx⟩ h,
    prod_insert fun hq' => hq (mem_of_mem_erase hq'), ← mul_prod_erase x ε hp]
  ac_rfl

end closed

section bordered

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {t : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤˣ}

/-- The crossing of the peripheral circle on the side `s`. -/
def sideCrossing (p₀ : Fin m) (s : Fin 4) : Fin (Fintype.card (CloseVertex p₀)) :=
  closeVertex p₀ (Sum.inr (peripheralCrossing (-(s.val : ZMod 4))))

/-- The sign of a generator of a bordered code with a side in its idempotent. -/
def sideSign (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (t : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤˣ) (s : Fin 4)
    (x : BorderedGenerators p₀ low up) : ℤˣ :=
  if hx : IsGenerator (closeCirc p₀ low up) (closeGenerator p₀ x.1 s) then
    generatorSign (closeCirc p₀ low up) (crossingSign t) ⟨_, hx⟩ else 1

/-- The parity of a generator of a bordered code on a side. -/
def codeParity (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (t : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤˣ) (s : Fin 4)
    (x : BorderedGenerators p₀ low up) : ZMod 2 :=
  if sideSign low up t s x = 1 then 0 else 1

/-- The parity gives the sign back. -/
theorem neg_one_pow_codeParity (s : Fin 4) (x : BorderedGenerators p₀ low up) :
    (-1 : ℤ) ^ (codeParity low up t s x).val = sideSign low up t s x := by
  rcases Int.units_eq_one_or (sideSign low up t s x) with h | h <;> rw [codeParity, h] <;> decide

/-- Generators with opposite signs have different parities. -/
theorem codeParity_of_neg {s s' : Fin 4} {x y : BorderedGenerators p₀ low up}
    (h : sideSign low up t s' y = -sideSign low up t s x) :
    codeParity low up t s' y = codeParity low up t s x + 1 := by
  rw [codeParity, codeParity, h]
  rcases Int.units_eq_one_or (sideSign low up t s x) with e | e <;> rw [e] <;> decide

/-- A generator with a side in its idempotent is one of the closed code. -/
theorem isGenerator_closeGenerator (h : IsLoopCode p₀ edge low P) {s : Fin 4}
    {x : BorderedGenerators p₀ low up} (hs : sideIdem s = generatorIdem low x.1) :
    IsGenerator (closeCirc p₀ low up) (closeGenerator p₀ x.1 s) :=
  (isGluedCode_close (up := up) h).isGenerator_joinGenerator x.2 (Peripheral.side s).2
    (hs.symm.trans (Peripheral.generatorIdem_side s).symm)

/-- The sign of a generator of the closed code. -/
theorem sideSign_eq (h : IsLoopCode p₀ edge low P) {s : Fin 4} {x : BorderedGenerators p₀ low up}
    (hs : sideIdem s = generatorIdem low x.1) :
    sideSign low up t s x = generatorSign (closeCirc p₀ low up) (crossingSign t)
      ⟨_, isGenerator_closeGenerator h hs⟩ :=
  dif_pos _

/-- The ends of the crossings of the peripheral circle. -/
theorem endSign_peripheral (h : IsLoopCode p₀ edge low P)
    (ht : IsEndOrientation (closeEdge p₀ edge) t) (j : ZMod 4) :
    t (closeVertex p₀ (Sum.inr (peripheralCrossing (j + 2))), 0) =
        -t (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 0) ∧
      t (closeVertex p₀ (Sum.inr (peripheralCrossing (j + 1))), 1) =
        t (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 1) := by
  have H := isGluedCode_close (up := fun _ => (0 : Fin (g + 1))) h
  have e₀ := H.edge_right (peripheralCrossing j) (peripheralCrossing (j + 2)) 0 0
    ((by decide : ∀ j, Peripheral.edge (Peripheral.crossing j, 0) =
      (Peripheral.crossing (j + 2), 0)) j)
  have e₁ := H.edge_right (peripheralCrossing j) (peripheralCrossing (j + 1)) 1 3
    ((by decide : ∀ j, Peripheral.edge (Peripheral.crossing j, 1) =
      (Peripheral.crossing (j + 1), 3)) j)
  refine ⟨by rw [← e₀, ht.neg_edge], ?_⟩
  have h₁ := ht.neg_opposite (closeVertex p₀ (Sum.inr (peripheralCrossing (j + 1)))) 1
  rw [show (1 : ZMod 4) + 2 = 3 by decide, ← e₁, ht.neg_edge] at h₁
  exact (neg_injective h₁).symm

/-- Opposite crossings of the peripheral circle have opposite signs. -/
theorem crossingSign_sideCrossing (h : IsLoopCode p₀ edge low P)
    (ht : IsEndOrientation (closeEdge p₀ edge) t) (s : Fin 4) :
    crossingSign t (sideCrossing p₀ (s + 2)) = -crossingSign t (sideCrossing p₀ s) := by
  have hs : -((s + 2 : Fin 4).val : ZMod 4) = -(s.val : ZMod 4) + 2 := by revert s; decide
  rw [crossingSign, crossingSign, sideCrossing, sideCrossing, hs]
  obtain ⟨a, -⟩ := endSign_peripheral h ht (-(s.val : ZMod 4))
  obtain ⟨-, b⟩ := endSign_peripheral h ht (-(s.val : ZMod 4))
  obtain ⟨-, c⟩ := endSign_peripheral h ht (-(s.val : ZMod 4) + 1)
  rw [add_assoc, show (1 : ZMod 4) + 1 = 2 by decide] at c
  rw [a, c, b, neg_mul]

/-- Passing to the opposite side moves one point. -/
theorem closeGenerator_add_two (x : Finset (Fin m)) (s : Fin 4) :
    closeGenerator p₀ x (s + 2) =
      insert (sideCrossing p₀ (s + 2)) ((closeGenerator p₀ x s).erase (sideCrossing p₀ s)) := by
  ext r
  obtain ⟨p | q, rfl⟩ := (closeVertex p₀).surjective r
  · simp [closeGenerator, mem_joinGenerator_left, sideCrossing]
  · simp only [closeGenerator, mem_joinGenerator_right, sideCrossing, Peripheral.side,
      mem_singleton, mem_insert, mem_erase, ne_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq,
      Subtype.ext_iff, peripheralCrossing, not_and_self_iff, or_false]

/-- The point of a generator of the closed code on the peripheral circle. -/
theorem sideCrossing_mem_iff (x : Finset (Fin m)) (s s' : Fin 4) :
    sideCrossing p₀ s' ∈ closeGenerator p₀ x s ↔ s' = s := by
  simp only [closeGenerator, sideCrossing, mem_joinGenerator_right, Peripheral.side, mem_singleton,
    peripheralCrossing]
  revert s s'
  decide

/-- Opposite crossings of the peripheral circle lie on the same two circles. -/
theorem closeCirc_sideCrossing (h : IsLoopCode p₀ edge low P) (s : Fin 4) (b : Bool) :
    closeCirc p₀ low up (sideCrossing p₀ (s + 2), b) =
      closeCirc p₀ low up (sideCrossing p₀ s, b) := by
  have H := isGluedCode_close (up := up) h
  cases b
  · rw [sideCrossing, sideCrossing, H.circ_right, H.circ_right]
    refine congrArg (fun z => closeLower (Sum.map Sum.inr Fin.rev z)) ?_
    simp only [peripheralCrossing]
    revert s
    decide
  · rw [sideCrossing, sideCrossing, H.circ_upper, H.circ_upper]
    rfl

/-- **The parity is a grading** of the type D structure of the code. -/
theorem isGraded_codeParity (h : IsCircleCode p₀ edge low up P)
    (ht : IsEndOrientation (closeEdge p₀ edge) t) {N : TypeD (BorderedGenerators p₀ low up)}
    (hi : ∀ x, N.idem x = generatorIdem low x.1) (hδ : N.δ = typeDMatrix p₀ edge low up P) :
    IsGraded N (codeParity low up t) 1 fun _ => 1 where
  add_self := by decide
  arrow x y k l hne := by
    rw [hδ] at hne
    obtain ⟨hk, hl⟩ := idem_of_block_ne_zero h.toIsLoopCode hne
    change block (typeDMatrix p₀ edge low up P) k l x y ≠ 0 at hne
    rw [block_eq_polygonCount h.toIsLoopCode x y hk hl] at hne
    refine codeParity_of_neg ?_
    obtain ⟨F, hF⟩ := card_pos.1 (Nat.pos_of_ne_zero fun h0 => hne (by
      rw [polygonCount] at *
      rw [h0, Nat.cast_zero]))
    obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple (isGenerator_closeGenerator h.toIsLoopCode hk)
    obtain ⟨⟨d, τ⟩, hτ, -⟩ := existsUnique_tuple (isGenerator_closeGenerator h.toIsLoopCode hl)
    rw [sideSign_eq h.toIsLoopCode hk, sideSign_eq h.toIsLoopCode hl,
      generatorSign_eq ⟨_, isGenerator_closeGenerator h.toIsLoopCode hk⟩ hσ,
      generatorSign_eq ⟨_, isGenerator_closeGenerator h.toIsLoopCode hl⟩ hτ]
    exact neg_eq_iff_eq_neg.1 (sign_ne_of_isEmptyPolygon (isDartCode_close h)
      (isNiceClosedCode_close h).nice ht (isGenerator_closeGenerator h.toIsLoopCode hk)
      (isGenerator_closeGenerator h.toIsLoopCode hl) (mem_filter.1 hF).2 hσ hτ).symm
  opposite k x hk := by
    rw [hi] at hk
    have hk' : sideIdem (k + 2) = generatorIdem low x.1 := (sideIdem_add_two k).trans hk.symm
    refine codeParity_of_neg ?_
    rw [sideSign_eq h.toIsLoopCode hk.symm, sideSign_eq h.toIsLoopCode hk']
    obtain ⟨hx, he⟩ := generatorSign_insert_erase (ε := crossingSign t)
      (isGenerator_closeGenerator h.toIsLoopCode hk.symm) (p := sideCrossing p₀ k)
      (q := sideCrossing p₀ (k + 2)) ((sideCrossing_mem_iff x.1 k k).2 rfl)
      (fun h' => (by decide : ∀ k : Fin 4, k + 2 ≠ k) k ((sideCrossing_mem_iff x.1 k _).1 h'))
      (closeCirc_sideCrossing h.toIsLoopCode k)
    rw [crossingSign_sideCrossing h.toIsLoopCode ht, mul_neg, ← neg_mul, mul_left_inj] at he
    rw [← he]
    congr 2
    exact closeGenerator_add_two x.1 k

end bordered

end FurtherProofs.GraphManifold
