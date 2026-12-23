/-
A degree of the generators of a bordered code.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeParity
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Degrees of the generators of a bordered code

A function on the crossings of a closed code whose alternating sum over the corners of each face
vanishes gives the generators a degree that the differential keeps.  The boundaries of two domains
have intersection number zero, so in a bordered code closed by the peripheral circle the two pairs
of opposite crossings of this circle are not both ends of domains.  Hence there is such a function
that tells the crossings of one of these pairs apart, and the degree changes along the boundary.

## Main results

* `FurtherProofs.GraphManifold.sum_pairing`: the boundaries of two domains.
* `FurtherProofs.GraphManifold.exists_isGraded_rat`: the degree of a bordered code.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open Finset Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.CurveClassification BorderedFloer.CurvePairing BorderedFloer.CurveTwist
  FloerAnalysis FloerAnalysis.BDC FloerTheory.BorderedUniqueness
  FloerTheory.BorderedUniqueness.CodeSquare

section closed

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}

/-- The alternating sum of a function of the corners at a crossing. -/
def corners (m : ℕ) : (Fin m × ZMod 4 → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun φ p := φ (p, 1) + φ (p, 3) - φ (p, 0) - φ (p, 2)
  map_add' φ ψ := by
    ext p
    simp only [Pi.add_apply]
    ring
  map_smul' a φ := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **The boundaries of two domains** have intersection number zero. -/
theorem sum_pairing (hc : CodeDarts.IsDartCode edge circ) {φ ψ : Fin m × ZMod 4 → ℚ}
    (hφ : ∀ d, φ (faceNext edge d) = φ d) (hψ : ∀ d, ψ (faceNext edge d) = ψ d) :
    ∑ p, (corners m φ p * (ψ (p, 0) + ψ (p, 2)) - corners m ψ p * (φ (p, 0) + φ (p, 2))) = 0 := by
  have hback : ∀ {φ : Fin m × ZMod 4 → ℚ}, (∀ d, φ (faceNext edge d) = φ d) →
      ∀ d : Fin m × ZMod 4, φ (d.1, d.2 - 1) = φ (edge d) := fun {φ} hφ d => by
    have h := hφ (edge d)
    rwa [faceNext, hc.edge_edge] at h
  let ω : Fin m × ZMod 4 → ℚ := fun d => φ (edge d) * ψ d - φ d * ψ (edge d)
  have hω : ∀ b, ∑ d with CodeDarts.endColour d = b, ω d = 0 := fun b => by
    refine sum_involution (fun d _ => edge d) (fun d _ => ?_) (fun d _ _ => hc.edge_ne d)
      (fun d hd => ?_) fun d _ => hc.edge_edge d
    · simp only [ω, hc.edge_edge]
      ring
    · exact mem_filter.2 ⟨mem_univ _, (hc.colour_edge d).trans (mem_filter.1 hd).2⟩
  have hsum : ∀ b, ∑ d with CodeDarts.endColour d = b, ω d =
      ∑ p, ∑ j : ZMod 4 with decide (j = 1 ∨ j = 3) = b, ω (p, j) := fun b => by
    simp only [sum_filter]
    rw [Fintype.sum_prod_type]
    rfl
  have h₀ := (hsum false).symm.trans (hω false)
  have h₁ := (hsum true).symm.trans (hω true)
  rw [show (univ.filter fun j : ZMod 4 => decide (j = 1 ∨ j = 3) = false) = {0, 2} by decide] at h₀
  rw [show (univ.filter fun j : ZMod 4 => decide (j = 1 ∨ j = 3) = true) = {1, 3} by decide] at h₁
  rw [← sub_self (0 : ℚ)]
  nth_rewrite 1 [← h₀]
  rw [← h₁, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_pair (by decide), sum_pair (by decide)]
  simp only [ω, ← hback hφ, ← hback hψ, corners, LinearMap.coe_mk, AddHom.coe_mk,
    show (0 : ZMod 4) - 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
    show (1 : ZMod 4) - 1 = 0 by decide, show (3 : ZMod 4) - 1 = 2 by decide]
  ring

/-- The functions of the faces of a code that vanish at the marked corners. -/
def faceFunctions (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) :
    Submodule ℚ (Fin m × ZMod 4 → ℚ) where
  carrier := {φ | (∀ d, φ (faceNext edge d) = φ d) ∧ ∀ d ∈ P, φ d = 0}
  add_mem' h h' := ⟨fun d => congrArg₂ (· + ·) (h.1 d) (h'.1 d), fun d hd => by
    rw [Pi.add_apply, h.2 d hd, h'.2 d hd, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' a _ h := ⟨fun d => congrArg (a * ·) (h.1 d), fun d hd => by
    rw [Pi.smul_apply, h.2 d hd, smul_zero]⟩

end closed

section bordered

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The values of a function of the faces of the closed code around the peripheral circle. -/
theorem faceFunctions_peripheral (h : IsLoopCode p₀ edge low P)
    {φ : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℚ}
    (hφ : φ ∈ faceFunctions (closeEdge p₀ edge) (closeMarked p₀ edge P)) (j : ZMod 4) :
    φ (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 0) = 0 ∧
      φ (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 3) = 0 ∧
        φ (closeVertex p₀ (Sum.inr (peripheralCrossing (j + 1))), 2) =
          φ (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 1) := by
  have H := isGluedCode_close (up := fun _ => (0 : Fin (g + 1))) h
  refine ⟨hφ.2 _ ((H.mem_right _ _).2 (Or.inl ?_)), hφ.2 _ ((H.mem_right _ _).2 (Or.inl ?_)), ?_⟩
  · exact (by decide : ∀ j, (Peripheral.crossing j, 0) ∈ Peripheral.marked) j
  · exact (by decide : ∀ j, (Peripheral.crossing j, 3) ∈ Peripheral.marked) j
  · have e := H.edge_right (peripheralCrossing j) (peripheralCrossing (j + 1)) 1 3
      ((by decide : ∀ j, Peripheral.edge (Peripheral.crossing j, 1) =
        (Peripheral.crossing (j + 1), 3)) j)
    rw [← hφ.1 (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 1), faceNext, e,
      show (3 : ZMod 4) - 1 = 2 by decide]

/-- **Opposite crossings of the peripheral circle** are not both ends of domains. -/
theorem exists_notMem_map_corners (h : IsCircleCode p₀ edge low up P) :
    ∃ j : ZMod 4, Pi.single (closeVertex p₀ (Sum.inr (peripheralCrossing (j + 2)))) (1 : ℚ) -
      Pi.single (closeVertex p₀ (Sum.inr (peripheralCrossing j))) 1 ∉
        (faceFunctions (closeEdge p₀ edge) (closeMarked p₀ edge P)).map (corners _) := by
  by_contra hall
  push Not at hall
  obtain ⟨φ, hφ, hφ'⟩ := hall 0
  obtain ⟨ψ, hψ, hψ'⟩ := hall 1
  set q : ZMod 4 → Fin (Fintype.card (CloseVertex p₀)) := fun j =>
    closeVertex p₀ (Sum.inr (peripheralCrossing j))
  have hq : ∀ i j, q i = q j ↔ i = j := fun i j => by
    simp only [q, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Subtype.ext_iff, peripheralCrossing]
    exact (by decide : ∀ i j, Peripheral.crossing i = Peripheral.crossing j ↔ i = j) i j
  -- a function of the faces with these corners, around the circle
  have hval : ∀ {φ} (_ : φ ∈ faceFunctions (closeEdge p₀ edge) (closeMarked p₀ edge P)) (i : ZMod 4)
      (_ : corners _ φ = Pi.single (q (i + 2)) 1 - Pi.single (q i) 1) (j : ZMod 4),
      φ (q j, 0) = 0 ∧ φ (q (j + 1), 2) = φ (q j, 1) ∧ φ (q (j + 1), 1) - φ (q j, 1) =
        (if j + 1 = i + 2 then 1 else 0) - if j + 1 = i then 1 else 0 := fun {φ} hφ i hi j => by
    obtain ⟨h0, -, h2⟩ := faceFunctions_peripheral h.toIsLoopCode hφ j
    obtain ⟨h0', h3, -⟩ := faceFunctions_peripheral h.toIsLoopCode hφ (j + 1)
    refine ⟨h0, h2, ?_⟩
    have := congrFun hi (q (j + 1))
    simp only [corners, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.single_apply, hq] at this
    rw [← this, ← h2]
    simp only [q, h0', h3]
    ring
  have key := sum_pairing (isDartCode_close h) hφ.1 hψ.1
  rw [hφ', hψ'] at key
  simp only [Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true] at key
  have a₀ : φ (q 1, 1) - φ (q 0, 1) = 0 := (hval hφ 0 hφ' 0).2.2.trans (by decide +kernel)
  have a₁ : φ (q 2, 1) - φ (q 1, 1) = 1 := (hval hφ 0 hφ' 1).2.2.trans (by decide +kernel)
  have b₁ : ψ (q 2, 1) - ψ (q 1, 1) = 0 := (hval hψ 1 hψ' 1).2.2.trans (by decide +kernel)
  have b₂ : ψ (q 3, 1) - ψ (q 2, 1) = 1 := (hval hψ 1 hψ' 2).2.2.trans (by decide +kernel)
  have c₁ : φ (q 1, 2) = φ (q 0, 1) := (hval hφ 0 hφ' 0).2.1
  have c₃ : φ (q (1 + 2), 2) = φ (q 2, 1) := (hval hφ 0 hφ' 2).2.1
  have d₀ : ψ (q 0, 2) = ψ (q 3, 1) := (hval hψ 1 hψ' 3).2.1
  have d₂ : ψ (q (0 + 2), 2) = ψ (q 1, 1) := (hval hψ 1 hψ' 1).2.1
  rw [(hval hφ 0 hφ' _).1, (hval hφ 0 hφ' _).1, (hval hψ 1 hψ' _).1, (hval hψ 1 hψ' _).1, c₁, c₃,
    d₀, d₂] at key
  linarith

/-- **A degree of the generators of a bordered code** that the structure matrix keeps.  Passing to
the opposite side changes it by constants that are not all zero. -/
theorem exists_isGraded_rat (h : IsCircleCode p₀ edge low up P)
    {N : TypeD (BorderedGenerators p₀ low up)} (hδ : N.δ = typeDMatrix p₀ edge low up P) :
    ∃ (σ : Fin 4 → BorderedGenerators p₀ low up → ℚ) (η : Fin 4 → ℚ), IsGraded N σ 0 η ∧
      (∀ k, η (k + 2) = -η k) ∧ ∃ k, η k ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_notMem_map_corners h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hj
  let F : Fin (Fintype.card (CloseVertex p₀)) → ℚ := fun p => f (Pi.single p 1)
  have hfF : ∀ v, f v = ∑ p, v p * F p := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_eq_mul]
    exact congrArg (fun w => v p * f w) (funext fun i => by simp [Pi.single_apply, eq_comm])
  have hdom : ∀ {S x y}, HeegaardFloer.IsDomain (closeEdge p₀ edge) (closeMarked p₀ edge P)
      (CodeDarts.ind S) x y → ∑ p ∈ y, F p = ∑ p ∈ x, F p := fun {S x y} hd => by
    have hφ : (fun d => (CodeDarts.ind S d : ℚ)) ∈
        faceFunctions (closeEdge p₀ edge) (closeMarked p₀ edge P) :=
      ⟨fun d => congrArg Int.cast (hd.1 d),
        fun d hP => (congrArg Int.cast (hd.2.1 d hP)).trans Int.cast_zero⟩
    have h0 : f (corners _ fun d => (CodeDarts.ind S d : ℚ)) = 0 := hle ⟨_, hφ, rfl⟩
    have hc : ∀ p, corners _ (fun d => (CodeDarts.ind S d : ℚ)) p =
        (if p ∈ y then 1 else 0) - if p ∈ x then 1 else 0 := fun p => by
      have := congrArg (Int.cast (R := ℚ)) (hd.2.2 p)
      push_cast at this
      exact this
    rw [hfF] at h0
    simp only [hc, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_mem,
      univ_inter] at h0
    exact sub_eq_zero.1 h0
  refine ⟨fun s x => ∑ p ∈ closeGenerator p₀ x.1 s, F p,
    fun k => F (sideCrossing p₀ (k + 2)) - F (sideCrossing p₀ k), ⟨add_zero 0, ?_, ?_⟩,
    fun k => ?_, ?_⟩
  · intro x y k l hne
    rw [hδ] at hne
    obtain ⟨hk, hl⟩ := idem_of_block_ne_zero h.toIsLoopCode hne
    change block (typeDMatrix p₀ edge low up P) k l x y ≠ 0 at hne
    rw [block_eq_polygonCount h.toIsLoopCode x y hk hl] at hne
    obtain ⟨S, hS⟩ := card_pos.1 (Nat.pos_of_ne_zero fun h0 => hne (by
      rw [polygonCount] at *
      rw [h0, Nat.cast_zero]))
    rw [add_zero]
    exact (mem_filter.1 hS).2.elim (fun h => hdom h.1) fun h => hdom h.1
  · intro k x hk
    have hmem := (sideCrossing_mem_iff (p₀ := p₀) x.1 k k).2 rfl
    have hnot : sideCrossing p₀ (k + 2) ∉ (closeGenerator p₀ x.1 k).erase (sideCrossing p₀ k) :=
      fun h => (by decide : ∀ k : Fin 4, k + 2 ≠ k) k
        ((sideCrossing_mem_iff x.1 k _).1 (mem_of_mem_erase h))
    rw [closeGenerator_add_two, sum_insert hnot, ← add_sum_erase _ _ hmem]
    ring
  · show F (sideCrossing p₀ (k + 2 + 2)) - F (sideCrossing p₀ (k + 2)) = -(_ - _)
    rw [show k + 2 + 2 = k from (by decide : ∀ k : Fin 4, k + 2 + 2 = k) k, neg_sub]
  · obtain ⟨s, rfl, hs⟩ := (by decide : ∀ j : ZMod 4, ∃ s : Fin 4, -(s.val : ZMod 4) = j ∧
      -((s + 2 : Fin 4).val : ZMod 4) = j + 2) j
    refine ⟨s, ?_⟩
    rwa [map_sub, ← hs] at hf

end bordered

end FurtherProofs.GraphManifold
