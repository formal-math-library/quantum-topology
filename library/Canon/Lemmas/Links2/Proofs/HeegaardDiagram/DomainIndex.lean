/-
Domains of index one of a code and of a combinatorial Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Strip
import Canon.Lemmas.Links2.Proofs.HeegaardDiagram.DiagramCode
import Canon.Published2.DomainIndex

/-!
# Domains of index one

In the proofs a domain of a code is a function on corners, and four times its index is a sum of
coefficients that is right for diagrams whose regions without basepoint are bigons and squares.  The
official domains of a pointed Heegaard diagram are functions on regions, and their index is given by
the formula of Lipshitz.  For the code of a diagram of this kind the domains of index one in the
proofs correspond to the positive ones among the official domains of index one.

## Main statements

* `Published2.Links.HeegaardDiagram.indexSum_eq`: the sum is four times the official index.
* `Published2.Links.HeegaardDiagram.bijOn_indexOne`: the domains of index one correspond.
-/

open Finset HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts Published2.DomainIndex

namespace Published2.Links.HeegaardDiagram

variable {D : PointedHeegaardDiagram} {m : ℕ} {e : D.Point ≃ Fin m}

/-- The boundary along the lower circles of the boundary of a chain, at a point, in terms of the
coefficients at the four corners. -/
theorem alphaBoundary_eq [DecidableEq D.Point] (φ : D.Region → ℤ) (p : D.Point) :
    D.alphaBoundary φ p = φ (cornerRegion e (e p, 1)) + φ (cornerRegion e (e p, 3)) -
      φ (cornerRegion e (e p, 0)) - φ (cornerRegion e (e p, 2)) := by
  obtain ⟨p0, p1, p2, p3⟩ := cornerRegion_apply e p
  obtain ⟨a, ⟨q, ha⟩, hu⟩ := D.alpha_tail p
  obtain ⟨a', ⟨q', ha'⟩, hu'⟩ := D.alpha_head p
  have h1 := D.alpha_corner a p q ha
  have h2 := D.alpha_corner a' q' p ha'
  have hin : ∑ b, (D.alphaEnds b).elim 0 (fun x => if x.2 = p then D.alphaPart φ b else 0) =
      D.alphaPart φ a' := by
    rw [Finset.sum_eq_single a' (fun b _ hb => ?_) fun h => absurd (mem_univ _) h, ha']
    · exact if_pos rfl
    · cases hx : D.alphaEnds b with
      | none => rfl
      | some x => exact if_neg fun hp => hb (hu' b ⟨x.1, by rw [hx, ← hp]⟩)
  have hout : ∑ b, (D.alphaEnds b).elim 0 (fun x => if x.1 = p then D.alphaPart φ b else 0) =
      D.alphaPart φ a := by
    rw [Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd (mem_univ _) h, ha]
    · exact if_pos rfl
    · cases hx : D.alphaEnds b with
      | none => rfl
      | some x => exact if_neg fun hp => hb (hu b ⟨x.2, by rw [hx, ← hp]⟩)
  have key : D.alphaBoundary φ p = D.alphaPart φ a' - D.alphaPart φ a := by
    rw [← hin, ← hout, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases D.alphaEnds b with
    | none => rfl
    | some x =>
      show D.alphaPart φ b * _ = _ - _
      simp only [Option.elim_some]
      split_ifs <;> ring
  rw [key, PointedHeegaardDiagram.alphaPart, PointedHeegaardDiagram.alphaPart, h1.1, h1.2.1,
    h2.2.2.1, h2.2.2.2, p0, p1, p2, p3]
  ring

/-- The sum of the coefficients around a point. -/
theorem sum_corner (φ : D.Region → ℤ) (p : D.Point) :
    ∑ j : ZMod 4, φ (cornerRegion e (e p, j)) = ∑ s : Bool, ∑ t : Bool, φ (D.corner p s t) := by
  obtain ⟨p0, p1, p2, p3⟩ := cornerRegion_apply e p
  refine (Fin.sum_univ_four fun j : ZMod 4 => φ (cornerRegion e (e p, j))).trans ?_
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg φ p0) (congrArg φ p1))
    (congrArg φ p2)) (congrArg φ p3)).trans ?_
  simp only [Fintype.sum_bool]
  cases D.positive p <;> simp only [Bool.not_true, Bool.not_false] <;> ring

/-- The number of the corners of a region. -/
theorem card_corners (R : D.Region) [DecidablePred fun d => cornerRegion e d = R] :
    Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} =
      (univ.filter fun d => cornerRegion e d = R).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((cornerEquiv (e := e)).subtypeEquiv fun d => Iff.rfl).symm

/-- A region with two or four corners has a corner. -/
theorem exists_cornerRegion_eq {R : D.Region}
    (hR : Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} = 2 ∨
      Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} = 4) :
    ∃ d, cornerRegion e d = R := by
  classical
  rw [card_corners (e := e)] at hR
  obtain ⟨d, hd⟩ := card_pos.1 (show 0 < (univ.filter fun d => cornerRegion e d = R).card by omega)
  exact ⟨d, (mem_filter.1 hd).2⟩

variable {edge : Fin m × ZMod 4 → Fin m × ZMod 4} (h : IsEdgeMap e edge)
include h

/-- In a region with one boundary cycle that has two or four corners, a corner comes back to itself
after two steps exactly when there are two corners. -/
theorem faceNext_faceNext_eq_iff {R : D.Region} (hR : Nat.card (D.boundaryCycles R) = 1)
    [DecidablePred fun d => cornerRegion e d = R]
    (hn : (univ.filter fun d => cornerRegion e d = R).card = 2 ∨
      (univ.filter fun d => cornerRegion e d = R).card = 4) {σ : Equiv.Perm (Fin m × ZMod 4)}
    (hσ : ∀ d, σ d = faceNext edge d) {d : Fin m × ZMod 4} (hd : cornerRegion e d = R) :
    σ (σ d) = d ↔ (univ.filter fun d => cornerRegion e d = R).card = 2 := by
  have hσR : ∀ d, cornerRegion e (σ d) = cornerRegion e d := fun d => by
    rw [hσ, cornerRegion_faceNext h]
  constructor
  · intro h2
    refine hn.resolve_right fun h4 => ?_
    have hsub : (univ.filter fun d => cornerRegion e d = R) ⊆ {d, σ d} := fun d' hd' => by
      obtain ⟨n, hn⟩ := (sameCycle_of_card_boundaryCycles h hR hσ hd
        (mem_filter.1 hd').2).exists_nat_pow_eq
      rw [← hn, mem_insert, mem_singleton]
      clear hn
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih <;> rw [ih]
        exacts [Or.inr rfl, Or.inl h2]
    have := (card_le_card hsub).trans card_le_two
    omega
  · intro h2
    by_contra hne
    have h1 : σ d ≠ d := fun h1 => hne (by rw [h1, h1])
    have h3 : ({d, σ d, σ (σ d)} : Finset _).card = 3 :=
      card_eq_three.2 ⟨_, _, _, h1.symm, Ne.symm hne, fun h4 => h1 (σ.injective h4).symm, rfl⟩
    have hsub : {d, σ d, σ (σ d)} ⊆ univ.filter fun d => cornerRegion e d = R := fun d' hd' => by
      simp only [mem_insert, mem_singleton] at hd'
      rcases hd' with rfl | rfl | rfl <;> simp [hσR, hd]
    have := card_le_card hsub
    omega

variable {circ : Fin m × Bool → Fin (D.g + D.k - 1)} (hα : ∀ p, circ (e p, false) = D.alphaOf p)
  (hβ : ∀ p, circ (e p, true) = D.betaOf p)
  (hD : ∀ R, (∀ i, D.basepoint i ≠ R) → Nat.card (D.boundaryCycles R) = 1 ∧
    (Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} = 2 ∨
      Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} = 4))
include hD

/-- Four times the index of a domain that avoids the basepoints is the index sum of the code. -/
theorem indexSum_eq (x y : D.Generator) {φ : D.Region → ℤ} (h0 : ∀ i, φ (D.basepoint i) = 0) :
    (DartMap.indexSum (codeMap (h.isDartCode hα hβ)) (fun d => d.1 ∈ x.points.map e.toEmbedding)
      (fun d => d.1 ∈ y.points.map e.toEmbedding) (fun d => φ (cornerRegion e d)) : ℚ) =
        4 * maslovIndex x y φ := by
  classical
  have hσ := codeMap_next (h.isDartCode hα hβ)
  have hpt : ∀ z : D.Generator, ((∑ d with d.1 ∈ z.points.map e.toEmbedding,
      φ (cornerRegion e d) : ℤ) : ℚ) = 4 * pointMeasure z φ := fun z => by
    have h1 : (univ.filter fun d : Fin m × ZMod 4 => d.1 ∈ z.points.map e.toEmbedding) =
        z.points.map e.toEmbedding ×ˢ univ := by
      ext
      simp
    rw [h1, sum_product, sum_map, pointMeasure, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Equiv.coe_toEmbedding, sum_corner, mul_div_cancel₀ _ (by norm_num)]
    push_cast
    rfl
  have heuler : ((∑ d with (codeMap (h.isDartCode hα hβ)).next
      ((codeMap (h.isDartCode hα hβ)).next d) = d, φ (cornerRegion e d) : ℤ) : ℚ) =
        4 * eulerMeasure D φ := by
    rw [← sum_fiberwise _ (cornerRegion e), eulerMeasure, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun R _ => ?_
    by_cases hR : ∃ i, D.basepoint i = R
    · obtain ⟨i, rfl⟩ := hR
      rw [sum_eq_zero fun d hd => by rw [(mem_filter.1 hd).2, h0], h0]
      simp
    · obtain ⟨h1, h2⟩ := hD R (not_exists.1 hR)
      rw [card_corners (e := e)] at h2 ⊢
      have h3 := fun d => faceNext_faceNext_eq_iff h h1 h2 hσ (d := d)
      rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, h1, filter_filter]
      rcases h2 with h2 | h2
      · rw [filter_congr (q := fun d => cornerRegion e d = R)
          fun d _ => ⟨fun hd => hd.2, fun hd => ⟨(h3 d hd).2 h2, hd⟩⟩, h2]
        push_cast [nsmul_eq_mul]
        ring
      · rw [filter_false_of_mem fun d _ hd => by
          have := (h3 d hd.2).1 hd.1
          omega, h2]
        push_cast [card_empty, zero_smul]
        ring
  rw [DartMap.indexSum, maslovIndex, mul_add, mul_add, ← hpt, ← hpt, ← heuler]
  push_cast
  congr!

variable {P : Finset (Fin m × ZMod 4)}
  (hP : ∀ d, d ∈ P ↔ ∃ i, D.basepoint i = cornerRegion e d)
include hP

/-- A chain that avoids the basepoints is a positive official domain of index one if and only if its
coefficients at the corners are a domain of index one of the code. -/
theorem mem_indexOne_iff [DecidableEq D.Point] (x y : D.Generator) {φ : D.Region → ℤ}
    (h0 : ∀ i, φ (D.basepoint i) = 0) :
    (fun d => φ (cornerRegion e d)) ∈ Gadget.indexOne (h.isDartCode hα hβ) P
        (x.points.map e.toEmbedding) (y.points.map e.toEmbedding) ↔
      φ ∈ indexOneDomains x y ∧ D.IsPositive φ := by
  have hdom : IsDomain edge P (fun d => φ (cornerRegion e d)) (x.points.map e.toEmbedding)
      (y.points.map e.toEmbedding) ↔ φ ∈ D.domainsZero x y := by
    have hmem : ∀ (z : D.Generator) p,
        (if e p ∈ z.points.map e.toEmbedding then (1 : ℤ) else 0) = z.chain p := fun z p => by
      simp [PointedHeegaardDiagram.Generator.chain]
    constructor
    · rintro ⟨-, -, h3⟩
      refine ⟨funext fun p => ?_, h0⟩
      rw [alphaBoundary_eq (e := e), h3, hmem, hmem]
      rfl
    · rintro ⟨h1, -⟩
      refine ⟨fun d => congrArg φ (cornerRegion_faceNext h d), fun d hd => ?_, fun k => ?_⟩
      · obtain ⟨i, hi⟩ := (hP d).1 hd
        exact (congrArg φ hi).symm.trans (h0 i)
      · obtain ⟨p, rfl⟩ := e.surjective k
        rw [← alphaBoundary_eq, hmem, hmem, show D.alphaBoundary φ = y.chain - x.chain from h1]
        rfl
  have hpos : (∀ d, 0 ≤ φ (cornerRegion e d)) ↔ D.IsPositive φ := by
    refine ⟨fun h1 R => ?_, fun h1 d => h1 _⟩
    by_cases hR : ∃ i, D.basepoint i = R
    · obtain ⟨i, rfl⟩ := hR
      exact (h0 i).ge
    · obtain ⟨d, rfl⟩ := exists_cornerRegion_eq (e := e) (hD R (not_exists.1 hR)).2
      exact h1 d
  have hind := indexSum_eq h hα hβ hD x y h0
  refine (and_congr hdom ((and_congr hpos ?_).trans and_comm)).trans and_assoc.symm
  rw [← Int.cast_inj (α := ℚ), hind]
  push_cast
  constructor <;> intro h1 <;> linarith

/-- **Domains of index one.**  In a diagram whose regions without basepoint are bigons and squares,
the positive official domains of index one are the domains of index one of its code: a domain goes
to its coefficients at the corners. -/
theorem bijOn_indexOne [DecidableEq D.Point] (x y : D.Generator) :
    Set.BijOn (fun φ d => φ (cornerRegion e d)) {φ ∈ indexOneDomains x y | D.IsPositive φ}
      (Gadget.indexOne (h.isDartCode hα hβ) P (x.points.map e.toEmbedding)
        (y.points.map e.toEmbedding)) := by
  classical
  refine ⟨fun φ hφ => (mem_indexOne_iff h hα hβ hD hP x y hφ.1.1.2).2 hφ, fun φ hφ ψ hψ hh =>
    funext fun R => ?_, fun F hF => ?_⟩
  · by_cases hR : ∃ i, D.basepoint i = R
    · obtain ⟨i, rfl⟩ := hR
      rw [hφ.1.1.2, hψ.1.1.2]
    · obtain ⟨d, rfl⟩ := exists_cornerRegion_eq (e := e) (hD R (not_exists.1 hR)).2
      exact congrFun hh d
  · have hσ := codeMap_next (h.isDartCode hα hβ)
    have hcon : ∀ d d', (∀ i, D.basepoint i ≠ cornerRegion e d) →
        cornerRegion e d' = cornerRegion e d → F d' = F d := fun d d' hd hdd' => by
      obtain ⟨n, hn⟩ :=
        (sameCycle_of_card_boundaryCycles h (hD _ hd).1 hσ hdd' rfl).exists_nat_pow_eq
      rw [← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, hF.1.1, ih]
    let φ : D.Region → ℤ := fun R =>
      if h : (∀ i, D.basepoint i ≠ R) ∧ ∃ d, cornerRegion e d = R then F h.2.choose else 0
    have hφ : (fun d => φ (cornerRegion e d)) = F := funext fun d => by
      by_cases hd : ∀ i, D.basepoint i ≠ cornerRegion e d
      · have hex : ∃ d', cornerRegion e d' = cornerRegion e d := ⟨d, rfl⟩
        exact (dif_pos ⟨hd, hex⟩).trans (hcon d _ hd hex.choose_spec)
      · rw [show φ (cornerRegion e d) = 0 from dif_neg fun hh => hd hh.1]
        push Not at hd
        exact (hF.1.2.1 d ((hP d).2 hd)).symm
    have h0 : ∀ i, φ (D.basepoint i) = 0 := fun i => dif_neg fun hh => hh.1 i rfl
    exact ⟨φ, (mem_indexOne_iff h hα hβ hD hP x y h0).1 (hφ ▸ hF), hφ⟩

end Published2.Links.HeegaardDiagram
