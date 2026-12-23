/-
Lemmas only: the homology of the top states of a layer of tiles is a summand.
-/
import Canon.Lemmas.Grid.TileSurface.Layer
import Canon.Lemmas.Grid.TileSurface.SupportedHomology

/-!
# The homology of the top states of a layer

For a layer over a closed set `C` of states, the states of the extreme layer grading span a direct
summand whose homology is that of the top states
(`Grid.Diagram.nonempty_avoidingHomology_topStates_equiv`): the states of smaller weight are an
exact subcomplex and those of larger weight an exact quotient.  When the layer grading is constant
on `C` the two homologies are thus equal; when two of its values carry homology the homology of
`C` is a sum of two parts (`Grid.Diagram.nonempty_avoidingHomology_prod_equiv`).
-/

open Finsupp

namespace Grid

variable {n : ℕ}

namespace Diagram

variable {G : Diagram n} {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ}
  {Q : Set (Fin n × Fin n)}

variable (G) in
/-- The homology in degree `d` of the complex of a closed set `C` for the rectangles avoiding
`Q`. -/
abbrev avoidingHomology (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Q : Set (Fin n × Fin n)) (C : Set (Equiv.Perm (Fin n))) (d : ℤ) : Type _ :=
  supportedHomology (avoidingBoundary k S Q) (G.degreePart C d) (G.degreePart C (d + 1))

/-- The part of a degree of a union. -/
theorem degreePart_union (B N : Set (Equiv.Perm (Fin n))) (d : ℤ) :
    G.degreePart (B ∪ N) d = G.degreePart B d ∪ G.degreePart N d := by
  ext x
  simp [degreePart, or_and_right]

/-- Disjoint sets have disjoint parts in a degree. -/
theorem disjoint_degreePart {B N : Set (Equiv.Perm (Fin n))} (h : Disjoint B N) (d : ℤ) :
    Disjoint (G.degreePart B d) (G.degreePart N d) :=
  h.mono (fun _ hx => hx.1) fun _ hx => hx.1

/-- Two disjoint closed sets give a product. -/
theorem nonempty_avoidingHomology_prod_equiv (hQ : G.ContainsMarks Q)
    {B N : Set (Equiv.Perm (Fin n))} (hdisj : Disjoint B N) (hB : IsClosedUnder Q B)
    (hN : IsClosedUnder Q N) (d : ℤ) :
    Nonempty ((G.avoidingHomology k S Q B d × G.avoidingHomology k S Q N d) ≃ₗ[k]
      G.avoidingHomology k S Q (B ∪ N) d) := by
  have h := nonempty_supportedHomology_equiv_prod (D := avoidingBoundary k S Q)
    (B := fun e => G.degreePart B e) (N := fun e => G.degreePart N e)
    (fun e => disjoint_degreePart hdisj e)
    (fun e z hz => avoidingBoundary_mem hQ S (fun r hr => (hB r hr).1) hz)
    (fun e z hz => avoidingBoundary_mem hQ S (fun r hr => (hN r hr).1) hz) d
  beta_reduce at h
  rw [← degreePart_union, ← degreePart_union] at h
  exact h

variable {ι : Type*} [Fintype ι] {T : ι → RectB n} {σ : ι → ℤˣ} {a : ι → ℤ}

/-- **The homology of the top states.**  It is the homology of the states of the extreme layer
grading, which are closed under the rectangles avoiding `Q`. -/
theorem nonempty_avoidingHomology_topStates_equiv (hG : ∀ i j, G.comp i = G.comp j)
    (hQ : G.ContainsMarks Q) (hS : IsSignFunction k S) (hL : IsLayer Q T σ a)
    {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder Q C) (d : ℤ) :
    Nonempty (G.avoidingHomology k S (Q ∪ cornerCells T) (topStates T σ C) d ≃ₗ[k]
      G.avoidingHomology k S Q
        {x | x ∈ C ∧ ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card =
          ((Finset.univ.filter fun t => σ t = 1).card : ℤ)} d) := by
  classical
  set P : ℤ := ((Finset.univ.filter fun t => σ t = 1).card : ℤ)
  set A : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card with hA
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hQ' : Q ∪ cornerCells T = Q := Set.union_eq_left.2 fun p ⟨t, _⟩ => isEmptyElim t
    have h1 : topStates T σ C = C := by
      ext x
      simp [topStates]
    have h2 : {x | x ∈ C ∧ A x = P} = C := by
      ext x
      simp [hA, P]
    rw [hQ', h1, h2]
    exact ⟨LinearEquiv.refl k _⟩
  set Ψ : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, a t * (tileColumns (T t) x).card with hΨdef
  set ψ : ℤ := ∑ t, a t * if σ t = 1 then 1 else 0
  have hΨ : IsCornerDrop Q T Ψ := hL.isCornerDrop
  set top : Set (Equiv.Perm (Fin n)) := topStates T σ C with htop
  set L : Set (Equiv.Perm (Fin n)) :=
    {x | x ∈ C ∧ A x = P ∧ Ψ x ≤ ψ ∧ x ∉ top} with hLdef
  set U : Set (Equiv.Perm (Fin n)) := {x | x ∈ C ∧ A x = P ∧ ψ < Ψ x} with hUdef
  have htopval : ∀ x ∈ top, A x = P ∧ Ψ x = ψ := by
    rintro x ⟨-, hx⟩
    refine ⟨?_, Finset.sum_congr rfl fun t _ => by simp only [hx t, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]⟩
    simp only [hA, P, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hx t]
    rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]
  have hcrowd : ∀ x ∈ C, A x = P → x ∉ top → IsCrowded T x := fun x hxC hxA hx =>
    isCrowded_of_not_top hxA fun h => hx ⟨hxC, h⟩
  have hstep : ∀ r : EmptyRectB n, r.rect.Avoids Q →
      (r.src ∈ C ↔ r.tgt ∈ C) ∧ A r.tgt = A r.src ∧ Ψ r.tgt ≤ Ψ r.src ∧
        (r.rect.Avoids (cornerCells T) → Ψ r.tgt = Ψ r.src ∧ (r.tgt ∈ top ↔ r.src ∈ top)) ∧
        (¬ r.rect.Avoids (cornerCells T) → Ψ r.tgt < Ψ r.src) := by
    intro r hr
    refine ⟨hC r hr, (hL.sum_sign_card_eq r hr).symm, ?_, fun hc => ⟨(hΨ r hr).1 hc,
      (isClosedUnder_topStates hC r (RectB.avoids_union.2 ⟨hr, hc⟩)).symm⟩, (hΨ r hr).2⟩
    by_cases hc : r.rect.Avoids (cornerCells T)
    · exact ((hΨ r hr).1 hc).le
    · exact ((hΨ r hr).2 hc).le
  have hLL : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.src ∈ L → r.tgt ∈ L := by
    intro r hr h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep r hr
    refine ⟨h1.1 h.1, h2.trans h.2.1, h3.trans h.2.2.1, fun ht => ?_⟩
    by_cases hc : r.rect.Avoids (cornerCells T)
    · exact h.2.2.2 ((h4 hc).2.1 ht)
    · exact absurd (h5 hc) (not_lt.2 ((htopval _ ht).2 ▸ h.2.2.1))
  -- the exact subcomplex
  have hLexact : ∀ e, ∀ z ∈ supported k k (G.degreePart L e), avoidingBoundary k S Q z = 0 →
      ∃ w ∈ supported k k (G.degreePart L (e + 1)), avoidingBoundary k S Q w = z := by
    intro e z hz hdz
    obtain ⟨w, hw, hw'⟩ := exists_boundary_mod_of_crowded (B := L) (N := ∅) hG hQ hL.blocks hΨ hS
      (Set.disjoint_empty _) (fun x hx => hcrowd x hx.1 hx.2.1 hx.2.2.2)
      (fun r hr hc => by
        obtain ⟨h1, h2, -, h4, -⟩ := hstep r hr
        simp only [hLdef, Set.mem_ofPred_eq, h1, h2, (h4 hc).1, (h4 hc).2])
      (fun r hr h => Or.inl (hLL r hr h))
      (fun r _ h => absurd h (Set.notMem_empty _)) hz (by rw [hdz]; exact Submodule.zero_mem _)
    refine ⟨w, hw, sub_eq_zero.1 ?_⟩
    have : G.degreePart (∅ : Set (Equiv.Perm (Fin n))) e = ∅ := by
      ext x
      simp [degreePart]
    rw [this, supported_empty] at hw'
    exact hw'
  have hdisjTL : Disjoint top L := Set.disjoint_left.2 fun x hx hx' => hx'.2.2.2 hx
  -- the two differentials agree on the top states modulo the subcomplex
  have hdiff : ∀ e, ∀ z ∈ supported k k (G.degreePart top e),
      avoidingBoundary k S (Q ∪ cornerCells T) z ∈ supported k k (G.degreePart top (e - 1)) ∧
        avoidingBoundary k S Q z - avoidingBoundary k S (Q ∪ cornerCells T) z ∈
          supported k k (G.degreePart L (e - 1)) := by
    intro e z hz
    refine ⟨avoidingBoundary_mem (hQ.union _) S
      (fun r hr => (isClosedUnder_topStates hC r hr).1) hz, ?_⟩
    rw [supported_eq_span_single] at hz
    refine Submodule.span_induction (p := fun v _ => avoidingBoundary k S Q v -
      avoidingBoundary k S (Q ∪ cornerCells T) v ∈ supported k k (G.degreePart L (e - 1)))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, ⟨hx, hxd⟩, rfl⟩
      rw [avoidingBoundary_single, avoidingBoundary_single,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun r : EmptyRectB n =>
          r.src = x ∧ r.rect.Avoids Q) (fun r => r.rect.Avoids (cornerCells T)),
        Finset.filter_filter, Finset.filter_filter]
      have hsame : Finset.univ.filter (fun r : EmptyRectB n =>
          (r.src = x ∧ r.rect.Avoids Q) ∧ r.rect.Avoids (cornerCells T)) =
          Finset.univ.filter fun r : EmptyRectB n =>
            r.src = x ∧ r.rect.Avoids (Q ∪ cornerCells T) := by
        ext r
        simp [RectB.avoids_union, and_assoc]
      rw [hsame, add_sub_cancel_left]
      refine Submodule.sum_mem _ fun r hr => single_mem_supported k _ ?_
      obtain ⟨⟨hs, hrQ⟩, hc⟩ := (Finset.mem_filter.1 hr).2
      obtain ⟨h1, h2, h3, -, h5⟩ := hstep r hrQ
      obtain ⟨hxA, hxΨ⟩ := htopval x hx
      refine ⟨⟨h1.1 (hs ▸ hx.1), by rw [h2, hs, hxA], ?_, fun ht => ?_⟩,
        by rw [(hQ.grading_tgt r hrQ).1, hs, hxd]⟩
      · rwa [hs, hxΨ] at h3
      · have := h5 hc
        rw [hs, hxΨ, (htopval _ ht).2] at this
        exact lt_irrefl _ this
    · simp
    · intro u v _ _ hu hv
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu hv
    · intro c v _ hv
      rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ c hv
  have hsq : ∀ z, avoidingBoundary k S Q (avoidingBoundary k S Q z) = 0 :=
    avoidingBoundary_avoidingBoundary G hS fun i => (hQ i).1
  obtain ⟨e1⟩ := nonempty_supportedHomology_union_equiv_right
    (D := avoidingBoundary k S Q) (D' := avoidingBoundary k S (Q ∪ cornerCells T))
    (B := fun e => G.degreePart top e) (N := fun e => G.degreePart L e)
    (fun e => disjoint_degreePart hdisjTL e)
    (fun e z hz => avoidingBoundary_mem hQ S hLL hz) hdiff hsq hLexact d
  -- the exact quotient
  have hWW : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.src ∈ top ∪ L → r.tgt ∈ top ∪ L := by
    intro r hr h
    obtain ⟨h1, h2, h3, -, -⟩ := hstep r hr
    by_cases ht : r.tgt ∈ top
    · exact Or.inl ht
    · rcases h with h | h
      · obtain ⟨hxA, hxΨ⟩ := htopval _ h
        exact Or.inr ⟨h1.1 h.1, h2.trans hxA, h3.trans hxΨ.le, ht⟩
      · exact Or.inr (hLL r hr h)
  have hUtop : ∀ x ∈ U, x ∉ top := fun x hx ht => hx.2.2.ne' (htopval x ht).2
  obtain ⟨e2⟩ := nonempty_supportedHomology_union_equiv_left
    (D := avoidingBoundary k S Q)
    (B := fun e => G.degreePart U e) (N := fun e => G.degreePart (top ∪ L) e)
    (fun e z hz => avoidingBoundary_mem hQ S hWW hz) hsq
    (fun e z hz hdz => exists_boundary_mod_of_crowded (B := U) (N := top ∪ L) hG hQ hL.blocks hΨ
      hS (Set.disjoint_left.2 fun x hx hx' => hx'.elim (hUtop x hx)
        fun h => absurd hx.2.2 (not_lt.2 h.2.2.1))
      (fun x hx => hcrowd x hx.1 hx.2.1 (hUtop x hx))
      (fun r hr hc => by
        obtain ⟨h1, h2, -, h4, -⟩ := hstep r hr
        simp only [hUdef, Set.mem_ofPred_eq, h1, h2, (h4 hc).1])
      (fun r hr h => by
        obtain ⟨h1, h2, -, -, -⟩ := hstep r hr
        by_cases h6 : ψ < Ψ r.tgt
        · exact Or.inl ⟨h1.1 h.1, h2.trans h.2.1, h6⟩
        · by_cases ht : r.tgt ∈ top
          · exact Or.inr (Or.inl ht)
          · exact Or.inr (Or.inr ⟨h1.1 h.1, h2.trans h.2.1, not_lt.1 h6, ht⟩))
      hWW hz hdz) d
  have hset : {x | x ∈ C ∧ A x = P} = U ∪ (top ∪ L) := by
    ext x
    constructor
    · rintro ⟨hxC, hxA⟩
      by_cases h : ψ < Ψ x
      · exact Or.inl ⟨hxC, hxA, h⟩
      · by_cases ht : x ∈ top
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ⟨hxC, hxA, not_lt.1 h, ht⟩)
    · rintro (h | h | h)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, (htopval x h).1⟩
      · exact ⟨h.1, h.2.1⟩
  rw [hset]
  rw [← degreePart_union, ← degreePart_union] at e1 e2
  exact ⟨e1.symm.trans e2⟩

/-- **Constant layer grading.**  If the layer grading takes its extreme value on all states of
`C`, passing to the top states keeps the homology. -/
theorem nonempty_avoidingHomology_topStates_equiv_of_forall (hG : ∀ i j, G.comp i = G.comp j)
    (hQ : G.ContainsMarks Q) (hS : IsSignFunction k S) (hL : IsLayer Q T σ a)
    {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder Q C)
    (hA : ∀ x ∈ C, ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card =
      ((Finset.univ.filter fun t => σ t = 1).card : ℤ)) (d : ℤ) :
    Nonempty (G.avoidingHomology k S (Q ∪ cornerCells T) (topStates T σ C) d ≃ₗ[k]
      G.avoidingHomology k S Q C d) := by
  have h := nonempty_avoidingHomology_topStates_equiv (k := k) hG hQ hS hL hC d
  rwa [show {x | x ∈ C ∧ ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card =
      ((Finset.univ.filter fun t => σ t = 1).card : ℤ)} = C from
    Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, hA x h⟩⟩] at h

end Diagram

end Grid
