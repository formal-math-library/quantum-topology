import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlTrace
import Canon.TemperleyLieb.JonesWenzl

/-!
# Jones–Wenzl idempotents

Under the isomorphism of the two Temperley–Lieb algebras the Jones–Wenzl elements of the proofs,
which run Wenzl's recursion inside the algebra on all strands, are the official ones, which add one
strand in each step. This holds over every commutative ring, for every loop value and every number
of strands. The two characterisations of a Jones–Wenzl idempotent correspond as well.

## Main results

* `algEquiv_jonesWenzl`: the two recursions give the same element.
* `isJonesWenzl_iff`: the two characterisations by the generators agree.
* `isInternalClasp_iff`: the two characterisations by the diagrams agree.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon Polynomial

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- One more vertical strand on the right of an element of the Temperley–Lieb algebra of the proofs
is the official map that adds a strand. -/
theorem algEquiv_tensorHom_id_one (x : TemperleyLieb δ n) :
    algEquiv δ (n + 1) (End.of (TL.tensorHom δ x.asHom (𝟙 (TLCat.of δ 1)))) =
      TemperleyLiebB.TL.addStrand R δ n (algEquiv δ n x) := by
  rw [TL.tensorHom_eq]
  exact (homEquiv_tensorHomBilin x.asHom (𝟙 (TLCat.of δ 1))).trans
    (congrArg (TemperleyLiebB.tensorLin (homEquiv δ n n x)) (homEquiv_id 1))

variable (δ) in
/-- The Jones–Wenzl element of the proofs is the official one, for every number of strands and every
loop value, also where the recursion divides by a non-unit. -/
theorem algEquiv_jonesWenzl : ∀ n : ℕ,
    algEquiv δ n (TL.jonesWenzl δ n) = TemperleyLiebB.jonesWenzl R δ n
  | 0 => map_one _
  | 1 => map_one _
  | n + 2 => by
    have h : algEquiv δ (n + 2) (TL.wenzlSeq δ (n + 2) (n + 1)) =
        TemperleyLiebB.TL.addStrand R δ (n + 1) (TemperleyLiebB.jonesWenzl R δ (n + 1)) := by
      rw [← algEquiv_jonesWenzl (n + 1), ← algEquiv_tensorHom_id_one]
      exact congrArg (algEquiv δ (n + 2))
        (TL.tensorHom_wenzlSeq_id_one (δ := δ) (n := n + 1) (n + 1) le_rfl).symm
    have he : algEquiv δ (n + 2) (TL.eNat δ (n + 2) n) =
        TemperleyLiebB.TL.gen R δ n (Nat.lt_succ_self (n + 1)) := by
      rw [TL.eNat_of_lt (show n < n + 2 - 1 by omega), algEquiv_e]
    rw [TL.jonesWenzl, TL.wenzlSeq, TemperleyLiebB.jonesWenzl, map_sub, map_smul, map_mul, map_mul,
      h, he, Nat.cast_succ]

/-- A homomorphism of rings that sends the elements of `s` into `t` sends the two-sided ideal
spanned by `s` into that spanned by `t`. -/
theorem map_mem_span {F A B : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B] (e : F)
    {s : Set A} {t : Set B} (h : ∀ y ∈ s, e y ∈ t) {x : A} (hx : x ∈ TwoSidedIdeal.span s) :
    e x ∈ TwoSidedIdeal.span t := by
  have hs : TwoSidedIdeal.span s ≤ (TwoSidedIdeal.span t).comap e :=
    TwoSidedIdeal.span_le.2 fun y hy => (TwoSidedIdeal.mem_comap e).2
      (TwoSidedIdeal.subset_span (h y hy))
  exact (TwoSidedIdeal.mem_comap e).1 (hs hx)

/-- An element of the Temperley–Lieb algebra of the proofs is a Jones–Wenzl idempotent exactly when
its image in the official algebra is one. -/
theorem isJonesWenzl_iff (f : TemperleyLieb δ n) :
    TL.IsJonesWenzl f ↔ TemperleyLiebB.IsJonesWenzlIdempotent (algEquiv δ n f) := by
  have hgen (i : ℕ) (hi : i + 1 < n) : TemperleyLiebB.TL.gen R δ i hi =
      algEquiv δ n (TL.e δ ⟨i, by omega⟩) := (algEquiv_e ⟨i, by omega⟩).symm
  have hspan : 1 - f ∈ TwoSidedIdeal.span (Set.range (TL.e δ (n := n))) ↔
      algEquiv δ n f - 1 ∈ TwoSidedIdeal.span
        {x : TemperleyLiebB.TL R δ n | ∃ i hi, x = TemperleyLiebB.TL.gen R δ i hi} := by
    rw [← map_one (algEquiv δ n), ← map_sub, ← neg_sub, neg_mem_iff]
    refine ⟨map_mem_span (algEquiv δ n) ?_, fun h => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, by omega, algEquiv_e i⟩
    · have h' := map_mem_span (algEquiv δ n).symm
        (t := Set.range (TL.e δ (n := n))) ?_ h
      · simpa using h'
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨⟨i, by omega⟩, by simp [hgen]⟩
  refine ⟨fun h => ⟨?_, hspan.1 h.one_sub_mem, fun i hi => ?_⟩, fun h => ⟨?_, hspan.2 h.2.1,
    fun i => ?_, fun i => ?_⟩⟩
  · rw [← map_mul, h.isIdempotentElem]
  · rw [hgen, ← map_mul, ← map_mul, h.e_mul, h.mul_e, map_zero]
    exact ⟨rfl, rfl⟩
  · exact (algEquiv δ n).injective ((map_mul _ _ _).trans h.1)
  · refine (algEquiv δ n).injective ?_
    rw [map_mul, algEquiv_e, (h.2.2 _ _).1, map_zero]
  · refine (algEquiv δ n).injective ?_
    rw [map_mul, algEquiv_e, (h.2.2 _ _).2, map_zero]

/-- An element of the Temperley–Lieb algebra of the proofs is an internal clasp exactly when its
image in the official algebra is one. -/
theorem isInternalClasp_iff (f : TemperleyLieb δ n) :
    TL.IsInternalClasp f ↔ TemperleyLiebB.IsInternalClasp (algEquiv δ n f) := by
  have hone : TemperleyLiebB.TL.basis R δ n (TemperleyLiebB.Diagram.id n) = 1 := by
    rw [← matchingEquiv_id, ← algEquiv_basis, TL.basis_apply]
    exact map_one (algEquiv δ n)
  have hmul (D : PlanarMatching n n) : f * End.of (TL.diagram δ D) = 0 ↔
      algEquiv δ n f * TemperleyLiebB.TL.basis R δ n (matchingEquiv n n D) = 0 := by
    rw [← algEquiv_basis, TL.basis_apply, ← map_mul, map_eq_zero_iff _ (algEquiv δ n).injective]
  refine ⟨fun h => ⟨(eps_algEquiv f).trans h.idCoeff_eq_one, fun E hE => ?_⟩,
    fun h => ⟨(eps_algEquiv f).symm.trans h.1, fun D hD => (hmul D).2 ?_⟩⟩
  · obtain ⟨D, rfl⟩ := (matchingEquiv n n).surjective E
    exact (hmul D).1 (h.mul_diagram D fun hD => hE (by rw [hD, matchingEquiv_id, hone]))
  · cases subsingleton_or_nontrivial R with
    | inl _ =>
      have := Module.subsingleton R (TemperleyLiebB.TL R δ n)
      exact Subsingleton.elim _ _
    | inr _ =>
      refine h.2 _ fun hE => hD ((matchingEquiv n n).injective ?_)
      exact (TemperleyLiebB.TL.basis R δ n).injective (hE.trans hone.symm)

end Published2.Links.TemperleyLieb
