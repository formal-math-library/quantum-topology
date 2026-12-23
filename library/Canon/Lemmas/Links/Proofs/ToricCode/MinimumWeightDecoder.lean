import Canon.Lemmas.Links.Proofs.ToricCode.DetectionEvents
import Canon.Lemmas.Links.ToricCode.LinkBoundary
import Canon.Published.ToricCode.MinimumWeightDecoder
import Canon.ToricCode.NoisyMemory.Proofs.MemoryDecoder

/-!
# Minimum-weight decoding of the toric code memory, in two forms

The decoder `ToricCode.minWeightDecoder` of the toric code memory chooses in each of the two sectors
a history with the least number of errors. The predicate
`Published.ToricCode.IsMinimumWeightDecoder` says of a decoder that it makes such a choice, for any
two weights of the errors of qubits and of the wrong measurements.

## Main results

* `Published.Links.MinimumWeightDecoder.isMinimalChain_minChain`: the chosen histories have minimal
  weight.
* `Published.Links.MinimumWeightDecoder.isMinimumWeightDecoder`: the chosen decoder is a
  minimum-weight decoder when both kinds of errors have the same weight.
-/

open EdgeTrail TorusChain ToricCode

namespace Published.Links.MinimumWeightDecoder

section Chain

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] [Fintype ι] {s t : ι → V}
  {R : SourceTargetQuiver} [Fintype R.I₁] [DecidableEq R.I₀] {φ : R.I₁ ≃ ι} {ψ : R.I₀ ≃ V}

omit [Fintype V] [DecidableEq ι] in
/-- A bijection of links that keeps the two ends of a link, in any order, keeps the boundaries of
chains. -/
theorem linkBoundary_comp (h : ∀ e, s(ψ (R.s e), ψ (R.t e)) = s(s (φ e), t (φ e)))
    (c : ι → ZMod 2) (x : R.I₀) :
    ToricCode.linkBoundary R (c ∘ φ) x = boundary s t c (ψ x) := by
  rw [ToricCode.linkBoundary_apply, boundary]
  refine Fintype.sum_equiv φ _ _ fun e => ?_
  rw [Function.comp_apply]
  rcases Sym2.eq_iff.1 (h e) with h | h
  · rw [← h.1, ← h.2]
    simp only [ψ.apply_eq_iff_eq]
  · rw [← h.1, ← h.2, add_comm (ite _ _ _)]
    simp only [ψ.apply_eq_iff_eq]

/-- The chosen chain of least size is a chain of minimal weight if all links have the same
weight. -/
theorem isMinimalChain_minChain (h : ∀ e, s(ψ (R.s e), ψ (R.t e)) = s(s (φ e), t (φ e))) {a : ℝ}
    (ha : 0 ≤ a) (c : ι → ZMod 2) :
    ToricCode.IsMinimalChain R (fun _ => a) (fun x => boundary s t c (ψ x))
      (chain (minChain s t (boundary s t c)) ∘ φ) := by
  have hs := minChain_spec (s := s) (t := t) (support c)
  rw [chain_support] at hs
  have hcard : ∀ z : ι → ZMod 2, ∑ e with (z ∘ φ) e = 1, a = (support z).card * a := fun z => by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 2
    refine Finset.card_equiv φ fun e => ?_
    simp [support]
  refine ⟨?_, fun c' hc' => ?_⟩
  · ext x
    rw [linkBoundary_comp h, hs.1]
  · obtain ⟨z, rfl⟩ : ∃ z, z ∘ φ = c' := ⟨c' ∘ φ.symm, by simp [Function.comp_assoc]⟩
    rw [hcard, hcard, support_chain]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hs.2 _ ?_)) ha
    rw [chain_support]
    ext v
    obtain ⟨x, rfl⟩ := ψ.surjective v
    rw [← linkBoundary_comp h, hc']

end Chain

section Spacetime

variable {Q : SourceTargetQuiver} {V ι : Type*} {s t : ι → V} (φ : Q.I₁ ≃ ι) (ψ : Q.I₀ ≃ V) (T : ℕ)

/-- The links of the space-time lattice as the edges of a history. -/
def historyEquiv : (ToricCode.spacetimeLattice Q T).I₁ ≃ ι × Fin T ⊕ V × Fin T :=
  ((φ.sumCongr ψ).prodCongr (Equiv.refl (Fin T))).trans (Equiv.sumProdDistrib ι V (Fin T))

variable {φ ψ T}

/-- The links of the space-time lattice have the same ends as the edges of a history. -/
theorem ends_historyEquiv (h : ∀ e, s(ψ (Q.s e), ψ (Q.t e)) = s(s (φ e), t (φ e)))
    (l : (ToricCode.spacetimeLattice Q T).I₁) :
    s((ψ.prodCongr (Equiv.refl _)) ((ToricCode.spacetimeLattice Q T).s l),
      (ψ.prodCongr (Equiv.refl _)) ((ToricCode.spacetimeLattice Q T).t l)) =
      s(histSrc s (historyEquiv φ ψ T l), histTgt t (historyEquiv φ ψ T l)) := by
  obtain ⟨e | x, k⟩ := l
  · have := h e
    simp [historyEquiv, histSrc, histTgt] at this ⊢
    exact this
  · simp [historyEquiv, histSrc, histTgt]

/-- The projections of a history to the lattice agree. -/
theorem timeProjection_comp_historyEquiv (z : ι × Fin T ⊕ V × Fin T → ZMod 2) (e : Q.I₁) :
    ToricCode.timeProjection (z ∘ historyEquiv φ ψ T) e = proj z (φ e) :=
  rfl

end Spacetime

section Torus

open CombinatorialMapB hiding dual

variable (L : ℕ) [NeZero L]

/-- The links of the square lattice on the torus, as pairs of a site and a direction. -/
def siteLink : (ToricCode.torusLattice L).I₁ ≃ Edge L :=
  (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)).symm

/-- The links of the dual lattice, as pairs of a site and a direction. -/
def faceLink : (ToricCode.dualTorusLattice L).I₁ ≃ Edge L :=
  (siteLink L).trans (Function.Involutive.toPerm dual dual_dual)

variable {L} {T : ℕ}

/-- The links of the square lattice have the same ends in both forms. -/
theorem ends_siteLink (e : (ToricCode.torusLattice L).I₁) :
    s(Equiv.refl (Site L) ((ToricCode.torusLattice L).s e),
      Equiv.refl (Site L) ((ToricCode.torusLattice L).t e)) =
      s(src (siteLink L e), tgt (siteLink L e)) := by
  obtain ⟨x, y, k⟩ := e
  fin_cases k <;>
    simp [siteLink, squareTorus, ofTables, squareTorusFlip, squareTorusFlipFun,
      Function.Involutive.toPerm, src, tgt]

/-- The links of the dual lattice have the same ends in both forms, up to the reflection of the
torus at the origin. -/
theorem ends_faceLink (e : (ToricCode.dualTorusLattice L).I₁) :
    s(Equiv.neg (Site L) ((ToricCode.dualTorusLattice L).s e),
      Equiv.neg (Site L) ((ToricCode.dualTorusLattice L).t e)) =
      s(src (faceLink L e), tgt (faceLink L e)) := by
  obtain ⟨x, y, k⟩ := e
  fin_cases k <;>
    simp [siteLink, faceLink, squareTorus, ofTables, squareTorusFlip, squareTorusFlipFun,
      Function.Involutive.toPerm, src, tgt, dual, CombinatorialMapB.dual, squareTorusFace,
      sub_eq_neg_add]

/-- The detection events of the star operators are the boundary of the history of their sector. -/
theorem detectionEvents_inl (ω : NoiseHistory L L) :
    ToricCode.detectionEvents (fun t x => (syndromeHistory L ω).1 t (.inl x),
        fun x => (syndromeHistory L ω).2 (.inl x)) =
      boundary (histSrc src) (histTgt tgt) (sectorEquiv L ω).1 := by
  rw [← DetectionEvents.detect_eq]
  simp [syndromeHistory, syndrome_inl, Prod.snd_sum, nestEquiv_sum, sectorEquiv,
    ← detect_eq_boundary]

/-- The detection events of the plaquette operators are the boundary of the history of their sector,
up to the reflection of the torus at the origin. -/
theorem detectionEvents_inr (ω : NoiseHistory L L) :
    ToricCode.detectionEvents (fun t x => (syndromeHistory L ω).1 t (.inr x),
        fun x => (syndromeHistory L ω).2 (.inr x)) =
      fun x => boundary (histSrc src) (histTgt tgt) (sectorEquiv L ω).2
        ((Equiv.neg (Site L)).prodCongr (Equiv.refl _) x) := by
  have h : boundary (histSrc src) (histTgt tgt) (sectorEquiv L ω).2 =
      detect (fun t x => (syndromeHistory L ω).1 t (.inr (-x)))
        (fun x => (syndromeHistory L ω).2 (.inr (-x))) := by
    simp [syndromeHistory, syndrome_inr, Prod.fst_sum, nestEquiv_sum_comp_dual, sectorEquiv,
      ← detect_eq_boundary]
  rw [h, ← DetectionEvents.detect_eq]
  funext x
  simp [detect]

/-- With equal weights all links of the space-time lattice have the same weight. -/
theorem weight_eq (Q : SourceTargetQuiver) (a : ℝ) :
    (fun l : (ToricCode.spacetimeLattice Q T).I₁ =>
      Sum.elim (fun _ => a) (fun _ => a) l.1) = fun _ => a :=
  funext fun l => by cases l.1 <;> rfl

/-- The phase flips are corrected along a history of minimal weight. -/
theorem isMinimumWeightCorrection_snd {a : ℝ} (ha : 0 ≤ a) (ω : NoiseHistory L L) :
    ToricCode.IsMinimumWeightCorrection (Q := ToricCode.torusLattice L) a a
      (fun t x => (syndromeHistory L ω).1 t (.inl x), fun x => (syndromeHistory L ω).2 (.inl x))
      (minWeightDecoder L (syndromeHistory L ω)).2 := by
  have h := isMinimalChain_minChain (ends_historyEquiv (T := L) ends_siteLink) ha
    (sectorEquiv L ω).1
  refine ⟨chain (minChain (histSrc src) (histTgt tgt) (boundary (histSrc src) (histTgt tgt)
    (sectorEquiv L ω).1)) ∘ historyEquiv (siteLink L) (Equiv.refl _) L, ?_, ?_⟩
  · rw [weight_eq, detectionEvents_inl]
    exact h
  · funext e
    rw [timeProjection_comp_historyEquiv, ← minWeightDecoder_syndromeHistory_snd, nestEquiv_apply]
    rfl

/-- The bit flips are corrected along a history of minimal weight on the dual lattice. -/
theorem isMinimumWeightCorrection_fst {a : ℝ} (ha : 0 ≤ a) (ω : NoiseHistory L L) :
    ToricCode.IsMinimumWeightCorrection (Q := ToricCode.dualTorusLattice L) a a
      (fun t x => (syndromeHistory L ω).1 t (.inr x), fun x => (syndromeHistory L ω).2 (.inr x))
      (minWeightDecoder L (syndromeHistory L ω)).1 := by
  have h := isMinimalChain_minChain (ends_historyEquiv (T := L) ends_faceLink) ha
    (sectorEquiv L ω).2
  refine ⟨chain (minChain (histSrc src) (histTgt tgt) (boundary (histSrc src) (histTgt tgt)
    (sectorEquiv L ω).2)) ∘ historyEquiv (faceLink L) (Equiv.neg _) L, ?_, ?_⟩
  · rw [weight_eq, detectionEvents_inr]
    exact h
  · funext e
    have h1 : dual (faceLink L e) = siteLink L e := dual_dual _
    rw [timeProjection_comp_historyEquiv, ← minWeightDecoder_syndromeHistory_fst,
      Function.comp_apply, h1, nestEquiv_apply]
    rfl

/-- **`ToricCode.minWeightDecoder` is a decoder in the sense of
`Published.ToricCode.IsMinimumWeightDecoder`**, when the errors of qubits and the wrong measurements
have the same weight `a ≥ 0`. -/
theorem isMinimumWeightDecoder {a : ℝ} (ha : 0 ≤ a) :
    ToricCode.IsMinimumWeightDecoder L a a (minWeightDecoder L) := by
  rintro _ ⟨ω, rfl⟩
  exact ⟨isMinimumWeightCorrection_snd ha ω, isMinimumWeightCorrection_fst ha ω⟩

end Torus

end Published.Links.MinimumWeightDecoder
