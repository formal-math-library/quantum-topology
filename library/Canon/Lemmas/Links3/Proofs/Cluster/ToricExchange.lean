import Canon.Lemmas.Links3.Cluster.QuantumExchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame.Exchange

/-!
# Exchanging a variable of a toric frame

An exchange of the proofs is given by the exponents of two monomials, an official one by a column
that is compatible with the form of the frame.  The official exchanges are the exchanges of the
proofs with two properties: the two monomials have no common factor, and the form is positive on
the basis vector of the exchanged index and the difference of the exponents.  The new variable, the
change of the exponents, the form and the frame are then the same.

## Main definitions and results

* `Published3.Links.ToricExchange.exchangeEquiv`: the exchanges of the two presentations.
* `Published3.Links.ToricExchange.sum_eq`, `Published3.Links.ToricExchange.map_eq`,
  `Published3.Links.ToricExchange.matrix_eq`, `Published3.Links.ToricExchange.frame_eq`.
-/

namespace Published3.Links.ToricExchange

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [CommRing k] {v : kˣ} {F : Type*}
  [DivisionRing F] [Algebra k F] {T : Canon.ToricFrame v F ι}

/-- The exchanges of the proofs whose monomials have no common factor, in the order that the form
determines. -/
def IsReduced (E : T.Exchange) : Prop :=
  0 < T.pairing (Pi.single E.index 1) (E.pos - E.neg) ∧
    ∀ j ≠ E.index, min (E.pos j) (E.neg j) = 0

/-- The exponents of a reduced exchange are the two parts of their difference. -/
theorem pos_neg_eq {E : T.Exchange} (h : IsReduced E) :
    (E.pos - E.neg)⁺ - Pi.single E.index 1 = E.pos ∧
      (E.pos - E.neg)⁻ - Pi.single E.index 1 = E.neg := by
  have key (j : ι) : max (E.pos j - E.neg j) 0 - (Pi.single E.index 1 : ι → ℤ) j = E.pos j ∧
      max (-(E.pos j - E.neg j)) 0 - (Pi.single E.index 1 : ι → ℤ) j = E.neg j := by
    by_cases hj : j = E.index
    · rw [hj, E.pos_index, E.neg_index, Pi.single_eq_same]
      decide
    · rw [Pi.single_eq_of_ne hj]
      have := h.2 j hj
      omega
  exact ⟨funext fun j => (key j).1, funext fun j => (key j).2⟩

/-- The exchange of the proofs that belongs to an official one. -/
def ofColumn {i : ι} (e : QuantumExchange T.Λ i) : T.Exchange where
  index := i
  pos := e.column⁺ - Pi.single i 1
  neg := e.column⁻ - Pi.single i 1
  pos_index := by simp [e.column_self]
  neg_index := by simp [e.column_self]
  pos_ne_neg h := by
    have h1 : e.column = 0 := by
      rw [← posPart_sub_negPart e.column, sub_left_inj.1 h, sub_self]
    have h2 := (e.compatible.2 ⟨i, Finset.mem_singleton_self i⟩).1
    simp [QuantumSeed.compatDiagonal, h1] at h2
  pairing_pos α hα := by
    rw [← sub_eq_zero, ← T.pairing_sub_right, sub_sub_sub_cancel_right, posPart_sub_negPart]
    exact (e.dotProduct_column α).trans (by rw [hα, zero_mul])

/-- The difference of the exponents of an official exchange is its column. -/
theorem ofColumn_sub {i : ι} (e : QuantumExchange T.Λ i) :
    (ofColumn e).pos - (ofColumn e).neg = e.column :=
  (sub_sub_sub_cancel_right _ _ _).trans (posPart_sub_negPart _)

/-- The monomials of an official exchange have no common factor. -/
theorem isReduced_ofColumn {i : ι} (e : QuantumExchange T.Λ i) : IsReduced (ofColumn e) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ofColumn_sub]
    exact (e.compatible.2 ⟨i, Finset.mem_singleton_self i⟩).1.trans_eq
      (single_one_dotProduct i (T.Λ *ᵥ e.column)).symm
  · change min (max (e.column j) 0 - (Pi.single i 1 : ι → ℤ) j)
      (max (-e.column j) 0 - (Pi.single i 1 : ι → ℤ) j) = 0
    rw [Pi.single_eq_of_ne (show j ≠ i from hj)]
    omega

/-- The reduced exchanges of a toric frame of the proofs are the official exchanges. -/
def exchangeEquiv (T : Canon.ToricFrame v F ι) :
    {E : T.Exchange // IsReduced E} ≃ Σ i, QuantumExchange T.Λ i where
  toFun E := ⟨E.1.index, E.1.pos - E.1.neg, T.Λ_skew, fun l => by
    have hl : (l : ι) = E.1.index := Finset.mem_singleton.1 l.2
    have key (j : ι) : (T.Λ * replicateCol ({E.1.index} : Finset ι) (E.1.pos - E.1.neg)) j l =
        T.pairing (Pi.single j 1) (E.1.pos - E.1.neg) :=
      (single_one_dotProduct j (T.Λ *ᵥ (E.1.pos - E.1.neg))).symm
    refine ⟨?_, fun j hj => ?_⟩
    · rw [QuantumSeed.compatDiagonal, key, hl]
      exact E.2.1
    · rw [key, T.pairing_sub_right, sub_eq_zero]
      exact E.1.pairing_pos _ (Pi.single_eq_of_ne (hl ▸ hj.symm) _)⟩
  invFun e := ⟨ofColumn e.2, isReduced_ofColumn e.2⟩
  left_inv E := by
    obtain ⟨⟨i, p, n, h1, h2, h3, h4⟩, h⟩ := E
    refine Subtype.ext ?_
    have h5 := pos_neg_eq h
    simp only [ofColumn, h5.1, h5.2]
  right_inv e := Sigma.ext rfl (heq_of_eq (QuantumExchange.ext (ofColumn_sub e.2)))

variable {i : ι} (e : QuantumExchange T.Λ i)

/-- The new variable is the official one. -/
theorem sum_eq : (ofColumn e).sum = e.binomial T.M :=
  rfl

omit [Fintype ι] in
/-- The part of a vector away from an index. -/
private theorem sub_smul_single (γ : ι → ℤ) : γ - γ i • Pi.single i 1 = Function.update γ i 0 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The change of the exponents is the official one. -/
theorem map_eq (γ : ι → ℤ) : (ofColumn e).map γ = e.exponentMatrix 1 *ᵥ γ := by
  rw [e.exponentMatrix_mulVec, Units.val_one, one_smul, ← sub_smul_single]
  exact (ofColumn e).map_eq γ

/-- The form of the new frame is the official one. -/
theorem matrix_eq : (ofColumn e).matrix = e.mutatedForm 1 := by
  refine Cluster.QuantumSeed.matrix_eq_of_dotProduct_eq fun α β => ?_
  rw [(ofColumn e).dotProduct_matrix_mulVec, map_eq, map_eq, QuantumExchange.mutatedForm,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec α, vecMul_transpose]
  rfl

/-- The new frame is the official one. -/
theorem frame_eq : (ofColumn e).frame = e.mutatedFrame 1 v T.M := by
  ext γ
  rw [e.mutatedFrame_eq T.M_mul T.linearIndependent_M (fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := T.exists_fraction x
    exact ⟨b, hb, a, ha, hb0, rfl⟩) 1 γ, ← sub_smul_single]
  have h := (ofColumn e).pairing_pos (γ - γ i • Pi.single i 1) (by simp [ofColumn])
  exact congrArg (fun d => v ^ (-(γ i * d)) • (T.M _ * _)) h.symm

end Published3.Links.ToricExchange
