import Canon.Export.Skein.LeadingTerm
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Skein.QuantumTorusLeading

/-!
# Leading terms in a quantum torus and in the Chekhov–Fock algebra

The proofs compare the exponents of the monomials of a quantum torus by a degree function `ℓ` on the
lattice (`Skein.QuantumTorus.HasLeading ℓ x a`). The official leading terms of the Chekhov–Fock
algebra compare exponents edge by edge (`Export.HasInvertibleLeadingTerm v side x a`). On the
Chekhov–Fock algebra, which is a quantum torus, the official condition says that `x` has the leading
term `a` in the sense of the proofs for all large degree functions, and, if there are finitely many
edges, for all degree functions that are positive on every edge.

## Main statements

* `Published2.Links.QuantumTorus.hasInvertibleLeadingTerm_iff`: any set of edges.
* `Published2.Links.QuantumTorus.hasInvertibleLeadingTerm_iff_of_finite`: finitely many edges.
-/

noncomputable section

namespace Published2.Links.QuantumTorus

open Skein.QuantumTorus (basis e HasLeading)

variable {R : Type*} [CommRing R]

/-- The leading terms of the proofs in coordinates: the coefficient at `a` is a unit, and all other
exponents that occur have smaller degree. -/
theorem hasLeading_iff_repr {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} (ℓ : Λ →+ ℤ)
    (x : Skein.QuantumTorus R q ω) (a : Λ) :
    HasLeading ℓ x a ↔
      IsUnit ((basis q ω).repr x a) ∧ ∀ b, (basis q ω).repr x b ≠ 0 → b ≠ a → ℓ b < ℓ a := by
  refine ⟨fun h => ⟨h.isUnit_repr, fun b hb hba => ?_⟩, fun ⟨hu, h⟩ => ⟨_, hu, ?_⟩⟩
  · by_contra hlt
    exact hb (h.repr_eq_zero (not_lt.1 hlt) hba)
  · have he : (e q ω : Λ → Skein.QuantumTorus R q ω) = basis q ω :=
      funext fun b => (Skein.QuantumTorus.basis_apply b).symm
    rw [Skein.QuantumTorus.degreeLE, he, Module.Basis.mem_span_image]
    intro b hb
    rw [Finset.mem_coe, Finsupp.mem_support_iff, map_sub, map_smul, Module.Basis.repr_self,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hb
    rcases eq_or_ne b a with rfl | hba
    · simp at hb
    · rw [Finsupp.single_eq_of_ne hba, mul_zero, sub_zero] at hb
      exact Int.le_sub_one_of_lt (h b hb hba)

variable {F E : Type*} [Fintype F] (v : Rˣ) (side : F → Fin 3 → E)

/-- The official leading terms in coordinates: the coefficient at `a` is a unit, and all exponents
that occur are at most `a`, edge by edge. -/
theorem hasInvertibleLeadingTerm_iff_repr (x : Skein.ChekhovFock R v side) (a : E → ℤ) :
    Export.HasInvertibleLeadingTerm v side x a ↔
      IsUnit ((basis v (Surface.edgeForm side)).repr x a) ∧
        ∀ b, (basis v (Surface.edgeForm side)).repr x b ≠ 0 → b ≤ a := by
  have hr (r : (E → ℤ) →₀ R) :
      (r.sum fun b z => z • Skein.ChekhovFock.monomial v side b) =
        (basis v (Surface.edgeForm side)).repr.symm r := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun b _ => by
      rw [Skein.ChekhovFock.monomial_eq_e, Skein.QuantumTorus.basis_apply]
  constructor
  · rintro ⟨r, rfl, h⟩
    rwa [hr, LinearEquiv.apply_symm_apply]
  · exact fun h => ⟨(basis v (Surface.edgeForm side)).repr x,
      by rw [hr, LinearEquiv.symm_apply_apply], h⟩

/-- **Leading terms agree.** An element `x` of the Chekhov–Fock algebra has the official leading
term `a` exactly when it has the leading term `a` in the sense of the proofs for all large degree
functions, that is, for all those that are at least a fixed one on the weights without negative
entries. -/
theorem hasInvertibleLeadingTerm_iff (x : Skein.ChekhovFock R v side) (a : E → ℤ) :
    Export.HasInvertibleLeadingTerm v side x a ↔
      ∃ ℓ₀ : (E → ℤ) →+ ℤ, ∀ ℓ : (E → ℤ) →+ ℤ, (∀ b, 0 ≤ b → ℓ₀ b ≤ ℓ b) →
        HasLeading ℓ (x : Skein.QuantumTorus R v (Surface.edgeForm side)) a := by
  classical
  simp only [hasInvertibleLeadingTerm_iff_repr, hasLeading_iff_repr]
  set r := (basis v (Surface.edgeForm side)).repr x
  constructor
  · rintro ⟨hu, h⟩
    let f (b : E → ℤ) : (E → ℤ) →+ ℤ :=
      if hb : ∃ i, b i < a i then Pi.evalAddMonoidHom _ hb.choose else 0
    have hf (c b : E → ℤ) (hb : b ≤ a) : 0 ≤ f c (a - b) := by
      dsimp only [f]
      split_ifs with hc
      · exact sub_nonneg.2 (hb _)
      · exact le_rfl
    refine ⟨∑ b ∈ r.support, f b, fun ℓ hℓ => ⟨hu, fun b hb hba => ?_⟩⟩
    have hlt : ∃ i, b i < a i := by
      by_contra hi
      push Not at hi
      exact hba (le_antisymm (h b hb) hi)
    have h1 := hℓ (a - b) fun i => sub_nonneg.2 (h b hb i)
    rw [AddMonoidHom.finsetSum_apply, map_sub] at h1
    have h2 : 0 < ∑ c ∈ r.support, f c (a - b) :=
      Finset.sum_pos' (fun c _ => hf c b (h b hb)) ⟨b, Finsupp.mem_support_iff.2 hb, by
        simp only [f, dif_pos hlt]
        exact sub_pos.2 hlt.choose_spec⟩
    omega
  · rintro ⟨ℓ₀, h⟩
    refine ⟨(h ℓ₀ fun _ _ => le_rfl).1, fun b hb i => ?_⟩
    by_contra hlt
    have hi : 1 ≤ b i - a i := Int.add_one_le_iff.2 (sub_pos.2 (not_le.1 hlt))
    have hba : b ≠ a := fun hba => by simp [hba] at hi
    have h1 := (h (ℓ₀ + (ℓ₀ (a - b)).natAbs • Pi.evalAddMonoidHom _ i) fun c hc => by
      have : 0 ≤ (ℓ₀ (a - b)).natAbs • c i := nsmul_nonneg (hc i) _
      simpa using this).2 b hb hba
    have h2 := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg (ℓ₀ (a - b)).natAbs)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, Pi.evalAddMonoidHom_apply,
      nsmul_eq_mul, map_sub, mul_sub] at h1 h2
    omega

/-- **Leading terms agree, for finitely many edges.** An element `x` of the Chekhov–Fock algebra has
the official leading term `a` exactly when it has the leading term `a` in the sense of the proofs
for every degree function that is positive on each edge. -/
theorem hasInvertibleLeadingTerm_iff_of_finite [Finite E] [DecidableEq E]
    (x : Skein.ChekhovFock R v side) (a : E → ℤ) :
    Export.HasInvertibleLeadingTerm v side x a ↔
      ∀ ℓ : (E → ℤ) →+ ℤ, (∀ i, 0 < ℓ (Pi.single i 1)) →
        HasLeading ℓ (x : Skein.QuantumTorus R v (Surface.edgeForm side)) a := by
  cases nonempty_fintype E
  have hℓ (ℓ : (E → ℤ) →+ ℤ) (b : E → ℤ) : ℓ b = ∑ i, b i * ℓ (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single b, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← smul_eq_mul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  constructor
  · intro h ℓ hpos
    rw [hasInvertibleLeadingTerm_iff_repr] at h
    rw [hasLeading_iff_repr]
    refine ⟨h.1, fun b hb hba => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, b i < a i := by
      by_contra hi
      push Not at hi
      exact hba (le_antisymm (h.2 b hb) hi)
    rw [hℓ ℓ a, hℓ ℓ b]
    exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (h.2 b hb j) (hpos j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right hi (hpos i)⟩
  · intro h
    rw [hasInvertibleLeadingTerm_iff]
    refine ⟨∑ i, Pi.evalAddMonoidHom _ i, fun ℓ hle => h ℓ fun i => ?_⟩
    have h1 := hle (Pi.single i 1) fun j => by
      rw [Pi.single_apply]
      split_ifs <;> simp
    simp only [AddMonoidHom.finsetSum_apply, Pi.evalAddMonoidHom_apply,
      Finset.sum_pi_single', Finset.mem_univ, if_true] at h1
    omega

end Published2.Links.QuantumTorus
