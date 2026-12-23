/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Induction
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.FHT.TwistedCharacters
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Representations of a compact group are determined by their characters

An invariant subspace has an invariant projection, obtained by averaging, so a representation of
positive degree has an irreducible summand `σ`.  The integral of its character against that of
`σ` is then not zero, and this gives a nonzero intertwiner from `σ` into any representation with
the same character, which is again a summand.  By induction on the degree the two representations
are equivalent, so the classes in the representation ring are determined by their characters.

## Main results

* `KTheory.exists_intertwiner_of_trace_eq`: equal characters give equivalent representations.
* `KTheory.equivariantK0.eq_of_character_eq`: a class is determined by its character.
-/

open Matrix MeasureTheory WittenVolume
open scoped Kronecker

namespace KTheory

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {r : ℕ} {θ : E →* Matrix (Fin r) (Fin r) ℂ}

/-- An invariant subspace is the image of an idempotent commuting with the representation. -/
theorem exists_invariant_idempotent (hθ : Continuous θ) {U : Submodule ℂ (Fin r → ℂ)}
    (hU : ∀ g, ∀ w ∈ U, θ g *ᵥ w ∈ U) :
    ∃ Q : Matrix (Fin r) (Fin r) ℂ, IsIdempotentElem Q ∧ (∀ g, θ g * Q = Q * θ g) ∧
      (∀ w, Q *ᵥ w ∈ U) ∧ ∀ w ∈ U, Q *ᵥ w = w := by
  borelize E
  obtain ⟨C, hC⟩ := U.exists_isCompl
  set P := LinearMap.toMatrix' (U.projection C hC)
  have hPmem : ∀ w, P *ᵥ w ∈ U := fun w => by
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem hC w
  have hPid : ∀ w ∈ U, P *ᵥ w = w := fun w hw => by
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_of_mem_left hC hw
  have hc : Continuous fun a => θ a * P * θ a⁻¹ :=
    (hθ.matrix_mul continuous_const).matrix_mul (hθ.comp continuous_inv)
  have hint := integrable_entry (compactHaar E) hc
  set Q := matrixAvg (compactHaar E) fun a => θ a * P * θ a⁻¹ with hQ
  have hPQ : P * Q = Q := by
    rw [hQ, ← matrixAvg_const_mul _ _ _ hint]
    congr 1
    funext a
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
    exact hPid _ (hU a _ (hPmem _))
  have hQP : Q * P = P := by
    rw [hQ, ← matrixAvg_mul_const _ _ _ hint]
    have h : ∀ a, θ a * P * θ a⁻¹ * P = P := fun a => by
      refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
      simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
      rw [hPid _ (hU _ _ (hPmem _)), mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
    ext i j
    simp [h]
  refine ⟨Q, ?_, fun g => matrixAvg_intertwines (compactHaar E) hθ hθ P g, fun w => ?_,
    fun w hw => ?_⟩
  · show Q * Q = Q
    conv_lhs => arg 2; rw [← hPQ]
    rw [← Matrix.mul_assoc, hQP, hPQ]
  · rw [← hPQ, ← mulVec_mulVec]
    exact hPmem _
  · conv_lhs => rw [← hPid w hw]
    rw [mulVec_mulVec, hQP, hPid w hw]

/-- A representation of positive degree has an irreducible summand. -/
theorem exists_irreducible_summand (hθ : Continuous θ) (hr : 0 < r) :
    ∃ (s : ℕ) (σ : E →* Matrix (Fin s) (Fin s) ℂ) (i : Matrix (Fin r) (Fin s) ℂ)
      (p : Matrix (Fin s) (Fin r) ℂ), MatrixIrrep σ ∧ p * i = 1 ∧
      (∀ g, θ g * i = i * σ g) ∧ ∀ g, σ g * p = p * θ g := by
  classical
  let S : Set (Submodule ℂ (Fin r → ℂ)) := {U | U ≠ ⊥ ∧ ∀ g, ∀ w ∈ U, θ g *ᵥ w ∈ U}
  have htop : (⊤ : Submodule ℂ (Fin r → ℂ)) ∈ S := by
    refine ⟨fun h => ?_, fun g w _ => Submodule.mem_top⟩
    have h1 : Module.finrank ℂ (⊤ : Submodule ℂ (Fin r → ℂ)) = r := by simp
    rw [h, finrank_bot] at h1
    omega
  set U := Function.argminOn (fun U : Submodule ℂ (Fin r → ℂ) => Module.finrank ℂ U) S ⟨⊤, htop⟩
  obtain ⟨hU0, hU⟩ : U ∈ S := Function.argminOn_mem _ S ⟨⊤, htop⟩
  obtain ⟨Q, hQ, hQc, hQU, hQid⟩ := exists_invariant_idempotent hθ hU
  obtain ⟨s, σ, hσ, ⟨p, i, hip, hpi, hp, hi⟩, -⟩ :=
    exists_idemEquiv_free (q := (1 : E →* E)) (χ := fun _ => (1 : ℂ)) hθ hQ hQc
  rw [intertwines_trivial_iff] at hp hi
  refine ⟨s, σ, i, p, ⟨?_, hσ, fun V hV => ?_⟩, hpi, hi, hp⟩
  · obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hU0
    rcases Nat.eq_zero_or_pos s with rfl | h
    · refine absurd ?_ hw0
      rw [← hQid w hw, ← hip, ← mulVec_mulVec, show p *ᵥ w = 0 from Subsingleton.elim _ _,
        mulVec_zero]
    · exact h
  have hinj : Function.Injective i.mulVecLin := fun v w h => by
    have := congrArg (p *ᵥ ·) (show i *ᵥ v = i *ᵥ w from h)
    simpa [mulVec_mulVec, hpi] using this
  set V' := V.map i.mulVecLin
  have hle : V' ≤ U := by
    rintro _ ⟨v, -, rfl⟩
    have h : Q *ᵥ (i *ᵥ v) = i *ᵥ v := by
      rw [mulVec_mulVec, ← hip, Matrix.mul_assoc, hpi, Matrix.mul_one]
    show i *ᵥ v ∈ U
    exact h ▸ hQU _
  by_cases hV0 : V' = ⊥
  · left
    exact Submodule.map_injective_of_injective hinj (hV0.trans (Submodule.map_bot _).symm)
  · right
    have hV' : V' ∈ S := ⟨hV0, by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨σ g *ᵥ v, hV g v hv, by simp [mulVec_mulVec, hi]⟩⟩
    have heq : V' = U := Submodule.eq_of_le_of_finrank_le hle
      (Function.argminOn_le (fun U : Submodule ℂ (Fin r → ℂ) => Module.finrank ℂ U) S hV')
    refine Submodule.eq_top_iff'.2 fun v => ?_
    obtain ⟨w, hw, hwv⟩ : i *ᵥ v ∈ V' := by
      rw [heq, ← Matrix.one_mulVec v, ← hpi, ← mulVec_mulVec, mulVec_mulVec, hip]
      exact hQU _
    exact hinj hwv ▸ hw

omit [IsTopologicalGroup E] [CompactSpace E] in
/-- A summand has a complementary representation. -/
theorem exists_complement_summand (hθ : Continuous θ) {s : ℕ}
    {σ : E →* Matrix (Fin s) (Fin s) ℂ} {i : Matrix (Fin r) (Fin s) ℂ}
    {p : Matrix (Fin s) (Fin r) ℂ} (hpi : p * i = 1) (hi : ∀ g, θ g * i = i * σ g)
    (hp : ∀ g, σ g * p = p * θ g) :
    ∃ (r' : ℕ) (θ' : E →* Matrix (Fin r') (Fin r') ℂ) (i' : Matrix (Fin r) (Fin r') ℂ)
      (p' : Matrix (Fin r') (Fin r) ℂ), Continuous θ' ∧ p' * i' = 1 ∧ i * p + i' * p' = 1 ∧
      p * i' = 0 ∧ p' * i = 0 ∧ (∀ g, θ g * i' = i' * θ' g) ∧ (∀ g, θ' g * p' = p' * θ g) ∧
      ∀ g, (θ g).trace = (σ g).trace + (θ' g).trace := by
  set e := 1 - i * p with he
  have hidem : IsIdempotentElem e := by
    refine IsIdempotentElem.one_sub ?_
    show i * p * (i * p) = i * p
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc p, hpi, Matrix.one_mul]
  have hcomm : ∀ g, θ g * e = e * θ g := fun g => by
    rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
      hi, Matrix.mul_assoc, hp, ← Matrix.mul_assoc]
  obtain ⟨r', θ', hθ', ⟨p', i', hip', hpi', hp', hi'⟩, -⟩ :=
    exists_idemEquiv_free (q := (1 : E →* E)) (χ := fun _ => (1 : ℂ)) hθ hidem hcomm
  rw [intertwines_trivial_iff] at hp' hi'
  have hpe : p * e = 0 := by rw [he, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hpi,
    Matrix.one_mul, sub_self]
  have hei : e * i = 0 := by rw [he, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hpi,
    Matrix.mul_one, sub_self]
  have hei' : e * i' = i' := by rw [← hip', Matrix.mul_assoc, hpi', Matrix.mul_one]
  have hpe' : p' * e = p' := by rw [← hip', ← Matrix.mul_assoc, hpi', Matrix.one_mul]
  refine ⟨r', θ', i', p', hθ', hpi', by rw [hip', he, add_sub_cancel], ?_, ?_, hi', hp', fun g => ?_⟩
  · rw [← hei', ← Matrix.mul_assoc, hpe, Matrix.zero_mul]
  · rw [← hpe', Matrix.mul_assoc, hei, Matrix.mul_zero]
  · have h : θ g = θ g * i * p + θ g * i' * p' := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hip', he, add_sub_cancel,
        Matrix.mul_one]
    rw [h, Matrix.trace_add, hi, hi', Matrix.trace_mul_comm (i * σ g), Matrix.trace_mul_comm
      (i' * θ' g), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hpi, hpi', Matrix.one_mul,
      Matrix.one_mul]

/-- An irreducible representation whose character is not orthogonal to that of a representation
is a summand of it. -/
theorem exists_summand_of_integral_ne_zero [MeasurableSpace E] [BorelSpace E] (hθ : Continuous θ)
    {s : ℕ} {σ : E →* Matrix (Fin s) (Fin s) ℂ} (hσ : MatrixIrrep σ)
    (hne : ∫ a, (θ a).trace * (σ a⁻¹).trace ∂compactHaar E ≠ 0) :
    ∃ (i : Matrix (Fin r) (Fin s) ℂ) (p : Matrix (Fin s) (Fin r) ℂ), p * i = 1 ∧
      (∀ g, θ g * i = i * σ g) ∧ ∀ g, σ g * p = p * θ g := by
  set μ := compactHaar E
  have hI : ∀ k l, Integrable (fun a => θ a k k * σ a⁻¹ l l) μ := fun k l =>
    ((hθ.matrix_elem k k).mul
      ((hσ.continuous.comp continuous_inv).matrix_elem l l)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  obtain ⟨k, l, hkl⟩ : ∃ (k : Fin r) (l : Fin s),
      matrixAvg μ (fun a => θ a * Matrix.single k l (1 : ℂ) * σ a⁻¹) k l ≠ 0 := by
    by_contra! h
    apply hne
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hI k l]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_entry_mul_entry_inv μ k k l l, h]
  set M := matrixAvg μ fun a => θ a * Matrix.single k l (1 : ℂ) * σ a⁻¹
  have hM : ∀ g, θ g * M = M * σ g := matrixAvg_intertwines μ hθ hσ.continuous _
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    refine (hσ.irreducible _ fun g w hw => ?_).resolve_right fun htop => hkl ?_
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
      rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hw, mulVec_zero]
    · have h := LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) (Pi.single l 1)
      simpa using congrFun h k
  obtain ⟨lin, hlin⟩ := M.mulVecLin.exists_leftInverse_of_injective hker
  set l' := LinearMap.toMatrix' lin
  have hl' : l' * M = 1 := by
    refine Matrix.toLin'.injective ?_
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact hlin
  have hc : Continuous fun a => σ a * l' * θ a⁻¹ :=
    (hσ.continuous.matrix_mul continuous_const).matrix_mul (hθ.comp continuous_inv)
  refine ⟨M, matrixAvg μ fun a => σ a * l' * θ a⁻¹, ?_, hM,
    matrixAvg_intertwines μ hσ.continuous hθ l'⟩
  rw [← matrixAvg_mul_const μ _ _ (integrable_entry μ hc)]
  have h : ∀ a, σ a * l' * θ a⁻¹ * M = 1 := fun a => by
    rw [Matrix.mul_assoc, hM, Matrix.mul_assoc, ← Matrix.mul_assoc l', hl', Matrix.one_mul,
      ← map_mul, mul_inv_cancel, map_one]
  ext i j
  simp [h]

/-- **Representations with equal characters are equivalent.** -/
theorem exists_intertwiner_of_trace_eq (hθ : Continuous θ) {r' : ℕ}
    {η : E →* Matrix (Fin r') (Fin r') ℂ} (hη : Continuous η)
    (h : ∀ g, (θ g).trace = (η g).trace) :
    ∃ (u : Matrix (Fin r') (Fin r) ℂ) (v : Matrix (Fin r) (Fin r') ℂ),
      v * u = 1 ∧ u * v = 1 ∧ (∀ g, η g * u = u * θ g) ∧ ∀ g, θ g * v = v * η g := by
  induction r using Nat.strong_induction_on generalizing r' with
  | _ r ih =>
    have hdeg : r = r' := by simpa using h 1
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      subst hdeg
      exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, fun g => Subsingleton.elim _ _,
        fun g => Subsingleton.elim _ _⟩
    borelize E
    obtain ⟨s, σ, i, p, hσ, hpi, hi, hp⟩ := exists_irreducible_summand hθ hpos
    obtain ⟨t, θ₁, i₁, p₁, hθ₁, hpi₁, hadd, hpi₁', hp₁i, hi₁, hp₁, htr⟩ :=
      exists_complement_summand hθ hpi hi hp
    have hne : ∫ a, (η a).trace * (σ a⁻¹).trace ∂compactHaar E ≠ 0 := by
      let T : E →* Matrix (Fin t × Fin s) (Fin t × Fin s) ℂ :=
        { toFun := fun a => θ₁ a ⊗ₖ (σ a⁻¹)ᵀ
          map_one' := by simp
          map_mul' := fun a a' => by simp [Matrix.mul_kronecker_mul] }
      let T' := (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toMonoidHom.comp T
      have hTc : Continuous T := continuous_matrix fun x y => (hθ₁.matrix_elem x.1 y.1).mul
        ((hσ.continuous.comp continuous_inv).matrix_elem y.2 x.2)
      have hT : Continuous T' := hTc.matrix_reindex finProdFinEquiv finProdFinEquiv
      obtain ⟨k, hk⟩ := exists_nat_integral_trace_eq T' hT
      have hT' : ∀ a, (T' a).trace = (θ₁ a).trace * (σ a⁻¹).trace := fun a => by
        have : (T' a).trace = (T a).trace := by
          show (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv (T a)).trace = _
          simp only [coe_reindexAlgEquiv, Matrix.trace, Matrix.diag, reindex_apply,
            submatrix_apply]
          exact Equiv.sum_comp finProdFinEquiv.symm fun x => T a x x
        rw [this, show T a = θ₁ a ⊗ₖ (σ a⁻¹)ᵀ from rfl, Matrix.trace_kronecker,
          Matrix.trace_transpose]
      simp only [hT'] at hk
      have hI : ∀ {d : ℕ} {π : E →* Matrix (Fin d) (Fin d) ℂ}, Continuous π →
          Integrable (fun a => (π a).trace * (σ a⁻¹).trace) (compactHaar E) := fun hπ =>
        (hπ.matrix_trace.mul
          (hσ.continuous.comp continuous_inv).matrix_trace).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      simp only [← h, htr, add_mul]
      rw [integral_add (hI hσ.continuous) (hI hθ₁), hσ.integral_trace_mul_trace_inv (compactHaar E), hk]
      exact_mod_cast (Nat.succ_ne_zero k) ∘ fun h => by omega
    obtain ⟨j, o, hoj, hj, ho⟩ := exists_summand_of_integral_ne_zero hη hσ hne
    obtain ⟨t', η₁, j₁, o₁, hη₁, hoj₁, hadd', hoj₁', ho₁j, hj₁, ho₁, htr'⟩ :=
      exists_complement_summand hη hoj hj ho
    have ht : t < r := by
      have h1 := htr 1
      simp only [map_one, Matrix.trace_one, Fintype.card_fin] at h1
      have h2 : r = s + t := by exact_mod_cast h1
      have := hσ.pos
      omega
    obtain ⟨u, v, hvu, huv, hu, hv⟩ := ih t ht hθ₁ hη₁ (fun g =>
      add_left_cancel ((htr g).symm.trans ((h g).trans (htr' g))))
    refine ⟨j * p + j₁ * u * p₁, i * o + i₁ * v * o₁, ?_, ?_, fun g => ?_, fun g => ?_⟩
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc o j,
        ← Matrix.mul_assoc o j₁, ← Matrix.mul_assoc o₁ j, ← Matrix.mul_assoc o₁ j₁, hoj, hoj₁,
        hoj₁', ho₁j, ← Matrix.mul_assoc v u, hvu, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.one_mul, add_zero, zero_add]
      exact hadd
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc p i,
        ← Matrix.mul_assoc p i₁, ← Matrix.mul_assoc p₁ i, ← Matrix.mul_assoc p₁ i₁, hpi, hpi₁,
        hpi₁', hp₁i, ← Matrix.mul_assoc u v, huv, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.one_mul, add_zero, zero_add]
      exact hadd'
    · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← hp, ← hp₁,
        ← Matrix.mul_assoc u (θ₁ g), ← hu, ← Matrix.mul_assoc (η g), hj, hj₁]
    · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← ho, ← ho₁,
        ← Matrix.mul_assoc v (η₁ g), ← hv, ← Matrix.mul_assoc (θ g), hi, hi₁]

omit [IsTopologicalGroup E] [CompactSpace E] in
/-- The character of a class is invariant under conjugation. -/
theorem equivariantK0.character_conj (g e : E) (x : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character (g * e * g⁻¹) x = equivariantK0.character e x := by
  have key : ∀ P : EquivariantIdempotent (1 : E →* (ℂ →ₐ[ℂ] ℂ)),
      equivariantK0.character (g * e * g⁻¹) (equivariantK0.of P) =
        equivariantK0.character e (equivariantK0.of P) := fun P => by
    have hc : P.rep g⁻¹ * P.matrix = P.matrix * P.rep g⁻¹ :=
      intertwines_trivial_iff.1 P.equivariant g⁻¹
    rw [character_of, character_of, map_mul, map_mul, Matrix.mul_assoc, hc, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, Matrix.mul_one]
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
  simp only [map_sub, key]

omit [IsTopologicalGroup E] [CompactSpace E] in
/-- The character of the class of a representation. -/
theorem equivariantK0.character_idemClass_one {d : ℕ} {ν : E →* Matrix (Fin d) (Fin d) ℂ}
    (hν : Continuous ν) (g : E) :
    equivariantK0.character g (idemClass (1 : E →* (ℂ →ₐ[ℂ] ℂ)) ν hν 1 IsIdempotentElem.one
      intertwines_one) = (ν g).trace := by
  have := idemClass_matrix (EquivariantIdempotent.ofRep (1 : E →* (ℂ →ₐ[ℂ] ℂ)) ν hν)
  exact (congrArg _ this).trans (equivariantK0.character_of_ofRep g ν hν)

/-- **A class in the representation ring is determined by its character.** -/
theorem equivariantK0.eq_of_character_eq {x y : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))}
    (h : ∀ g, equivariantK0.character g x = equivariantK0.character g y) : x = y := by
  rw [← sub_eq_zero]
  have hz : ∀ g, equivariantK0.character g (x - y) = 0 := fun g => by
    rw [map_sub, h, sub_self]
  obtain ⟨n, m, ρ, hρ, e, he, heq, π, hπ, hxy⟩ := exists_eq_idemClass_sub_free (x - y)
  obtain ⟨k, ρ', hρ', heqv, -⟩ := exists_idemEquiv_free (q := (1 : E →* E))
    (χ := fun _ => (1 : ℂ)) hρ he (intertwines_trivial_iff.1 heq)
  rw [hxy, idemClass_congr hρ hρ' he IsIdempotentElem.one heq intertwines_one heqv] at hz ⊢
  obtain ⟨u, v, hvu, huv, hu, hv⟩ := exists_intertwiner_of_trace_eq hρ' hπ fun g => by
    have := hz g
    rwa [map_sub, character_idemClass_one, character_idemClass_one, sub_eq_zero] at this
  exact sub_eq_zero.2 (idemClass_congr _ _ _ _ _ _
    ⟨u, v, hvu, huv, intertwines_trivial_iff.2 hu, intertwines_trivial_iff.2 hv⟩)

end KTheory
