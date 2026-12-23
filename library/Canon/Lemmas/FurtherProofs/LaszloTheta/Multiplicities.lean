/-
A unitary representation is known from the multiplicities of its irreducible parts.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloTheta.Maps

/-!
# Multiplicities of irreducible parts

Maps between irreducible systems of unitary matrices are zero or multiples of unitary matrices, so
that two representations with the same irreducible parts, counted with multiplicity, are conjugate.

## Main definitions

* `LaszloTheta.HasMap`: a map between two systems.

## Main results

* `LaszloTheta.HasMap.exists_unitary`: Schur's lemma.
* `LaszloTheta.toModuli_eq_of_card_eq`: multiplicities determine the class of a representation.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace LaszloTheta

variable {g M M' M'' N : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
  {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ}
  {R'' : Fin g × Fin 2 → Matrix (Fin M'') (Fin M'') ℂ}

/-- There is a non-zero map between the systems. -/
def HasMap (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ)
    (R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ) : Prop :=
  ∃ A : Matrix (Fin M') (Fin M) ℂ, A ≠ 0 ∧ ∀ x, R' x * A = A * R x

/-- The identity is a map of a system of positive rank. -/
theorem HasMap.refl (hM : 0 < M) (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) : HasMap R R := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact ⟨1, one_ne_zero, fun x => by rw [Matrix.mul_one, Matrix.one_mul]⟩

/-- The adjoint of a map of unitary systems is a map in the other direction. -/
theorem mul_conjTranspose_eq (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ unitaryGroup (Fin M') ℂ) {A : Matrix (Fin M') (Fin M) ℂ}
    (hA : ∀ x, R' x * A = A * R x) (x : Fin g × Fin 2) : R x * Aᴴ = Aᴴ * R' x := by
  have h1 := congrArg conjTranspose (hA x)
  rw [conjTranspose_mul, conjTranspose_mul] at h1
  calc R x * Aᴴ = R x * (Aᴴ * ((R' x)ᴴ * R' x)) := by
        rw [show (R' x)ᴴ * R' x = 1 from mem_unitaryGroup_iff'.1 (hR' x), Matrix.mul_one]
    _ = R x * (R x)ᴴ * Aᴴ * R' x := by rw [← Matrix.mul_assoc Aᴴ, h1]; simp only [Matrix.mul_assoc]
    _ = Aᴴ * R' x := by
        rw [show R x * (R x)ᴴ = 1 from mem_unitaryGroup_iff.1 (hR x), Matrix.one_mul]

/-- The relation is symmetric for unitary systems. -/
theorem HasMap.symm (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ unitaryGroup (Fin M') ℂ) (h : HasMap R R') : HasMap R' R := by
  obtain ⟨A, hA0, hA⟩ := h
  exact ⟨Aᴴ, fun h0 => hA0 (conjTranspose_eq_zero.1 h0), mul_conjTranspose_eq hR hR' hA⟩

/-- Matrices that commute with an irreducible system are scalar. -/
theorem IsIrreducibleSystem.exists_smul_one (hi : IsIrreducibleSystem R)
    {B : Matrix (Fin M) (Fin M) ℂ} (hB : ∀ x, R x * B = B * R x) : ∃ c : ℂ, B = c • 1 := by
  rcases isEmpty_or_nonempty (Fin M) with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toLin' B)
  refine ⟨c, ?_⟩
  have h1 := hi (Module.End.eigenspace (toLin' B) c) fun x v hv => by
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv ⊢
    rw [mulVec_mulVec, ← hB, ← mulVec_mulVec, hv, mulVec_smul]
  rcases h1 with h1 | h1
  · exact absurd h1 hc
  · refine ext_of_mulVec_single fun j => ?_
    have h2 : Pi.single j 1 ∈ Module.End.eigenspace (toLin' B) c := h1 ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at h2
    rw [h2, smul_mulVec, one_mulVec]

/-- **Schur's lemma**: irreducible unitary systems with a map between them are equivalent by a
unitary matrix. -/
theorem HasMap.exists_unitary (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ unitaryGroup (Fin M') ℂ) (hi : IsIrreducibleSystem R)
    (hi' : IsIrreducibleSystem R') (h : HasMap R R') :
    ∃ U : Matrix (Fin M') (Fin M) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ x, R' x * U = U * R x := by
  obtain ⟨A, hA0, hA⟩ := h
  have hA' := mul_conjTranspose_eq hR hR' hA
  obtain ⟨c, hc⟩ := hi.exists_smul_one (B := Aᴴ * A) fun x => by
    rw [← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, Matrix.mul_assoc]
  obtain ⟨c', hc'⟩ := hi'.exists_smul_one (B := A * Aᴴ) fun x => by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hA', Matrix.mul_assoc]
  have hcc : c' = c := by
    have h1 : c' • A = c • A := by
      rw [← Matrix.one_mul (c' • A), Matrix.mul_smul, ← Matrix.smul_mul, ← hc', Matrix.mul_assoc,
        hc, Matrix.mul_smul, Matrix.mul_one]
    exact smul_left_injective ℂ hA0 h1
  subst hcc
  obtain ⟨i, hi0⟩ : ∃ i, A.col i ≠ 0 := by
    by_contra! h0
    exact hA0 (Matrix.ext fun k i => congrFun (h0 i) k)
  have hpos : 0 < c' := by
    have h1 : (Aᴴ * A) i i = star (A.col i) ⬝ᵥ A.col i := rfl
    rw [hc, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
    exact h1 ▸ dotProduct_star_self_pos_iff.2 hi0
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 hpos
  let s : ℂ := (Real.sqrt c'.re : ℝ)
  have hs : star s⁻¹ * s⁻¹ * c' = 1 := by
    have h3 : s * s = c' := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1.le]
      exact Complex.ext rfl h2
    have h4 : star s = s := Complex.conj_ofReal _
    rw [star_inv₀, h4, ← mul_inv, h3, inv_mul_cancel₀ hpos.ne']
  refine ⟨s⁻¹ • A, ?_, ?_, fun x => by rw [Matrix.mul_smul, hA, Matrix.smul_mul]⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul, smul_smul, hs,
      one_smul]
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hc', smul_smul, smul_smul,
      mul_comm s⁻¹, hs, one_smul]

/-- The relation is transitive for irreducible unitary systems. -/
theorem HasMap.trans (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hR' : ∀ x, R' x ∈ unitaryGroup (Fin M') ℂ) (hi : IsIrreducibleSystem R)
    (hi' : IsIrreducibleSystem R') (h : HasMap R R') (h' : HasMap R' R'') : HasMap R R'' := by
  obtain ⟨U, -, hU, hRU⟩ := h.exists_unitary hR hR' hi hi'
  obtain ⟨A, hA0, hA⟩ := h'
  refine ⟨A * U, fun h0 => hA0 ?_, fun x => ?_⟩
  · rw [← Matrix.mul_one A, ← hU, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hRU, Matrix.mul_assoc]

/-- The irreducible systems with a map to a given one. -/
def equivalentSystems (S : IrreducibleSystem g N) : Set (IrreducibleSystem g N) :=
  {S' | HasMap S'.system S.system}

/-- The equivalent systems determine a system of positive rank up to equivalence. -/
theorem equivalentSystems_eq_iff {S S' : IrreducibleSystem g N} (hS : 0 < S.rank) :
    equivalentSystems S' = equivalentSystems S ↔ HasMap S.system S'.system := by
  refine ⟨fun h => ?_, fun h => Set.ext fun T => ⟨fun hT => ?_, fun hT => ?_⟩⟩
  · exact (h ▸ HasMap.refl hS S.system : S ∈ equivalentSystems S')
  · exact HasMap.trans T.unitary S'.unitary T.irreducible S'.irreducible hT
      (h.symm S.unitary S'.unitary)
  · exact HasMap.trans T.unitary S.unitary T.irreducible S.irreducible hT h

variable {R R' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}

/-- Two decompositions with equal multiplicities have equivalent parts. -/
theorem UnitaryDecomposition.exists_equiv (D : UnitaryDecomposition R)
    (D' : UnitaryDecomposition R')
    (h : ∀ S : IrreducibleSystem g N, Nat.card {j // HasMap S.system (D.part j)} =
      Nat.card {j // HasMap S.system (D'.part j)}) :
    ∃ σ : D.index ≃ D'.index, ∀ j, HasMap (D.part j) (D'.part (σ j)) := by
  have hcard : ∀ c : Set (IrreducibleSystem g N),
      Nat.card {j // equivalentSystems (D.constituent j) = c} =
        Nat.card {j // equivalentSystems (D'.constituent j) = c} := fun c => by
    by_cases hc : ∃ S : IrreducibleSystem g N, 0 < S.rank ∧ equivalentSystems S = c
    · obtain ⟨S, hS, rfl⟩ := hc
      simp only [equivalentSystems_eq_iff hS]
      exact h S
    · have h1 : IsEmpty {j // equivalentSystems (D.constituent j) = c} :=
        ⟨fun j => hc ⟨_, D.rank_pos j, j.2⟩⟩
      have h2 : IsEmpty {j // equivalentSystems (D'.constituent j) = c} :=
        ⟨fun j => hc ⟨_, D'.rank_pos j, j.2⟩⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  let e := fun c => (Finite.card_eq.1 (hcard c)).some
  exact ⟨Equiv.ofFiberEquiv e, fun j => (equivalentSystems_eq_iff (S := D.constituent j)
    (S' := D'.constituent _) (D.rank_pos j)).1 (Equiv.ofFiberEquiv_map e j)⟩

/-- **Unitary systems with the same irreducible parts**, counted with multiplicity, are
conjugate. -/
theorem UnitaryDecomposition.exists_unitary (hR : ∀ x, R x ∈ unitaryGroup (Fin N) ℂ)
    (D : UnitaryDecomposition R) (D' : UnitaryDecomposition R')
    (h : ∀ S : IrreducibleSystem g N, Nat.card {j // HasMap S.system (D.part j)} =
      Nat.card {j // HasMap S.system (D'.part j)}) :
    ∃ V ∈ unitaryGroup (Fin N) ℂ, ∀ x, R' x * V = V * R x := by
  obtain ⟨σ, hσ⟩ := D.exists_equiv D' h
  choose U hU hU' hRU using fun j => (hσ j).exists_unitary (D.unitary j) (D'.unitary _)
    (D.irreducible j) (D'.irreducible _)
  let V : Matrix (Fin N) (Fin N) ℂ := ∑ j, D'.embed (σ j) * U j * (D.embed j)ᴴ
  have hV : ∀ j, V * D.embed j = D'.embed (σ j) * U j := fun j => by
    rw [Matrix.sum_mul, Finset.sum_eq_single j (fun i _ hij => by
      rw [Matrix.mul_assoc, D.orthogonal i j hij, Matrix.mul_zero]) fun hj =>
        absurd (Finset.mem_univ j) hj, Matrix.mul_assoc, D.isometry, Matrix.mul_one]
  refine ⟨V, mem_unitaryGroup_iff.2 ?_, fun x => ?_⟩
  · calc V * Vᴴ = V * (∑ j, D.embed j * (D.embed j)ᴴ) * Vᴴ := by rw [D.sum_eq, Matrix.mul_one]
      _ = ∑ j, V * D.embed j * (V * D.embed j)ᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ j, D'.embed (σ j) * (D'.embed (σ j))ᴴ := Finset.sum_congr rfl fun j _ => by
        rw [hV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U j), hU', Matrix.one_mul]
      _ = 1 := (Equiv.sum_comp σ fun j => D'.embed j * (D'.embed j)ᴴ).trans D'.sum_eq
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc _ _ (R x), ← D.part_mul_conjTranspose hR, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, D'.mul_embed, Matrix.mul_assoc _ _ (U j), hRU]
    simp only [Matrix.mul_assoc]

/-- A unitary matrix times some number of norm one has determinant one. -/
theorem exists_pow_mul_det_eq_one {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ unitaryGroup (Fin N) ℂ) :
    ∃ c : ℂ, star c * c = 1 ∧ c ^ N * V.det = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, by simp, by simp⟩
  have h1 : star V.det * V.det = 1 := (Unitary.mem_iff.1 (det_of_mem_unitary hV)).1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (star V.det) hN
  refine ⟨c, ?_, by rw [hc, h1]⟩
  have h2 : ‖V.det‖ = 1 := by
    have h3 := congrArg norm h1
    rw [norm_mul, norm_star, norm_one, mul_self_eq_one_iff] at h3
    exact h3.resolve_right fun h4 => by linarith [norm_nonneg V.det]
  have h3 : ‖c‖ = 1 := by
    have h4 := congrArg norm hc
    rw [norm_pow, norm_star, h2] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hN.ne').1 h4
  rw [Complex.star_def, Complex.conj_mul', h3]
  simp

/-- **The class of a representation** is determined by the multiplicities of its irreducible
parts. -/
theorem toModuli_eq_of_card_eq {ρ ρ' : LaszloRoute.Rep g N} (D : UnitaryDecomposition ρ.value)
    (D' : UnitaryDecomposition ρ'.value)
    (h : ∀ S : IrreducibleSystem g N, Nat.card {j // HasMap S.system (D.part j)} =
      Nat.card {j // HasMap S.system (D'.part j)}) : ρ.toModuli = ρ'.toModuli := by
  obtain ⟨V, hV, hρV⟩ := D.exists_unitary (fun x => (ρ.1 (some x)).2.1) D' h
  obtain ⟨c, hc, hcV⟩ := exists_pow_mul_det_eq_one hV
  let k : specialUnitaryGroup (Fin N) ℂ := ⟨c • V, mem_specialUnitaryGroup_iff.2
    ⟨mem_unitaryGroup_iff'.2 (by
      rw [star_smul, smul_mul_smul_comm, hc, mem_unitaryGroup_iff'.1 hV, one_smul]), by
      rw [det_smul, Fintype.card_fin, hcV]⟩⟩
  have hk : ConjAct.toConjAct k • ρ = ρ' := by
    refine Subtype.ext (funext fun o => mul_inv_eq_iff_eq_mul.2 ?_)
    cases o with
    | none =>
      rw [ρ.2.2, ρ'.2.2]
      exact Subgroup.mem_center_iff.1 (FlatConnection.specialUnitaryCentre N 0).2 k
    | some x =>
      refine Subtype.ext ?_
      change c • V * ρ.value x = ρ'.value x * c • V
      rw [Matrix.smul_mul, Matrix.mul_smul, hρV]
      rfl
  rw [← hk]
  exact (Quotient.sound' (MulAction.mem_orbit ρ (ConjAct.toConjAct k))).symm

end LaszloTheta

end
