import Canon.Lemmas.KhovanovRozansky.FactorCoordinates
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The power of a mark at the end of a tensor factor

The matrix of a tensor factor of the complex of a marked link diagram has as its square the
potential of the factor, a signed sum of the powers `xⁿ⁺¹` of the marks at its ends.  The derivative
in one of these marks shows that `xⁿ` is the anticommutator of the matrix with another one.

## Main results

* `KhovanovRozansky.LinkMarking.exists_anticommutator_eq_pow`: the other matrix.
-/

noncomputable section

open MatrixFactorization MvPolynomial

namespace KhovanovRozansky

/-- The derivative of a matrix with a scalar square. -/
theorem sum_mul_pderiv_add {G κ : Type} {s : Finset G} {A : G → G → MvPolynomial κ ℚ}
    {w : MvPolynomial κ ℚ} {c a : G} (h : ∑ b ∈ s, A c b * A b a = w) (k : κ) :
    ∑ b ∈ s, (A c b * pderiv k (A b a) + pderiv k (A c b) * A b a) = pderiv k w := by
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (A b a)]

/-- The derivative of a signed sum of powers. -/
theorem pderiv_sum_pow {κ : Type} [Fintype κ] (n : ℕ) (ε : κ → ℚ) (k : κ) :
    pderiv k (∑ i, ε i • (X i : MvPolynomial κ ℚ) ^ (n + 1)) = (ε k * (n + 1)) • X k ^ n := by
  classical
  rw [map_sum, Finset.sum_eq_single k]
  · rw [Derivation.map_smul, pderiv_pow, pderiv_X_self, mul_one, mul_smul, Nat.add_sub_cancel,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_add_one]
  · intro i _ hi
    rw [Derivation.map_smul, pderiv_pow, pderiv_X_of_ne hi, mul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- The matrices of the resolutions have as their square the potential of the crossing. -/
theorem sum_resolutionBlocks_mul (n : ℕ) (b : Bool) (c a : Fin 2 ⊕ Fin 2) :
    ∑ z, resolutionBlocks n b (0 : Fin 4) 1 2 3 c z * resolutionBlocks n b (0 : Fin 4) 1 2 3 z a =
      if c = a then ∑ i, (![1, 1, -1, -1] : Fin 4 → ℚ) i • X i ^ (n + 1) else 0 := by
  have h : resolutionBlocks n b (0 : Fin 4) 1 2 3 * resolutionBlocks n b (0 : Fin 4) 1 2 3 =
      (X 0 ^ (n + 1) + X 1 ^ (n + 1) - X 2 ^ (n + 1) - X 3 ^ (n + 1) : MvPolynomial (Fin 4) ℚ) •
        1 := by
    cases b
    · simp only [resolutionBlocks, cond_false, Matrix.fromBlocks_multiply, Matrix.zero_mul,
        Matrix.mul_zero, zero_add, add_zero, resolutionZeroMatrices_snd_mul_fst,
        resolutionZeroMatrices_fst_mul_snd, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
        smul_zero]
    · simp only [resolutionBlocks, cond_true, Matrix.fromBlocks_multiply, Matrix.zero_mul,
        Matrix.mul_zero, zero_add, add_zero, resolutionOneMatrices_snd_mul_fst,
        resolutionOneMatrices_fst_mul_snd, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
        smul_zero]
  have := congrFun (congrFun h c) a
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero, smul_eq_mul,
    mul_one] at this
  rw [this]
  congr 1
  simp [Fin.sum_univ_four, sub_eq_add_neg]

variable {ι : Type} (n : ℕ)

/-- The matrices of the resolutions at four marks are those at four variables, renamed. -/
theorem rename_resolutionBlocks (f : Fin 4 → ι) (b : Bool) (c a : Fin 2 ⊕ Fin 2) :
    rename f (resolutionBlocks n b (0 : Fin 4) 1 2 3 c a) =
      resolutionBlocks n b (f 0) (f 1) (f 2) (f 3) c a := by
  have h₀ := map_arcPoly (rename f : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom n
  have h₁ := map_wideEdgeU₁ (rename f : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom n
  have h₂ := map_wideEdgeU₂ (rename f : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom n
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h₀ h₁ h₂
  rcases c with c | c <;> rcases a with a | a <;> cases b <;> fin_cases c <;> fin_cases a <;>
    simp [resolutionBlocks, resolutionZeroMatrices, resolutionOneMatrices, h₀, h₁, h₂]

/-- The degrees of the entries of the matrices of the resolutions. -/
theorem hasDegree_resolutionBlocks (s b : Bool) (i₁ i₂ i₃ i₄ : ι) (c a : Fin 2 ⊕ Fin 2) :
    HasDegree (resolutionBlocks n b i₁ i₂ i₃ i₄ c a)
      (factorGenDeg n s (b, a) + (n + 1) - factorGenDeg n s (b, c)) := by
  rcases c with c | c <;> rcases a with a | a <;> cases b
  · exact HasDegree.zero _
  · exact HasDegree.zero _
  · exact (hasDegree_resolutionZeroMatrices_snd n i₁ i₂ i₃ i₄ c a).congr
      (by simp only [factorGenDeg, cond_false, Sum.elim_inl, Sum.elim_inr]; ring)
  · exact (hasDegree_resolutionOneMatrices_snd n i₁ i₂ i₃ i₄ c a).congr
      (by simp only [factorGenDeg, cond_true, Sum.elim_inl, Sum.elim_inr]; ring)
  · exact (hasDegree_resolutionZeroMatrices_fst n i₁ i₂ i₃ i₄ c a).congr
      (by simp only [factorGenDeg, cond_false, Sum.elim_inl, Sum.elim_inr]; ring)
  · exact (hasDegree_resolutionOneMatrices_fst n i₁ i₂ i₃ i₄ c a).congr
      (by simp only [factorGenDeg, cond_true, Sum.elim_inl, Sum.elim_inr]; ring)
  · exact HasDegree.zero _
  · exact HasDegree.zero _

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)

/-- Every mark is at an end of a factor. -/
theorem exists_mem_ends (x : m.MarkVar) : ∃ r, x ∈ m.ends r := by
  have hx : x ∉ Set.range (m.boundaryMark (linkOrientation X.1 X.2)) := by
    rintro ⟨p, -⟩
    exact isEmptyElim p
  rcases m.exists_arc_or_nearMark _ x hx with ⟨p, hp, h⟩ | ⟨c, j, rfl⟩
  · obtain ⟨l, rfl⟩ := List.get_of_mem hp
    refine ⟨.inr (.inl l), ?_⟩
    show x ∈ [(m.linkArcs.get l).1, (m.linkArcs.get l).2]
    rcases h with rfl | rfl <;> simp
  · refine ⟨.inl c, ?_⟩
    set o := outIndex (linkOrientation X.1 X.2) c
    obtain ⟨i, rfl⟩ : ∃ i, j = o + i := ⟨j - o, (add_sub_cancel o j).symm⟩
    show _ ∈ [m.nearMark _ (Sum.inl (c, o + 1)), m.nearMark _ (Sum.inl (c, o)),
      m.nearMark _ (Sum.inl (c, o + 3)), m.nearMark _ (Sum.inl (c, o + 2))]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    rcases hi with rfl | rfl | rfl | rfl <;> simp

open Classical in
/-- The matrix of a factor is one of polynomials in the marks at its ends.  It changes the parity,
and its square is a sum of the powers `xⁿ⁺¹` of these marks with signs. -/
theorem exists_matrix_of_ends (r : m.Position) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → m.MarkVar) (ε : κ → ℚ)
      (A : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial κ ℚ),
      (∀ x, x ∈ m.ends r ↔ ∃ k, f k = x) ∧ (∀ k, ε k ≠ 0) ∧
      (∀ b a, rename f (A b a) = m.dEntry n r b a) ∧
      (∀ b a, A b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
        genHeight n (m.kind r) a = genHeight n (m.kind r) b) ∧
      (∀ b a, HasDegree (A b a)
        (genDeg n (m.kind r) a + (n + 1) - genDeg n (m.kind r) b)) ∧
      ∀ c a, ∑ b ∈ genFinset n (m.kind r), A c b * A b a =
        if c = a then ∑ k, ε k • MvPolynomial.X k ^ (n + 1) else 0 := by
  rcases r with c | l | q
  · set i := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
    let f : Fin 4 → m.MarkVar := ![i.1, i.2.1, i.2.2.1, i.2.2.2]
    refine ⟨Fin 4, inferInstance, f, ![1, 1, -1, -1], fun (b a : Bool × (Fin 2 ⊕ Fin 2)) =>
      if b.1 = a.1 then resolutionBlocks n a.1 0 1 2 3 b.2 a.2 else 0, fun x => ?_, fun k => ?_,
      fun b a => ?_, fun b a h => ?_, fun b a => ?_, fun c a => ?_⟩
    · show x ∈ [i.1, i.2.1, i.2.2.1, i.2.2.2] ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ,
        Fin.exists_fin_zero, eq_comm (a := x)]
      rfl
    · fin_cases k <;> simp
    · obtain ⟨b', b⟩ := b
      obtain ⟨a', a⟩ := a
      show rename f (if b' = a' then _ else 0) = if b' = a' then _ else 0
      split_ifs
      · exact rename_resolutionBlocks n f a' b a
      · exact map_zero _
    · obtain ⟨b', b⟩ := b
      obtain ⟨a', a⟩ := a
      obtain rfl : b' = a' := by_contra fun e => h (if_neg e)
      refine ⟨?_, rfl⟩
      have hne : resolutionBlocks n b' (0 : Fin 4) 1 2 3 b a ≠ 0 :=
        fun e => h ((if_pos rfl).trans e)
      rcases b with b | b <;> rcases a with a | a
      · cases b' <;> exact absurd rfl hne
      · show (1 : ZMod 2) + 0 = 1
        rfl
      · show (0 : ZMod 2) + 1 = 1
        rfl
      · cases b' <;> exact absurd rfl hne
    · obtain ⟨b', b⟩ := b
      obtain ⟨a', a⟩ := a
      show HasDegree (if b' = a' then _ else 0) _
      split_ifs with e
      · subst e
        exact hasDegree_resolutionBlocks n _ b' 0 1 2 3 b a
      · exact HasDegree.zero _
    · obtain ⟨c', c⟩ := c
      obtain ⟨a', a⟩ := a
      refine (Fintype.sum_prod_type _).trans
        ((Finset.sum_eq_single a' (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ a') h).trans
          ?_)
      · exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (if_neg hb)
      · by_cases e : c' = a'
        · subst e
          simp only [if_true, sum_resolutionBlocks_mul, Prod.mk.injEq, true_and]
        · rw [if_neg fun h => e (Prod.mk.inj h).1]
          exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_left (if_neg e) _
  · let f : Fin 2 → m.MarkVar := ![(m.linkArcs.get l).1, (m.linkArcs.get l).2]
    let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      !![0, MvPolynomial.X 1 - MvPolynomial.X 0;
        arcPoly n (MvPolynomial.X 1) (MvPolynomial.X 0), 0]
    have hA : ∀ i, A i i = 0 := fun i => by fin_cases i <;> rfl
    have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    refine ⟨Fin 2, inferInstance, f, ![-1, 1], A, fun x => ?_, fun k => ?_,
      fun (b a : Fin 2) => ?_, fun (b a : Fin 2) h => ?_, fun (b a : Fin 2) => ?_,
      fun (c a : Fin 2) => ?_⟩
    · show x ∈ [(m.linkArcs.get l).1, (m.linkArcs.get l).2] ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_two,
        eq_comm (a := x)]
      rfl
    · fin_cases k <;> simp
    · have h₀ := map_arcPoly
        (rename f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial m.MarkVar ℚ).toRingHom n
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h₀
      show _ = (!![0, _; _, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial m.MarkVar ℚ)) b a
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
      · exact map_zero _
      · exact (h₀ _ _).trans (by rw [rename_X, rename_X]; rfl)
      · exact (map_sub _ _ _).trans (by rw [rename_X, rename_X]; rfl)
      · exact map_zero _
    · refine ⟨?_, rfl⟩
      show ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) = 1
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
      exacts [absurd (hA _) h, rfl, rfl, absurd (hA _) h]
    · have hx : ∀ i : Fin 2, HasDegree (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) 2 := HasDegree.X
      show HasDegree (A b a) ((if a = 0 then 0 else (n : ℤ) + 1 - 2 * n) + (n + 1) -
        if b = 0 then 0 else (n : ℤ) + 1 - 2 * n)
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
      · exact HasDegree.zero _
      · exact (hasDegree_arcPoly n (hx 1) (hx 0)).congr (by simp)
      · exact ((hx 1).sub (hx 0)).congr (by simp; ring)
      · exact HasDegree.zero _
    · have h := arcPoly_mul_sub n (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 0)
      show ∑ b : Fin 2, A c b * A b a = ite (h := Classical.propDecidable _) (c = a) _ 0
      rcases h01 a with rfl | rfl <;> rcases h01 c with rfl | rfl <;>
        simp [Fin.sum_univ_two, A, h, mul_comm _ (arcPoly _ _ _)] <;> ring
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun _ _ => 0,
      fun x => ⟨fun h => absurd h List.not_mem_nil, fun ⟨k, _⟩ => k.elim⟩, fun k => k.elim,
      fun _ _ => map_zero _, fun _ _ h => absurd rfl h, fun _ _ => HasDegree.zero _,
      fun _ _ => by simp⟩

open Classical in
/-- The power `xⁿ` of a mark at an end of a factor is the anticommutator of the matrix of the factor
with a matrix that changes the parity and has degree `n - 1`. -/
theorem exists_anticommutator_eq_pow {r : m.Position} {x : m.MarkVar} (hx : x ∈ m.ends r) :
    ∃ H : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ,
      (∀ b a, H b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
        genHeight n (m.kind r) a = genHeight n (m.kind r) b) ∧
      (∀ b a, HasDegree (H b a)
        (genDeg n (m.kind r) a + (n - 1) - genDeg n (m.kind r) b)) ∧
      ∀ c a, ∑ b ∈ genFinset n (m.kind r),
          (m.dEntry n r c b * H b a + H c b * m.dEntry n r b a) =
        if c = a then MvPolynomial.X x ^ n else 0 := by
  obtain ⟨κ, _, f, ε, A, hf, hε, hA, hp, hd, hs⟩ := m.exists_matrix_of_ends n r
  obtain ⟨k, rfl⟩ := (hf x).1 hx
  have hk : ε k * (n + 1) ≠ 0 := mul_ne_zero (hε k) n.cast_add_one_ne_zero
  refine ⟨fun b a => (ε k * (n + 1))⁻¹ • rename f (pderiv k (A b a)), fun b a hba => hp b a ?_,
    fun b a => ?_, fun c a => ?_⟩
  · rintro h
    exact hba (by simp only [h, map_zero, smul_zero])
  · have h : HasDegree (pderiv k (A b a)) (genDeg n (m.kind r) a + (n - 1) -
        genDeg n (m.kind r) b) := IsWeightedHomogeneous.pderiv (hd b a) (by ring)
    show HasDegree ((ε k * (n + 1))⁻¹ • _) _
    rw [smul_eq_C_mul]
    exact ((HasDegree.C _).mul (h.rename f)).congr (zero_add _)
  · have h := congrArg (fun p => (ε k * (n + 1))⁻¹ • rename f p) (sum_mul_pderiv_add (hs c a) k)
    simp only [map_sum, map_add, map_mul, Finset.smul_sum, smul_add, hA] at h
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (h.trans ?_)
    · rw [mul_smul_comm, smul_mul_assoc]
    · split_ifs with hca
      · rw [pderiv_sum_pow, map_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, map_pow, rename_X]
      · rw [map_zero, map_zero, smul_zero]

/-- An entry of the matrix of a factor changes the parity and keeps the cohomological degree. -/
theorem dEntry_parity_height {r : m.Position} (b a : FactorGen n (m.kind r))
    (h : m.dEntry n r b a ≠ 0) : genParity n (m.kind r) a + genParity n (m.kind r) b = 1 ∧
      genHeight n (m.kind r) a = genHeight n (m.kind r) b := by
  obtain ⟨κ, _, f, ε, A, -, -, hA, hp, -⟩ := m.exists_matrix_of_ends n r
  exact hp b a fun h0 => h (by rw [← hA, h0, map_zero])

/-- A map that commutes with the marks at the ends of a factor commutes with the entries of its
matrix. -/
theorem map_dEntry_smul {r : m.Position} {K : m.Chain n →ₗ[ℚ] m.Chain n}
    (hK : ∀ x ∈ m.ends r, ∀ v, K ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • K v)
    (b a : FactorGen n (m.kind r)) (v : m.Chain n) :
    K (m.dEntry n r b a • v) = m.dEntry n r b a • K v := by
  obtain ⟨κ, _, f, ε, A, hf, -, hA, -⟩ := m.exists_matrix_of_ends n r
  rw [← hA]
  generalize A b a = p
  induction p using MvPolynomial.induction_on generalizing v with
  | C c =>
    rw [rename_C, ← algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [map_add, add_smul, add_smul, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, rename_X, mul_smul, mul_smul, hp, hK _ ((hf _).2 ⟨k, rfl⟩)]

end LinkMarking

end KhovanovRozansky

end
