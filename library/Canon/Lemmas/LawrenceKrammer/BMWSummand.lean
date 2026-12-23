import Canon.Lemmas.BMW.KrammerUniversal
import Canon.Lemmas.BMW.KrammerSummand

/-!
# The Lawrence–Krammer module is a summand of the Birman–Murakami–Wenzl algebra

Over a field, for parameters as in Zinno's theorem, the Lawrence–Krammer module on `n ≥ 2`
strands embeds into the Birman–Murakami–Wenzl algebra on `n` strands, compatibly with the
actions of the algebra, and the image has a complement that is a left ideal.

The proof is an induction on the number of strands, which constructs at the same time an
element of the algebra on which every crossing generator acts by `κ` and on which the trivial
character is `1` (the analogue of the symmetriser of the Hecke algebra). The induction step is
`BMWAlgebraB.exists_summand` and `BMWAlgebraB.exists_symmetrizer`.

The first section defines a linear form used in the induction: the sum of the coordinates of
the pairs `(0, k)` is a linear form on the space of the Lawrence–Krammer representation that is
invariant under every generator `σ i` with `i ≥ 1`, for all values of the parameters `q` and
`t`, and it takes the value `1` on the basis vector of the pair `(0, 1)`.
-/

namespace LawrenceKrammer

open Finsupp

open scoped Matrix

variable {R : Type*} [CommRing R] (q t : R)

/-- The linear form on the free module on `ℕ × ℕ` that sums the coordinates of the pairs
`(0, k)`. -/
noncomputable def firstSum : (ℕ × ℕ →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun p : ℕ × ℕ => if p.1 = 0 then 1 else 0

/-- The value of `firstSum` on a basis vector. -/
theorem firstSum_single (c d : ℕ) :
    firstSum (single (c, d) (1 : R)) = if c = 0 then 1 else 0 := by
  simp [firstSum, linearCombination_single]

/-- The form `firstSum` is invariant under the generators with index `i ≥ 1`. -/
theorem firstSum_act {i c d : ℕ} (hi : 1 ≤ i) (hcd : c < d) :
    firstSum (act q t i (single (c, d) 1)) = firstSum (single (c, d) (1 : R)) := by
  have hc : c < i ∨ c = i ∨ c = i + 1 ∨ i + 1 < c := by omega
  have hd : d < i ∨ d = i ∨ d = i + 1 ∨ i + 1 < d := by omega
  rcases hc with hc | rfl | rfl | hc <;> rcases hd with hd | rfl | rfl | hd <;>
    first
    | (exfalso; omega)
    | (simp (disch := omega) only [map_add, map_sub, map_smul, act_fix, act_two, act_three,
        act_four, act_five, act_six, firstSum_single, smul_eq_mul] <;>
       first
       | ring1
       | (split_ifs <;> first | ring1 | (exfalso; omega)))

/-- The linear form on coordinate vectors indexed by the pairs `(j, k)`, `j < k < n`, that sums
the coordinates of the pairs `(0, k)`. -/
noncomputable def firstRow (n : ℕ) : (Pair n → R) →ₗ[R] R :=
  firstSum ∘ₗ emb n

/-- The value of `firstRow` on a basis vector. -/
theorem firstRow_single (n : ℕ) (γ : Pair n) :
    firstRow n (Pi.single γ (1 : R)) = if (γ.1.1 : ℕ) = 0 then 1 else 0 := by
  have h : emb n (Pi.single γ (1 : R)) = single ((γ.1.1 : ℕ), (γ.1.2 : ℕ)) 1 := by
    rw [emb, Fintype.linearCombination_apply_single, one_smul]
  rw [firstRow, LinearMap.comp_apply, h, firstSum_single]

/-- The form `firstRow` is invariant under the matrices of the generators with index
`i ≥ 1`. -/
theorem firstRow_mulVec {n : ℕ} (i : Fin (n - 1)) (hi : 1 ≤ i.val) (x : Pair n → R) :
    firstRow n (genMatrix q t n i *ᵥ x) = firstRow n x := by
  rw [firstRow, LinearMap.comp_apply, LinearMap.comp_apply, ← act_emb, emb_apply, map_sum,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, map_smul, map_smul, firstSum_act q t hi β.2]

end LawrenceKrammer

namespace BMWAlgebraB

open LawrenceKrammer Finset

open scoped Matrix

variable {F : Type*} [Field F] {κ t q l m : Fˣ}

/-- The relation `m = κ + κ⁻¹`, with the inverse. -/
theorem KrammerParams.m_eq (h : KrammerParams κ t q l m) :
    (m : F) = (κ : F) + ((κ⁻¹ : Fˣ) : F) := by
  have h1 := h.m_mul
  have h2 : (κ : F) * ((κ⁻¹ : Fˣ) : F) = 1 := Units.mul_inv κ
  linear_combination ((κ⁻¹ : Fˣ) : F) * h1 - ((m : F) - (κ : F)) * h2

/-- The pair `(0, 1)`, which indexes the first basis vector of the Lawrence–Krammer module on
`n ≥ 2` strands. -/
def firstPair {n : ℕ} (hn : 0 < n - 1) : Pair n :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩

section

variable (h : KrammerParams κ t q l m)
  (hirr : ∀ (n : ℕ) (W : Submodule F (Pair n → F)),
    (∀ i : Fin (n - 1), W ≤ W.comap (Matrix.toLin' (genMatrix (q : F) (t : F) n i))) →
      W = ⊥ ∨ W = ⊤)
  (hδ : delta l m ≠ 0)
  (hsum : ∀ n : ℕ, ∑ j ∈ range (n + 1), (-((κ : F) ^ 2)) ^ j ≠ 0)

include hirr in
/-- Irreducibility of the Lawrence–Krammer module, for the action of the algebra. -/
theorem krammerAction_irreducible (n : ℕ) (W : Submodule F (Pair n → F))
    (hW : ∀ i : Fin (n - 1), ∀ y ∈ W, krammerAction h n (g l m i) y ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine hirr n W fun i y hy => ?_
  have h1 := W.smul_mem ((κ⁻¹ : Fˣ) : F) (hW i y hy)
  rw [krammerAction_g_apply, smul_smul, Units.inv_mul, one_smul] at h1
  rw [Submodule.mem_comap, Matrix.toLin'_apply]
  exact h1

/-- If all crossing generators act by `κ` on `p`, the crossing generators `g 2, g 3, …` act by
`κ` on `e 0 * shift p`. -/
theorem g_mul_e_zero_mul_shift (n : ℕ) (hn : 0 < n + 1 - 1) (p : BMWAlgebraB F l m n)
    (hp : ∀ i : Fin (n - 1), (g l m i : BMWAlgebraB F l m n) * p = (κ : F) • p)
    (i : Fin (n + 1 - 1)) (hi : 2 ≤ i.val) :
    (g l m i : BMWAlgebraB F l m (n + 1)) * (e l m ⟨0, hn⟩ * shift l m n p) =
      (κ : F) • (e l m ⟨0, hn⟩ * shift l m n p) := by
  rw [← mul_assoc, ← e_g_comm' l m ⟨0, hn⟩ i (Or.inl (by simpa using hi)), mul_assoc,
    g_mul_shift l m κ p hp i (by omega), mul_smul_comm]

/-- The form `firstRow` does not vanish at the first basis vector. -/
theorem firstRow_firstPair_ne_zero {n : ℕ} (hn : 0 < n - 1) :
    firstRow n (Pi.single (firstPair hn) (1 : F)) ≠ 0 := by
  rw [firstRow_single]
  simp [firstPair]

/-- The crossing generators `g 1, g 2, …` multiply the form `firstRow` by `κ`. -/
theorem firstRow_krammerAction_g (n : ℕ) (i : Fin (n - 1)) (hi : 1 ≤ i.val) (y : Pair n → F) :
    firstRow n (krammerAction h n (g l m i) y) = (κ : F) * firstRow n y := by
  rw [krammerAction_g_apply, map_smul, smul_eq_mul, firstRow_mulVec _ _ i hi]

include hirr hδ in
/-- One step of the induction: if every crossing generator of the algebra on `n` strands acts
by `κ` on `p`, and the trivial character of `p` is `1`, then the intertwining map from the
Lawrence–Krammer module on `n + 1` strands that sends the first basis vector to
`e 0 * shift p` is injective, and its range is complemented by the kernel of the orbit map of
the first basis vector. -/
theorem krammerLift_injective_and_isCompl (n : ℕ) (hn : 0 < n + 1 - 1) (p : BMWAlgebraB F l m n)
    (hp : ∀ i : Fin (n - 1), (g l m i : BMWAlgebraB F l m n) * p = (κ : F) • p)
    (hχ : character l m κ h.m_eq n p = 1) :
    Function.Injective (krammerLift κ l m (n + 1) (e l m ⟨0, hn⟩ * shift l m n p)) ∧
      IsCompl (LinearMap.range (krammerLift κ l m (n + 1) (e l m ⟨0, hn⟩ * shift l m n p)))
        (LinearMap.ker
          (AlgHom.orbitMap (krammerAction h (n + 1)) (Pi.single (firstPair hn) 1))) :=
  exists_summand l m κ h.m_eq hn (krammerAction h (n + 1))
    (krammerAction_irreducible h hirr (n + 1)) (krammerAction_e_ne_zero h hδ (n + 1) ⟨0, hn⟩)
    (Pi.single (firstPair hn) 1)
    (firstRow (n + 1)) (firstRow_firstPair_ne_zero hn) (firstRow_krammerAction_g h (n + 1))
    p hp hχ _ (krammerLift_g h (shift l m n p) (g_mul_e_zero_mul_shift n hn p hp))
    (krammerLift_single _ _ rfl rfl)

include hirr hδ hsum in
/-- For every number of strands, the Birman–Murakami–Wenzl algebra contains an element on which
every crossing generator acts by `κ` and on which the trivial character is `1`. -/
theorem exists_symmetrizer_all (n : ℕ) :
    ∃ p : BMWAlgebraB F l m n,
      (∀ i : Fin (n - 1), (g l m i : BMWAlgebraB F l m n) * p = (κ : F) • p) ∧
        character l m κ h.m_eq n p = 1 := by
  induction n with
  | zero => exact ⟨1, fun i => absurd i.isLt (by omega), map_one _⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨1, fun i => absurd i.isLt (by omega), map_one _⟩
    · have hn : 0 < n + 1 - 1 := by omega
      obtain ⟨p, hp, hχ⟩ := ih
      exact exists_symmetrizer l m κ h.m_eq hn (krammerAction h (n + 1))
        (krammerAction_irreducible h hirr (n + 1))
        (krammerAction_e_ne_zero h hδ (n + 1) ⟨0, hn⟩) (Pi.single (firstPair hn) 1)
        (firstRow (n + 1)) (firstRow_firstPair_ne_zero hn)
        (firstRow_krammerAction_g h (n + 1)) p hp hχ _
        (krammerLift_g h (shift l m n p) (g_mul_e_zero_mul_shift n hn p hp))
        (krammerLift_single _ _ rfl rfl) (hsum n)

include h hirr hδ hsum in
/-- The Lawrence–Krammer module on `n ≥ 2` strands embeds into the Birman–Murakami–Wenzl
algebra on `n` strands: there is an injective linear map that intertwines the matrix of each
Artin generator `σ i` with left multiplication by `κ⁻¹ g i`, and its range has a complement
that is a left ideal. -/
theorem exists_intertwining_isCompl (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ψ : (Pair n → F) →ₗ[F] BMWAlgebraB F l m n) (C : Submodule F (BMWAlgebraB F l m n)),
      Function.Injective ψ ∧
      (∀ (i : Fin (n - 1)) (x : Pair n → F), ψ (genMatrix (q : F) (t : F) n i *ᵥ x) =
        ((κ⁻¹ : Fˣ) : F) • ((g l m i : BMWAlgebraB F l m n) * ψ x)) ∧
      (∀ b : BMWAlgebraB F l m n, ∀ c ∈ C, b * c ∈ C) ∧
      IsCompl (LinearMap.range ψ) C := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn' : 0 < n + 1 - 1 := by omega
  obtain ⟨p, hp, hχ⟩ := exists_symmetrizer_all h hirr hδ hsum n
  obtain ⟨hinj, hcompl⟩ := krammerLift_injective_and_isCompl h hirr hδ n hn' p hp hχ
  refine ⟨_, _, hinj, fun i x => ?_, fun b c hc => AlgHom.mul_mem_ker_orbitMap _ _ b hc, hcompl⟩
  have h1 := krammerLift_g h (shift l m n p) (g_mul_e_zero_mul_shift n hn' p hp) i x
  rw [krammerAction_g_apply, map_smul] at h1
  rw [← h1, smul_smul, Units.inv_mul, one_smul]

end

end BMWAlgebraB
