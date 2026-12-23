import Canon.Lemmas.GeometricCanonicalBasis.FlagRepresentable

/-!
# Common bases of two flags

Let `g` be a basis of `R^κ` in `2 m` blocks. The flags with `m` steps in a fixed position to the
flag that belongs to `g` have a basis that arises from `g` when multiples of vectors of the last `m`
blocks are added to vectors of the first `m` blocks. The coefficients are unique.
-/

open Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {m n : ℕ} {μ : Fin m → ℕ} {μ' : Fin (m + m) → ℕ}

/-- A basis can be changed by a matrix whose square is zero. -/
theorem exists_basis_add {R M J : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype J]
    [DecidableEq J] (b : Basis J R M) {N : Matrix J J R} (hN : N * N = 0) :
    ∃ b' : Basis J R M, ∀ j, b' j = b j + ∑ q, N q j • b q := by
  let φ : M →ₗ[R] M := Matrix.toLin b b N
  have hφ : φ ∘ₗ φ = 0 := by rw [← Matrix.toLin_mul, hN, map_zero]
  refine ⟨b.map (.ofLinearMap (LinearMap.id + φ) (LinearMap.id - φ) ?_ ?_), fun j => ?_⟩
  · rw [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_sub, hφ]
    simp
  · rw [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_add, hφ]
    simp
  · simp [φ, Matrix.toLin_self]

/-- The block to which a member of a basis in `2 m` blocks belongs when the last `m` blocks are
united with the first `m` blocks. -/
def foldLevel (j : Σ r : Fin (m + m), Fin (μ' r)) : ℕ :=
  if level j < m then level j else level j - m

variable (μ') in
/-- The index set of the coefficients: pairs of a member of the last `m` blocks and one of the first
`m` blocks, of which the first belongs to an earlier block when the blocks are united. -/
abbrev PositionIndex : Type :=
  {p : (Σ r, Fin (μ' r)) × (Σ r, Fin (μ' r)) //
    level p.2 < m ∧ m ≤ level p.1 ∧ level p.1 < m + level p.2}

section Algebra

variable {R S κ : Type*} [CommRing R] [CommRing S]

/-- The matrix with given coefficients. -/
def positionMatrix (c : PositionIndex μ' → R) : Matrix (Σ r, Fin (μ' r)) (Σ r, Fin (μ' r)) R :=
  .of fun q p => if h : level p < m ∧ m ≤ level q ∧ level q < m + level p then c ⟨(q, p), h⟩ else 0

/-- A homomorphism of rings maps the matrix with given coefficients to the one with the images of
the coefficients. -/
theorem positionMatrix_comp (φ : R →+* S) (c : PositionIndex μ' → R) :
    positionMatrix (φ ∘ c) = (positionMatrix c).map φ := by
  ext p q
  simp only [positionMatrix, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp

/-- The product of two such matrices is zero. -/
theorem positionMatrix_mul (c c' : PositionIndex μ' → R) :
    positionMatrix c * positionMatrix c' = 0 := by
  ext q p
  refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ => ?_)
  simp only [positionMatrix, Matrix.of_apply]
  split_ifs with h h'
  · exact absurd h.1 (not_lt.2 h'.2.1)
  all_goals simp

/-- The basis with given coefficients. -/
def positionVector (g : (Σ r, Fin (μ' r)) → κ → R) (c : PositionIndex μ' → R)
    (j : Σ r, Fin (μ' r)) : κ → R :=
  g j + ∑ q, positionMatrix c q j • g q

/-- If `g` is a basis, the vectors with given coefficients form a basis, too. -/
theorem exists_basis_positionVector (g : Basis (Σ r, Fin (μ' r)) R (κ → R))
    (c : PositionIndex μ' → R) :
    ∃ f : Basis (Σ r, Fin (μ' r)) R (κ → R), ⇑f = positionVector g c := by
  obtain ⟨f, hf⟩ := exists_basis_add g (positionMatrix_mul c c)
  exact ⟨f, funext hf⟩

/-- The entries that belong to no coefficient are zero. -/
theorem positionMatrix_eq_zero (c : PositionIndex μ' → R) {q p : Σ r, Fin (μ' r)}
    (h : ¬ (level p < m ∧ m ≤ level q ∧ level q < m + level p)) : positionMatrix c q p = 0 :=
  dif_neg h

/-- The vectors of the last `m` blocks do not change. -/
theorem positionVector_of_le (g : (Σ r, Fin (μ' r)) → κ → R) (c : PositionIndex μ' → R)
    {q : Σ r, Fin (μ' r)} (h : m ≤ level q) : positionVector g c q = g q := by
  rw [positionVector, Finset.sum_eq_zero, add_zero]
  intro l _
  rw [positionMatrix_eq_zero c fun hl => absurd hl.1 (not_lt.2 h), zero_smul]

/-- The coefficients are determined by the flag. -/
theorem positionVector_injective [Finite κ] (g : Basis (Σ r, Fin (μ' r)) R (κ → R))
    {c c' : PositionIndex μ' → R} (h : ∀ r, flagStep foldLevel (positionVector g c) r =
      flagStep foldLevel (positionVector g c') r) : c = c' := by
  obtain ⟨f, hf⟩ := exists_basis_positionVector g c
  ext ⟨⟨q, p⟩, hqp⟩
  have hqp' : level p < m ∧ m ≤ level q ∧ level q < m + level p := hqp
  have hmem : positionVector g c p - positionVector g c' p ∈
      flagStep foldLevel f (foldLevel p) := by
    rw [hf]
    exact sub_mem (mem_flagStep _ _ le_rfl) (h (foldLevel p) ▸ mem_flagStep _ _ le_rfl)
  have e : positionVector g c p - positionVector g c' p =
      ∑ l, (positionMatrix c l p - positionMatrix c' l p) • f l := by
    rw [positionVector, positionVector, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_smul, hf]
    by_cases hl : m ≤ level l
    · rw [positionVector_of_le _ _ hl]
    · rw [positionMatrix_eq_zero c fun h => hl h.2.1, positionMatrix_eq_zero c' fun h => hl h.2.1,
        sub_self, zero_smul, zero_smul]
  have := eq_zero_of_mem_flagStep f e hmem (p := q) (by
    rw [foldLevel, foldLevel, if_pos hqp'.1, if_neg (not_lt.2 hqp'.2.1)]
    omega)
  rw [sub_eq_zero, positionMatrix, positionMatrix, Matrix.of_apply, Matrix.of_apply,
    dif_pos hqp', dif_pos hqp'] at this
  exact this

/-- Submodules `V r` in the given position to a flag contain the vectors with suitable
coefficients. -/
theorem exists_positionVector_mem (g : Basis (Σ r, Fin (μ' r)) R (κ → R))
    {V : ℕ → Submodule R (κ → R)} (h : ∀ r, flagStep level g (m + r) ≤ V r)
    (h' : ∀ r, flagStep level g r ≤ V r ⊔ flagStep level g m) :
    ∃ c : PositionIndex μ' → R, ∀ j, positionVector g c j ∈ V (foldLevel j) := by
  have key (j : Σ r, Fin (μ' r)) : ∃ v ∈ V (level j), ∃ w ∈ flagStep level g m, v + w = g j :=
    Submodule.mem_sup.1 (h' (level j) (mem_flagStep _ _ le_rfl))
  choose v hv w hw hvw using key
  refine ⟨fun p => - g.repr (w p.1.2) p.1.1, fun j => ?_⟩
  by_cases hj : level j < m
  · rw [foldLevel, if_pos hj, positionVector, ← hvw, ← g.sum_repr (w j), add_assoc,
      ← Finset.sum_add_distrib]
    refine add_mem (hv j) (sum_mem fun q _ => ?_)
    rw [← add_smul]
    by_cases hq : m ≤ level q
    · by_cases hqj : level q < m + level j
      · rw [positionMatrix, Matrix.of_apply, dif_pos ⟨hj, hq, hqj⟩, add_neg_cancel, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (h _ (mem_flagStep _ _ (not_lt.1 hqj)))
    · rw [positionMatrix_eq_zero _ fun h => hq h.2.1, add_zero]
      have : g.repr (w j) q = 0 := by
        by_contra hne
        exact hq (g.mem_span_image.1 (hw j) (Finsupp.mem_support_iff.2 hne))
      rw [this, zero_smul]
      exact zero_mem _
  · rw [positionVector_of_le _ _ (not_lt.1 hj), foldLevel, if_neg hj]
    exact h _ (mem_flagStep _ _ (by omega))

/-- A homomorphism of rings maps the vectors with given coefficients to those with the images of the
coefficients. -/
theorem positionVector_comp (φ : R →+* S) (g : (Σ r, Fin (μ' r)) → κ → R)
    (c : PositionIndex μ' → R) (j : Σ r, Fin (μ' r)) :
    φ ∘ positionVector g c j = positionVector (fun j => φ ∘ g j) (φ ∘ c) j := by
  ext a
  simp [positionVector, positionMatrix_comp]

/-- The step `m + r` of the flag of `g` lies in the step `r` of the flag with given coefficients. -/
theorem flagStep_add_le_positionVector (g : (Σ r, Fin (μ' r)) → κ → R) (c : PositionIndex μ' → R)
    (r : ℕ) : flagStep level g (m + r) ≤ flagStep foldLevel (positionVector g c) r := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have hq' : m + r ≤ level q := hq
  rw [← positionVector_of_le g c (q := q) (by omega)]
  refine mem_flagStep _ _ ?_
  rw [foldLevel, if_neg (by omega)]
  omega

/-- The vector that is added to a member of `g` lies in the span of the last `m` blocks. -/
theorem sum_positionMatrix_mem (g : (Σ r, Fin (μ' r)) → κ → R) (c : PositionIndex μ' → R)
    (j : Σ r, Fin (μ' r)) : ∑ q, positionMatrix c q j • g q ∈ flagStep level g m := by
  refine sum_mem fun q _ => ?_
  by_cases hq : m ≤ level q
  · exact Submodule.smul_mem _ _ (mem_flagStep _ _ hq)
  · rw [positionMatrix_eq_zero c fun h => hq h.2.1, zero_smul]
    exact zero_mem _

/-- A step of the flag of `g` lies in the sum of the step with the same number of the flag with
given coefficients and the span of the last `m` blocks. -/
theorem flagStep_le_positionVector_sup (g : (Σ r, Fin (μ' r)) → κ → R) (c : PositionIndex μ' → R)
    (r : ℕ) : flagStep level g r ≤
      flagStep foldLevel (positionVector g c) r ⊔ flagStep level g m := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  by_cases hm : m ≤ level j
  · exact Submodule.mem_sup_right (mem_flagStep _ _ hm)
  · rw [← add_sub_cancel_right (g j) (∑ q, positionMatrix c q j • g q)]
    refine sub_mem (Submodule.mem_sup_left (mem_flagStep _ (positionVector g c) ?_))
      (Submodule.mem_sup_right (sum_positionMatrix_mem g c j))
    rwa [foldLevel, if_pos (not_le.1 hm)]

/-- Up to the number `m`, the steps of the flag with given coefficients lie in those of the flag of
`g`. -/
theorem positionVector_flagStep_le (g : (Σ r, Fin (μ' r)) → κ → R) (c : PositionIndex μ' → R)
    {r : ℕ} (hr : r ≤ m) : flagStep foldLevel (positionVector g c) r ≤ flagStep level g r := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  refine add_mem (mem_flagStep _ _ ?_) (flagStep_antitone _ _ hr (sum_positionMatrix_mem g c j))
  have hj' : r ≤ foldLevel j := hj
  rw [foldLevel] at hj'
  split_ifs at hj' <;> omega

/-- A vector of the span of the last `m` blocks that lies in the step `r` of the flag with given
coefficients lies in the step `m + r` of the flag of `g`. -/
theorem positionVector_flagStep_inf_le (g : Basis (Σ r, Fin (μ' r)) R (κ → R))
    (c : PositionIndex μ' → R) (r : ℕ) :
    flagStep foldLevel (positionVector g c) r ⊓ flagStep level g m ≤ flagStep level g (m + r) := by
  obtain ⟨f, hf⟩ := exists_basis_positionVector g c
  have key {s : ℕ} (hs : m ≤ s) : flagStep level g s = flagStep level f s :=
    congrArg (Submodule.span R) (Set.image_congr fun q hq => by
      rw [hf, positionVector_of_le _ _ (hs.trans hq)])
  rw [key le_rfl, key (Nat.le_add_right m r), ← hf]
  rintro v ⟨h₁, h₂⟩
  refine f.mem_span_image.2 fun j hj => ?_
  have h₃ : r ≤ foldLevel j := f.mem_span_image.1 h₁ hj
  have h₄ : m ≤ level j := f.mem_span_image.1 h₂ hj
  rw [foldLevel, if_neg (not_lt.2 h₄)] at h₃
  change m + r ≤ level j
  omega

/-- Over a local ring flags of the same type are equal if the steps of one lie in those of the
other. -/
theorem flagStep_eq_of_le [IsLocalRing R] [Finite κ] {J : Type*} [Fintype J] {ρ : J → ℕ}
    (b b' : Basis J R (κ → R)) (h : ∀ r, flagStep ρ b r ≤ flagStep ρ b' r) (r : ℕ) :
    flagStep ρ b r = flagStep ρ b' r := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_isUnit ρ b
  exact (isUnit_minor_of_flagStep_le (h r) (hσ r)).2.symm

end Algebra

/-- A new numbering of the vectors does not change the steps of their flag. -/
theorem flagStep_comp_equiv {R κ J J' : Type*} [CommRing R] {ρ : J → ℕ} {ρ' : J' → ℕ} {e : J' ≃ J}
    (he : ∀ j, ρ (e j) = ρ' j) (f : J → κ → R) (r : ℕ) :
    flagStep ρ' (f ∘ e) r = flagStep ρ f r := by
  refine congrArg (Submodule.span R) ?_
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, show r ≤ ρ (e j) by rw [he]; exact hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e.symm j, show r ≤ ρ' (e.symm j) by rw [← he, e.apply_symm_apply]; exact hj, by simp⟩

/-- A finite set with blocks of the sizes `μ r` is the set of the pairs of a block and a number. -/
theorem exists_equiv_level {J : Type*} [Finite J] (ρ : J → Fin m)
    (h : ∀ r, Nat.card {j // ρ j = r} = μ r) : ∃ e : (Σ r, Fin (μ r)) ≃ J, ∀ j, ρ (e j) = j.1 :=
  ⟨(Equiv.sigmaCongrRight fun r => (Finite.equivFinOfCardEq (h r)).symm).trans
    (Equiv.sigmaFiberEquiv ρ), fun j => ((Finite.equivFinOfCardEq (h j.1)).symm j.2).2⟩

/-- If the sizes add up, the members of the `2 m` blocks can be numbered such that the united blocks
have the sizes `μ r`. -/
theorem exists_equiv_foldLevel
    (h : ∀ r, μ' (Fin.castAdd m r) + μ' (Fin.natAdd m r) = μ r) :
    ∃ e : (Σ r, Fin (μ r)) ≃ Σ r, Fin (μ' r), ∀ j, foldLevel (e j) = level j := by
  let ρ (j : Σ r, Fin (μ' r)) : Fin m := Fin.addCases id id j.1
  have hρ (j : Σ r, Fin (μ' r)) : foldLevel j = ρ j := by
    obtain ⟨r, i⟩ := j
    induction r using Fin.addCases with
    | left r => simp [ρ, foldLevel, level]
    | right r => simp [ρ, foldLevel, level, -Fin.natAdd_eq_addNat]
  obtain ⟨e, he⟩ := exists_equiv_level (μ := μ) ρ fun r => by
    rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma,
      Fin.sum_univ_add]
    simp [ρ, -Fin.natAdd_eq_addNat]
  exact ⟨e, fun j => (hρ _).trans (congrArg Fin.val (he j))⟩

end ComparisonTheorems.GeometricCanonicalBasis
