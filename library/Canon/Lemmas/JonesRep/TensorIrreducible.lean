import Canon.Lemmas.JonesRep.Density

/-!
# The diagonal action on a tensor product of two jointly dense representations

Let two representations `ρ₁`, `ρ₂` of one group on spaces of dimension at least two satisfy the
tensor condition `JonesRep.ClosureContainsSUTensor`: the closed image of the diagonal action on
the tensor product contains the Kronecker products of special unitary matrices.  Then the
diagonal action `ρ₁.tprod ρ₂` is irreducible (`ClosureContainsSUTensor.isIrreducible_tprod`),
because a subspace stable under all Kronecker products of special unitary matrices is zero or
everything (`eq_bot_or_eq_top_of_kronecker_specialUnitary_mulVec_mem`), and its closed image does
not contain the special unitary group of the tensor product
(`ClosureContainsSUTensor.not_closureContainsSU_tprod`), because the Kronecker products form a
closed set of matrices that misses a diagonal special unitary matrix.
-/

namespace JonesRep

open Matrix
open scoped Kronecker

section KroneckerSU

/-- A Kronecker product `A ⊗ 1` acts on the first index of a vector indexed by pairs. -/
theorem kronecker_one_mulVec {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ ℂ) (w : m₁ × m₂ → ℂ) (p : m₁ × m₂) :
    ((A ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w) p = (A *ᵥ fun a => w (a, p.2)) p.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hb
    exact absurd (Finset.mem_univ _) hb

/-- A Kronecker product `1 ⊗ B` acts on the second index of a vector indexed by pairs. -/
theorem one_kronecker_mulVec {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂]
    (B : Matrix m₂ m₂ ℂ) (w : m₁ × m₂ → ℂ) (p : m₁ × m₂) :
    (((1 : Matrix m₁ m₁ ℂ) ⊗ₖ B) *ᵥ w) p = (B *ᵥ fun b => w (p.1, b)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · intro ha
    exact absurd (Finset.mem_univ _) ha

variable {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- A subspace stable under the matrices `u ⊗ 1`, `u` special unitary of size at least two,
contains with each vector its part on the pairs with a given first index. -/
theorem restrict_fst_mem_of_kronecker_one_mulVec_mem (hn : ∀ i : m₁, ∃ j, j ≠ i)
    (W : Submodule ℂ (m₁ × m₂ → ℂ))
    (h : ∀ u ∈ specialUnitaryGroup m₁ ℂ, ∀ w ∈ W, (u ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w ∈ W)
    (i : m₁) {w : m₁ × m₂ → ℂ} (hw : w ∈ W) :
    (fun p : m₁ × m₂ => if p.1 = i then w p else 0) ∈ W := by
  obtain ⟨j, hji⟩ := hn i
  have hij : i ≠ j := hji.symm
  have hI : star Complex.I * Complex.I = 1 := by simp
  have hm1 : star (-1 : ℂ) * (-1) = 1 := by simp
  have h1 := h _ (suDiag_mem hij hI) w hw
  have h2 := h _ (suDiag_mem hij hm1) w hw
  have hv : (2 : ℂ) • ((suDiag i j Complex.I ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w - w) +
      (Complex.I + 1) • (w - (suDiag i j (-1) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w) ∈ W :=
    W.add_mem (W.smul_mem _ (W.sub_mem h1 hw)) (W.smul_mem _ (W.sub_mem hw h2))
  have hv' : (2 : ℂ) • ((suDiag i j Complex.I ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w - w) +
      (Complex.I + 1) • (w - (suDiag i j (-1) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w) =
      (4 * Complex.I) • fun p : m₁ × m₂ => if p.1 = i then w p else 0 := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, kronecker_one_mulVec, suDiag_mulVec,
      smul_eq_mul]
    by_cases hki : a = i
    · subst hki
      simp
      ring
    · by_cases hkj : a = j
      · subst hkj
        simp [hki]
        ring
      · simp [hki, hkj]
  rw [hv'] at hv
  have h4 : (4 * Complex.I) ≠ 0 := by simp
  have := W.smul_mem (4 * Complex.I)⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at this

/-- A subspace stable under the matrices `1 ⊗ u`, `u` special unitary of size at least two,
contains with each vector its part on the pairs with a given second index. -/
theorem restrict_snd_mem_of_one_kronecker_mulVec_mem (hn : ∀ i : m₂, ∃ j, j ≠ i)
    (W : Submodule ℂ (m₁ × m₂ → ℂ))
    (h : ∀ u ∈ specialUnitaryGroup m₂ ℂ, ∀ w ∈ W, ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ u) *ᵥ w ∈ W)
    (i : m₂) {w : m₁ × m₂ → ℂ} (hw : w ∈ W) :
    (fun p : m₁ × m₂ => if p.2 = i then w p else 0) ∈ W := by
  obtain ⟨j, hji⟩ := hn i
  have hij : i ≠ j := hji.symm
  have hI : star Complex.I * Complex.I = 1 := by simp
  have hm1 : star (-1 : ℂ) * (-1) = 1 := by simp
  have h1 := h _ (suDiag_mem hij hI) w hw
  have h2 := h _ (suDiag_mem hij hm1) w hw
  have hv : (2 : ℂ) • (((1 : Matrix m₁ m₁ ℂ) ⊗ₖ suDiag i j Complex.I) *ᵥ w - w) +
      (Complex.I + 1) • (w - ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ suDiag i j (-1)) *ᵥ w) ∈ W :=
    W.add_mem (W.smul_mem _ (W.sub_mem h1 hw)) (W.smul_mem _ (W.sub_mem hw h2))
  have hv' : (2 : ℂ) • (((1 : Matrix m₁ m₁ ℂ) ⊗ₖ suDiag i j Complex.I) *ᵥ w - w) +
      (Complex.I + 1) • (w - ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ suDiag i j (-1)) *ᵥ w) =
      (4 * Complex.I) • fun p : m₁ × m₂ => if p.2 = i then w p else 0 := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, one_kronecker_mulVec, suDiag_mulVec,
      smul_eq_mul]
    by_cases hki : b = i
    · subst hki
      simp
      ring
    · by_cases hkj : b = j
      · subst hkj
        simp [hki]
        ring
      · simp [hki, hkj]
  rw [hv'] at hv
  have h4 : (4 * Complex.I) ≠ 0 := by simp
  have := W.smul_mem (4 * Complex.I)⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at this

/-- The signed transposition matrix of `i` and `k` sends the basis vector at `i` to minus the
basis vector at `k`. -/
theorem suSwap_mulVec_single {n : Type*} [Fintype n] [DecidableEq n] {i k : n} (hki : k ≠ i) :
    suSwap i k *ᵥ (Pi.single i 1 : n → ℂ) = (-1 : ℂ) • Pi.single k 1 := by
  funext l
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, suSwap_apply, Pi.smul_apply, smul_eq_mul, if_true]
  by_cases hl : l = k
  · subst hl
    simp
  · have hne : Equiv.swap i k l ≠ i := by
      intro e
      have e' := congrArg (Equiv.swap i k) e
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at e'
      exact hl e'
    simp [hne, hl]

/-- A subspace of the functions on pairs of indices, both index sets with at least two
elements, that is stable under every Kronecker product of two special unitary matrices is zero
or everything. -/
theorem eq_bot_or_eq_top_of_kronecker_specialUnitary_mulVec_mem (hn₁ : ∀ i : m₁, ∃ j, j ≠ i)
    (hn₂ : ∀ i : m₂, ∃ j, j ≠ i) (W : Submodule ℂ (m₁ × m₂ → ℂ))
    (h : ∀ u₁ ∈ specialUnitaryGroup m₁ ℂ, ∀ u₂ ∈ specialUnitaryGroup m₂ ℂ, ∀ w ∈ W,
      (u₁ ⊗ₖ u₂) *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have hfst : ∀ u ∈ specialUnitaryGroup m₁ ℂ, ∀ w ∈ W,
      (u ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ w ∈ W := fun u hu w hw => h u hu 1 (one_mem _) w hw
  have hsnd : ∀ u ∈ specialUnitaryGroup m₂ ℂ, ∀ w ∈ W,
      ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ u) *ᵥ w ∈ W := fun u hu w hw => h 1 (one_mem _) u hu w hw
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨p₀, hp₀⟩ : ∃ p, w p ≠ 0 := by
    by_contra hc
    exact hw0 (funext fun k => not_not.1 fun hk => hc ⟨k, hk⟩)
  have h1 := restrict_snd_mem_of_one_kronecker_mulVec_mem hn₂ W hsnd p₀.2
    (restrict_fst_mem_of_kronecker_one_mulVec_mem hn₁ W hfst p₀.1 hw)
  have h2 : (fun p : m₁ × m₂ => if p.2 = p₀.2 then (if p.1 = p₀.1 then w p else 0) else 0) =
      w p₀ • (Pi.single p₀ 1 : m₁ × m₂ → ℂ) := by
    funext p
    by_cases hp : p = p₀
    · subst hp
      simp
    · have : ¬ (p.2 = p₀.2 ∧ p.1 = p₀.1) := fun hc => hp (Prod.ext hc.2 hc.1)
      by_cases h2 : p.2 = p₀.2
      · have h1 : p.1 ≠ p₀.1 := fun h1 => this ⟨h2, h1⟩
        simp [h2, h1, hp]
      · simp [h2, hp]
  rw [h2] at h1
  have he₀ : (Pi.single p₀ 1 : m₁ × m₂ → ℂ) ∈ W := by
    have := W.smul_mem (w p₀)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hp₀, one_smul] at this
  have hsingle : ∀ (a : m₁) (b : m₂) (x : m₁ × m₂),
      (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) x =
        (Pi.single a 1 : m₁ → ℂ) x.1 * (Pi.single b 1 : m₂ → ℂ) x.2 := by
    intro a b x
    by_cases hx : x = (a, b)
    · subst hx
      simp
    · by_cases h1 : x.1 = a
      · have h2 : x.2 ≠ b := fun h2 => hx (Prod.ext h1 h2)
        simp [Pi.single_apply, hx, h2]
      · simp [Pi.single_apply, hx, h1]
  have hmove₁ : ∀ (a a' : m₁) (b : m₂), (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) ∈ W →
      (Pi.single (a', b) 1 : m₁ × m₂ → ℂ) ∈ W := by
    intro a a' b hab
    by_cases haa : a' = a
    · rw [haa]; exact hab
    · have h3 := hfst _ (suSwap_mem (Ne.symm haa)) _ hab
      have h4 : (suSwap a a' ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) *ᵥ (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) =
          (-1 : ℂ) • Pi.single (a', b) 1 := by
        funext x
        rw [kronecker_one_mulVec]
        have h5 : (fun c : m₁ => (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) (c, x.2)) =
            (Pi.single b 1 : m₂ → ℂ) x.2 • (Pi.single a 1 : m₁ → ℂ) := by
          funext c
          rw [hsingle, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [h5, Matrix.mulVec_smul, suSwap_mulVec_single haa, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, hsingle, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [h4] at h3
      have := W.smul_mem (-1 : ℂ) h3
      rwa [smul_smul, neg_one_mul, neg_neg, one_smul] at this
  have hmove₂ : ∀ (a : m₁) (b b' : m₂), (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) ∈ W →
      (Pi.single (a, b') 1 : m₁ × m₂ → ℂ) ∈ W := by
    intro a b b' hab
    by_cases hbb : b' = b
    · rw [hbb]; exact hab
    · have h3 := hsnd _ (suSwap_mem (Ne.symm hbb)) _ hab
      have h4 : ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ suSwap b b') *ᵥ (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) =
          (-1 : ℂ) • Pi.single (a, b') 1 := by
        funext x
        rw [one_kronecker_mulVec]
        have h5 : (fun c : m₂ => (Pi.single (a, b) 1 : m₁ × m₂ → ℂ) (x.1, c)) =
            (Pi.single a 1 : m₁ → ℂ) x.1 • (Pi.single b 1 : m₂ → ℂ) := by
          funext c
          rw [hsingle, Pi.smul_apply, smul_eq_mul]
        rw [h5, Matrix.mulVec_smul, suSwap_mulVec_single hbb, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, hsingle, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [h4] at h3
      have := W.smul_mem (-1 : ℂ) h3
      rwa [smul_smul, neg_one_mul, neg_neg, one_smul] at this
  have he : ∀ p : m₁ × m₂, (Pi.single p 1 : m₁ × m₂ → ℂ) ∈ W := fun p =>
    hmove₂ p.1 p₀.2 p.2 (hmove₁ p₀.1 p.1 p₀.2 he₀)
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hv : v = ∑ k, v k • (Pi.single k 1 : m₁ × m₂ → ℂ) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact W.sum_mem fun k _ => W.smul_mem _ (he k)

/-- Renumbering the rows and columns of a unitary matrix gives a unitary matrix. -/
theorem submatrix_equiv_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : κ ≃ ι) {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) :
    M.submatrix e e ∈ unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.1 hM, Matrix.submatrix_one_equiv]

/-- Renumbering the rows and columns of a special unitary matrix gives a special unitary
matrix. -/
theorem submatrix_equiv_mem_specialUnitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {M : Matrix ι ι ℂ}
    (hM : M ∈ specialUnitaryGroup ι ℂ) : M.submatrix e e ∈ specialUnitaryGroup κ ℂ := by
  obtain ⟨h1, h2⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hM
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨submatrix_equiv_mem_unitaryGroup e h1, by rw [Matrix.det_submatrix_equiv_self, h2]⟩

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {A : Matrix m₁ m₁ ℂ} {B : Matrix m₂ m₂ ℂ}
    (hA : A ∈ unitaryGroup m₁ ℂ) (hB : B ∈ unitaryGroup m₂ ℂ) :
    A ⊗ₖ B ∈ unitaryGroup (m₁ × m₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.1 hA, Matrix.mem_unitaryGroup_iff.1 hB, Matrix.one_kronecker_one]

end KroneckerSU

section Tprod

variable {G : Type*} [Monoid G] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]

/-- **Irreducibility of the tensor product.** If two representations on spaces of dimension at
least two satisfy the tensor condition, the diagonal action on the tensor product of the two
spaces is irreducible. -/
theorem ClosureContainsSUTensor.isIrreducible_tprod {ρ₁ : Representation ℂ G V₁}
    {ρ₂ : Representation ℂ G V₂} (h : ClosureContainsSUTensor ρ₁ ρ₂)
    (h₁ : 2 ≤ Module.finrank ℂ V₁) (h₂ : 2 ≤ Module.finrank ℂ V₂) :
    (ρ₁.tprod ρ₂).IsIrreducible := by
  obtain ⟨m₁, m₂, b₁, b₂, -, -, hcl⟩ := (closureContainsSUTensor_iff_tprod ρ₁ ρ₂).1 h
  have hm₁ : 2 ≤ m₁ := by
    rw [Module.finrank_eq_card_basis b₁] at h₁
    simpa using h₁
  have hm₂ : 2 ≤ m₂ := by
    rw [Module.finrank_eq_card_basis b₂] at h₂
    simpa using h₂
  set b := b₁.tensorProduct b₂ with hb
  have key : ∀ W : Subrepresentation (ρ₁.tprod ρ₂), W = ⊥ ∨ W = ⊤ := by
    intro W
    set W' : Submodule ℂ (Fin m₁ × Fin m₂ → ℂ) := W.toSubmodule.map b.equivFun.toLinearMap
      with hW'
    have hstab : ∀ g, ∀ w ∈ W', LinearMap.toMatrix b b ((ρ₁.tprod ρ₂) g) *ᵥ w ∈ W' := by
      rintro g _ ⟨v, hv, rfl⟩
      refine ⟨(ρ₁.tprod ρ₂) g v, W.apply_mem_toSubmodule g hv, ?_⟩
      exact (LinearMap.toMatrix_mulVec_repr b b ((ρ₁.tprod ρ₂) g) v).symm
    have hclosed : IsClosed {A : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ |
        ∀ w ∈ W', A *ᵥ w ∈ W'} := by
      have : {A : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ | ∀ w ∈ W', A *ᵥ w ∈ W'} =
          ⋂ w ∈ W', (fun A : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℂ => A *ᵥ w) ⁻¹'
            (W' : Set (Fin m₁ × Fin m₂ → ℂ)) := by
        ext A; simp
      rw [this]
      refine isClosed_biInter fun w _ => IsClosed.preimage ?_
        (Submodule.closed_of_finiteDimensional W')
      fun_prop
    have hsu : ∀ u₁ ∈ specialUnitaryGroup (Fin m₁) ℂ, ∀ u₂ ∈ specialUnitaryGroup (Fin m₂) ℂ,
        ∀ w ∈ W', (u₁ ⊗ₖ u₂) *ᵥ w ∈ W' := fun u₁ hu₁ u₂ hu₂ =>
      (closure_minimal (by rintro _ ⟨g, rfl⟩; exact hstab g) hclosed) (hcl u₁ hu₁ u₂ hu₂)
    rcases eq_bot_or_eq_top_of_kronecker_specialUnitary_mulVec_mem (exists_ne_of_two_le hm₁)
      (exists_ne_of_two_le hm₂) W' hsu with h0 | h1
    · left
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.map_eq_bot_iff (e := b.equivFun)).1 h0
    · right
      apply Subrepresentation.toSubmodule_injective
      have : W.toSubmodule.map b.equivFun.toLinearMap =
          (⊤ : Submodule ℂ (TensorProduct ℂ V₁ V₂)).map b.equivFun.toLinearMap := by
        rw [← hW', h1, Submodule.map_top, LinearMap.range_eq_top.2 b.equivFun.surjective]
      exact Submodule.map_injective_of_injective b.equivFun.injective this
  have hfin : Module.finrank ℂ (TensorProduct ℂ V₁ V₂) = m₁ * m₂ := by
    simpa using Module.finrank_eq_card_basis b
  have hnt : Nontrivial (TensorProduct ℂ V₁ V₂) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hfin]; positivity)
  have hne : (⊥ : Subrepresentation (ρ₁.tprod ρ₂)) ≠ ⊤ := by
    intro e
    have : (⊥ : Submodule ℂ (TensorProduct ℂ V₁ V₂)) = ⊤ :=
      congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top this
  exact { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := key }

/-- **The tensor product is not dense.** If two representations on spaces of dimension at
least two are unitary in some bases, the closed image of the diagonal action on the tensor
product of the two spaces does not contain the special unitary group of the tensor product: the
matrices of the action are Kronecker products, which form a closed set, and a diagonal special
unitary matrix is not a Kronecker product. -/
theorem not_closureContainsSU_tprod_of_unitary (ρ₁ : Representation ℂ G V₁)
    (ρ₂ : Representation ℂ G V₂) {m₁ m₂ : ℕ} (b₁ : Module.Basis (Fin m₁) ℂ V₁)
    (b₂ : Module.Basis (Fin m₂) ℂ V₂)
    (hb₁ : ∀ g, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ unitaryGroup (Fin m₁) ℂ)
    (hb₂ : ∀ g, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ unitaryGroup (Fin m₂) ℂ) (hm₁ : 2 ≤ m₁)
    (hm₂ : 2 ≤ m₂) : ¬ ClosureContainsSU (ρ₁.tprod ρ₂) := by
  intro hSU
  let e : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
  let b : Module.Basis (Fin (m₁ * m₂)) ℂ (TensorProduct ℂ V₁ V₂) :=
    (b₁.tensorProduct b₂).reindex e
  have hmat : ∀ g, LinearMap.toMatrix b b ((ρ₁.tprod ρ₂) g) =
      ((LinearMap.toMatrix b₁ b₁ (ρ₁ g)) ⊗ₖ (LinearMap.toMatrix b₂ b₂ (ρ₂ g))).submatrix
        e.symm e.symm := by
    intro g
    have h0 : LinearMap.toMatrix b b ((ρ₁.tprod ρ₂) g) =
        (LinearMap.toMatrix (b₁.tensorProduct b₂) (b₁.tensorProduct b₂)
          ((ρ₁.tprod ρ₂) g)).submatrix e.symm e.symm := by
      ext i j
      simp [b, LinearMap.toMatrix_apply]
    rw [h0, toMatrix_tprod]
    rfl
  have hunit : ∀ g, LinearMap.toMatrix b b ((ρ₁.tprod ρ₂) g) ∈ unitaryGroup (Fin (m₁ * m₂)) ℂ :=
    fun g => by
      rw [hmat]
      exact submatrix_equiv_mem_unitaryGroup _ (kronecker_mem_unitaryGroup (hb₁ g) (hb₂ g))
  have H := (closureContainsSU_iff_of_unitary (ρ₁.tprod ρ₂) b hunit).1 hSU
  let i : Fin m₁ := ⟨0, by omega⟩
  let i' : Fin m₁ := ⟨1, by omega⟩
  let j : Fin m₂ := ⟨0, by omega⟩
  let j' : Fin m₂ := ⟨1, by omega⟩
  have hii : i ≠ i' := by simp [i, i', Fin.ext_iff]
  have hjj : j ≠ j' := by simp [j, j', Fin.ext_iff]
  have hS : IsClosed {M : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) ℂ |
      M (e (i, j)) (e (i, j)) * M (e (i', j')) (e (i', j')) =
        M (e (i, j')) (e (i, j')) * M (e (i', j)) (e (i', j))} :=
    isClosed_eq ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _))
      ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _))
  have hsub : (Set.range fun g => LinearMap.toMatrix b b ((ρ₁.tprod ρ₂) g)) ⊆
      {M : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) ℂ |
        M (e (i, j)) (e (i, j)) * M (e (i', j')) (e (i', j')) =
          M (e (i, j')) (e (i, j')) * M (e (i', j)) (e (i', j))} := by
    rintro _ ⟨g, rfl⟩
    simp only [Set.mem_ofPred_eq, hmat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply]
    ring
  have hI : star Complex.I * Complex.I = 1 := by simp
  have hne : ((i, j) : Fin m₁ × Fin m₂) ≠ (i, j') := fun h => hjj (Prod.ext_iff.1 h).2
  have hu : (suDiag ((i, j) : Fin m₁ × Fin m₂) (i, j') Complex.I).submatrix e.symm e.symm ∈
      specialUnitaryGroup (Fin (m₁ * m₂)) ℂ :=
    submatrix_equiv_mem_specialUnitaryGroup _ (suDiag_mem hne hI)
  have hmem := closure_minimal hsub hS (H _ hu)
  have h1 : ((i', j') : Fin m₁ × Fin m₂) ≠ (i, j) := fun h => hii (Prod.ext_iff.1 h).1.symm
  have h2 : ((i', j') : Fin m₁ × Fin m₂) ≠ (i, j') := fun h => hii (Prod.ext_iff.1 h).1.symm
  have h3 : ((i', j) : Fin m₁ × Fin m₂) ≠ (i, j) := fun h => hii (Prod.ext_iff.1 h).1.symm
  have h4 : ((i', j) : Fin m₁ × Fin m₂) ≠ (i, j') := fun h => hii (Prod.ext_iff.1 h).1.symm
  simp only [Set.mem_ofPred_eq, Matrix.submatrix_apply, Equiv.symm_apply_apply, suDiag,
    Matrix.diagonal_apply_eq, if_true, if_neg hne.symm, if_neg h1, if_neg h2, if_neg h3,
    if_neg h4, mul_one] at hmem
  have := congrArg Complex.im hmem
  simp at this
  norm_num at this

/-- If two representations on spaces of dimension at least two satisfy the tensor condition,
the closed image of the diagonal action on the tensor product does not contain the special
unitary group of the tensor product. -/
theorem ClosureContainsSUTensor.not_closureContainsSU_tprod {ρ₁ : Representation ℂ G V₁}
    {ρ₂ : Representation ℂ G V₂} (h : ClosureContainsSUTensor ρ₁ ρ₂)
    (h₁ : 2 ≤ Module.finrank ℂ V₁) (h₂ : 2 ≤ Module.finrank ℂ V₂) :
    ¬ ClosureContainsSU (ρ₁.tprod ρ₂) := by
  obtain ⟨m₁, m₂, b₁, b₂, hb₁, hb₂, -⟩ := h
  have hm₁ : 2 ≤ m₁ := by
    rw [Module.finrank_eq_card_basis b₁] at h₁
    simpa using h₁
  have hm₂ : 2 ≤ m₂ := by
    rw [Module.finrank_eq_card_basis b₂] at h₂
    simpa using h₂
  exact not_closureContainsSU_tprod_of_unitary ρ₁ ρ₂ b₁ b₂ hb₁ hb₂ hm₁ hm₂

end Tprod

end JonesRep
