import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Lemmas.Subfactor.SubfactorFactor
import Canon.Lemmas.Subfactor.TraceBasic

/-!
# The index of the subfactor of two involutions

An involution that changes the sign of an invertible element makes the algebra free of rank two over
its fixed algebra. So the crossed product by an involution `τ` is free of rank four over the fixed
algebra of such an involution `σ`. If `τ` is outer, the crossed product has trivial centre.

## Main results

* `FurtherTheorems.IndexFour.jonesIndex_eq_card`: the index of an inclusion with a basis.
* `FurtherTheorems.IndexFour.jonesIndex_eq_two`: the index of the fixed algebra of an involution.
* `FurtherTheorems.IndexFour.IsDihedralPair.isFactorB_left`,
  `FurtherTheorems.IndexFour.IsDihedralPair.isFactorB_right`,
  `FurtherTheorems.IndexFour.IsDihedralPair.jonesIndex_eq_four`: the subfactor of two involutions.
-/

namespace FurtherTheorems.IndexFour

/-- The coordinates of an element with respect to the fixed algebra of an involution. -/
theorem exists_coordinates {A : Type*} [Ring A] [Algebra ℂ A] {σ : A →ₐ[ℂ] A}
    (hσ : ∀ x, σ (σ x) = x) {w w' : A} (h : w * w' = 1) (h' : w' * w = 1) (hw : σ w = -w) :
    ∃ f : Fin 2 → A → A, (∀ i x, σ (f i x) = f i x) ∧ (∀ i x y, f i (x + y) = f i x + f i y) ∧
      (∀ i a x, σ a = a → f i (a * x) = a * f i x) ∧ (∀ x, ∑ i, f i x * ![1, w] i = x) ∧
      ∀ i, f i (![1, w] i) = 1 := by
  have hw' : σ w' = -w' := by
    have e : σ w' * σ w = 1 := by rw [← map_mul, h', map_one]
    rw [← mul_one (σ w'), ← h, ← mul_assoc, ← neg_neg w, ← hw, mul_neg, e, neg_one_mul]
  refine ⟨![fun x => (2⁻¹ : ℂ) • (x + σ x), fun x => (2⁻¹ : ℂ) • (x - σ x) * w'], ?_, ?_, ?_, ?_,
    ?_⟩
  · intro i x
    fin_cases i
    · change σ ((2⁻¹ : ℂ) • (x + σ x)) = (2⁻¹ : ℂ) • (x + σ x)
      rw [map_smul, map_add, hσ, add_comm]
    · change σ ((2⁻¹ : ℂ) • (x - σ x) * w') = (2⁻¹ : ℂ) • (x - σ x) * w'
      rw [map_mul, map_smul, map_sub, hσ, hw', mul_neg, ← neg_mul, ← smul_neg, neg_sub]
  · intro i x y
    fin_cases i
    · change (2⁻¹ : ℂ) • (x + y + σ (x + y)) = (2⁻¹ : ℂ) • (x + σ x) + (2⁻¹ : ℂ) • (y + σ y)
      rw [map_add, ← smul_add, add_add_add_comm]
    · change (2⁻¹ : ℂ) • (x + y - σ (x + y)) * w' =
        (2⁻¹ : ℂ) • (x - σ x) * w' + (2⁻¹ : ℂ) • (y - σ y) * w'
      rw [map_add, ← add_mul, ← smul_add, add_sub_add_comm]
  · intro i a x ha
    fin_cases i
    · change (2⁻¹ : ℂ) • (a * x + σ (a * x)) = a * (2⁻¹ : ℂ) • (x + σ x)
      rw [map_mul, ha, ← mul_add, mul_smul_comm]
    · change (2⁻¹ : ℂ) • (a * x - σ (a * x)) * w' = a * ((2⁻¹ : ℂ) • (x - σ x) * w')
      rw [map_mul, ha, ← mul_sub, ← mul_smul_comm, mul_assoc]
  · intro x
    rw [Fin.sum_univ_two]
    change (2⁻¹ : ℂ) • (x + σ x) * 1 + (2⁻¹ : ℂ) • (x - σ x) * w' * w = x
    rw [mul_assoc, h', ← add_mul, ← smul_add, add_add_sub_cancel, mul_one, ← two_smul ℂ x,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · intro i
    fin_cases i
    · change (2⁻¹ : ℂ) • (1 + σ 1) = 1
      rw [map_one, ← two_smul ℂ (1 : A), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · change (2⁻¹ : ℂ) • (w - σ w) * w' = 1
      rw [hw, sub_neg_eq_add, ← two_smul ℂ w, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, h]

section Index

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- If the larger algebra is free over the smaller one, the index is the number of elements of a
basis. -/
theorem jonesIndex_eq_card (hNM : N ≤ M) (hN : ∃ τ, N.IsTrace τ) {κ : Type*} [Fintype κ]
    (b : κ → M.toStarSubalgebra) (f : κ → M.toStarSubalgebra → M.toStarSubalgebra)
    (hf : ∀ i x, (f i x : H →L[ℂ] H) ∈ N) (hadd : ∀ i x y, f i (x + y) = f i x + f i y)
    (hmul : ∀ i (a x : M.toStarSubalgebra), (a : H →L[ℂ] H) ∈ N → f i (a * x) = a * f i x)
    (hsum : ∀ x, ∑ i, f i x * b i = x) (h1 : ∀ i, f i (b i) = 1) :
    VonNeumannAlgebra.jonesIndex N M = Fintype.card κ := by
  classical
  let e := (Fintype.equivFin κ).symm
  let g (i : Fin (Fintype.card κ)) (x : H →L[ℂ] H) : H →L[ℂ] H :=
    if h : x ∈ M then f (e i) ⟨x, h⟩ else 0
  have hg : ∀ i x (hx : x ∈ M), g i x = f (e i) ⟨x, hx⟩ := fun i x hx => dif_pos hx
  have hb : VonNeumannAlgebra.IsDualBasis N M (fun i => (b (e i) : H →L[ℂ] H)) g := by
    refine ⟨fun i => (b (e i)).2, fun i x hx => hg i x hx ▸ hf _ _, fun i x hx y hy => ?_,
      fun i a ha x hx => ?_, fun x hx => ?_⟩
    · rw [hg _ _ (add_mem hx hy), hg _ _ hx, hg _ _ hy]
      exact congrArg Subtype.val (hadd (e i) ⟨x, hx⟩ ⟨y, hy⟩)
    · rw [hg _ _ (mul_mem (hNM ha) hx), hg _ _ hx]
      exact congrArg Subtype.val (hmul (e i) ⟨a, hNM ha⟩ ⟨x, hx⟩ ha)
    · simp_rw [hg _ _ hx]
      rw [e.sum_comp fun i => (f i ⟨x, hx⟩ : H →L[ℂ] H) * b i]
      have h := congrArg Subtype.val (hsum ⟨x, hx⟩)
      simpa using h
  rw [VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis hNM hN hb (Fintype.card κ) fun τ hτ => ?_,
    ENNReal.ofReal_natCast]
  have h : ∀ i, g i (b (e i)) = 1 := fun i => by
    rw [hg _ _ (b (e i)).2]
    exact congrArg Subtype.val (h1 (e i))
  simp [h, hτ.map_one]

/-- The fixed algebra of an involution that changes the sign of an involution has index two. -/
theorem jonesIndex_eq_two (hNM : N ≤ M) (hN : ∃ τ, N.IsTrace τ)
    {α : M.toStarSubalgebra →ₐ[ℂ] M.toStarSubalgebra} (hα : ∀ x, α (α x) = x)
    (hαN : ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N ↔ α x = x) {z : M.toStarSubalgebra}
    (hz : z * z = 1) (hαz : α z = -z) : VonNeumannAlgebra.jonesIndex N M = 2 := by
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅⟩ := exists_coordinates hα hz hz hαz
  have h := jonesIndex_eq_card hNM hN ![1, z] f (fun i x => (hαN _).2 (h₁ i x)) h₂
    (fun i a x ha => h₃ i a x ((hαN a).1 ha)) h₄ h₅
  rwa [Fintype.card_fin] at h

end Index

section Pair

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {σ τ : A ≃⋆ₐ[ℂ] A} {m : ℕ} {u w : A} {γ : ℂ}
  {N M : VonNeumannAlgebra H}

/-- The crossed product of an algebra with trivial centre by an outer involution has trivial
centre. -/
theorem IsInvolutionProduct.hasTrivialCentre {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {ι : A →⋆ₐ[ℂ] B} {s : B} (h : IsInvolutionProduct ι τ s) (hA : HasTrivialCentre A)
    (hτ : IsFree τ) : HasTrivialCentre B := fun z hz => by
  obtain ⟨a, b, rfl⟩ := h.exists_add z
  have e : ∀ x, a * x = x * a ∧ b * τ x = x * b := fun x => h.ext (by
    have := hz (ι x)
    rwa [mul_add, add_mul, mul_assoc, h.mul_apply, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul] at this)
  obtain rfl : b = 0 := hτ b fun x => (e x).2.symm
  obtain ⟨c, rfl⟩ := hA a fun x => (e x).1
  exact ⟨c, by rw [map_smul, map_one, map_zero, zero_mul, add_zero]⟩

namespace IsDihedralPair

variable (h : IsDihedralPair σ τ N M)
include h

/-- The larger algebra is a factor. -/
theorem isFactorB_right (hA : HasTrivialCentre A) (hτ : IsFree τ) : M.IsFactorB := by
  intro z hz hz'
  obtain ⟨ι, s, hs, -⟩ := h
  obtain ⟨c, hc⟩ := hs.hasTrivialCentre hA hτ ⟨z, hz⟩ fun x =>
    Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hz' x x.2).symm
  exact ⟨c, congrArg Subtype.val hc⟩

/-- The smaller algebra is a factor. -/
theorem isFactorB_left (hA : HasTrivialCentre A) (ht : IsDihedralTwist σ τ m u w γ) (hNM : N ≤ M) :
    N.IsFactorB := fun z hz hz' => by
  obtain ⟨ι, s, hs, -, hN⟩ := h
  obtain ⟨a, ha, haz⟩ := (hN ⟨z, hNM hz⟩).1 hz
  obtain ⟨c, rfl⟩ := ht.eq_smul_one hA (a := a) fun x hx => hs.injective <| by
    rw [map_mul, map_mul, haz]
    exact Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hz' _ ((hN _).2 ⟨x, hx, rfl⟩)).symm
  rw [map_smul, map_one] at haz
  exact ⟨c, (congrArg Subtype.val haz).symm⟩

/-- The index is four. -/
theorem jonesIndex_eq_four (ht : IsDihedralTwist σ τ m u w γ) (hNM : N ≤ M)
    (hN : ∃ φ, N.IsTrace φ) : VonNeumannAlgebra.jonesIndex N M = 4 := by
  obtain ⟨ι, s, hs, -, hι⟩ := h
  choose a b hab using hs.exists_add
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅⟩ := exists_coordinates (σ := (σ.toAlgEquiv : A →ₐ[ℂ] A))
    ht.sigma_sigma ht.mul_star_self ht.star_mul_self ht.sigma_apply
  have key := jonesIndex_eq_card hNM hN (κ := Fin 2 × Fin 2)
    (fun p => ι (![1, w] p.1) * ![1, s] p.2) (fun p z => ι (f p.1 (![a z, b z] p.2)))
    (fun p z => (hι _).2 ⟨_, h₁ _ _, rfl⟩) (fun p x y => ?_) (fun p x y hx => ?_) (fun z => ?_)
    fun p => ?_
  · rw [key]
    simp
  · have e : a (x + y) = a x + a y ∧ b (x + y) = b x + b y := hs.ext (by
      rw [← hab, map_add, map_add, add_mul, add_add_add_comm, ← hab, ← hab])
    rw [← map_add, ← h₂, e.1, e.2]
    congr 2
    obtain ⟨i, j⟩ := p
    fin_cases j <;> rfl
  · obtain ⟨c, hc, rfl⟩ := (hι x).1 hx
    have e : a (ι c * y) = c * a y ∧ b (ι c * y) = c * b y := hs.ext (by
      rw [← hab, map_mul, map_mul, mul_assoc, ← mul_add, ← hab])
    rw [← map_mul, ← h₃ _ _ _ hc, e.1, e.2]
    congr 2
    obtain ⟨i, j⟩ := p
    fin_cases j <;> rfl
  · rw [Fintype.sum_prod_type_right]
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h₄]
    rw [Fin.sum_univ_two]
    change ι (a z) * 1 + ι (b z) * s = z
    rw [mul_one, ← hab]
  · obtain ⟨i, j⟩ := p
    have e : ![a (ι (![1, w] i) * ![1, s] j), b (ι (![1, w] i) * ![1, s] j)] j = ![1, w] i := by
      fin_cases j
      · exact (hs.ext ((hab (ι (![1, w] i) * 1)).symm.trans
          (by rw [map_zero, zero_mul, add_zero, mul_one] :
            _ = ι (![1, w] i) + ι 0 * s))).1
      · exact (hs.ext ((hab (ι (![1, w] i) * s)).symm.trans
          (by rw [map_zero, zero_add] : _ = ι 0 + ι (![1, w] i) * s))).2
    change ι (f i _) = 1
    rw [e, h₅, map_one]

end IsDihedralPair

end Pair

end FurtherTheorems.IndexFour
