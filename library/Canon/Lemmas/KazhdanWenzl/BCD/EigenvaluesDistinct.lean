import Canon.Lemmas.KazhdanWenzl.BCD.TensorSquare

/-!
# The first two eigenvalues of the braiding are different

Let `X ⊗ X` be the sum of the unit object and two simple objects `A`, `B` on which the braiding
acts by `a`, `b` (Tuba and Wenzl, Lemma 6.1). If `a = b`, the braiding of `X ⊗ X` with itself
acts by a scalar on every morphism into `A ⊗ B` that is killed by the middle cap, so the
multiplicity of each object in `A ⊗ B` is at most that in `X ⊗ X`
(`TubaWenzl.HasThreeSummandSquare.finrank_hom_tensor_le`). This contradicts the multiplicities of
the products by `X` in the categories of orthogonal and symplectic type:

* `TubaWenzl.HasThreeSummandSquare.eigenvalue_ne_of_outside`: when a simple object outside
  `X ⊗ X` occurs twice in `(A ⊗ X) ⊗ X` and also in `(B ⊗ X) ⊗ X`, and `A` three times in
  `(A ⊗ X) ⊗ X`, as the diagram `[3, 1]` does for `A` labelled `[2]`, `B` labelled `[1, 1]`;
* `TubaWenzl.HasThreeSummandSquare.eigenvalue_ne_of_selfDual`: when `A` is dual to itself and
  each of `A`, `B` occurs three times in its own product with two copies of `X` and twice in that
  of the other.
-/

namespace TubaWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u

namespace HasThreeSummandSquare

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] [BraidedCategory C]
  {X A B : C}

/-- The hypothesis of equal eigenvalues bounds the multiplicities in `A ⊗ B` by those in
`X ⊗ X`. -/
theorem finrank_hom_tensor_le (h : HasThreeSummandSquare X A B) {a l : k}
    (ha : rSymbol k X X A = a • LinearMap.id) (hb : rSymbol k X X B = a • LinearMap.id)
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id) (S : C) :
    finrank k (S ⟶ A ⊗ B) ≤ finrank k (S ⟶ X ⊗ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.finite_hom (k := k) S (X ⊗ X)
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  obtain ⟨sA, rA, sB, rB, -, -, hA, hB, -, hAB, -, -, -, -, -, -⟩ := h.exists_retracts k
  obtain ⟨d, P, Q, hE, -⟩ := h.exists_eigenDecomposition k ha hb hl
  have := h.simple_left
  have hane : a ≠ 0 := hE.left_ne_zero
  have hc : (β_ X X).hom = a • 𝟙 (X ⊗ X) + ((l - a) * d⁻¹) • cupcap X := by
    rw [hE.braiding, ← hE.sum]
    module
  have hcA : sA ≫ (β_ X X).hom = a • sA := by simpa [rSymbol] using LinearMap.congr_fun ha sA
  have hcB : sB ≫ (β_ X X).hom = a • sB := by simpa [rSymbol] using LinearMap.congr_fun hb sB
  let m : (X ⊗ X) ⊗ (X ⊗ X) ⟶ X ⊗ X :=
    (α_ X X (X ⊗ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom)
  let M : (X ⊗ X ⟶ X ⊗ X) → ((X ⊗ X) ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ (X ⊗ X)) := fun f =>
    (α_ X X (X ⊗ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ f ▷ X ≫ (α_ X X X).hom) ≫
      (α_ X X (X ⊗ X)).inv
  have hMe : M (cupcap X) =
      m ≫ X ◁ ((λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv := by
    simp only [M, m, cupcap]
    monoidal
  have hMc : M (β_ X X).hom = a • 𝟙 _ + ((l - a) * d⁻¹) • M (cupcap X) := by
    rw [hc]
    simp [M, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
  have hC : (β_ (X ⊗ X) (X ⊗ X)).hom = M (β_ X X).hom ≫ (β_ X X).hom ▷ (X ⊗ X) ≫
      (X ⊗ X) ◁ (β_ X X).hom ≫ M (β_ X X).hom := by
    simp only [M, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  have hinj : Function.Injective (Linear.rightComp k S ((sA ⊗ₘ sB) ≫ m)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    change s ≫ (sA ⊗ₘ sB) ≫ m = 0 at hs
    have h1 : s ≫ (sA ⊗ₘ sB) ≫ M (β_ X X).hom = a • (s ≫ (sA ⊗ₘ sB)) := by
      simp only [hMc, hMe, Preadditive.comp_add, Linear.comp_smul, Category.comp_id,
        reassoc_of% hs, zero_comp, smul_zero, add_zero]
    have h2 : (sA ⊗ₘ sB) ≫ (X ⊗ X) ◁ (β_ X X).hom = a • (sA ⊗ₘ sB) := by
      rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp, hcB,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    have h3 : (sA ⊗ₘ sB) ≫ (β_ X X).hom ▷ (X ⊗ X) = a • (sA ⊗ₘ sB) := by
      rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, hcA,
        MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    have h4 : (s ≫ (sA ⊗ₘ sB)) ≫ (β_ (X ⊗ X) (X ⊗ X)).hom =
        (a * (a * (a * a))) • (s ≫ (sA ⊗ₘ sB)) := by
      simp only [hC, Category.assoc, reassoc_of% h1, Linear.smul_comp, reassoc_of% h2,
        reassoc_of% h3, h1, Linear.comp_smul, smul_smul, mul_assoc]
    rw [Category.assoc, BraidedCategory.braiding_naturality] at h4
    have h5 := congrArg (· ≫ (rA ⊗ₘ rB)) h4
    simp only [Category.assoc, Linear.smul_comp, tensorHom_comp_tensorHom, hA, hB,
      id_tensorHom_id, Category.comp_id] at h5
    have h6 : (sB ≫ rA) ⊗ₘ (sA ≫ rB) = (0 : B ⊗ A ⟶ A ⊗ B) := by
      rw [hAB, tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    rw [h6, comp_zero, comp_zero, eq_comm, smul_eq_zero_iff_right] at h5
    · exact h5
    · exact mul_ne_zero hane (mul_ne_zero hane (mul_ne_zero hane hane))
  exact LinearMap.finrank_le_finrank_of_injective hinj

omit [IsAlgClosed k] [BraidedCategory C] in
/-- The multiplicity of an object in `(A ⊗ X) ⊗ X`. -/
theorem finrank_hom_leftTensor (h : HasThreeSummandSquare X A B) (T : C) :
    finrank k (T ⟶ (A ⊗ X) ⊗ X) =
      finrank k (T ⟶ A) + finrank k (T ⟶ A ⊗ A) + finrank k (T ⟶ A ⊗ B) := by
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k T
  have h1 : (GrothendieckRing.mk ((A ⊗ X) ⊗ X) : GrothendieckRing C) =
      GrothendieckRing.mk A + GrothendieckRing.mk (A ⊗ A) + GrothendieckRing.mk (A ⊗ B) := by
    simp only [GrothendieckRing.mk_tensor, mul_assoc]
    rw [← GrothendieckRing.mk_tensor X X, h.mk_sq, mul_add, mul_add, mul_one]
  have h2 := congrArg m h1
  rw [map_add, map_add, hm, hm, hm, hm] at h2
  exact_mod_cast h2

omit [BraidedCategory C] in
include k in
/-- The multiplicity of a summand in `X ⊗ X` is one. -/
theorem finrank_hom_summands (h : HasThreeSummandSquare X A B) :
    finrank k (𝟙_ C ⟶ X ⊗ X) = 1 ∧ finrank k (A ⟶ X ⊗ X) = 1 ∧
      finrank k (B ⟶ X ⊗ X) = 1 := by
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have z' : ∀ {S T : C}, IsEmpty (S ≅ T) → IsEmpty (T ≅ S) := fun he => ⟨fun e => he.false e.symm⟩
  simp only [h.finrank_hom k, finrank_end_simple, finrank_hom_simple_eq_zero k h.unit_left,
    finrank_hom_simple_eq_zero k h.unit_right, finrank_hom_simple_eq_zero k h.left_right,
    finrank_hom_simple_eq_zero k (z' h.unit_left), finrank_hom_simple_eq_zero k (z' h.unit_right),
    finrank_hom_simple_eq_zero k (z' h.left_right), and_self]

omit [BraidedCategory C] in
/-- The unit object occurs exactly once in `A ⊗ A` and `A ⊗ B` together. -/
theorem finrank_unit_left (h : HasThreeSummandSquare X A B) :
    finrank k (𝟙_ C ⟶ A ⊗ A) + finrank k (𝟙_ C ⟶ A ⊗ B) = 1 := by
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  have := h.simple_left
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have h1 := h.finrank_hom_leftTensor k (𝟙_ C)
  rw [finrank_hom_simple_eq_zero k h.unit_left, ← finrank_hom_tensor_right k (𝟙_ C) X X,
    (Linear.homCongr k (λ_ X) (Iso.refl (A ⊗ X))).finrank_eq, finrank_hom_symm,
    finrank_hom_tensor_right k A X X, (h.finrank_hom_summands k).2.1] at h1
  omega

omit [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] in
/-- The class of a product does not depend on the order of the factors. -/
theorem mk_tensor_comm (Y Z : C) :
    (GrothendieckRing.mk Y : GrothendieckRing C) * GrothendieckRing.mk Z =
      GrothendieckRing.mk Z * GrothendieckRing.mk Y := by
  rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor]
  exact GrothendieckRing.mk_eq_of_iso (β_ Y Z)

/-- The two alternatives for the duals of `A` and `B`, with the resulting identities between
dimensions of morphism spaces. -/
theorem selfDual_or_dual (h : HasThreeSummandSquare X A B) :
    (finrank k (𝟙_ C ⟶ A ⊗ A) = 1 ∧ finrank k (𝟙_ C ⟶ B ⊗ B) = 1 ∧
      finrank k (𝟙_ C ⟶ A ⊗ B) = 0 ∧ finrank k (A ⟶ B ⊗ B) = finrank k (B ⟶ A ⊗ B) ∧
      finrank k (A ⊗ A ⟶ B ⊗ B) = finrank k (A ⊗ B ⟶ A ⊗ B)) ∨
    (finrank k (𝟙_ C ⟶ A ⊗ A) = 0 ∧ finrank k (𝟙_ C ⟶ A ⊗ B) = 1 ∧
      finrank k (A ⊗ A ⟶ A ⊗ A) = finrank k (A ⊗ B ⟶ A ⊗ B)) := by
  have := h.simple_left
  have := h.simple_right
  have hA := h.finrank_unit_left k
  have hB := h.swap.finrank_unit_left k
  have hcomm : finrank k (𝟙_ C ⟶ B ⊗ A) = finrank k (𝟙_ C ⟶ A ⊗ B) :=
    (Linear.homCongr k (Iso.refl _) (β_ B A)).finrank_eq
  have pair : ∀ {S T : C} [Simple S] [Simple T], finrank k (𝟙_ C ⟶ S ⊗ T) = 1 →
      Nonempty (ExactPairing S T) := fun {S T} _ _ h1 => by
    refine nonempty_exactPairing_of_hom k ?_
    by_contra h0
    have : Subsingleton (𝟙_ C ⟶ S ⊗ T) :=
      ⟨fun f g => by rw [not_exists_not.mp h0 f, not_exists_not.mp h0 g]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  rcases Nat.eq_zero_or_pos (finrank k (𝟙_ C ⟶ A ⊗ B)) with h0 | h0
  · obtain ⟨pA⟩ := pair (S := A) (T := A) (by omega)
    obtain ⟨pB⟩ := pair (S := B) (T := B) (by omega)
    refine Or.inl ⟨by omega, by omega, h0, ?_, ?_⟩
    · rw [← finrank_hom_tensor_right k A B B B]
      exact finrank_hom_symm k _ _
    · rw [finrank_hom_tensor_right k A A A, finrank_hom_tensor_right k A B B]
      refine finrank_hom_eq_of_mk_eq k A ?_
      simp only [GrothendieckRing.mk_tensor]
      rw [mk_tensor_comm A B, mul_assoc, mul_assoc, mk_tensor_comm B A]
  · obtain ⟨pAB⟩ := pair (S := A) (T := B) (by omega)
    obtain ⟨pBA⟩ := pair (S := B) (T := A) (by omega)
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [finrank_hom_tensor_right k A A B, finrank_hom_tensor_right k A B A]
    refine finrank_hom_eq_of_mk_eq k A ?_
    simp only [GrothendieckRing.mk_tensor]
    rw [mul_assoc, mul_assoc, mk_tensor_comm A B]

/-- With equal eigenvalues the endomorphisms of `A ⊗ B` are counted by its multiplicities at
the three summands of `X ⊗ X`. -/
theorem finrank_end_tensor (h : HasThreeSummandSquare X A B) {a l : k}
    (ha : rSymbol k X X A = a • LinearMap.id) (hb : rSymbol k X X B = a • LinearMap.id)
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id) :
    finrank k (A ⊗ B ⟶ A ⊗ B) = finrank k (𝟙_ C ⟶ A ⊗ B) ^ 2 +
        finrank k (A ⟶ A ⊗ B) ^ 2 + finrank k (B ⟶ A ⊗ B) ^ 2 ∧
      finrank k (A ⟶ A ⊗ B) ≤ 1 ∧ finrank k (B ⟶ A ⊗ B) ≤ 1 := by
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨-, hA, hB⟩ := h.finrank_hom_summands k
  have hle := h.finrank_hom_tensor_le k ha hb hl
  refine ⟨?_, hA ▸ hle A, hB ▸ hle B⟩
  have : ∀ i, Simple (![𝟙_ C, A, B] i) := fun i => by fin_cases i <;> assumption
  have hS : ∀ i j, Nonempty (![𝟙_ C, A, B] i ≅ ![𝟙_ C, A, B] j) → i = j := by
    intro i j ⟨e⟩
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h.unit_left.false e).elim
      | exact (h.unit_left.false e.symm).elim
      | exact (h.unit_right.false e).elim
      | exact (h.unit_right.false e.symm).elim
      | exact (h.left_right.false e).elim
      | exact (h.left_right.false e.symm).elim
  rw [finrank_hom_eq_sum_mul k hS, Fin.sum_univ_three]
  · simp only [sq]
    rfl
  · intro T _ hT
    left
    have h0 := hle T
    rw [h.finrank_hom k, finrank_hom_simple_eq_zero k (show IsEmpty (T ≅ 𝟙_ C) from hT 0),
      finrank_hom_simple_eq_zero k (show IsEmpty (T ≅ A) from hT 1),
      finrank_hom_simple_eq_zero k (show IsEmpty (T ≅ B) from hT 2)] at h0
    omega

/-- **The first two eigenvalues differ**: a simple object outside `X ⊗ X` occurs twice in
`(A ⊗ X) ⊗ X` and also in `(B ⊗ X) ⊗ X`, and `A` occurs at least three times in `(A ⊗ X) ⊗ X`. -/
theorem eigenvalue_ne_of_outside (h : HasThreeSummandSquare X A B) {a b l : k}
    (ha : rSymbol k X X A = a • LinearMap.id) (hb : rSymbol k X X B = b • LinearMap.id)
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id) {μ : C} [Simple μ]
    (hμ : finrank k (μ ⟶ X ⊗ X) = 0) (hμA : 2 ≤ finrank k (μ ⟶ (A ⊗ X) ⊗ X))
    (hμB : finrank k (μ ⟶ (B ⊗ X) ⊗ X) ≠ 0) (hAA : 3 ≤ finrank k (A ⟶ (A ⊗ X) ⊗ X)) :
    a ≠ b := by
  rintro rfl
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨hend, hm, hn⟩ := h.finrank_end_tensor k ha hb hl
  have hμ' := h.finrank_hom k μ
  have hμAB := h.finrank_hom_tensor_le k ha hb hl μ
  have hμBA : finrank k (μ ⟶ B ⊗ A) = finrank k (μ ⟶ A ⊗ B) :=
    (Linear.homCongr k (Iso.refl _) (β_ B A)).finrank_eq
  have h1 := h.finrank_hom_leftTensor k μ
  have h2 := h.swap.finrank_hom_leftTensor k μ
  have h3 := h.finrank_hom_leftTensor k A
  rw [finrank_end_simple] at h3
  have iso : ∀ {S T : C} [Simple S] [Simple T], Nonempty (S ≅ T) → finrank k (S ⟶ T) = 1 :=
    fun {S T} _ _ ⟨e⟩ => by
      rw [(Linear.homCongr k e (Iso.refl T)).finrank_eq, finrank_end_simple]
  have hμ1 : IsEmpty (μ ≅ 𝟙_ C) := ⟨fun e => by have := iso ⟨e⟩; omega⟩
  have hμ2 : IsEmpty (μ ≅ A) := ⟨fun e => by have := iso ⟨e⟩; omega⟩
  rcases h.selfDual_or_dual k with ⟨hAA1, hBB1, hAB0, hABB, hid⟩ | ⟨-, hAB1, hid⟩
  · have : ∀ i, Simple (![𝟙_ C, A, μ] i) := fun i => by fin_cases i <;> assumption
    have hS : ∀ i j, Nonempty (![𝟙_ C, A, μ] i ≅ ![𝟙_ C, A, μ] j) → i = j := by
      intro i j ⟨e⟩
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (h.unit_left.false e).elim
        | exact (h.unit_left.false e.symm).elim
        | exact (hμ1.false e).elim
        | exact (hμ1.false e.symm).elim
        | exact (hμ2.false e).elim
        | exact (hμ2.false e.symm).elim
    have hge := sum_mul_le_finrank_hom k hS (A ⊗ A) (B ⊗ B)
    rw [Fin.sum_univ_three] at hge
    replace hge : finrank k (𝟙_ C ⟶ A ⊗ A) * finrank k (𝟙_ C ⟶ B ⊗ B) +
        finrank k (A ⟶ A ⊗ A) * finrank k (A ⟶ B ⊗ B) +
        finrank k (μ ⟶ A ⊗ A) * finrank k (μ ⟶ B ⊗ B) ≤ finrank k (A ⊗ A ⟶ B ⊗ B) := hge
    simp only [hAA1, hBB1, hABB, hid, hend, hAB0] at hge
    have hA2 : 1 * 1 ≤ finrank k (μ ⟶ A ⊗ A) * finrank k (μ ⟶ B ⊗ B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hA3 : (2 - finrank k (A ⟶ A ⊗ B)) * finrank k (B ⟶ A ⊗ B) ≤
        finrank k (A ⟶ A ⊗ A) * finrank k (B ⟶ A ⊗ B) := Nat.mul_le_mul_right _ (by omega)
    generalize finrank k (A ⟶ A ⊗ B) = m at hm hge hA3
    generalize finrank k (B ⟶ A ⊗ B) = n at hn hge hA3
    interval_cases m <;> interval_cases n <;> omega
  · have : ∀ i : Fin 1, Simple ((fun _ : Fin 1 => μ) i) := fun _ => ‹Simple μ›
    have hge := sum_mul_le_finrank_hom k (S := fun _ : Fin 1 => μ)
      (fun i j _ => Subsingleton.elim i j) (A ⊗ A) (A ⊗ A)
    simp only [Fin.sum_univ_one, hid, hend, hAB1] at hge
    have hA2 : 2 * 2 ≤ finrank k (μ ⟶ A ⊗ A) * finrank k (μ ⟶ A ⊗ A) :=
      Nat.mul_le_mul (by omega) (by omega)
    generalize finrank k (A ⟶ A ⊗ B) = m at hm hge
    generalize finrank k (B ⟶ A ⊗ B) = n at hn hge
    interval_cases m <;> interval_cases n <;> omega

/-- **The first two eigenvalues differ**: `A` is dual to itself, and each of `A`, `B` occurs three
times in its own product with two copies of `X` and twice in that of the other. -/
theorem eigenvalue_ne_of_selfDual (h : HasThreeSummandSquare X A B) {a b l : k}
    (ha : rSymbol k X X A = a • LinearMap.id) (hb : rSymbol k X X B = b • LinearMap.id)
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id)
    (hAA : finrank k (A ⟶ (A ⊗ X) ⊗ X) = 3) (hBA : finrank k (B ⟶ (A ⊗ X) ⊗ X) = 2)
    (hAB : finrank k (A ⟶ (B ⊗ X) ⊗ X) = 2) (hBB : finrank k (B ⟶ (B ⊗ X) ⊗ X) = 3)
    (hself : finrank k (𝟙_ C ⟶ A ⊗ A) = 1) : a ≠ b := by
  rintro rfl
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨hend, hm, hn⟩ := h.finrank_end_tensor k ha hb hl
  have hc : ∀ T : C, finrank k (T ⟶ B ⊗ A) = finrank k (T ⟶ A ⊗ B) := fun T =>
    (Linear.homCongr k (Iso.refl _) (β_ B A)).finrank_eq
  have z' : ∀ {S T : C}, IsEmpty (S ≅ T) → IsEmpty (T ≅ S) := fun he => ⟨fun e => he.false e.symm⟩
  have z1 := finrank_hom_simple_eq_zero k h.left_right
  have z2 := finrank_hom_simple_eq_zero k (z' h.left_right)
  have h1 := h.finrank_hom_leftTensor k A
  have h2 := h.finrank_hom_leftTensor k B
  have h3 := h.swap.finrank_hom_leftTensor k A
  have h4 := h.swap.finrank_hom_leftTensor k B
  rw [finrank_end_simple] at h1 h4
  rw [z1, hc] at h3
  rw [z2] at h2
  rw [hc] at h4
  have : ∀ i, Simple (![𝟙_ C, A, B] i) := fun i => by fin_cases i <;> assumption
  have hS : ∀ i j, Nonempty (![𝟙_ C, A, B] i ≅ ![𝟙_ C, A, B] j) → i = j := by
    intro i j ⟨e⟩
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h.unit_left.false e).elim
      | exact (h.unit_left.false e.symm).elim
      | exact (h.unit_right.false e).elim
      | exact (h.unit_right.false e.symm).elim
      | exact (h.left_right.false e).elim
      | exact (h.left_right.false e.symm).elim
  rcases h.selfDual_or_dual k with ⟨hAA1, hBB1, hAB0, -, hid⟩ | ⟨hAA0, -, -⟩
  swap
  · omega
  have hge := sum_mul_le_finrank_hom k hS (A ⊗ A) (B ⊗ B)
  rw [Fin.sum_univ_three] at hge
  replace hge : finrank k (𝟙_ C ⟶ A ⊗ A) * finrank k (𝟙_ C ⟶ B ⊗ B) +
      finrank k (A ⟶ A ⊗ A) * finrank k (A ⟶ B ⊗ B) +
      finrank k (B ⟶ A ⊗ A) * finrank k (B ⟶ B ⊗ B) ≤ finrank k (A ⊗ A ⟶ B ⊗ B) := hge
  simp only [hid, hAA1, hBB1, hend, hAB0] at hge
  rw [show finrank k (A ⟶ A ⊗ A) = 2 - finrank k (A ⟶ A ⊗ B) by omega,
    show finrank k (A ⟶ B ⊗ B) = 2 - finrank k (A ⟶ A ⊗ B) by omega,
    show finrank k (B ⟶ A ⊗ A) = 2 - finrank k (B ⟶ A ⊗ B) by omega,
    show finrank k (B ⟶ B ⊗ B) = 2 - finrank k (B ⟶ A ⊗ B) by omega] at hge
  generalize finrank k (A ⟶ A ⊗ B) = m at hm hge
  generalize finrank k (B ⟶ A ⊗ B) = n at hn hge
  interval_cases m <;> interval_cases n <;> simp at hge

end HasThreeSummandSquare

end TubaWenzl
