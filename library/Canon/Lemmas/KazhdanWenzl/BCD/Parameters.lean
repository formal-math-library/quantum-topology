import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Canon.Lemmas.KazhdanWenzl.BCD.Families

/-!
# Parameters and tower of a category with the one-box rule

Let the simple objects of a semisimple braided tensor category over an algebraically closed
field be labelled by a set of diagrams under the one-box rule, and let `X` be the object of one
box.

* `TubaWenzl.HasThreeSummandSquare.exists_hasEigenvalues`: the braiding of `X` with itself acts
  by scalars on the three summands of `X ⊗ X`.
* `TubaWenzl.exists_parameters`: these scalars are `γ q`, `-γ q⁻¹`, `γ r⁻¹` with `γ ^ 4 = 1` and
  `q ^ 2 ≠ -1`, and the tensor powers of `X` form a power tower with the parameters `q`, `r`,
  the loop value being the self-duality scalar times `γ ^ 2`.
* `TubaWenzl.exists_parameters_of_ne`: the same from different eigenvalues on `[2]` and `[1, 1]`.
* `TubaWenzl.exists_powerTower_of_eigenvalues`: for given parameters with these scalars and this
  self-duality scalar there is such a tower.
* `TubaWenzl.threeBoxes_permissibleOrthogonal` and its companions: the hypothesis on diagrams of
  three boxes holds for the label sets of the classification.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat Module YoungDiagram KazhdanWenzl

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] [BraidedCategory C]

namespace HasThreeSummandSquare

/-- The braiding acts by scalars on the three summands of the tensor square. -/
theorem exists_hasEigenvalues {X A B : C} (h : HasThreeSummandSquare X A B) :
    ∃ a b c : k, HasEigenvalues X A B a b c := by
  have := h.simple
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have z : ∀ {S T : C} [Simple S] [Simple T], IsEmpty (S ≅ T) → finrank k (S ⟶ T) = 0 :=
    fun {S T} _ _ he => finrank_hom_simple_eq_zero k he
  have z' : ∀ {S T : C}, IsEmpty (S ≅ T) → IsEmpty (T ≅ S) :=
    fun he => ⟨fun e => he.false e.symm⟩
  have key : ∀ T : C, finrank k (T ⟶ X ⊗ X) = 1 →
      ∃ c : k, Nontrivial (T ⟶ X ⊗ X) ∧ rSymbol k X X T = c • LinearMap.id := fun T h1 => by
    obtain ⟨f, hf0, hf⟩ := finrank_eq_one_iff'.1 h1
    obtain ⟨c, hc⟩ := hf (rSymbol k X X T f)
    refine ⟨c, nontrivial_of_ne _ _ hf0, LinearMap.ext fun g => ?_⟩
    obtain ⟨d, rfl⟩ := hf g
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  obtain ⟨a, ha⟩ := key A (by
    rw [h.finrank_hom k, finrank_end_simple k A, z (z' h.unit_left), z h.left_right])
  obtain ⟨b, hb⟩ := key B (by
    rw [h.finrank_hom k, finrank_end_simple k B, z (z' h.unit_right), z (z' h.left_right)])
  obtain ⟨c, hc⟩ := key (𝟙_ C) (by
    rw [h.finrank_hom k, finrank_end_simple k (𝟙_ C), z h.unit_left, z h.unit_right])
  exact ⟨a, b, c, ha, hb, hc⟩

end HasThreeSummandSquare

variable [MonoidalPreadditive C] [MonoidalLinear k C]

variable {k} in
/-- **The tower for given parameters.** If the braiding of `X` with itself has the eigenvalues
`γ q`, `-γ q⁻¹`, `γ r⁻¹` of the parameters `P`, with `γ ^ 4 = 1` and `q ^ 2 ≠ -1`, and the
self-duality scalar of `X` is `γ ^ 2 d`, the tensor powers of `X` form a power tower over `P`
whose trace kills no nonzero right ideal. -/
theorem exists_powerTower_of_eigenvalues {X A B : C} (h : HasThreeSummandSquare X A B)
    (P : Param k) {γ : k} (hγ : γ ^ 4 = 1) (hq : (P.q : k) ^ 2 ≠ -1)
    (he : HasEigenvalues X A B (γ * P.q) (-γ * (P.q : k)⁻¹) (γ * (P.r : k)⁻¹))
    (hd : IsSelfDualityScalar k X (γ ^ 2 * P.d)) :
    ∃ (p : ExactPairing X X) (T : Tower P fun n => End (lpow X n)),
      T.IsPowerTower p γ ∧ Function.Bijective (algebraMap k (End (lpow X 0))) ∧
        ∀ n (x : End (lpow X n)), (∀ y, T.trace n (x * y) = 0) → x = 0 := by
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  let := p
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, -, hc⟩ := he
  obtain ⟨δ, E, F, hD, hδ, -⟩ := h.exists_eigenDecomposition k ha hb hc
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have hδd : δ = γ ^ 2 * P.d := by
    have : Simple (𝟙_ C) := TensorCat.simple_unit k
    exact smul_left_injective k (id_nonzero (𝟙_ C)) ((hδ.2 p).symm.trans (hd.2 p))
  have hne : γ * (P.q : k) ≠ -γ * (P.q : k)⁻¹ := fun e => hq (by
    have := P.q.ne_zero
    field_simp at e
    linear_combination e)
  have cd := SelfDual.CrossingData.of_eigenDecomposition hD hne
  obtain ⟨γ', rfl⟩ : ∃ u : kˣ, (u : k) = γ := ⟨Units.mk0 γ hγ0, rfl⟩
  have hsq : (γ' : k) ^ 2 = -((γ' * (P.q : k)) * (-(γ' : k) * (P.q : k)⁻¹)) := by
    field_simp
  have hP : cd.param hD.d_ne hsq = P := by
    refine Param.eq_of_values (Units.ext ?_) (Units.ext ?_) ?_
    · simp [SelfDual.CrossingData.param]
    · simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam]
      field_simp
    · rw [show (cd.param hD.d_ne hsq).d = (γ' : k) ^ 2 * δ from rfl, hδd, ← mul_assoc,
        ← pow_add, hγ, one_mul]
  rw [← hP]
  exact ⟨p, cd.tower hD.d_ne hsq, cd.isPowerTower_tower hD.d_ne hsq,
    cd.trace_tower_nondegenerate hD.d_ne hsq⟩

variable {k} in
/-- **The parameters of an object whose square has three summands** with different eigenvalues on
the first two. The eigenvalues of its braiding with itself are `γ q`, `-γ q⁻¹`, `γ r⁻¹` with
`γ ^ 4 = 1` and `q ^ 2 ≠ -1`, and its tensor powers form a power tower over these parameters with
the self-duality scalar `γ ^ 2 d`. -/
theorem HasThreeSummandSquare.exists_parameters {X A B : C} (hs : HasThreeSummandSquare X A B)
    {a b c : k} (he : HasEigenvalues X A B a b c) (hab : a ≠ b) :
    ∃ (P : Param k) (γ : k) (p : ExactPairing X X) (T : Tower P fun n => End (lpow X n)),
      γ ^ 4 = 1 ∧ (P.q : k) ^ 2 ≠ -1 ∧ T.IsPowerTower p γ ∧
        Function.Bijective (algebraMap k (End (lpow X 0))) ∧
        (∀ n (x : End (lpow X n)), (∀ y, T.trace n (x * y) = 0) → x = 0) ∧
        HasEigenvalues X A B (γ * P.q) (-γ * (P.q : k)⁻¹) (γ * (P.r : k)⁻¹) ∧
        IsSelfDualityScalar k X (γ ^ 2 * P.d) := by
  obtain ⟨p⟩ := hs.nonempty_exactPairing k
  let := p
  obtain ⟨δ, E, F, hD, hδ, -⟩ := hs.exists_eigenDecomposition k he.1.2 he.2.1.2 he.2.2.2
  have cd := SelfDual.CrossingData.of_eigenDecomposition hD hab
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (-(a * b)) (n := 2) (by norm_num)
  have ha0 : a ≠ 0 := left_ne_zero_of_mul cd.mul_ne_zero
  have hg0 : g ≠ 0 := fun h0 => cd.mul_ne_zero (by simpa [h0] using hg.symm)
  obtain ⟨γ, rfl⟩ : ∃ u : kˣ, (u : k) = g := ⟨Units.mk0 g hg0, rfl⟩
  have hq : ((cd.param hD.d_ne hg).q : k) = a / γ := by
    simp [SelfDual.CrossingData.param, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  have hr : ((cd.param hD.d_ne hg).r : k) = γ / c := by
    simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam]
  have e4 : (γ : k) ^ 4 = 1 := by
    linear_combination ((γ : k) ^ 2 - a * b) * hg + cd.mul_sq_eq_one
  refine ⟨_, γ, p, cd.tower hD.d_ne hg, e4, ?_,
    cd.isPowerTower_tower hD.d_ne hg, (cd.trace_tower_nondegenerate hD.d_ne hg).1,
    (cd.trace_tower_nondegenerate hD.d_ne hg).2, ?_, ?_⟩
  · rw [hq]
    intro e
    refine hab (mul_left_cancel₀ ha0 ?_)
    field_simp at e
    linear_combination e - hg
  · convert he using 1
    · rw [hq]; field_simp
    · rw [hq]; field_simp; linear_combination -hg
    · rw [hr]; have := cd.mu_ne_zero; field_simp
  · convert hδ using 1
    rw [show (cd.param hD.d_ne hg).d = (γ : k) ^ 2 * δ from rfl, ← mul_assoc, ← pow_add, e4,
      one_mul]

variable {k} in
/-- **The parameters of a category with different eigenvalues on `[2]` and `[1, 1]`.** -/
theorem exists_parameters_of_ne {S : Set YoungDiagram} {Y : YoungDiagram → C}
    (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) {a b c : k}
    (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c) (hab : a ≠ b) :
    ∃ (P : Param k) (γ : k) (p : ExactPairing (Y oneBox) (Y oneBox))
      (T : Tower P fun n => End (lpow (Y oneBox) n)),
      γ ^ 4 = 1 ∧ (P.q : k) ^ 2 ≠ -1 ∧ T.IsPowerTower p γ ∧
        Function.Bijective (algebraMap k (End (lpow (Y oneBox) 0))) ∧
        (∀ n (x : End (lpow (Y oneBox) n)), (∀ y, T.trace n (x * y) = 0) → x = 0) ∧
        HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol)
          (γ * P.q) (-γ * (P.q : k)⁻¹) (γ * (P.r : k)⁻¹) ∧
        IsSelfDualityScalar k (Y oneBox) (γ ^ 2 * P.d) :=
  (IsBoxRuleLabelling.hasThreeSummandSquare k h h₂ h₁₁).exists_parameters he hab

variable {k} in
/-- **The parameters of a category with the one-box rule.** The eigenvalues of the braiding of
the one-box object with itself are `γ q`, `-γ q⁻¹`, `γ r⁻¹` with `γ ^ 4 = 1` and `q ^ 2 ≠ -1`,
and its tensor powers form a power tower over these parameters with the self-duality scalar
`γ ^ 2 d`. -/
theorem exists_parameters {S : Set YoungDiagram} {Y : YoungDiagram → C}
    (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h₃ : (threeRow ∈ S ∧ hookThree ∈ S ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ S) ∨
      (hookThree ∈ S ∧ threeCol ∈ S ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S) ∨
      (threeRow ∈ S ∧ hookThree ∈ S ∧ threeCol ∈ S)) :
    ∃ (P : Param k) (γ : k) (p : ExactPairing (Y oneBox) (Y oneBox))
      (T : Tower P fun n => End (lpow (Y oneBox) n)),
      γ ^ 4 = 1 ∧ (P.q : k) ^ 2 ≠ -1 ∧ T.IsPowerTower p γ ∧
        Function.Bijective (algebraMap k (End (lpow (Y oneBox) 0))) ∧
        (∀ n (x : End (lpow (Y oneBox) n)), (∀ y, T.trace n (x * y) = 0) → x = 0) ∧
        HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol)
          (γ * P.q) (-γ * (P.q : k)⁻¹) (γ * (P.r : k)⁻¹) ∧
        IsSelfDualityScalar k (Y oneBox) (γ ^ 2 * P.d) := by
  have hs := IsBoxRuleLabelling.hasThreeSummandSquare k h h₂ h₁₁
  obtain ⟨a, b, c, he⟩ := hs.exists_hasEigenvalues k
  exact exists_parameters_of_ne h h₂ h₁₁ he
    (IsBoxRuleLabelling.eigenvalue_ne k h h₂ h₁₁ h₃ he)

/-- The permissible diagrams of `O(N)`, `3 ≤ N`, contain `[2]`, `[1, 1]`, `[3]`, `[2, 1]`,
`[3, 1]`. -/
theorem threeBoxes_permissibleOrthogonal {N : ℕ} (hN : 3 ≤ N) :
    twoRow ∈ permissibleOrthogonal N ∧ twoCol ∈ permissibleOrthogonal N ∧
      threeRow ∈ permissibleOrthogonal N ∧ hookThree ∈ permissibleOrthogonal N ∧
      YoungDiagram.ofRowLens [3, 1] (by decide) ∈ permissibleOrthogonal N := by
  simp only [permissibleOrthogonal, Set.mem_ofPred_eq, colLen_eq_card]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact le_trans (by decide) hN

/-- The permissible diagrams of `Sp(2N)`, `2 ≤ N`, contain `[2]`, `[1, 1]`, `[3]`, `[2, 1]`,
`[3, 1]`. -/
theorem threeBoxes_permissibleSymplectic {N : ℕ} (hN : 2 ≤ N) :
    twoRow ∈ permissibleSymplectic N ∧ twoCol ∈ permissibleSymplectic N ∧
      threeRow ∈ permissibleSymplectic N ∧ hookThree ∈ permissibleSymplectic N ∧
      YoungDiagram.ofRowLens [3, 1] (by decide) ∈ permissibleSymplectic N := by
  simp only [permissibleSymplectic, Set.mem_ofPred_eq, colLen_eq_card]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact le_trans (by decide) hN

/-- The label sets of the fusion categories that contain every diagram of three boxes contain
`[2]`, `[1, 1]` and satisfy the hypothesis of `exists_parameters`. -/
theorem threeBoxes_fusionLabels {N M : ℕ} {P : Set YoungDiagram}
    (hP : P = orthogonalLabels N M ∨ P = orthoSymplecticLabels N M ∨ P = symplecticLabels N M)
    (h : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ P) :
    twoRow ∈ P ∧ twoCol ∈ P ∧
      ((threeRow ∈ P ∧ hookThree ∈ P ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ P) ∨
        (hookThree ∈ P ∧ threeCol ∈ P ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ P) ∨
        (threeRow ∈ P ∧ hookThree ∈ P ∧ threeCol ∈ P)) := by
  have h3 := h threeRow (by decide)
  have h111 := h threeCol (by decide)
  refine ⟨?_, ?_, Or.inr (Or.inr ⟨h3, h hookThree (by decide), h111⟩)⟩ <;>
  rcases hP with rfl | rfl | rfl <;>
    simp only [orthogonalLabels, orthoSymplecticLabels, symplecticLabels, Set.mem_ofPred_eq,
      colLen_eq_card, rowLen_eq_card] at h3 h111 ⊢ <;>
    exact ⟨le_trans (by decide) (le_trans (by decide) h111.1 : 3 ≤ N),
      le_trans (by decide) (le_trans (by decide) h3.2 : 3 ≤ M)⟩

end TubaWenzl
