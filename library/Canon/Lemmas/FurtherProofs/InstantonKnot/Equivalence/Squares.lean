/-
Metrics and connections which are carried back along commuting squares of equivalences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# Commuting squares of equivalences

Let equivalences of bundles form a commuting square.  Then metrics and connections which are carried
back along its sides agree.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.comap_comap_eq`: metrics.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carry_carry_eq`: connections.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' T'' S : MetricFrame I M n}

namespace MetricFrame

section

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {T₁ : MetricFrame I₁ M₁ n}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {T₂ : MetricFrame I₂ M₂ n}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [IsManifold I₃ ∞ M₃] {T₃ : MetricFrame I₃ M₃ n} [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
  [FiniteDimensional ℝ E₂] (G : T.Stretch) {i : M₃ → M₁} {j : M₁ → M} {i' : M₃ → M₂} {j' : M₂ → M}
  (hi : ContMDiff I₃ I₁ ∞ i) (hj : ContMDiff I₁ I ∞ j) (hi' : ContMDiff I₃ I₂ ∞ i')
  (hj' : ContMDiff I₂ I ∞ j') (h0i : ∀ x, 0 < (T₃.derivMatrix T₁ i x).det)
  (h0j : ∀ x, 0 < (T₁.derivMatrix T j x).det) (h0i' : ∀ x, 0 < (T₃.derivMatrix T₂ i' x).det)
  (h0j' : ∀ x, 0 < (T₂.derivMatrix T j' x).det)

/-- Metrics which are carried back twice. -/
private theorem comap_comap (x : M₃) : ((G.comap hj h0j).comap hi h0i).toFun x =
    CFC.sqrt ((G.comapMatrix T₃ (j ∘ i) x)ᵀ * G.comapMatrix T₃ (j ∘ i) x) := by
  set G' := G.comap hj h0j
  have h1 : (G'.toFun (i x))ᵀ * G'.toFun (i x) =
      (G.comapMatrix T₁ j (i x))ᵀ * G.comapMatrix T₁ j (i x) := by
    have h2 : (G'.toFun (i x))ᵀ = G'.toFun (i x) := by
      simpa using (G.posDef_comap hj h0j (i x)).isHermitian.eq
    rw [h2]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self
      (G.comapMatrix T₁ j (i x))).nonneg
  have h2 : G.comapMatrix T₃ (j ∘ i) x =
      G.comapMatrix T₁ j (i x) * (T₃.derivMatrix T₁ i x)⁻¹ := by
    rw [Stretch.comapMatrix, Stretch.comapMatrix, derivMatrix_comp (T' := T₁)
      (hj.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)), Matrix.mul_inv_rev,
      ← mul_assoc]
    rfl
  have h3 : (G'.comapMatrix T₃ i x)ᵀ * G'.comapMatrix T₃ i x =
      (G.comapMatrix T₃ (j ∘ i) x)ᵀ * G.comapMatrix T₃ (j ∘ i) x := by
    have h4 : G'.comapMatrix T₃ i x = G'.toFun (i x) * (T₃.derivMatrix T₁ i x)⁻¹ := rfl
    rw [h2, h4, Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc, ← mul_assoc _ (G'.toFun _),
      h1]
    simp only [mul_assoc]
  exact congrArg CFC.sqrt h3

/-- Metrics which are carried back along the sides of a commuting square. -/
theorem comap_comap_eq (h : j ∘ i = j' ∘ i') :
    (G.comap hj h0j).comap hi h0i = (G.comap hj' h0j').comap hi' h0i' :=
  Stretch.ext <| funext fun x => by rw [comap_comap, comap_comap, h]

omit [FiniteDimensional ℝ E₁] in
/-- The metric of the frames is carried back to itself along isometries. -/
theorem comap_one (h : ∀ x, T₁.derivMatrix T j x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (1 : T.Stretch).comap hj h0j = 1 :=
  Stretch.ext <| funext fun x => by
    have h1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h x)).1
    have h2 : (1 : T.Stretch).comapMatrix T₁ j x = (T₁.derivMatrix T j x)ᵀ := by
      rw [← Matrix.inv_eq_right_inv h1]
      exact one_mul _
    have h3 : ((1 : T.Stretch).comapMatrix T₁ j x)ᵀ * (1 : T.Stretch).comapMatrix T₁ j x = 1 := by
      rw [h2, Matrix.transpose_transpose, h1]
    exact (congrArg CFC.sqrt h3).trans CFC.sqrt_one

end

end MetricFrame

namespace QuaternionBundle.IsEquivalence

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {F₁ : QuaternionBundle S} {i j i' j' : OpenPartialHomeomorph M M}
  {U V U' V' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K L K' L' : Set M} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  [T2Space M]

/-- Covariant derivatives correspond. -/
private theorem deriv_add_lie (h : F'.IsEquivalence F j U K) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    {φ : M → ℍ[ℝ]} {x : M} (hφ : F.IsDiffAt φ (j x)) (m : Fin n) :
    F'.deriv m (fun y => (U y).symm (φ (j y))) x + ⁅h.carry A x m, (U x).symm (φ (j x))⁆ =
      (U x).symm (∑ l, T'.derivMatrix T j x m l •
        (F.deriv l φ (j x) + ⁅A (j x) l, φ (j x)⁆)) := by
  have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  rw [h.isBundleMap.deriv_comp m (h.mem_source x) hφ, h.carry_apply, PiLp.add_apply,
    formMap_apply_eq]
  simp only [map_sum, map_smul, map_add, Ring.lie_def, map_sub, h1, add_mul, mul_add,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- Covariant derivatives correspond for two equivalences, one after the other. -/
private theorem deriv_add_lie_comp (h₁ : F''.IsEquivalence F' i V L) (h₂ : F'.IsEquivalence F j U K)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) {φ : M → ℍ[ℝ]} {x : M} (hφ : F.IsSmoothAt φ (j (i x)))
    (m : Fin n) : F''.deriv m (fun y => (V y).symm ((U (i y)).symm (φ (j (i y))))) x +
      ⁅h₁.carry (h₂.carry A) x m, (V x).symm ((U (i x)).symm (φ (j (i x))))⁆ =
        (V x).symm ((U (i x)).symm (∑ l, T''.derivMatrix T (j ∘ i) x m l •
          (F.deriv l φ (j (i x)) + ⁅A (j (i x)) l, φ (j (i x))⁆))) := by
  rw [deriv_add_lie h₁ (h₂.carry A) (φ := fun y => (U y).symm (φ (j y)))
    (h₂.isBundleMap.isSmoothAt_comp (h₂.mem_source _) hφ).isDiffAt,
    MetricFrame.derivMatrix_comp (T' := T') (h₂.contMDiff.mdifferentiableAt (by simp))
      (h₁.contMDiff.mdifferentiableAt (by simp)), sum_mul_smul]
  simp only [deriv_add_lie h₂ A hφ.isDiffAt, map_sum, map_smul]

/-- **Connections which are carried back along the sides of a commuting square.** -/
theorem carry_carry_eq [CompleteSpace E] (h₁ : F''.IsEquivalence F' i V L)
    (h₂ : F'.IsEquivalence F j U K) (h₁' : F''.IsEquivalence F₁ i' V' L')
    (h₂' : F₁.IsEquivalence F j' U' K') (hij : ∀ x, j (i x) = j' (i' x))
    (hUV : ∀ x v, U (i x) (V x v) = U' (i' x) (V' x v)) (hA : F.IsConnection A) :
    h₁.carry (h₂.carry A) = h₁'.carry (h₂'.carry A) := by
  refine funext fun x => PiLp.ext fun m => sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun v => ?_)
  · have h1 := (h₁.isConnection_carry.2 (h₂.isConnection_carry.2 hA)).2 x m
    have h2 := (h₁'.isConnection_carry.2 (h₂'.isConnection_carry.2 hA)).2 x m
    rw [Quaternion.re_sub, h1, h2, sub_zero]
  · set k := T.index (j (i x))
    set φ : M → ℍ[ℝ] := fun z => (F.turn k z).symm (F.turn k (j (i x)) (U (i x) (V x v)))
    have h1 : F.IsSmoothAt φ (j (i x)) := (MetricBundle.isSmoothAt_iff (T.mem_source_index _)).2
      ((contMDiffAt_const (c := F.turn k (j (i x)) (U (i x) (V x v)))).congr_of_eventuallyEq
        (.of_forall fun z => (F.turn k z).apply_symm_apply _))
    have h2 (x : M) (p : ℍ[ℝ]) :
        (V x).symm ((U (i x)).symm p) = (V' x).symm ((U' (i' x)).symm p) := by
      refine (V' x).injective ((U' (i' x)).injective ?_)
      rw [← hUV]
      simp
    have h3 := deriv_add_lie_comp h₁ h₂ A h1 m
    have h4 := deriv_add_lie_comp h₁' h₂' A (hij x ▸ h1) m
    have h5 : (j ∘ i : M → M) = j' ∘ i' := funext hij
    simp only [h2, h5, hij] at h3
    have h6 := add_left_cancel (h3.trans h4.symm)
    have h7 : (V' x).symm ((U' (i' x)).symm (φ (j' (i' x)))) = v := by
      rw [← hij, ← h2]
      simp [φ]
    simp only [h7, Ring.lie_def] at h6
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h6, sub_self]

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
