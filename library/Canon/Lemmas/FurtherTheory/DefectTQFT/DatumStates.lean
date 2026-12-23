import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Canon.Lemmas.FurtherTheory.DefectTQFT.StateValues

/-!
# The states of the orbifold datum without bases

On the vectors of morphisms of a spherical category the states of the two point labels of its
orbifold datum are the maps `α` and `ᾱ`.

## Main results

* `FurtherTheory.StateValues.stateValue_one_homVec`: the map `α`.
* `FurtherTheory.StateValues.stateValue_neg_one_homVec`: the map `ᾱ`.
* `FurtherTheory.StateValues.stateValue_act`: functions at the arcs act through the sheets.
* `FurtherTheory.StateValues.exists_stateValue_eq`: the states are linear maps from pairs of vectors
  to pairs of vectors.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT Ribbonisation
open FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights
open scoped TensorProduct

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.StateValues

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin N → kˣ} {φ : kˣ} {ε : ℤˣ}
  {K : StratifiedComplex (eulerRTData k).Label 1}

/-- The value of the state of a point of the datum. -/
theorem stateValue_state (hK : K = signedSphere S ψ φ ε) (μ : EndFraming K) (g : Fin 3 → Fin N → k)
    (v v' : TriangleColour k S → k) (w w' : Module.Dual k (TriangleColour k S → k)) :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ ε μ) g v v' w w' = (φ : k) ^ 4 * ∑ s,
      (sphericalPointWeight S hS ε s * ((∏ i, ψ ((s 3).edge S i)) * ψ ((s 0).edge S 0) *
        ψ ((s 0).edge S 2) * ψ ((s 1).edge S 0) : kˣ)) *
      ∏ i, (if (ε * if i = 0 ∨ i = 2 then 1 else -1) = 1 then ![w, w, w', w'] i (Pi.single (s i) 1)
        else ![v, v, v', v'] i (s i)) * ∏ j, g j ((s i).edge S j) :=
  stateValue_eq hK μ (fun _ => rfl) g v v' w w'

variable (S ψ φ) in
/-- The action of the functions `g i` on the vectors of the line label through its sheets `i`. -/
def sheetAct (g : Fin 3 → Fin N → k) : (TriangleColour k S → k) →ₗ[k] (TriangleColour k S → k) :=
  (sphericalLine S ψ φ).act (0 : Fin 3) (g 0) ∘ₗ
    (sphericalLine S ψ φ).act (1 : Fin 3) (g 1) ∘ₗ (sphericalLine S ψ φ).act (2 : Fin 3) (g 2)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
theorem sheetAct_one : sheetAct S ψ φ 1 = LinearMap.id :=
  LinearMap.ext fun v => funext fun t => (one_mul _).trans ((one_mul _).trans (one_mul (v t)))

/-- **Functions at the arcs act on the vectors at the points through the sheets.** -/
theorem stateValue_act (hK : K = signedSphere S ψ φ ε) (μ : EndFraming K) (g : Fin 3 → Fin N → k)
    (v v' : TriangleColour k S → k) (w w' : Module.Dual k (TriangleColour k S → k)) :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ ε μ) g v v' w w' =
      stateValue S ψ φ μ (sphericalPointState S hS ψ φ ε μ) 1 (sheetAct S ψ φ g v)
        (sheetAct S ψ φ g v') (w ∘ₗ sheetAct S ψ φ g) (w' ∘ₗ sheetAct S ψ φ g) := by
  set a := sheetAct S ψ φ g
  have ha (v : TriangleColour k S → k) (t) : a v t = (∏ j, g j (t.edge S j)) * v t := by
    rw [Fin.prod_univ_three, mul_assoc, mul_assoc]
    rfl
  have hs (w : Module.Dual k (TriangleColour k S → k)) (t) :
      w (a (Pi.single t 1)) = (∏ j, g j (t.edge S j)) * w (Pi.single t 1) := by
    classical
    rw [← smul_eq_mul, ← map_smul]
    refine congrArg w (funext fun t' => ?_)
    rw [ha]
    by_cases h : t' = t <;> simp [h]
  refine (stateValue_state hK μ g v v' w w').trans ((congrArg _ (Finset.sum_congr rfl
    fun s _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_))).trans
      (stateValue_state hK μ 1 (a v) (a v') (w ∘ₗ a) (w' ∘ₗ a)).symm)
  have h1 : ![w ∘ₗ a, w ∘ₗ a, w' ∘ₗ a, w' ∘ₗ a] i (Pi.single (s i) 1) =
      (∏ j, g j ((s i).edge S j)) * ![w, w, w', w'] i (Pi.single (s i) 1) := by
    fin_cases i <;> exact hs _ _
  have h2 : ![a v, a v, a v', a v'] i (s i) =
      (∏ j, g j ((s i).edge S j)) * ![v, v, v', v'] i (s i) := by
    fin_cases i <;> exact ha _ _
  rw [h1, h2, ← mul_ite, mul_comm]
  simp

/-- Tensors are equal if all pairs of covectors have the same values on them. -/
theorem eq_of_dualDistrib {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {t t' : V ⊗[k] V} (h : ∀ w w' : Module.Dual k V, TensorProduct.dualDistrib k V V (w ⊗ₜ w') t =
      TensorProduct.dualDistrib k V V (w ⊗ₜ w') t') : t = t' := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_)
  obtain ⟨u, rfl⟩ := (TensorProduct.dualDistribEquiv k V V).surjective f
  induction u with
  | zero => simp
  | tmul w w' => exact (map_sub _ _ _).trans (sub_eq_zero.2 (h w w'))
  | add u u' hu hu' => rw [map_add, LinearMap.add_apply, hu, hu', add_zero]

variable (S hS ψ φ ε) in
/-- **The state of a point is a linear map** from pairs of vectors to pairs of vectors. -/
theorem exists_stateValue_eq : ∃ F : Module.End k ((TriangleColour k S → k) ⊗[k]
    (TriangleColour k S → k)), ∀ (μ : EndFraming (signedSphere S ψ φ ε)) v v' w w',
      stateValue S ψ φ μ (sphericalPointState S hS ψ φ ε μ) 1 v v' w w' =
        TensorProduct.dualDistrib k _ _ (w ⊗ₜ w') (F (v ⊗ₜ v')) := by
  let F (p q : (Fin 4 → TriangleColour k S) → TriangleColour k S × TriangleColour k S)
      (W : (Fin 4 → TriangleColour k S) → k) :
      Module.End k ((TriangleColour k S → k) ⊗[k] (TriangleColour k S → k)) :=
    (φ : k) ^ 4 • ∑ s, W s •
      (LinearMap.toSpanSingleton k _ (Pi.single (p s).1 1 ⊗ₜ Pi.single (p s).2 1)) ∘ₗ
        TensorProduct.dualDistrib k _ _ (LinearMap.proj (q s).1 ⊗ₜ LinearMap.proj (q s).2)
  have h (W : (Fin 4 → TriangleColour k S) → k) : ∃ F' : Module.End k ((TriangleColour k S → k) ⊗[k]
      (TriangleColour k S → k)), ∀ (v v' : TriangleColour k S → k)
        (w w' : Module.Dual k (TriangleColour k S → k)), (φ : k) ^ 4 * ∑ s, W s *
      ∏ i, (if (ε * if i = 0 ∨ i = 2 then 1 else -1) = 1 then ![w, w, w', w'] i (Pi.single (s i) 1)
        else ![v, v, v', v'] i (s i)) * ∏ j : Fin 3, (1 : Fin 3 → Fin N → k) j ((s i).edge S j) =
      TensorProduct.dualDistrib k _ _ (w ⊗ₜ w') (F' (v ⊗ₜ v')) := by
    obtain rfl | rfl := Int.units_eq_one_or ε
    · refine ⟨F (fun s => (s 0, s 2)) (fun s => (s 1, s 3)) W, fun v v' w w' => ?_⟩
      simp [F, LinearMap.sum_apply, Fin.prod_univ_four]
      exact Finset.sum_congr rfl fun s _ => by ring
    · refine ⟨F (fun s => (s 1, s 3)) (fun s => (s 0, s 2)) W, fun v v' w w' => ?_⟩
      simp [F, LinearMap.sum_apply, Fin.prod_univ_four]
      exact Finset.sum_congr rfl fun s _ => by ring
  exact (h _).imp fun F hF μ v v' w w' => (stateValue_state rfl μ 1 v v' w w').trans (hF v v' w w')
/-- With the unit object alone the state pairs the covectors with the vectors. -/
theorem stateValue_unit {ψ : Fin 1 → kˣ} (hK : K = signedSphere (fun _ : Fin 1 => 𝟙_ C) ψ φ ε)
    (μ : EndFraming K) (v v' : (TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k)
    (w w' : Module.Dual k ((TriangleColour k fun _ : Fin 1 => 𝟙_ C) → k)) :
    stateValue (fun _ : Fin 1 => 𝟙_ C) ψ φ μ (sphericalPointState (fun _ : Fin 1 => 𝟙_ C)
      (fun _ => isSimpleObject_unit k) ψ φ ε μ) 1 v v' w w' = φ ^ 4 * ψ 0 ^ 6 * (w v * w' v') := by
  refine stateValue_eq_unit hK μ (fun _ => rfl) (fun s => ?_) v v' w w'
  rw [weight_unit, one_mul, Fin.prod_univ_three]
  simp only [show ∀ i, ψ i = ψ 0 from fun i => congrArg ψ (Subsingleton.elim i 0)]
  push_cast
  ring

variable (hC : IsNonDegenerate C)

include hC

section Positive

variable (hK : K = signedSphere S ψ φ 1) (μ : EndFraming K) {a b b' c d f : Fin N}
  (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b') (w₀ w₂ : Module.Dual k (TriangleColour k S → k))

include hK

omit hC in
theorem stateValue_one_eq_sum :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ 1 μ) 1 (homVec l) (homVec m) w₀ w₂ =
      φ ^ 4 * (edgeWeights ψ 1 (d, f, b) * edgeWeights ψ 3 (c, b', a) *
        ∑ s, sphericalPointWeight S hS 1 s *
          ((w₀ ∘ₗ colourMul (edgeWeights ψ 0)) (Pi.single (s 0) 1) * homVec l (s 1) *
            ((w₂ ∘ₗ colourMul (edgeWeights ψ 2)) (Pi.single (s 2) 1) * homVec m (s 3)))) := by
  refine (stateValue_state hK μ 1 _ _ _ _).trans (congrArg _ (Eq.trans
    (Finset.sum_congr rfl fun s _ => ?_) (sum_mul_colourMul (edgeWeights ψ) _ w₀ w₂ l m)))
  rw [← coe_edgeWeights]
  refine congrArg _ ?_
  rw [Fin.prod_univ_four, if_pos (by decide), if_neg (by decide), if_pos (by decide),
    if_neg (by decide)]
  simp [mul_assoc]

/-- **The map `α`**, with the weights of the ball. -/
theorem stateValue_one_homVec (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j) (m : S c ⊗ S a ⟶ S b)
    {ι : Type*} [Fintype ι] (e : ι → Fin N) (m' : ∀ i, S d ⊗ S c ⟶ S (e i))
    (l' : ∀ i, S (e i) ⊗ S a ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m ≫ l = ∑ i, m' i ▷ S a ≫ l' i) :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ 1 μ) 1 (homVec l) (homVec m) w₀ w₂ =
      φ ^ 4 * (ψ a * ψ b * ψ c * ψ d * ψ f) * ∑ i, ψ (e i) *
        (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ *
          (w₀ (homVec (m' i)) * w₂ (homVec (l' i))) := by
  rw [stateValue_one_eq_sum hK, sum_weight_one_homVec hC hne l m e m' l' h]
  simp only [Finset.mul_sum, LinearMap.comp_apply, colourMul_homVec, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [edgeWeights]
  ring

/-- The map `α` is zero where the two morphisms have no common edge. -/
theorem stateValue_one_eq_zero (hb : b ≠ b') :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ 1 μ) 1 (homVec l) (homVec m) w₀ w₂ = 0 := by
  rw [stateValue_one_eq_sum hK, sum_weight_one_eq_zero hC hb l m]
  simp

end Positive

section Negative

variable (hK : K = signedSphere S ψ φ (-1)) (μ : EndFraming K) {a c d e e' f : Fin N}
  (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e') (w₁ w₃ : Module.Dual k (TriangleColour k S → k))

include hK

omit hC in
theorem stateValue_neg_one_eq_sum :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ (-1) μ) 1 (homVec m) (homVec l) w₁ w₃ =
      φ ^ 4 * (edgeWeights ψ 0 (d, e', c) * edgeWeights ψ 2 (e, f, a) *
        ∑ s, sphericalPointWeight S hS (-1) s *
          (homVec m (s 0) * (w₁ ∘ₗ colourMul (edgeWeights ψ 1)) (Pi.single (s 1) 1) *
            (homVec l (s 2) * (w₃ ∘ₗ colourMul (edgeWeights ψ 3)) (Pi.single (s 3) 1)))) := by
  refine (stateValue_state hK μ 1 _ _ _ _).trans (congrArg _ (Eq.trans
    (Finset.sum_congr rfl fun s _ => ?_) (sum_mul_colourMul' (edgeWeights ψ) _ w₁ w₃ m l)))
  rw [← coe_edgeWeights]
  refine congrArg _ ?_
  rw [Fin.prod_univ_four, if_neg (by decide), if_pos (by decide), if_neg (by decide),
    if_pos (by decide)]
  simp [mul_assoc]

/-- **The map `ᾱ`**, with the weights of the ball. -/
theorem stateValue_neg_one_homVec (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (m : S d ⊗ S c ⟶ S e) {ι : Type*} [Fintype ι] (b : ι → Fin N) (m' : ∀ i, S c ⊗ S a ⟶ S (b i))
    (l' : ∀ i, S d ⊗ S (b i) ⟶ S f)
    (h : (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l = ∑ i, S d ◁ m' i ≫ l' i) :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ (-1) μ) 1 (homVec m) (homVec l) w₁ w₃ =
      φ ^ 4 * (ψ a * ψ c * ψ d * ψ e * ψ f) * ∑ i, ψ (b i) *
        (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ *
          (w₁ (homVec (l' i)) * w₃ (homVec (m' i))) := by
  rw [stateValue_neg_one_eq_sum hK, sum_weight_neg_one_homVec hC hne l m b m' l' h]
  simp only [Finset.mul_sum, LinearMap.comp_apply, colourMul_homVec, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [edgeWeights]
  ring

/-- The map `ᾱ` is zero where the two morphisms have no common edge. -/
theorem stateValue_neg_one_eq_zero (he : e ≠ e') :
    stateValue S ψ φ μ (sphericalPointState S hS ψ φ (-1) μ) 1 (homVec m) (homVec l) w₁ w₃ = 0 := by
  rw [stateValue_neg_one_eq_sum hK, sum_weight_neg_one_eq_zero hC he l m]
  simp

end Negative

end FurtherTheory.StateValues
