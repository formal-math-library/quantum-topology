/-
Automorphisms of the vacuum module over moving loops of matrices.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SugawaraWords
import Canon.Lemmas.FurtherProofs.LaszloSection.Curvature
import Canon.Lemmas.FurtherProofs.LaszloSection.ValueDerivative

/-!
# Automorphisms over moving loops

An automorphism of the vacuum module over a loop of matrices carries the operator of a vector field
to the same operator and the action of the logarithmic derivative of the loop along the field.  When
the loop moves with parameters so does the automorphism, with the action of the logarithmic
derivative in the parameters.  Both hold up to scalars.

## Main results

* `LaszloHitchin.exists_vectorFieldOperator_seriesOperator`: the operators of vector fields.
* `LaszloHitchin.hasWeakLineDerivAt_of_apply_matrixAction`: moving loops.
-/

noncomputable section

open CFT CFT.Propagation FarTopology.ConformalBlocks LaszloLoops LaszloRoute LaszloVacuum LieAlgebra
  LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module QuantumRep.SUn
  FurtherProofs.LaszloSection
open Matrix (SpecialLinearGroup)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloHitchin

variable {N : ℕ} (hN : 2 ≤ N)

/-- The operator of a vector field differentiates the loops along it. -/
theorem vectorFieldOperator_loop (K : ℕ) (ℓ f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) :
    vectorFieldOperator hN K ℓ * (vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) -
        (vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) * vectorFieldOperator hN K ℓ =
      (vacuumRep hN K).toLieHom (loop _ _
        ((HahnSeries.single (-1) 1 * ℓ * LaurentSeries.eulerDerivation ℂ f) ⊗ₜ x)) := by
  have : NeZero N := ⟨by omega⟩
  have h := seriesOperator_commutator_loop (vacuumRep hN K)
    (isSmoothModule_slRep hN _) (exists_vacuumSugawara_apply_eq_zero hN K)
    (fun n f x => sugawara_commutator_loop SpecialLinear.traceForm_nondegenerate
      (slBasis N) (vacuumRep hN K) (isSmoothModule_slRep hN _)
      (SpecialLinear.sum_lie_lie_dualBasis_trace (slBasis N))
      (by exact_mod_cast (show K + N ≠ 0 by omega)) n f x)
    (HahnSeries.single (-1) 1 * ℓ) f x
  simp only [vectorFieldOperator, neg_mul, mul_neg]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_neg _))
  abel

/-- The logarithmic derivative of a word along a vector field. -/
theorem scalar_mul_eulerMatrix_mul_inv (f : SeriesFactor N) (a : LaurentSeries ℂ)
    (M : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) :
    Matrix.scalar (Fin N) a * (eulerMatrix (SpecialLinearGroup.transvection f.1.2 f.2 * M).1 *
        ((SpecialLinearGroup.transvection f.1.2 f.2 * M)⁻¹).1) =
      Matrix.single f.1.1.1 f.1.1.2 (a * LaurentSeries.eulerDerivation ℂ f.2) +
        (SpecialLinearGroup.transvection f.1.2 f.2).1 *
          (Matrix.scalar (Fin N) a * (eulerMatrix M.1 * (M⁻¹).1)) *
            ((SpecialLinearGroup.transvection f.1.2 f.2)⁻¹).1 := by
  set F := SpecialLinearGroup.transvection f.1.2 f.2 with hF
  have h1 : M.1 * (M⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel M)
  have h2 : ((F * M)⁻¹).1 = (M⁻¹).1 * (F⁻¹).1 := congrArg Subtype.val (mul_inv_rev F M)
  have h3 : eulerMatrix F.1 * (F⁻¹).1 = Matrix.single f.1.1.1 f.1.1.2
      (LaurentSeries.eulerDerivation ℂ f.2) := by
    rw [hF, SpecialLinearGroup.transvection_inv]
    change eulerMatrix (1 + Matrix.single f.1.1.1 f.1.1.2 f.2) *
      (1 + Matrix.single f.1.1.1 f.1.1.2 (-f.2)) = _
    rw [map_add, eulerMatrix_one, zero_add, show eulerMatrix (Matrix.single f.1.1.1 f.1.1.2 f.2) =
      Matrix.single f.1.1.1 f.1.1.2 (LaurentSeries.eulerDerivation ℂ f.2) from Matrix.map_single ..,
      mul_add, mul_one, Matrix.single_mul_single_of_ne (h := f.1.2.symm), add_zero]
  have h4 : Matrix.scalar (Fin N) a * Matrix.single f.1.1.1 f.1.1.2
      (LaurentSeries.eulerDerivation ℂ f.2) =
        Matrix.single f.1.1.1 f.1.1.2 (a * LaurentSeries.eulerDerivation ℂ f.2) := by
    ext1 i j
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply,
      mul_ite, mul_zero]
  have h5 := Matrix.scalar_commute a (Commute.all a) F.1
  rw [h2, show (F * M).1 = F.1 * M.1 from rfl, eulerMatrix_mul, ← h4, ← h3, ← mul_assoc F.1,
    ← h5.eq]
  generalize Matrix.scalar (Fin N) a = S
  generalize (F⁻¹).1 = F' at *
  generalize (M⁻¹).1 = M' at *
  generalize F.1 = F at *
  generalize M.1 = M at *
  calc _ = S * (eulerMatrix F * (M * M') * F' + F * (eulerMatrix M * M') * F') := by
        simp only [add_mul, mul_assoc]
    _ = _ := by rw [h1, mul_one, mul_add]; simp only [mul_assoc]

/-- **The operator of a vector field and the action of a word**: they commute up to the action of
the logarithmic derivative of the word along the field and a multiple of the level. -/
theorem exists_vectorFieldOperator_seriesOperator [NeZero N] (w : List (SeriesFactor N))
    (ℓ : LaurentSeries ℂ) : ∃ b : ℂ, ∀ (K : ℕ) (u : vacuumModule hN K),
      vectorFieldOperator hN K ℓ (seriesOperator hN K w u) =
        seriesOperator hN K w (vectorFieldOperator hN K ℓ u) +
          matrixAction (vacuumRep hN K) (Matrix.scalar (Fin N) (HahnSeries.single (-1) 1 * ℓ) *
            (eulerMatrix (seriesMatrix w).1 * ((seriesMatrix w)⁻¹).1)) (seriesOperator hN K w u) +
          (K * b) • seriesOperator hN K w u := by
  induction w with
  | nil =>
    refine ⟨0, fun K u => ?_⟩
    rw [show (seriesMatrix ([] : List (SeriesFactor N))).1 = 1 from rfl, eulerMatrix_one, zero_mul,
      mul_zero, map_zero, LinearMap.zero_apply, add_zero, mul_zero, zero_smul, add_zero]
    rfl
  | cons f w ih =>
    obtain ⟨b, hb⟩ := ih
    have hM : seriesMatrix (f :: w) =
        SpecialLinearGroup.transvection f.1.2 f.2 * seriesMatrix w := by
      rw [seriesMatrix, List.map_cons, List.prod_cons]
      rfl
    rw [hM, scalar_mul_eulerMatrix_mul_inv]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = Matrix.scalar (Fin N) (HahnSeries.single (-1) 1 * ℓ) *
      (eulerMatrix (seriesMatrix w).1 * ((seriesMatrix w)⁻¹).1) := ⟨_, rfl⟩
    rw [← hY] at hb ⊢
    refine ⟨b + conjugationResidue (SpecialLinearGroup.transvection f.1.2 f.2) Y, fun K u => ?_⟩
    have hD := exists_vacuumRep_pow_eq_zero hN K f.1.2 f.2
    have h1 := apply_flow hD (vectorFieldOperator_loop hN K ℓ f.2 _) (by
      rw [← matrixAction_single f.1.2, ← matrixAction_single f.1.2]
      exact matrixAction_single_commute f.1.2 _ _) 1 (seriesOperator hN K w u)
    have h2 := apply_matrixAction (isLoopOperator_transvection f.1.2 f.2 hD) Y
      (seriesOperator hN K w u)
    have hflow : ∀ v, flow hD 1 v = End.locExpEquiv _ hD v := fun v =>
      LinearMap.congr_fun (locExp_congr (one_smul ℂ _) _ hD) v
    rw [one_smul, hflow, hflow, hb, map_add, map_add, map_smul, h2] at h1
    refine h1.trans ?_
    rw [map_add, LinearMap.add_apply, mul_add, add_smul, matrixAction_single f.1.2]
    have key : ∀ a b c d e : vacuumModule hN K, a + (b + c) + d + e = a + (e + b) + (d + c) :=
      fun a b c d e => by abel
    exact key _ _ _ _ _

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {n : WithTop ℕ∞} {J : Set T} {t e : T}
  {K : ℕ}

/-- Moving loops of matrices take vectors to families of finite type. -/
theorem matrixAction_mem_finiteFamilies [NeZero N]
    {Y : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hY : IsMatrixFamily n J Y)
    (u : vacuumModule hN K) :
    (fun s => matrixAction (vacuumRep hN K) (Y s) u) ∈ finiteFamilies (vacuumModule hN K) n J := by
  have h1 : (fun s => matrixAction (vacuumRep hN K) (Y s) u) = ∑ i, ∑ j, fun s =>
      (vacuumRep hN K).toLieHom (loop _ _ (Y s i j ⊗ₜ slProjection (Matrix.single i j 1))) u := by
    funext s
    rw [matrixAction, LinearMap.comp_apply, matrixLoop_apply]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  rw [h1]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  obtain ⟨m, hm⟩ := isSmoothModule_slRep hN (w := vacuumWeight hN K) u
  obtain ⟨b, hb⟩ := (hY i j).2
  have h2 : (fun s => (vacuumRep hN K).toLieHom
      (loop _ _ (Y s i j ⊗ₜ slProjection (Matrix.single i j 1))) u) = ∑ k ∈ Finset.Icc b m, fun s =>
        (Y s i j).coeff k • modeMap (vacuumRep hN K) k (slProjection (Matrix.single i j 1)) u := by
    funext s
    rw [AffineLaurent.loop_apply_eq_sum (vacuumRep hN K) (fun d hd => hm d _ hd) (hb s) (hi := m)
      (by omega), Finset.sum_apply]
  rw [h2]
  exact sum_mem fun k _ => smul_mem_finiteFamilies ((hY i j).1 k) _

/-- **Operators over moving loops.**  When they move the vacuum vector in a family of finite type,
with the action of the logarithmic derivative of the loop and a scalar for derivative, they do so
with every vector. -/
theorem hasWeakLineDerivAt_of_apply_matrixAction [NeZero N] (hJ : IsOpen J) (hn : n ≠ 0)
    (ht : t ∈ J) {M : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    (hM : IsMatrixFamily n J fun s => (M s).1) {M' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hM' : HasMatrixDerivAt (fun s => (M s).1) M' t e)
    {Θ : T → End ℂ (vacuumModule hN K)}
    (hΘ : ∀ s X u, Θ s (matrixAction (vacuumRep hN K) X u) =
      matrixAction (vacuumRep hN K) ((M s).1 * X * ((M s)⁻¹).1) (Θ s u) +
        (K * conjugationResidue (M s) X) • Θ s u) {b : ℂ}
    (h0 : (fun s => Θ s (slHighestVector hN (vacuumWeight hN K))) ∈
      finiteFamilies (vacuumModule hN K) n J)
    (h1 : HasWeakLineDerivAt (fun s => Θ s (slHighestVector hN (vacuumWeight hN K)))
      (matrixAction (vacuumRep hN K) (M' * ((M t)⁻¹).1)
        (Θ t (slHighestVector hN (vacuumWeight hN K))) +
          b • Θ t (slHighestVector hN (vacuumWeight hN K))) t e) (u : vacuumModule hN K) :
    (fun s => Θ s u) ∈ finiteFamilies (vacuumModule hN K) n J ∧ HasWeakLineDerivAt (fun s => Θ s u)
      (matrixAction (vacuumRep hN K) (M' * ((M t)⁻¹).1) (Θ t u) + b • Θ t u) t e := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M' * ((M t)⁻¹).1 := ⟨_, rfl⟩
  rw [← hY] at h1 ⊢
  let S : Submodule ℂ (vacuumModule hN K) :=
    { carrier := {u | (fun s => Θ s u) ∈ finiteFamilies (vacuumModule hN K) n J ∧
        HasWeakLineDerivAt (fun s => Θ s u)
          (matrixAction (vacuumRep hN K) Y (Θ t u) + b • Θ t u) t e}
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, map_add] at hu hv ⊢
        refine ⟨add_mem hu.1 hv.1, ?_⟩
        rw [smul_add, add_add_add_comm]
        exact hu.2.add hv.2
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, smul_zero, add_zero]
        exact ⟨zero_mem _, hasWeakLineDerivAt_const 0 t e⟩
      smul_mem' := fun a u hu => by
        simp only [Set.mem_ofPred_eq, map_smul] at hu ⊢
        refine ⟨Submodule.smul_mem _ a hu.1, ?_⟩
        rw [smul_comm b, ← smul_add]
        exact hu.2.smul a }
  suffices h : S = ⊤ from (h ▸ Submodule.mem_top : u ∈ S)
  refine slRep_eq_top_of_mem hN _ S ⟨h0, h1⟩ fun z v hv =>
    apply_mem_of_loop_apply_mem (vacuumRep hN K) (fun f x v hv => ?_) z hv
  obtain ⟨X, hX, hXx⟩ : ∃ X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), X.trace = 0 ∧
      (vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) = matrixAction (vacuumRep hN K) X := by
    refine ⟨x.1.map fun a => a • f, ?_, ?_⟩
    · change ∑ i, x.1 i i • f = 0
      rw [← Finset.sum_smul, show ∑ i, x.1 i i = 0 from (x.2 : x.1.trace = 0), zero_smul]
    · rw [← matrixLoop_map]
      rfl
  have h2 := fun s => hΘ s X v
  have h3 := (hM.mul (isMatrixFamily_const X)).mul hM.inv
  have h4 := (hM'.mul hM (isMatrixFamily_const X) (hasMatrixDerivAt_const X t e)).mul
    (hM.mul (isMatrixFamily_const X)) hM.inv (hM'.inv hJ hn ht hM)
  have h5 := contDiffOn_conjugationResidue hM X
  have h6 := hasLineDerivAt_conjugationResidue hJ hn ht hM hM' X
  rw [hXx]
  refine ⟨?_, fun φ => ?_⟩
  · simp only [h2]
    exact add_mem (operator_mem_finiteFamilies
      (T := fun s => matrixAction (vacuumRep hN K) ((M s).1 * X * ((M s)⁻¹).1))
      (fun v => matrixAction_mem_finiteFamilies hN h3 v) hv.1)
        (funSmul_mem_finiteFamilies (contDiffOn_const.mul h5) hv.1)
  · have h7 := hasLineDerivAt_apply_family hJ hn (φ := fun s => φ ∘ₗ
      matrixAction (vacuumRep hN K) ((M s).1 * X * ((M s)⁻¹).1)) ht
        (fun v => hasLineDerivAt_matrixAction hN h3 h4 v φ) hv.1 hv.2
    have h8 := HasDerivAt.fun_add h7 (HasDerivAt.fun_mul (HasDerivAt.const_mul (K : ℂ) h6) (hv.2 φ))
    simp only [h2, map_add φ, map_smul φ, smul_eq_mul]
    refine (congrArg (HasDerivAt _ · 0) ?_).mp h8
    have h9 : ((M t)⁻¹).1 * (M t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (M t))
    have h10 : (M' * X + (M t).1 * 0) * ((M t)⁻¹).1 +
        (M t).1 * X * -(((M t)⁻¹).1 * M' * ((M t)⁻¹).1) =
          Y * ((M t).1 * X * ((M t)⁻¹).1) - (M t).1 * X * ((M t)⁻¹).1 * Y := by
      rw [mul_zero, add_zero, Matrix.mul_neg, ← sub_eq_add_neg, hY,
        show M' * ((M t)⁻¹).1 * ((M t).1 * X * ((M t)⁻¹).1) =
          M' * (((M t)⁻¹).1 * (M t).1) * X * ((M t)⁻¹).1 by simp only [mul_assoc], h9, mul_one]
      simp only [mul_assoc]
    have h11 : ((M t).1 * X * ((M t)⁻¹).1).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, h9, one_mul, hX]
    have h12 := congrArg φ (LinearMap.congr_fun (matrixAction_commutator (vacuumRep hN K) Y
      ((M t).1 * X * ((M t)⁻¹).1)) (Θ t v))
    rw [h10, ← hY]
    rw [h11, map_zero, mul_zero, sub_zero] at h12
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.one_apply, map_sub φ, map_add φ, map_smul φ, smul_eq_mul, LinearMap.comp_apply,
      map_add, map_smul, zero_smul, add_zero] at h12 ⊢
    linear_combination -h12

end LaszloHitchin
