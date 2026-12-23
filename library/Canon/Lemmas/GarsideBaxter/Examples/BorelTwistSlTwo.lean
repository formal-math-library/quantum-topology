/-
Rescaling k in relations of the Borel algebra of sl(2).
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.GarsideBaxter.Examples.TruncatedVerma
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Relations of the Borel algebra of `sl(2)` after rescaling `k`

A word in `k^{±1}`, `e`, `e_0` that vanishes in the Borel algebra acts as `0` on the products of
two truncated Verma modules.  Its action is polynomial in the parameter of the first factor; at
the value `0` the top vector of that factor is killed by `e` and `e_0` and only rescales `k`.  So
the word with `k` rescaled by any power of `v` kills every truncated Verma module.

## Main definitions

* `GarsideBaxter.SlTwo.borelWord`, `affineWord`: the values of the words;
* `GarsideBaxter.SlTwo.twist`: the rescaling of `k`.
-/

open QuantumGroup QuantumGroup.QuantumAffine TensorProduct

namespace GarsideBaxter.SlTwo

open QuantumGroup.CartanDatum (slTwo)

/-- The generators `k^{±1}`, `e`, `e_0` of the Borel algebra of `sl(2)`. -/
inductive Letter
  | k (s : ℤˣ)
  | e
  | eZero

variable (q : ℂˣ)

/-- A generator in the quantum affine algebra. -/
noncomputable def affineLetter : Letter → QuantumAffine slTwo q
  | .k s => QuantumAffine.k slTwo q s 0
  | .e => x slTwo q 1 0 0
  | .eZero => eZero slTwo q [] 0

/-- A generator lies in the Borel algebra. -/
theorem toLoop_affineLetter_mem (x : Letter) :
    toLoop slTwo q (affineLetter q x) ∈ borel slTwo q := by
  cases x with
  | k s => exact (Borel.k slTwo q s 0).2
  | e => exact (Borel.e slTwo q 0).2
  | eZero => exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))

/-- A word in the quantum affine algebra. -/
noncomputable def affineWord : FreeAlgebra ℂ Letter →ₐ[ℂ] QuantumAffine slTwo q :=
  FreeAlgebra.lift ℂ (affineLetter q)

/-- A word in the Borel algebra. -/
noncomputable def borelWord : FreeAlgebra ℂ Letter →ₐ[ℂ] borel slTwo q :=
  FreeAlgebra.lift ℂ fun x => ⟨_, toLoop_affineLetter_mem q x⟩

/-- The two values of a word correspond. -/
theorem coe_borelWord (w : FreeAlgebra ℂ Letter) :
    (borelWord q w : QuantumLoop slTwo q) = toLoop slTwo q (affineWord q w) :=
  DFunLike.congr_fun (show (borel slTwo q).val.comp (borelWord q) =
      (toLoop slTwo q).comp (affineWord q) from
    FreeAlgebra.hom_ext (funext fun x => by simp [borelWord, affineWord])) w

/-- The generators generate. -/
theorem borelWord_surjective : Function.Surjective (borelWord q) := by
  intro b
  have hle : borel slTwo q ≤ ((borel slTwo q).val.comp (borelWord q)).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, h, rfl⟩)
    · exact ⟨FreeAlgebra.ι ℂ (.k s), by simp [borelWord, affineLetter, Fin.eq_zero i]⟩
    · exact ⟨FreeAlgebra.ι ℂ .e, by simp [borelWord, affineLetter, Fin.eq_zero i]⟩
    · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
      exact ⟨FreeAlgebra.ι ℂ .eZero, by simp [borelWord, affineLetter]⟩
  obtain ⟨w, hw⟩ := hle b.2
  exact ⟨w, Subtype.ext hw⟩

/-- The rescaling `k ↦ c k` of the words. -/
noncomputable def twist (c : ℂˣ) : FreeAlgebra ℂ Letter →ₐ[ℂ] FreeAlgebra ℂ Letter :=
  FreeAlgebra.lift ℂ fun
    | .k s => ((c ^ (s : ℤ) : ℂˣ) : ℂ) • FreeAlgebra.ι ℂ (.k s)
    | .e => FreeAlgebra.ι ℂ .e
    | .eZero => FreeAlgebra.ι ℂ .eZero

variable {q} (hv : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The values of `e` on the truncated modules do not depend on the parameter. -/
theorem truncRep_e (n : ℕ) (a : ℂˣ) :
    truncRep hv n a (x slTwo q 1 0 0) = truncRep hv n 1 (x slTwo q 1 0 0) := by
  refine LinearMap.ext fun f => ?_
  rw [← restrictFirst_extendFirst n f, truncRep_restrictFirst, truncRep_restrictFirst, x, freeX,
    vermaRep_mk_ι, vermaRep_mk_ι]
  funext i
  simp [vermaGen, vermaRaise]

/-- The values of `k` on the truncated modules do not depend on the parameter. -/
theorem truncRep_k (n : ℕ) (a : ℂˣ) (s : ℤˣ) :
    truncRep hv n a (QuantumAffine.k slTwo q s 0) =
      truncRep hv n 1 (QuantumAffine.k slTwo q s 0) := by
  refine LinearMap.ext fun f => ?_
  rw [← restrictFirst_extendFirst n f, truncRep_restrictFirst, truncRep_restrictFirst,
    QuantumAffine.k, freeK, vermaRep_mk_ι, vermaRep_mk_ι]
  funext i
  simp [vermaGen]

/-- The values of `e_0` are proportional to the parameter. -/
theorem truncRep_eZero (n : ℕ) (a : ℂˣ) :
    truncRep hv n a (eZero slTwo q [] 0) = (a : ℂ) • truncRep hv n 1 (eZero slTwo q [] 0) := by
  rw [eZero_slTwo, map_mul, map_mul, truncRep_k hv n a, ← smul_mul_assoc]
  congr 1
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.smul_apply, ← restrictFirst_extendFirst n f, truncRep_restrictFirst,
    truncRep_restrictFirst, x, freeX, vermaRep_mk_ι, vermaRep_mk_ι, ← map_smul]
  refine congrArg _ (funext fun i => ?_)
  rcases i with _ | i
  · simp [vermaGen, vermaLower]
  · simp [vermaGen, vermaLower, vermaPoint]
    ring

/-- The top vector is killed by `e` and is a weight vector. -/
theorem truncRep_top (n : ℕ) :
    truncRep hv n 1 (x slTwo q 1 0 0) (Pi.single 0 1) = 0 ∧
      ∀ s : ℤˣ, truncRep hv n 1 (QuantumAffine.k slTwo q s 0) (Pi.single 0 1) =
        (((qPow slTwo q 0 ^ n) ^ (s : ℤ) : ℂˣ) : ℂ) • (Pi.single 0 1 : Fin (n + 1) → ℂ) := by
  refine ⟨?_, fun s => ?_⟩
  · have h : (Pi.single 0 1 : Fin (n + 1) → ℂ) = restrictFirst n (Pi.single 0 1) := by
      funext j
      rcases j with ⟨_ | j, hj⟩ <;> simp
    rw [h, truncRep_restrictFirst, x, freeX, vermaRep_mk_ι]
    funext i
    simp [vermaGen, vermaRaise]
  · rw [truncRep_k_single]
    simp

/-- The element `k_θ⁻¹` of `sl(2)` is `k⁻¹`. -/
theorem kTheta_slTwo (s : ℤˣ) :
    kTheta slTwo q [] 0 s = QuantumAffine.k slTwo q s 0 := by
  have h : (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
      (s : ℤ) * pathSum [] 0 y) = Finsupp.single 0 (s : ℤ) := by
    refine Finsupp.ext fun y => ?_
    simp [pathSum, Fin.eq_zero y]
  rw [kTheta, h, kMonomial_single]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Units.val_one, zpow_one]; rfl
  · rw [Units.val_neg, Units.val_one, zpow_neg_one]; rfl

/-- The Cartan datum of `sl(2)` is indecomposable. -/
theorem slTwo_isIndecomposable : slTwo.IsIndecomposable :=
  ⟨⟨0⟩, fun _ hS _ => Finset.eq_univ_iff_forall.2 fun i => by
    obtain ⟨j, hj⟩ := hS
    rwa [Subsingleton.elim i j]⟩

/-- The linear coordinate of the parameter on a product of two truncated modules. -/
noncomputable def paramOp (l n : ℕ) (a : ℂˣ) :
    Letter → Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ))
  | .k _ => 0
  | .e => 0
  | .eZero => TensorProduct.map (truncRep hv l 1 (eZero slTwo q [] 0))
      (truncRep hv n a (QuantumAffine.k slTwo q (-1) 0))

/-- The value at the parameter `0` on a product of two truncated modules. -/
noncomputable def baseOp (l n : ℕ) (a : ℂˣ) :
    Letter → Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ))
  | .k s => TensorProduct.map (truncRep hv l 1 (QuantumAffine.k slTwo q s 0))
      (truncRep hv n a (QuantumAffine.k slTwo q s 0))
  | .e => TensorProduct.map (truncRep hv l 1 (x slTwo q 1 0 0))
      (truncRep hv n a (QuantumAffine.k slTwo q 1 0)) +
        TensorProduct.map LinearMap.id (truncRep hv n a (x slTwo q 1 0 0))
  | .eZero => TensorProduct.map LinearMap.id (truncRep hv n a (eZero slTwo q [] 0))

/-- The words act on the product of two truncated modules polynomially in the first parameter. -/
theorem exists_tensorRep (hq : ¬ IsOfFinOrder q) (l n : ℕ) (a a' : ℂˣ) :
    ∃ ρ : QuantumAffine slTwo q →ₐ[ℂ] Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ)),
      ρ (cHalf slTwo q 1) = 1 ∧ ∀ y, ρ (affineLetter q y) =
        baseOp hv l n a y + (a' : ℂ) • paramOp hv l n a y := by
  obtain ⟨ρ, p, j, hρ⟩ := exists_isTensorAction (C := slTwo) (CartanDatum.isFiniteType_typeA 1)
    slTwo_isIndecomposable hq (truncModule hv l a') (truncModule hv n a)
  obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo hρ.path
  let Φ := TensorProduct.congr (RepModule.of (truncRep hv l a')) (RepModule.of (truncRep hv n a))
  refine ⟨(Φ.symm.conjAlgEquiv ℂ).toAlgHom.comp ρ, ?_, fun y => ?_⟩
  · exact (congrArg (Φ.symm.conjAlgEquiv ℂ) hρ.central).trans (map_one _)
  refine TensorProduct.ext' fun f g => ?_
  change Φ.symm (ρ (affineLetter q y) (Φ (f ⊗ₜ g))) = _
  rw [show Φ (f ⊗ₜ g) = RepModule.of (truncRep hv l a') f ⊗ₜ[ℂ]
    RepModule.of (truncRep hv n a) g from rfl]
  cases y with
  | k s =>
    refine (congrArg Φ.symm (LinearMap.congr_fun (hρ.kk s 0) _)).trans ?_
    change (truncRep hv l a' _ f) ⊗ₜ[ℂ] (truncRep hv n a _ g) = _
    simp [baseOp, paramOp, truncRep_k hv l a']
  | e =>
    refine (congrArg Φ.symm (LinearMap.congr_fun (hρ.xPlus 0) _)).trans ?_
    refine (map_add Φ.symm _ _).trans ?_
    change (truncRep hv l a' _ f) ⊗ₜ[ℂ] (truncRep hv n a _ g) +
      f ⊗ₜ[ℂ] (truncRep hv n a _ g) = _
    simp [baseOp, paramOp, truncRep_e hv l a']
  | eZero =>
    refine (congrArg Φ.symm (LinearMap.congr_fun hρ.eZero _)).trans ?_
    refine (map_add Φ.symm _ _).trans ?_
    change (truncRep hv l a' _ f) ⊗ₜ[ℂ] (truncRep hv n a (kTheta slTwo q [] 0 (-1)) g) +
      f ⊗ₜ[ℂ] (truncRep hv n a _ g) = _
    simp [baseOp, paramOp, truncRep_eZero hv l a', kTheta_slTwo, smul_tmul', add_comm]

/-- Evaluation of a polynomial with coefficients in an algebra at a scalar. -/
noncomputable def evalScalar {A : Type*} [Semiring A] [Algebra ℂ A] (c : ℂ) :
    Polynomial A →ₐ[ℂ] A :=
  Polynomial.eval₂AlgHom (AlgHom.id ℂ A) (algebraMap ℂ A c)
    fun b => (Algebra.commutes c b).symm

/-- A polynomial with coefficients operators vanishing at all nonzero scalars is zero at `0`. -/
theorem evalScalar_zero_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : Polynomial (Module.End ℂ V)) (h : ∀ c : ℂˣ, evalScalar (c : ℂ) p = 0) :
    evalScalar 0 p = 0 := by
  refine LinearMap.ext fun z => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  set P : Polynomial ℂ := ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial i (φ (p.coeff i z))
  have hP : ∀ c : ℂ, φ (evalScalar c p z) = P.eval c := by
    intro c
    rw [show evalScalar c p = Polynomial.eval₂ (RingHom.id _)
      (algebraMap ℂ (Module.End ℂ V) c) p from rfl, Polynomial.eval₂_eq_sum_range,
      LinearMap.sum_apply, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, RingHom.id_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, map_smul, Polynomial.eval_monomial, smul_eq_mul, mul_comm]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun c (hc : c ≠ 0) => by
      change P.eval c = 0
      rw [← hP, ← Units.val_mk0 hc, h, LinearMap.zero_apply, map_zero])
  rw [hP, hP0, Polynomial.eval_zero]

/-- A vanishing word with `k` rescaled by a power of `v` kills the truncated Verma modules. -/
theorem truncRep_twist_eq_zero (hq : ¬ IsOfFinOrder q) {w : FreeAlgebra ℂ Letter}
    (hw : borelWord q w = 0) (l n : ℕ) (a : ℂˣ) :
    truncRep hv n a (affineWord q (twist (qPow slTwo q 0 ^ l) w)) = 0 := by
  set P : FreeAlgebra ℂ Letter →ₐ[ℂ]
      Polynomial (Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ))) :=
    FreeAlgebra.lift ℂ fun y =>
      Polynomial.C (baseOp hv l n a y) + Polynomial.C (paramOp hv l n a y) * Polynomial.X
  have hP : ∀ (c : ℂ) y, evalScalar c (P (FreeAlgebra.ι ℂ y)) =
      baseOp hv l n a y + c • paramOp hv l n a y := by
    intro c y
    simp only [P, FreeAlgebra.lift_ι_apply, map_add, map_mul]
    simp [evalScalar, Polynomial.eval₂AlgHom, Algebra.smul_def,
      (Algebra.commutes c (paramOp hv l n a y))]
  have h0 : evalScalar (A := Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ))) 0
      (P w) = 0 := by
    refine evalScalar_zero_eq_zero _ fun c => ?_
    obtain ⟨ρ, hρc, hρ⟩ := exists_tensorRep hv hq l n a c
    have hcomp : (evalScalar (c : ℂ)).comp P = ρ.comp (affineWord q) :=
      FreeAlgebra.hom_ext (funext fun y => by simp [hP, hρ, affineWord])
    refine (DFunLike.congr_fun hcomp w).trans ?_
    let ρ' : QuantumLoop slTwo q →ₐ[ℂ] Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ)) :=
      RingQuot.liftAlgHom ℂ ⟨ρ, by rintro _ _ ⟨rfl, rfl⟩; rw [hρc, map_one]⟩
    have hρ' : ∀ u, ρ' (toLoop slTwo q u) = ρ u := RingQuot.liftAlgHom_mkAlgHom_apply _ _ _
    rw [AlgHom.comp_apply, ← hρ', ← coe_borelWord, hw, ZeroMemClass.coe_zero, map_zero]
  set top : Fin (l + 1) → ℂ := Pi.single 0 1
  set ι₀ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ)) :=
    TensorProduct.mk ℂ _ _ top
  set T := ((truncRep hv n a).comp (affineWord q)).comp (twist (qPow slTwo q 0 ^ l))
  have hint : ∀ w g, evalScalar (A := Module.End ℂ ((Fin (l + 1) → ℂ) ⊗[ℂ] (Fin (n + 1) → ℂ))) 0
      (P w) (ι₀ g) = ι₀ (T w g) := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 r => intro g; simp [Algebra.algebraMap_eq_smul_one]
    | add w w' hw hw' => intro g; simp [hw, hw']
    | mul w w' hw hw' => intro g; simp [hw, hw']
    | grade1 y =>
      intro g
      rw [hP, zero_smul, add_zero]
      cases y <;>
        simp [baseOp, ι₀, T, top, twist, affineWord, affineLetter, (truncRep_top hv l).1,
          (truncRep_top hv l).2, TensorProduct.mk_apply, TensorProduct.smul_tmul]
  refine LinearMap.ext fun g => ?_
  have h1 := hint w g
  rw [h0, LinearMap.zero_apply] at h1
  have h2 := congrArg (fun z => TensorProduct.lid ℂ _
    (TensorProduct.map (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (l + 1) => ℂ) 0)
      LinearMap.id z)) h1
  simpa [ι₀, T, top] using h2.symm

end GarsideBaxter.SlTwo
