/-
Torsion classes of degree one and extensions of algebraically closed fields.
-/
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Canon.Lemmas.GeometricCanonicalBasis.CurveLine
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.ConstantCurve
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.CurveClass
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.BaseChange

/-!
# Rigidity of torsion classes of degree one

Let `K` be an algebraically closed extension of an algebraically closed field `k`. For every algebra
`D` over `k`, the classes of `H¹(D ⊗ K, μ_N)` come from `H¹(D, μ_N)`. In the case of transcendence
degree one, such a class is defined over an affine curve, and its restrictions to two points of the
curve with values in `K` agree: to the generic one and to one defined over `k`.

## Main results

* `isTorsionBoundary_map_sub_map_of_isCurveField`: the restrictions to two points of a curve.
* `isTorsionSurjective_includeRight`: rigidity.
-/

universe u v

open Polynomial TensorProduct StatementNotions.EtaleCohomology CategoryTheory
open Algebra.TensorProduct (lift includeLeft includeRight)

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The algebraic closure of a subring of an algebraically closed field. -/
theorem exists_isAlgClosed_isAlgebraic (R K : Type u) [CommRing R] [IsDomain R] [Field K]
    [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra R F) (_ : Algebra F K), IsAlgClosed F ∧
      FaithfulSMul R F ∧ Algebra.IsAlgebraic R F ∧ IsScalarTower R F K := by
  let := FractionRing.liftAlgebra R K
  let f : AlgebraicClosure (FractionRing R) →ₐ[FractionRing R] K := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have : IsScalarTower (FractionRing R) (AlgebraicClosure (FractionRing R)) K :=
    .of_algebraMap_eq' f.comp_algebraMap.symm
  refine ⟨AlgebraicClosure (FractionRing R), inferInstance, inferInstance, inferInstance,
    inferInstance, .trans R (FractionRing R) _, ?_, .to₁₃₄ R (FractionRing R) _ K⟩
  exact (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).2 inferInstance

/-- Torsion cocycles over `D ⊗ K` come from finitely generated subalgebras of `K`. -/
theorem exists_subalgebra_torsion_cocycle {k : Type u} [CommRing k] (J : FlasqueComplex.{u, v} k)
    {K D : Type u} [CommRing K] [Algebra k K] [CommRing D] [Algebra k D] {n N : ℕ}
    {x : J.obj n (D ⊗[k] K)} (hNx : N • x = 0) (hx : J.d n _ x = 0) :
    ∃ (R : Subalgebra k K) (y : J.obj n (D ⊗[k] R)), R.FG ∧ N • y = 0 ∧ J.d n _ y = 0 ∧
      J.map n (Algebra.TensorProduct.map (AlgHom.id k D) R.val) y = x := by
  have hK (A : CommAlgCat.{u} k) :
      ObjectProperty.ind.{u} (fun A : CommAlgCat.{u} k => Algebra.FiniteType k A) A :=
    ⟨ReducedPoints.FGSubalgebra A, inferInstance, inferInstance,
      ⟨_, _, ReducedPoints.isColimitCocone A⟩, ReducedPoints.finiteType_diagram A⟩
  obtain ⟨E, f, y, hE, hNy, hy, rfl⟩ := J.exists_torsion_cocycle_of_ind (A' := D) (hK _) hNx hx
  refine ⟨f.range, J.map n (Algebra.TensorProduct.map (AlgHom.id k D) f.rangeRestrict) y,
    (Subalgebra.fg_iff_finiteType _).2 (.of_surjective f.rangeRestrict f.rangeRestrict_surjective),
    by rw [← map_nsmul, hNy, map_zero], by rw [J.d_map, hy, map_zero], ?_⟩
  rw [← J.map_comp, ← Algebra.TensorProduct.map_comp]
  rfl

/-- A class of degree one on a curve has the same restriction to any two points with values in an
algebraically closed field. -/
theorem isTorsionBoundary_map_sub_map_of_isCurveField {k : Type u} [Field k] [IsAlgClosed k]
    (J : UnitsResolution.{u, v} k) {N : ℕ} (hN : (N : k) ≠ 0) {R K D : Type u} [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [CurveField.IsCurveField k (FractionRing R)] [Field K] [IsAlgClosed K] [Algebra k K]
    [CommRing D] [Algebra k D] (a b : R →ₐ[k] K) {x : J.obj 1 (D ⊗[k] R)} (hNx : N • x = 0)
    (hx : J.d 1 _ x = 0) : J.IsTorsionBoundary N 1
      (J.map 1 (Algebra.TensorProduct.map (AlgHom.id k D) a) x -
        J.map 1 (Algebra.TensorProduct.map (AlgHom.id k D) b) x) := by
  obtain rfl | hab := eq_or_ne a b
  · rw [sub_self]
    exact .zero
  have := isDomain_tensorProduct k K R
  have := isCurveField_fractionRing_tensorProduct k K R
  have hNK : (N : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (_root_.map_ne_zero _).2 hN
  let p (a : R →ₐ[k] K) : K ⊗[k] R →ₐ[K] K := lift (AlgHom.id K K) a fun _ _ => .all _ _
  have hp : p a ≠ p b := fun h => hab <| AlgHom.ext fun r => by
    simpa [p] using congr($h (1 ⊗ₜ r))
  obtain ⟨R₁, _, _, _, _, _, _, φ, z₀, z₁, h₀, h₁, hX₀, hX₁, hz⟩ :=
    CurveLine.exists_cover_norm (FractionRing (K ⊗[k] R)) hNK hp
  let v : D ⊗[k] R →ₐ[k] (K ⊗[k] D) ⊗[K] R₁ := lift
    ((includeLeft : K ⊗[k] D →ₐ[k] (K ⊗[k] D) ⊗[K] R₁).comp includeRight)
    (((includeRight.comp φ : K ⊗[k] R →ₐ[K] (K ⊗[k] D) ⊗[K] R₁).restrictScalars k).comp
      includeRight) fun _ _ => .all _ _
  obtain ⟨w, hw⟩ := exists_isTorsionBoundary_sub_map (J.restrictScalars K) hNK (R := R₁)
    (D := K ⊗[k] D) (x := (J.valueEquiv K _ 1).symm (J.map 1 v x))
    (by rw [← map_nsmul, ← map_nsmul, hNx, map_zero, map_zero])
    ((J.valueEquiv K _ 2).injective (by simp [J.d_map, hx]))
  have h := J.isTorsionBoundary_valueEquiv <| sub_sub_sub_cancel_left _ _ w ▸
    (hw z₁ fun E _ _ _ _ ht g hg ζ hζ => (hz E g ζ hζ).2 (by simpa [hX₁] using ht X) hg).sub
      (hw z₀ fun E _ _ _ _ ht g hg ζ hζ => (hz E g ζ hζ).1 (by simpa [hX₀] using ht X) hg)
  let c : K ⊗[k] D →ₐ[k] D ⊗[k] K := (Algebra.TensorProduct.comm k K D).toAlgHom
  have hc {a : R →ₐ[k] K} {z : R₁ →ₐ[K] K} (hz : z.comp φ = p a) : c.comp
      (((lift (AlgHom.id K (K ⊗[k] D)) ((Algebra.ofId K _).comp z)
        fun _ _ => .all _ _).restrictScalars k).comp v) =
      Algebra.TensorProduct.map (AlgHom.id k D) a := Algebra.TensorProduct.ext' fun d r => by
    have hr : z (φ (1 ⊗ₜ r)) = a r := by simpa [p] using congr($hz (1 ⊗ₜ r))
    simp [c, v, hr]
  replace h := h.map c
  rwa [map_sub, J.valueEquiv_map, J.valueEquiv_map, AddEquiv.apply_symm_apply, ← J.map_comp,
    ← J.map_comp, map_sub, ← J.map_comp, ← J.map_comp, hc h₀, hc h₁] at h

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) (K D : Type u) [Field K] [IsAlgClosed K] [Algebra k K] [CommRing D]
  [Algebra k D]

include hN

/-- Extension of scalars to an algebraically closed field of transcendence degree at most one does
not change torsion classes of degree one. -/
theorem isTorsionSurjective_includeLeft_of_trdeg_le_one (hK : Algebra.trdeg k K ≤ 1) :
    J.IsTorsionSurjective N 1 (includeLeft : D →ₐ[k] D ⊗[k] K) := by
  by_cases hkK : Algebra.IsAlgebraic k K
  · let e := AlgEquiv.ofBijective (Algebra.ofId k K) IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine FlasqueComplex.isTorsionSurjective_of_comp_eq_id (g := lift (AlgHom.id k D)
      ((Algebra.ofId k D).comp e.symm.toAlgHom) fun _ _ => .all _ _) <|
      Algebra.TensorProduct.ext' fun d a => ?_
    obtain ⟨a, rfl⟩ := e.surjective a
    trans (a • d) ⊗ₜ 1
    · simp [Algebra.smul_def, mul_comm]
    · rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
  classical
  intro x hNx hx
  obtain ⟨t, ht⟩ := Algebra.transcendental_iff_not_isAlgebraic.2 hkK
  obtain ⟨_, y, ⟨s, rfl⟩, hNy, hy, rfl⟩ :=
    exists_subalgebra_torsion_cocycle J.toFlasqueComplex hNx hx
  let R := Algebra.adjoin k (insert t s : Set K)
  have hR : Algebra.adjoin k (s : Set K) ≤ R := Algebra.adjoin_mono (Set.subset_insert t _)
  have htR : t ∈ R := Algebra.subset_adjoin (Set.mem_insert t _)
  have : Algebra.FiniteType k R :=
    R.fg_iff_finiteType.1 ⟨insert t s, by rw [Finset.coe_insert]⟩
  have : CurveField.IsCurveField k (FractionRing R) :=
    { Algebra.EssFiniteType.comp k R (FractionRing R) with
      trdeg_eq_one := le_antisymm ((trdeg_le_of_injective (IsFractionRing.liftAlgHom
          (g := R.val) Subtype.val_injective) (RingHom.injective _)).trans hK) <|
        Cardinal.one_le_iff_pos.2 <|
        have : Algebra.Transcendental k (FractionRing R) := ⟨algebraMap R _ ⟨t, htR⟩,
          (transcendental_algebraMap_iff (IsFractionRing.injective R _)).2
            ((transcendental_algebraMap_iff (A := K) Subtype.val_injective).1 ht)⟩
        trdeg_pos _ _ }
  obtain ⟨A, φ, hA, -⟩ := CurveField.Descent.exists_algHom_ne_zero k (insert t s) ∅ (by simp)
  let η : R →ₐ[k] k :=
    φ.comp (Subalgebra.inclusion (Algebra.adjoin_le fun a ha => hA a (by simpa using ha)))
  have h := isTorsionBoundary_map_sub_map_of_isCurveField J hN (D := D) R.val
    ((Algebra.ofId k K).comp η)
    (x := J.map 1 (Algebra.TensorProduct.map (AlgHom.id k D) (Subalgebra.inclusion hR)) y)
    (by rw [← map_nsmul, hNy, map_zero]) (by rw [J.d_map, hy, map_zero])
  let q : D ⊗[k] R →ₐ[k] D := lift (AlgHom.id k D) ((Algebra.ofId k D).comp η) fun _ _ => .all _ _
  refine ⟨J.map 1 (q.comp (Algebra.TensorProduct.map (AlgHom.id k D) (Subalgebra.inclusion hR))) y,
    by rw [← map_nsmul, hNy, map_zero], by rw [J.d_map, hy, map_zero], ?_⟩
  have hq : Algebra.TensorProduct.map (AlgHom.id k D) ((Algebra.ofId k K).comp η) =
      includeLeft.comp q := Algebra.TensorProduct.ext' fun d r => by
    trans (η r • d) ⊗ₜ 1
    · rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    · simp [q, Algebra.smul_def, mul_comm]
  rw [hq, ← J.map_comp, ← J.map_comp, AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp] at h
  rwa [← J.map_comp]

/-- The same statement for the other order of the factors. -/
theorem isTorsionSurjective_includeRight_of_trdeg_le_one (hK : Algebra.trdeg k K ≤ 1) :
    J.IsTorsionSurjective N 1 (includeRight : D →ₐ[k] K ⊗[k] D) := by
  let c := Algebra.TensorProduct.comm k D K
  have h := (FlasqueComplex.isTorsionSurjective_of_comp_eq_id (J := J.toFlasqueComplex) (N := N)
    (n := 1) c.comp_symm).comp (isTorsionSurjective_includeLeft_of_trdeg_le_one J hN K D hK)
  rwa [show c.toAlgHom.comp includeLeft = includeRight from AlgHom.ext fun d => by simp [c]] at h

omit hN in
/-- Extension of scalars to an algebraically closed field of finite transcendence degree does not
change torsion classes of degree one. -/
theorem isTorsionSurjective_includeRight_of_trdeg_le (n : ℕ) :
    ∀ {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) (_ : (N : k) ≠ 0)
      (K D : Type u) [Field K] [IsAlgClosed K] [Algebra k K] [CommRing D] [Algebra k D],
      Algebra.trdeg k K ≤ n → J.IsTorsionSurjective N 1 (includeRight : D →ₐ[k] K ⊗[k] D) := by
  induction n with
  | zero =>
    intro k _ _ J hN K D _ _ _ _ _ hK
    exact isTorsionSurjective_includeRight_of_trdeg_le_one J hN K D (hK.trans (by simp))
  | succ n ih =>
    intro k _ _ J hN K D _ _ _ _ _ hK
    by_cases hkK : Algebra.IsAlgebraic k K
    · exact isTorsionSurjective_includeRight_of_trdeg_le_one J hN K D (by simp [trdeg_eq_zero])
    obtain ⟨t, ht⟩ := Algebra.transcendental_iff_not_isAlgebraic.2 hkK
    let := (aeval (R := k) t).toRingHom.toAlgebra
    have : FaithfulSMul k[X] K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
    obtain ⟨F, _, _, _, _, _, _, _⟩ := exists_isAlgClosed_isAlgebraic k[X] K
    let := ((algebraMap k[X] F).comp C).toAlgebra
    have : IsScalarTower k k[X] F := .of_algebraMap_eq' rfl
    have : IsScalarTower k F K := .of_algebraMap_eq fun c =>
      (aeval_C t c).symm.trans (IsScalarTower.algebraMap_apply k[X] F K (C c))
    have hF : Algebra.trdeg k F = 1 := by
      rw [← trdeg_add_eq k k[X] (A := F), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
    have hFK : Algebra.trdeg F K ≤ n := by
      rwa [← trdeg_add_eq k F (A := K), hF, add_comm, Nat.cast_succ,
        Cardinal.add_one_le_add_one_iff] at hK
    have hNF : (N : F) ≠ 0 := by
      rw [← map_natCast (algebraMap k F)]
      exact (_root_.map_ne_zero _).2 hN
    let e := (Algebra.TensorProduct.cancelBaseChange k F F K D).restrictScalars k
    have h := ((FlasqueComplex.isTorsionSurjective_of_comp_eq_id (J := J.toFlasqueComplex) (N := N)
      (n := 1) e.comp_symm).comp (J.isTorsionSurjective_restrictScalars
        (ih (J.restrictScalars F) hNF K (F ⊗[k] D) hFK))).comp
      (isTorsionSurjective_includeRight_of_trdeg_le_one J hN F D hF.le)
    convert h using 1
    ext d
    simp [e]

/-- **Torsion classes of degree one are rigid**: extension of scalars from an algebraically closed
field to another one yields no new classes, for any algebra. -/
theorem isTorsionSurjective_includeRight :
    J.IsTorsionSurjective N 1 (includeRight : D →ₐ[k] K ⊗[k] D) := by
  intro x hNx hx
  let c := Algebra.TensorProduct.comm k K D
  obtain ⟨R, y, hR, hNy, hy, hyx⟩ := exists_subalgebra_torsion_cocycle J.toFlasqueComplex
    (x := J.map 1 c.toAlgHom x) (by rw [← map_nsmul, hNx, map_zero]) (by rw [J.d_map, hx, map_zero])
  have := R.fg_iff_finiteType.1 hR
  obtain ⟨F, _, _, _, _, _, _, _⟩ := exists_isAlgClosed_isAlgebraic R K
  let := ((algebraMap R F).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R F := .of_algebraMap_eq' rfl
  have : IsScalarTower k F K := .to₁₃₄ k R F K
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := R))
  have hF : Algebra.trdeg k F = n := by
    rw [← trdeg_add_eq k R (A := F), hn, trdeg_eq_zero, add_zero]
  let u : D ⊗[k] R →ₐ[k] F ⊗[k] D := (Algebra.TensorProduct.comm k D F).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k D) (IsScalarTower.toAlgHom k R F))
  obtain ⟨w, hNw, hw, h⟩ := isTorsionSurjective_includeRight_of_trdeg_le n J hN F D hF.le
    (J.map 1 u y) (by rw [← map_nsmul, hNy, map_zero]) (by rw [J.d_map, hy, map_zero])
  refine ⟨w, hNw, hw, ?_⟩
  let v := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F K) (AlgHom.id k D)
  have hu : v.comp u = c.symm.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k D) R.val) :=
    Algebra.TensorProduct.ext' fun d r => by simp [v, u, c, ← IsScalarTower.algebraMap_apply]
  have hx' : J.map 1 (v.comp u) y = x := by
    rw [hu, J.map_comp, hyx, ← J.map_comp]
    exact (congr_arg (fun f => J.map 1 f x) c.symm_comp).trans (J.map_id ..)
  have h' := h.map v
  rwa [map_sub, ← J.map_comp, ← J.map_comp, hx', show v.comp includeRight = includeRight from
    AlgHom.ext fun d => by simp [v]] at h'

end ComparisonTheorems.GeometricCanonicalBasis
