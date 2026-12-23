/-
Spectral flows of the extended Hessians of two bundles with parallel units.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.FlatField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Field

/-!
# Two bundles with parallel units

A parallel section of imaginary units splits the imaginary part of a bundle of quaternions into a
real line and a complex line.  For two such bundles the complex structures of the complex lines and
an exchange of the real lines are a complex structure of the sum, which commutes with the extended
Hessians.  So the sum of the spectral flows from operators that commute with a complex structure of
the directions is even.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsParallelUnit.even_add`: the theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Values

/-- The vector product `(a p - p a) / 2` of imaginary quaternions. -/
private def crossMap : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip).compr₂ ((2⁻¹ : ℝ) • LinearMap.id)

private theorem crossMap_apply (a p : ℍ[ℝ]) : crossMap a p = (2⁻¹ : ℝ) • (a * p - p * a) := rfl

/-- The map `p ↦ ⟨b, p⟩ a`. -/
private def exchangeMap (a b : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  (LinearMap.lsmul ℝ ℍ[ℝ]).flip a ∘ₗ innerₗ ℍ[ℝ] b

private theorem exchangeMap_apply (a b p : ℍ[ℝ]) : exchangeMap a b p = ⟪b, p⟫ • a := rfl

private theorem inner_crossMap (a p q : ℍ[ℝ]) : ⟪crossMap a p, q⟫ = ⟪p, (-crossMap a) q⟫ := by
  rw [LinearMap.neg_apply, crossMap_apply, crossMap_apply, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

private theorem inner_exchangeMap (a b p q : ℍ[ℝ]) :
    ⟪exchangeMap a b p, q⟫ = ⟪p, exchangeMap b a q⟫ := by
  rw [exchangeMap_apply, exchangeMap_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm b p, mul_comm]

variable {a b p : ℍ[ℝ]}

/-- The square of the vector product with an imaginary unit. -/
private theorem crossMap_crossMap (ha : a.re = 0) (ha' : ⟪a, a⟫ = 1) (hp : p.re = 0) :
    crossMap a (crossMap a p) = ⟪a, p⟫ • a - p := by
  have h : a * (a * p - p * a) - (a * p - p * a) * a = (4 : ℝ) • (⟪a, p⟫ • a - p) := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, ha, hp] at ha' ⊢
    ext <;> simp [ha, hp]
    · ring
    · linear_combination (-4 * p.imI) * ha'
    · linear_combination (-4 * p.imJ) * ha'
    · linear_combination (-4 * p.imK) * ha'
  rw [crossMap_apply a p, map_smul, crossMap_apply, h]
  module

private theorem crossMap_exchangeMap (a b p : ℍ[ℝ]) : crossMap a (exchangeMap a b p) = 0 := by
  rw [crossMap_apply, exchangeMap_apply, mul_smul_comm, smul_mul_assoc, sub_self, smul_zero]

private theorem exchangeMap_crossMap (a b p : ℍ[ℝ]) : exchangeMap a b (crossMap b p) = 0 := by
  rw [exchangeMap_apply, real_inner_comm, inner_crossMap, LinearMap.neg_apply, crossMap_apply,
    sub_self, smul_zero, neg_zero, inner_zero_right, zero_smul]

private theorem exchangeMap_exchangeMap (hb : ⟪b, b⟫ = 1) (a p : ℍ[ℝ]) :
    exchangeMap a b (exchangeMap b a p) = ⟪a, p⟫ • a := by
  rw [exchangeMap_apply, exchangeMap_apply, real_inner_smul_right, hb, mul_one]

/-- The left multiplications commute with the maps of the values. -/
private theorem fieldMap_pairMap (v : Fin 3 → ℝ) (L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    fieldMap v (pairMap L p) = pairMap L (fieldMap v p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · show (fieldMap v (pairMap L p)).fst = L (fieldMap v p).fst
    simp [fieldMap_fst, pairMap_snd]
  · show (fieldMap v (pairMap L p)).snd j = L ((fieldMap v p).snd j)
    simp [fieldMap_snd, pairMap_fst, pairMap_snd]

end Values

section Sum

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S']

/-- A matrix of linear maps. -/
private def matrixMap (P : End ℝ S) (Q : S' →ₗ[ℝ] S) (Q' : S →ₗ[ℝ] S') (P' : End ℝ S') :
    End ℝ (WithLp 2 (S × S')) :=
  (WithLp.linearEquiv 2 ℝ (S × S')).symm.conj
    ((P ∘ₗ .fst ℝ S S' + Q ∘ₗ .snd ℝ S S').prod (Q' ∘ₗ .fst ℝ S S' + P' ∘ₗ .snd ℝ S S'))

variable {P T : End ℝ S} {Q : S' →ₗ[ℝ] S} {Q' : S →ₗ[ℝ] S'} {P' T' : End ℝ S'}

private theorem matrixMap_apply (z : WithLp 2 (S × S')) : matrixMap P Q Q' P' z =
    WithLp.toLp 2 (P z.fst + Q z.snd, Q' z.fst + P' z.snd) := rfl

private theorem matrixMap_matrixMap (h1 : ∀ u, P (P u) + Q (Q' u) = -u)
    (h2 : ∀ w, P (Q w) + Q (P' w) = 0) (h3 : ∀ u, Q' (P u) + P' (Q' u) = 0)
    (h4 : ∀ w, Q' (Q w) + P' (P' w) = -w) (z : WithLp 2 (S × S')) :
    matrixMap P Q Q' P' (matrixMap P Q Q' P' z) = -z := by
  refine congrArg₂ (fun a b => WithLp.toLp 2 (a, b)) ?_ ?_
  · show P (P z.fst + Q z.snd) + Q (Q' z.fst + P' z.snd) = -z.fst
    rw [map_add, map_add, add_add_add_comm, h1, h2, add_zero]
  · show Q' (P z.fst + Q z.snd) + P' (Q' z.fst + P' z.snd) = -z.snd
    rw [map_add, map_add, add_add_add_comm, h3, h4, zero_add]

private theorem inner_matrixMap (hP : ∀ u v, ⟪P u, v⟫ = -⟪u, P v⟫)
    (hP' : ∀ u v, ⟪P' u, v⟫ = -⟪u, P' v⟫) (hQ : ∀ w u, ⟪Q w, u⟫ = -⟪w, Q' u⟫)
    (z w : WithLp 2 (S × S')) : ⟪matrixMap P Q Q' P' z, w⟫ = -⟪z, matrixMap P Q Q' P' w⟫ := by
  have hQ' (u : S) (w : S') : ⟪Q' u, w⟫ = -⟪u, Q w⟫ := by
    rw [real_inner_comm, ← neg_eq_iff_eq_neg.2 (hQ w u), real_inner_comm]
  show ⟪P z.fst + Q z.snd, w.fst⟫ + ⟪Q' z.fst + P' z.snd, w.snd⟫ =
    -(⟪z.fst, P w.fst + Q w.snd⟫ + ⟪z.snd, Q' w.fst + P' w.snd⟫)
  simp only [inner_add_left, inner_add_right, hP, hP', hQ, hQ']
  ring

private theorem matrixMap_comm (h1 : ∀ u, T (P u) = P (T u)) (h2 : ∀ w, T (Q w) = Q (T' w))
    (h3 : ∀ u, T' (Q' u) = Q' (T u)) (h4 : ∀ w, T' (P' w) = P' (T' w)) (z : WithLp 2 (S × S')) :
    WithLp.toLp 2 (T (matrixMap P Q Q' P' z).fst, T' (matrixMap P Q Q' P' z).snd) =
      matrixMap P Q Q' P' (WithLp.toLp 2 (T z.fst, T' z.snd)) := by
  refine congrArg₂ (fun a b => WithLp.toLp 2 (a, b)) ?_ ?_
  · exact (map_add T _ _).trans (congrArg₂ (· + ·) (h1 _) (h2 _))
  · exact (map_add T' _ _).trans (congrArg₂ (· + ·) (h3 _) (h4 _))

private theorem sub_smul_comm (h : ∀ w, T (Q w) = Q (T' w)) (γ : ℝ) (w : S') :
    (T - γ • LinearMap.id : End ℝ S) (Q w) = Q ((T' - γ • LinearMap.id : End ℝ S') w) := by
  simp [h]

end Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {F F' : QuaternionBundle T}
  {A A' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s s' : N → ℍ[ℝ]} {v : N → Fin 3 → ℝ}

/-- A parallel unit is parallel for the connection as the reference connection. -/
private theorem deriv_recentre_eq_zero (hA : F.forms.IsSmooth A) (hs : F.IsParallelUnit A s)
    (i : Fin 3) (x : N) : (F.recentre hA).deriv i s x = 0 := by
  rw [QuaternionBundle.deriv_recentre, ← QuaternionBundle.covForm_apply, hs.covForm_eq_zero]
  rfl

private theorem isFlatField_crossMap (hA : F.forms.IsSmooth A) (hs : F.IsParallelUnit A s) :
    IsFlatField (F.recentre hA).toMetricBundle (F.recentre hA).toMetricBundle
      fun x => crossMap (s x) :=
  (IsParallel.comp_pairing (F'' := (F.recentre hA).toMetricBundle)
    ⟨fun _ p => map_smul ((F.recentre hA).turn _ _) _ p,
      fun _ i p => map_smul ((F.recentre hA).form _ i _) _ p⟩
        (F.recentre hA).isParallelPairing_lie).isFlatField hs.isSmooth
          (deriv_recentre_eq_zero hA hs)

private theorem isFlatField_exchangeMap (hA : F.forms.IsSmooth A) (hs : F.IsParallelUnit A s)
    (hA' : F'.forms.IsSmooth A') (hs' : F'.IsParallelUnit A' s') :
    IsFlatField (F'.recentre hA').toMetricBundle (F.recentre hA).toMetricBundle
      fun x => exchangeMap (s x) (s' x) :=
  ((F.recentre hA).isParallelPairing_smul.flip.isFlatField hs.isSmooth
    (deriv_recentre_eq_zero hA hs)).comp
      ((F'.recentre hA').isParallelPairing_inner.isFlatField hs'.isSmooth
        (deriv_recentre_eq_zero hA' hs'))

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N]

section Maps

variable {P : End ℝ (SmoothSection F.imaginaryPairs)}
  {Q : SmoothSection F'.imaginaryPairs →ₗ[ℝ] SmoothSection F.imaginaryPairs}
  {Q' : SmoothSection F.imaginaryPairs →ₗ[ℝ] SmoothSection F'.imaginaryPairs}
  {P' : End ℝ (SmoothSection F'.imaginaryPairs)}
  (hP : ∀ u x, (P u x).1 = pairMap (crossMap (s x)) (u x).1)
  (hP' : ∀ u x, (P' u x).1 = pairMap (crossMap (s' x)) (u x).1)
  (hQ : ∀ u x, (Q u x).1 = pairMap (exchangeMap (s x) (s' x)) (u x).1)
  (hQ' : ∀ u x, (Q' u x).1 = pairMap (exchangeMap (s' x) (s x)) (u x).1)

include hP hQ hQ' in
private theorem turn_turn (hs : F.IsUnitSection s) (hs' : F'.IsUnitSection s')
    (u : SmoothSection F.imaginaryPairs) : P (P u) - Q (Q' u) = -u := by
  have h1 (x : N) : ⟪s x, s x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hs.norm_eq_one, one_pow]
  have h2 (x : N) : ⟪s' x, s' x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hs'.norm_eq_one, one_pow]
  have h3 (x : N) {p : ℍ[ℝ]} (hp : p.re = 0) : crossMap (s x) (crossMap (s x) p) -
      exchangeMap (s x) (s' x) (exchangeMap (s' x) (s x) p) = -p := by
    rw [crossMap_crossMap (hs.re_eq_zero x) (h1 x) hp, exchangeMap_exchangeMap (h2 x),
      sub_sub_cancel_left]
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  have h4 : (P (P u) x).1 - (Q (Q' u) x).1 = -(u x).1 := by
    rw [hP, hP, hQ, hQ']
    exact WithLp.ofLp_injective 2 (Prod.ext (h3 x (u x).2.1) (PiLp.ext fun i => h3 x ((u x).2.2 i)))
  exact h4

include hP hP' hQ in
private theorem turn_exchange (w : SmoothSection F'.imaginaryPairs) : P (Q w) + Q (P' w) = 0 := by
  have h3 (x : N) (p : ℍ[ℝ]) : crossMap (s x) (exchangeMap (s x) (s' x) p) +
      exchangeMap (s x) (s' x) (crossMap (s' x) p) = 0 := by
    rw [crossMap_exchangeMap, exchangeMap_crossMap, add_zero]
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  have h4 : (P (Q w) x).1 + (Q (P' w) x).1 = 0 := by
    rw [hP, hQ, hQ, hP']
    exact WithLp.ofLp_injective 2 (Prod.ext (h3 x _) (PiLp.ext fun i => h3 x _))
  exact h4

/-- The maps of the values commute with the complex structure of the directions. -/
private theorem directions_comm {J : End ℝ (SmoothSection F.imaginaryPairs)}
    {J' : End ℝ (SmoothSection F'.imaginaryPairs)} (hJ : ∀ u x, (J u x).1 = fieldMap (v x) (u x).1)
    (hJ' : ∀ u x, (J' u x).1 = fieldMap (v x) (u x).1) {q : N → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hQ : ∀ u x, (Q u x).1 = pairMap (q x) (u x).1) (w : SmoothSection F'.imaginaryPairs) :
    J (Q w) = Q (J' w) :=
  DFunLike.ext _ _ fun x => Subtype.ext (by rw [hJ, hQ, hQ, hJ', fieldMap_pairMap])

omit hP hP' hQ hQ' in
private theorem directions_directions {J : End ℝ (SmoothSection F.imaginaryPairs)}
    (hJ : ∀ u x, (J u x).1 = fieldMap (v x) (u x).1) (hv : ∀ x, ∑ i, v x i ^ 2 = 1)
    (u : SmoothSection F.imaginaryPairs) : J (J u) = -u :=
  DFunLike.ext _ _ fun x => Subtype.ext (by
    rw [hJ, hJ, fieldMap_fieldMap (hv x)]
    rfl)

variable [MeasurableSpace N] [BorelSpace N]

/-- Maps of the pairs which are adjoint at every point are adjoint. -/
private theorem inner_eq_of_forall
    {Q : SmoothSection F.imaginaryPairs →ₗ[ℝ] SmoothSection F'.imaginaryPairs}
    {Q' : SmoothSection F'.imaginaryPairs →ₗ[ℝ] SmoothSection F.imaginaryPairs} {u v}
    (h : ∀ x, ⟪(Q u x).1, (v x).1⟫ = ⟪(u x).1, (Q' v x).1⟫) : ⟪Q u, v⟫ = ⟪u, Q' v⟫ := by
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  exact congrArg _ (funext h)

/-- Maps of the pairs which are skew at every point are skew. -/
private theorem inner_eq_neg {Q : End ℝ (SmoothSection F.imaginaryPairs)}
    (h : ∀ u w x, ⟪(Q u x).1, (w x).1⟫ = -⟪(u x).1, (Q w x).1⟫)
    (u w : SmoothSection F.imaginaryPairs) : ⟪Q u, w⟫ = -⟪u, Q w⟫ := by
  rw [← inner_neg_right]
  exact inner_eq_of_forall (Q := Q) (Q' := -Q) fun x => (h u w x).trans (inner_neg_right _ _).symm

include hP hP' hQ hQ'

omit [MeasurableSpace N] [BorelSpace N] in
/-- The complex structure of the sum of two bundles with parallel units. -/
private theorem turn_sum (hs : F.IsUnitSection s) (hs' : F'.IsUnitSection s') (z) :
    matrixMap P Q (-Q') P' (matrixMap P Q (-Q') P' z) = -z := by
  have h1 := turn_turn hP hQ hQ' hs hs'
  have h2 := turn_turn hP' hQ' hQ hs' hs
  have h3 := turn_exchange hP' hP hQ'
  refine matrixMap_matrixMap (fun u => ?_) (turn_exchange hP hP' hQ) (fun u => ?_) (fun w => ?_) z
  · rw [LinearMap.neg_apply, map_neg, ← sub_eq_add_neg, h1]
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, add_comm, h3, neg_zero]
  · rw [LinearMap.neg_apply, neg_add_eq_sub, h2]

omit [MeasurableSpace N] [BorelSpace N] in
private theorem turn_directions {J : End ℝ (SmoothSection F.imaginaryPairs)}
    {J' : End ℝ (SmoothSection F'.imaginaryPairs)} (hJ : ∀ u x, (J u x).1 = fieldMap (v x) (u x).1)
    (hJ' : ∀ u x, (J' u x).1 = fieldMap (v x) (u x).1) (z) :
    matrixMap J 0 0 J' (matrixMap P Q (-Q') P' z) =
      matrixMap P Q (-Q') P' (matrixMap J 0 0 J' z) := by
  have hK (z) : matrixMap J 0 0 J' z = WithLp.toLp 2 (J z.fst, J' z.snd) := by
    simp [matrixMap_apply]
  rw [hK, hK]
  refine matrixMap_comm (directions_comm hJ hJ hP) (directions_comm hJ hJ' hQ) (fun u => ?_)
    (directions_comm hJ' hJ' hP') z
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, directions_comm hJ' hJ hQ']

private theorem inner_turn (z w) :
    ⟪matrixMap P Q (-Q') P' z, w⟫ = -⟪z, matrixMap P Q (-Q') P' w⟫ := by
  have hPs {F : QuaternionBundle T} {s : N → ℍ[ℝ]} {P : End ℝ (SmoothSection F.imaginaryPairs)}
      (hP : ∀ u x, (P u x).1 = pairMap (crossMap (s x)) (u x).1) :=
    inner_eq_neg (Q := P) fun u w x => by
      rw [hP, hP, inner_pairMap (inner_crossMap (s x)), map_neg, LinearMap.neg_apply,
        inner_neg_right]
  refine inner_matrixMap (hPs hP) (hPs hP') (fun w u => ?_) z w
  rw [LinearMap.neg_apply, inner_neg_right, neg_neg]
  refine inner_eq_of_forall fun x => ?_
  rw [hQ, hQ', inner_pairMap (inner_exchangeMap _ _)]

end Maps

variable [MeasurableSpace N] [BorelSpace N]

/-- **Two bundles with parallel units.**  The spectral flows from operators which commute with a
complex structure of the tangent spaces to the extended Hessians are equal modulo two. -/
theorem QuaternionBundle.IsParallelUnit.even_add (hA : F.IsConnection A) (hA' : F'.IsConnection A')
    (hs : F.IsParallelUnit A s) (hs' : F'.IsParallelUnit A' s') (hv : ∀ x, ∑ i, v x i ^ 2 = 1)
    {J D : End ℝ (SmoothSection F.imaginaryPairs)} {J' D' : End ℝ (SmoothSection F'.imaginaryPairs)}
    (hJ : ∀ u x, (J u x).1 = fieldMap (v x) (u x).1)
    (hJ' : ∀ u x, (J' u x).1 = fieldMap (v x) (u x).1)
    (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (hDJ : ∀ u, D (J u) = J (D u))
    (hDJ' : ∀ u, D' (J' u) = J' (D' u)) (γ : ℝ) {m m' : ℤ}
    (hm : IsSliceFlow pairSymbol D (F.hessian hA.1 - γ • LinearMap.id) m)
    (hm' : IsSliceFlow pairSymbol D' (F'.hessian hA'.1 - γ • LinearMap.id) m') :
    Even (m + m') := by
  have hcr (a p : ℍ[ℝ]) (_ : p.re = 0) : (crossMap a p).re = 0 := by
    simp only [crossMap_apply, Quaternion.re_smul, Quaternion.re_sub, Quaternion.re_mul]
    ring_nf
  obtain ⟨P, hP, hPH⟩ := (isFlatField_crossMap hA.1 hs).exists_hessian_eq fun x => hcr (s x)
  obtain ⟨P', hP', hPH'⟩ := (isFlatField_crossMap hA'.1 hs').exists_hessian_eq fun x => hcr (s' x)
  obtain ⟨Q, hQ, hQH⟩ := (isFlatField_exchangeMap hA.1 hs hA'.1 hs').exists_hessian_eq
    fun x p _ => by rw [exchangeMap_apply, Quaternion.re_smul, hs.re_eq_zero, smul_zero]
  obtain ⟨Q', hQ', hQH'⟩ := (isFlatField_exchangeMap hA'.1 hs' hA.1 hs).exists_hessian_eq
    fun x p _ => by rw [exchangeMap_apply, Quaternion.re_smul, hs'.re_eq_zero, smul_zero]
  have hJs {F : QuaternionBundle T} {J : End ℝ (SmoothSection F.imaginaryPairs)}
      (hJ : ∀ u x, (J u x).1 = fieldMap (v x) (u x).1) := inner_eq_neg (Q := J) fun u w x => by
    rw [hJ, hJ, inner_fieldMap]
  have hH {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hA : F.forms.IsSmooth A) : (F.hessian hA - γ • LinearMap.id).IsSymmetric := fun u w => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, isSymmetric_hessian hA u w]
  refine IsSliceFlow.even_add F.isParallelSymbol_imaginaryPairs inner_pairSymbol
    isDiracSymbol_pairSymbol F'.isParallelSymbol_imaginaryPairs inner_pairSymbol
    isDiracSymbol_pairSymbol hD (hH hA.1) hD' (hH hA'.1) hm hm'
    (J := matrixMap J 0 0 J') (R := matrixMap P Q (-Q') P')
    (matrixMap_matrixMap ?_ ?_ ?_ ?_) (inner_matrixMap (hJs hJ) (hJs hJ') ?_)
    (turn_sum hP hP' hQ hQ' hs.toIsUnitSection hs'.toIsUnitSection) (inner_turn hP hP' hQ hQ')
    (turn_directions hP hP' hQ hQ' hJ hJ') (matrixMap_comm hDJ ?_ ?_ hDJ')
    (matrixMap_comm (sub_smul_comm hPH γ) (sub_smul_comm hQH γ) (sub_smul_comm (fun u => ?_) γ)
      (sub_smul_comm hPH' γ))
  · simpa using directions_directions hJ hv
  · simp
  · simp
  · simpa using directions_directions hJ' hv
  · simp
  · simp
  · simp
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hQH']

end FurtherProofs.InstantonKnot
