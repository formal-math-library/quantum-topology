/-
Anti-self-duality of a two-form in a positively oriented basis which need not be orthonormal.
-/
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Lemmas.Gauge.CurvatureEstimates.AntiSelfDual
import Canon.Lemmas.Gauge.ChartBridge.Chart
import Canon.Manifold.SelfDual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Orientation

/-!
# Anti-self-duality in a coordinate frame

Let `d` be a positively oriented basis of a four-dimensional oriented inner product space, `G`
the inverse of its Gram matrix and `ρ` the square root of the Gram determinant.  The star of a
two-form `F` takes on `(d p, d q)` the value of the Euclidean dual of `ρ G^pr G^qs F_rs`, so `F`
is anti-self-dual exactly when `ρ G^pr G^qs F_rs = -(dual F)_pq`, which is the form of the
equation used by the estimates.

## Main results

* `Gauge.ChartBridge.hodgeStar_two_form_apply_basis`: the star in any positive basis.
* `Gauge.ChartBridge.hodgeStar_eq_neg_iff_coord`: anti-self-duality in coordinates, on a manifold.
* `Gauge.ChartBridge.hodgeStar_eq_neg_iff_chart`: the same in the frame of a chart.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace Manifold ContDiff Bundle
open Gauge.CurvatureEstimates

noncomputable section

namespace Gauge.ChartBridge

/-- The determinant of the rows of the identity selected by `f` is the alternating symbol. -/
theorem det_one_submatrix (f : Fin 4 → Fin 4) :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix f id).det =
      alternator (f 0) (f 1) (f 2) (f 3) := by
  set v : Fin 4 → ℝ := fun i => (i : ℕ) with hv
  have h : Matrix.vandermonde (v ∘ f) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix f id * Matrix.vandermonde v := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vandermonde, Matrix.one_apply]
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_vandermonde] at h2
  simp [Fin.prod_univ_succ, hv] at h2
  norm_num at h2
  unfold alternator
  linear_combination (-(1 : ℝ) / 12) * h2

/-- The alternating symbol changes sign under the exchange of the first two indices. -/
theorem alternator_swap (p q i j : Fin 4) : alternator q p i j = -alternator p q i j := by
  unfold alternator
  ring

/-- The alternating symbol is unchanged by the exchange of the two pairs of indices. -/
theorem alternator_pairs (p q i j : Fin 4) : alternator i j p q = alternator p q i j := by
  unfold alternator
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The dual is antisymmetric. -/
theorem dualForm_swap (F : Fin 4 → Fin 4 → V) (p q : Fin 4) :
    dualForm F q p = -dualForm F p q := by
  simp [dualForm, alternator_swap p q, neg_div, neg_smul]

/-- The dual is an involution on antisymmetric arrays. -/
theorem dualForm_dualForm {F : Fin 4 → Fin 4 → V} (hF : ∀ i j, F j i = -F i j) (p q : Fin 4) :
    dualForm (dualForm F) p q = F p q := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := dualForm_values hF
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := dualForm_values (dualForm_swap F)
  have e01 := c1.trans a4
  have e02 := c2.trans a5
  have e03 := c3.trans a6
  have e23 := c4.trans a1
  have e31 := c5.trans a2
  have e12 := c6.trans a3
  have hY := dualForm_swap (dualForm F)
  generalize dualForm (dualForm F) = Y at e01 e02 e03 e23 e31 e12 hY ⊢
  have key : ∀ i j, Y i j = F i j → Y j i = F j i := fun i j h => by rw [hY, h, hF i j]
  have h00 : ∀ i, Y i i = F i i := fun i => by
    have hdiag : ∀ X : Fin 4 → Fin 4 → V, (∀ i j, X j i = -X i j) → X i i = 0 := fun X hX => by
      have h2 : (2 : ℝ) • X i i = 0 := by rw [two_smul]; nth_rewrite 1 [hX i i]; simp
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    rw [hdiag _ hY, hdiag _ hF]
  fin_cases p <;> fin_cases q <;> first
    | exact h00 _
    | exact e01 | exact e02 | exact e03 | exact e23 | exact e31 | exact e12
    | exact key _ _ e01 | exact key _ _ e02 | exact key _ _ e03
    | exact key _ _ e23 | exact key _ _ e31 | exact key _ _ e12

section Pointwise

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)] (o : Orientation ℝ W (Fin n)) (h : 2 + 2 = n)
  (d : Basis (Fin 4) ℝ W)
  (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ k p, ∑ j, ⟪d k, d j⟫ * G j p = if k = p then 1 else 0)

/-- The star of a two-form as a sum over the standard orthonormal basis. -/
theorem hodgeStar_two_form_apply_eq_sum (a : W [⋀^Fin 2]→L[ℝ] V) (v w : W) :
    o.hodgeStar 2 a ![v, w] = (2 : ℝ)⁻¹ • ∑ i, ∑ j,
      o.volumeFormL h ![stdOrthonormalBasis ℝ W i, stdOrthonormalBasis ℝ W j, v, w] •
        a ![stdOrthonormalBasis ℝ W i, stdOrthonormalBasis ℝ W j] := by
  have h1 : o.hodgeStar 2 a = ((2 : ℕ).factorial : ℝ)⁻¹ •
      ∑ f : Fin 2 → Fin (finrank ℝ W),
        ((o.volumeFormL h).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (a (stdOrthonormalBasis ℝ W ∘ f)) := dif_pos h
  set s := stdOrthonormalBasis ℝ W with hs
  rw [h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      ← (finTwoArrowEquiv (Fin (finrank ℝ W))).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have hf : s ∘ (finTwoArrowEquiv _).symm (i, j) = ![s i, s j] := by
      funext t
      fin_cases t <;> rfl
  rw [ContinuousAlternatingMap.smulRight_apply, hf]
  rfl

omit [FiniteDimensional ℝ W] in
include hG in
/-- A vector through its inner products with the basis. -/
theorem sum_inverseGram_smul (x : W) : ∑ p, (∑ r, G p r * ⟪d r, x⟫) • d p = x := by
  have h1 : Matrix.of G * Matrix.of (fun r k => ⟪d r, d k⟫) = 1 := mul_eq_one_comm.1 (by
    ext k p
    simpa [Matrix.mul_apply, Matrix.one_apply] using hG k p)
  let L : W →ₗ[ℝ] W :=
    { toFun := fun x => ∑ p, (∑ r, G p r * ⟪d r, x⟫) • d p
      map_add' := fun x y => by
        simp only [inner_add_right, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun c x => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul,
          mul_left_comm _ c, Finset.mul_sum] }
  have hL : L = LinearMap.id := d.ext fun k => by
    show ∑ p, (∑ r, G p r * ⟪d r, d k⟫) • d p = d k
    calc ∑ p, (∑ r, G p r * ⟪d r, d k⟫) • d p
        = ∑ p, (if p = k then (1 : ℝ) else 0) • d p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show (∑ r, G p r * ⟪d r, d k⟫) = (1 : Matrix (Fin 4) (Fin 4) ℝ) p k by
            rw [← h1]; simp [Matrix.mul_apply], Matrix.one_apply]
      _ = d k := by simp
  exact LinearMap.congr_fun hL x

omit [FiniteDimensional ℝ W] in
include hG in
/-- A bilinear map summed over the diagonal of an orthonormal basis is its contraction with the
inverse Gram matrix of any basis. -/
theorem sum_bilin_orthonormal {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    (φ : W →ₗ[ℝ] W →ₗ[ℝ] V) : ∑ i, φ (b i) (b i) = ∑ p, ∑ r, G p r • φ (d p) (d r) := by
  calc ∑ i, φ (b i) (b i)
      = ∑ i, ∑ p, (∑ r, G p r * ⟪d r, b i⟫) • φ (d p) (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => arg 1; rw [← sum_inverseGram_smul d G hG (b i)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ p, ∑ r, G p r • φ (d p) (∑ i, ⟪b i, d r⟫ • b i) := by
        simp only [map_sum, map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        simp only [real_inner_comm]
    _ = _ := by simp only [b.sum_repr' ]

/-- The value of a two-form as a bilinear map. -/
def pairMap (a : W [⋀^Fin 2]→L[ℝ] V) : W →ₗ[ℝ] W →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => a ![x, y])
    (fun x x' y => a.toAlternatingMap.map_vecCons_add ![y] x x')
    (fun c x y => a.toAlternatingMap.map_vecCons_smul ![y] c x)
    (fun x y y' => (a.curryLeft x).toAlternatingMap.map_vecCons_add ![] y y')
    (fun c x y => (a.curryLeft x).toAlternatingMap.map_vecCons_smul ![] c y)

/-- The first two arguments of a four-form as a bilinear map. -/
def frontMap (a : W [⋀^Fin 4]→L[ℝ] ℝ) (v w : W) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => a ![x, y, v, w])
    (fun x x' y => a.toAlternatingMap.map_vecCons_add ![y, v, w] x x')
    (fun c x y => a.toAlternatingMap.map_vecCons_smul ![y, v, w] c x)
    (fun x y y' => (a.curryLeft x).toAlternatingMap.map_vecCons_add ![v, w] y y')
    (fun c x y => (a.curryLeft x).toAlternatingMap.map_vecCons_smul ![v, w] c y)

variable (hd : (d.reindex (finCongr h)).orientation = o)

include hd in
/-- The volume of a positively oriented basis, rearranged along any map of the indices, is the
alternating symbol times the square root of the Gram determinant. -/
theorem volumeFormL_basis_comp (f : Fin 4 → Fin 4) :
    o.volumeFormL h (fun i => d (f i)) = alternator (f 0) (f 1) (f 2) (f 3) *
      √(Matrix.of fun p q => ⟪d p, d q⟫).det := by
  subst h
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  set e : OrthonormalBasis (Fin 4) ℝ W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr (Fact.out : finrank ℝ W = 4))).adjustToOrientation
      o with he
  have hori : e.toBasis.orientation = o := OrthonormalBasis.orientation_adjustToOrientation _ _
  set T : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => ⟪e i, d j⟫ with hT
  have hvol : ∀ g : Fin 4 → Fin 4, o.volumeFormL rfl (fun i => d (g i)) =
      (T.submatrix id g).det := fun g => by
    change o.volumeForm (fun i => d (g i)) = _
    rw [o.volumeForm_robust e hori, Basis.det_apply]
    congr 1
    ext i j
    simp [hT, Basis.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  have hpos : 0 < T.det := by
    have h1 : e.toBasis.orientation = (d.reindex (finCongr (rfl : 2 + 2 = 2 + 2))).orientation :=
      hori.trans hd.symm
    have h2 := (Basis.orientation_eq_iff_det_pos _ _).1 h1
    have h3 := hvol id
    rw [Matrix.submatrix_id_id] at h3
    rw [← h3]
    change 0 < o.volumeForm fun i => d i
    rw [o.volumeForm_robust e hori]
    rw [Basis.coe_reindex] at h2
    exact h2
  have hH : (Matrix.of fun p q => ⟪d p, d q⟫ : Matrix (Fin 4) (Fin 4) ℝ) = T.transpose * T := by
    ext p q
    simp only [hT, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [← e.sum_inner_mul_inner (d p) (d q)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (d p) (e i)]
  have hsub : T.submatrix id f =
      T * ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix f id).transpose := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hvol f, hsub, Matrix.det_mul, Matrix.det_transpose, det_one_submatrix, hH, Matrix.det_mul,
    Matrix.det_transpose, Real.sqrt_mul_self hpos.le, mul_comm]

include hG hd in
/-- **The Hodge star of a two-form in a positive basis.** -/
theorem hodgeStar_two_form_apply_basis (a : W [⋀^Fin 2]→L[ℝ] V) (k l : Fin 4) :
    o.hodgeStar 2 a ![d k, d l] = dualForm (fun p q =>
      √(Matrix.of fun r s => ⟪d r, d s⟫).det •
        ∑ r, ∑ s, (G p r * G q s) • a ![d r, d s]) k l := by
  set s := stdOrthonormalBasis ℝ W with hs
  set ρ := √(Matrix.of fun r s => ⟪d r, d s⟫).det with hρ
  set ν := frontMap (o.volumeFormL h) (d k) (d l) with hν
  set φa := pairMap a with hφa
  have h2 : o.hodgeStar 2 a ![d k, d l] =
      (2 : ℝ)⁻¹ • ∑ i, ∑ j, ν (s i) (s j) • φa (s i) (s j) :=
    hodgeStar_two_form_apply_eq_sum o h a (d k) (d l)
  have hinner : ∀ x : W, ∑ j, ν x (s j) • φa x (s j) = ∑ q, ∑ r, G q r • (ν x (d q) • φa x (d r)) :=
    fun x => sum_bilin_orthonormal d G hG s
      (LinearMap.mk₂ ℝ (fun y z => ν x y • φa x z)
        (fun y y' z => by rw [map_add, add_smul]) (fun c y z => by rw [map_smul, smul_assoc])
        (fun y z z' => by rw [map_add, smul_add]) (fun c y z => by rw [map_smul, smul_comm]))
  have houter : ∀ q r, ∑ i, ν (s i) (d q) • φa (s i) (d r) =
      ∑ p, ∑ t, G p t • (ν (d p) (d q) • φa (d t) (d r)) := fun q r =>
    sum_bilin_orthonormal d G hG s
      (LinearMap.mk₂ ℝ (fun y z => ν y (d q) • φa z (d r))
        (fun y y' z => by rw [map_add, LinearMap.add_apply, add_smul])
        (fun c y z => by rw [map_smul, LinearMap.smul_apply, smul_assoc])
        (fun y z z' => by rw [map_add, LinearMap.add_apply, smul_add])
        (fun c y z => by rw [map_smul, LinearMap.smul_apply, smul_comm]))
  have hvol : ∀ p q, ν (d p) (d q) = alternator k l p q * ρ := fun p q => by
    have h3 := volumeFormL_basis_comp o h d hd ![p, q, k, l]
    rw [show (fun i => d (![p, q, k, l] i)) = ![d p, d q, d k, d l] from
      funext fun i => by fin_cases i <;> rfl] at h3
    exact h3.trans (by simp [alternator_pairs k l p q, hρ])
  rw [h2]
  calc (2 : ℝ)⁻¹ • ∑ i, ∑ j, ν (s i) (s j) • φa (s i) (s j)
      = (2 : ℝ)⁻¹ • ∑ q, ∑ r, G q r • ∑ i, ν (s i) (d q) • φa (s i) (d r) := by
        simp only [hinner, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = (2 : ℝ)⁻¹ • ∑ p, ∑ q, ∑ t, ∑ r,
          (G p t * G q r * (alternator k l p q * ρ)) • φa (d t) (d r) := by
        congr 1
        simp only [houter, hvol, Finset.smul_sum, smul_smul]
        refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl
          fun q _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ =>
            Finset.sum_congr rfl fun r _ => ?_))
        congr 1
        ring
    _ = _ := by
        simp only [dualForm, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
        rw [show φa (d t) (d r) = a ![d t, d r] from rfl]
        congr 1
        ring

include hG hd in
/-- Anti-self-duality of a two-form in a positive basis. -/
theorem hodgeStar_eq_neg_iff_basis (a : W [⋀^Fin 2]→L[ℝ] V) :
    o.hodgeStar 2 a = -a ↔ ∀ p q, √(Matrix.of fun r s => ⟪d r, d s⟫).det •
      ∑ r, ∑ s, (G p r * G q s) • a ![d r, d s] = -dualForm (fun i j => a ![d i, d j]) p q := by
  set X : Fin 4 → Fin 4 → V := fun p q => √(Matrix.of fun r s => ⟪d r, d s⟫).det •
    ∑ r, ∑ s, (G p r * G q s) • a ![d r, d s] with hX
  set F : Fin 4 → Fin 4 → V := fun i j => a ![d i, d j] with hF
  have hFswap : ∀ i j, F j i = -F i j := fun i j => a.apply_pair_swap _ _
  have hXswap : ∀ p q, X q p = -X p q := fun p q => by
    simp only [hX, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [a.apply_pair_swap (d r) (d s), smul_neg, smul_neg, mul_comm]
  have hstar : ∀ k l, o.hodgeStar 2 a ![d k, d l] = dualForm X k l :=
    hodgeStar_two_form_apply_basis o h d G hG hd a
  have hneg : ∀ (Y : Fin 4 → Fin 4 → V) p q,
      dualForm (fun i j => -Y i j) p q = -dualForm Y p q := fun Y p q => by
    simp [dualForm]
  change _ ↔ ∀ p q, X p q = -dualForm F p q
  constructor
  · intro hasd p q
    rw [← dualForm_dualForm hXswap p q, ← hneg]
    congr 1
    funext i j
    rw [← hstar, hasd]
    rfl
  · intro heq
    refine ContinuousAlternatingMap.ext_pair_of_basis d fun i j _ => ?_
    rw [hstar, show X = fun p q => -dualForm F p q from funext₂ heq, hneg,
      dualForm_dualForm hFswap]
    rfl

end Pointwise

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M) (h4 : finrank ℝ E = 4)

/-- **Anti-self-duality in a coordinate frame.**  At a point `x` of an oriented Riemannian
four-manifold, with a positively oriented basis `d` of the tangent space, `H` its Gram matrix and
`G` a right inverse of it, a two-form is anti-self-dual exactly when
`√(det H) G^pr G^qs F_rs = -(dual F)_pq`. -/
theorem hodgeStar_eq_neg_iff_coord {x : M} (d : Basis (Fin 4) ℝ (TangentSpace I x))
    (hd : (d.reindex (finCongr h4.symm)).orientation = o.toFun x)
    (G : Fin 4 → Fin 4 → ℝ)
    (hG : ∀ k p, ∑ j, g.inner x (d k) (d j) * G j p = if k = p then 1 else 0)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) :
    Manifold.hodgeStar g o 2 β x = -β x ↔
      ∀ p q, √(Matrix.of fun r s => g.inner x (d r) (d s)).det •
        ∑ r, ∑ s, (G p r * G q s) • β x ![d r, d s] =
          -dualForm (fun i j => β x ![d i, d j]) p q := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact hodgeStar_eq_neg_iff_basis (o.toFun x) h4.symm d G hG hd (β x)

end Manifold

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M) {e : OpenPartialHomeomorph M (Space n)} {z : Space n}

/-- The Gram matrix of a positive coordinate frame is positive definite. -/
theorem IsPositiveAt.gram_posDef (h : IsPositiveAt o e z) : (gram g e z).PosDef := by
  obtain ⟨B, hB, -⟩ := h
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hli := B.linearIndependent
  rw [show (B : Fin n → TangentSpace (𝓡 n) (e.symm z)) = fun p => frame e p z from funext hB]
    at hli
  have h2 : gram g e z = Matrix.gram ℝ fun p => frame e p z := by
    ext p q
    rfl
  rw [h2]
  exact Matrix.posDef_gram_iff_linearIndependent.2 hli

/-- The Gram determinant of a positive coordinate frame is positive. -/
theorem IsPositiveAt.det_gram_pos (h : IsPositiveAt o e z) : 0 < (gram g e z).det :=
  (h.gram_posDef g o).det_pos

/-- The inverse Gram matrix inverts the Gram matrix, entry by entry. -/
theorem IsPositiveAt.sum_gram_mul_inv (h : IsPositiveAt o e z) (k p : Fin n) :
    ∑ j, gram g e z k j * (gram g e z)⁻¹ j p = if k = p then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (h.det_gram_pos g o).ne'.isUnit,
    Matrix.one_apply]

/-- The inverse Gram matrix is symmetric. -/
theorem IsPositiveAt.inv_gram_symm (h : IsPositiveAt o e z) (i j : Fin n) :
    (gram g e z)⁻¹ i j = (gram g e z)⁻¹ j i := by
  simpa using ((h.gram_posDef g o).inv.isHermitian.apply j i)

/-- The inverse Gram matrix is positive. -/
theorem IsPositiveAt.inv_gram_pos (h : IsPositiveAt o e z) {ξ : Fin n → ℝ} (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ l, (gram g e z)⁻¹ i l * ξ i * ξ l := by
  have h1 := (h.gram_posDef g o).inv.dotProduct_mulVec_pos hξ
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm] using h1

/-- The inverse Gram matrix and the volume density are smooth where the Gram matrix is smooth and
positive definite. -/
theorem contDiffOn_inv_gram_of_posDef {W : Set (Space n)}
    (hpos : ∀ z ∈ W, Matrix.PosDef (gram g e z))
    (hH : ∀ p q, ContDiffOn ℝ ∞ (fun z => gram g e z p q) W) :
    (∀ p q, ContDiffOn ℝ ∞ (fun z => (gram g e z)⁻¹ p q) W) ∧
      ContDiffOn ℝ ∞ (fun z => √(gram g e z).det) W := by
  have hdet : ∀ A : Space n → Matrix (Fin n) (Fin n) ℝ,
      (∀ p q, ContDiffOn ℝ ∞ (fun z => A z p q) W) →
        ContDiffOn ℝ ∞ (fun z => (A z).det) W := fun A hA => by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hA _ _)
  refine ⟨fun p q => ?_, (hdet _ hH).sqrt fun z hz => (hpos z hz).det_pos.ne'⟩
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((hdet _ hH).inv fun z hz => (hpos z hz).det_pos.ne').mul
    (hdet _ fun k l => ?_)
  by_cases hk : k = q
  · subst hk
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hk]
    exact hH k l

/-- The inverse Gram matrix and the volume density are smooth where the Gram matrix is. -/
theorem contDiffOn_inv_gram {W : Set (Space n)} (hpos : ∀ z ∈ W, IsPositiveAt o e z)
    (hH : ∀ p q, ContDiffOn ℝ ∞ (fun z => gram g e z p q) W) :
    (∀ p q, ContDiffOn ℝ ∞ (fun z => (gram g e z)⁻¹ p q) W) ∧
      ContDiffOn ℝ ∞ (fun z => √(gram g e z).det) W :=
  contDiffOn_inv_gram_of_posDef g (fun z hz => (hpos z hz).gram_posDef g o) hH

/-- **Anti-self-duality in a chart.**  At a point where the coordinate frame is positive a
two-form is anti-self-dual exactly when its components satisfy the coordinate equation. -/
theorem hodgeStar_eq_neg_iff_chart {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) {e : OpenPartialHomeomorph M (Space 4)} {z : Space 4}
    (h : IsPositiveAt o e z) (F : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] V) :
    Manifold.hodgeStar g o 2 F (e.symm z) = -F (e.symm z) ↔
      ∀ p q, √(gram g e z).det • ∑ r, ∑ s,
        ((gram g e z)⁻¹ p r * (gram g e z)⁻¹ q s) • coordTwoForm e F r s z =
          -dualForm (fun i j => coordTwoForm e F i j z) p q := by
  have hinv := h.sum_gram_mul_inv g o
  obtain ⟨B, hB, ho⟩ := h
  have key := hodgeStar_eq_neg_iff_coord g o finrank_euclideanSpace_fin B ho
    (fun i j => (gram g e z)⁻¹ i j) (fun k p => by simp only [hB]; exact hinv k p) F
  have hH : (Matrix.of fun r s => g.inner (e.symm z) (B r) (B s)) = gram g e z := by
    ext r s
    simp only [Matrix.of_apply, hB]
    rfl
  rw [key, hH]
  simp only [hB, coordTwoForm]

end Chart

section Limit

variable {ι : Type*} {l : Filter ι} [NeBot l]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {β : InvariantBracket U}

end Limit

end Gauge.ChartBridge

end
