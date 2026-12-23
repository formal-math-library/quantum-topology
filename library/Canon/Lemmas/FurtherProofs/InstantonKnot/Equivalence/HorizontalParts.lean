/-
Horizontal tangent vectors under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Values

/-!
# Horizontal parts under equivalences

An equivalence of bundles over an isometry carries the covariant derivatives and divergences of the
one bundle to those of the other one.  So irreducible connections are carried to irreducible ones,
and the horizontal parts of tangent vectors and their curvatures correspond.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carrySection`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.carryTangent`: the sections and the
  tangent vectors which correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.isIrreducible_carry`: irreducible
  connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.horizontalPart_carry`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.horizontalCurvature_carry`: **the
  horizontal parts and their curvatures**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Rotations keep the sum of the products of the components. -/
private theorem sum_mul_turn {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (a b : Fin n → ℍ[ℝ]) :
    ∑ k, (∑ i, R k i • a i) * ∑ i, R k i • b i = ∑ i, a i * b i := by
  have h1 (i : Fin n) : ∑ k, R k i • ∑ l, R k l • b l = b i := by
    have h := sum_mul_smul R.transpose R b i
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1] at h
    simpa [Matrix.one_apply] using h.symm
  simp only [Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  simp only [← mul_smul_comm, ← Finset.mul_sum, h1]

namespace QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K)
  {A b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {φ : M → ℍ[ℝ]}

/-- The sections which correspond. -/
def carrySection (_ : F'.IsEquivalence F j U K) (φ : M → ℍ[ℝ]) (x : N) : ℍ[ℝ] :=
  (U x).symm (φ (j x))

/-- The tangent vectors which correspond. -/
def carryTangent (_ : F'.IsEquivalence F j U K) (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j x))

theorem re_carrySection (hφ : ∀ y, (φ y).re = 0) (x : N) : (h.carrySection φ x).re = 0 :=
  (re_apply_of_map_mul (h.symm_mul x) _).trans (hφ _)

variable [T2Space N]

theorem isSmooth_carrySection (hφ : F.IsSmooth φ) : F'.IsSmooth (h.carrySection φ) :=
  MetricBundle.isSmooth_iff.2 fun x =>
    h.isBundleMap.isSmoothAt_comp (h.mem_source x) (hφ.isSmoothAt _)

/-- **Covariant derivatives correspond.** -/
theorem covForm_carry (hφ : F.IsSmooth φ) :
    F'.covForm (h.carry A) (h.carrySection φ) = h.carryTangent (F.covForm A φ) := by
  refine funext fun x => PiLp.ext fun m => ?_
  rw [carryTangent, formMap_apply_eq, covForm_apply, carrySection, h.carry_apply, PiLp.add_apply,
    formMap_apply_eq]
  refine (congrArg (· + _) (h.isBundleMap.deriv_comp m (h.mem_source x) (hφ.isDiffAt _))).trans ?_
  simp only [covForm_apply, map_sum, map_smul, map_add, Ring.lie_def, map_sub, h.symm_mul, add_mul,
    mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- **Irreducible connections correspond.** -/
theorem isIrreducible_carry (hA : F.IsIrreducible A) : F'.IsIrreducible (h.carry A) := by
  intro φ' hφ' h0 h1
  have hs := h.isBundleMap.symm h.isPositive
  let φ (y : M) : ℍ[ℝ] := U (j.symm y) (φ' (j.symm y))
  have h2 : h.carrySection φ = φ' := funext fun x => by
    simp [carrySection, φ, h.symm_apply_apply]
  have hφ : F.IsSmooth φ := MetricBundle.isSmooth_iff.2 fun y =>
    hs.isSmoothAt_comp (h.mem_target y) (hφ'.isSmoothAt _)
  have h3 : h.carryTangent (F.covForm A φ) = 0 := by rw [← h.covForm_carry hφ, h2, h1]
  have h4 : F.covForm A φ = 0 := h.carry.injective <| funext fun x => by
    rw [h.carry_apply, h.carry_apply, Pi.zero_apply, map_zero]
    exact congrArg (· + _) (congrFun h3 x)
  rw [← h2, hA φ hφ (fun y => (re_apply_of_map_mul (h.map_mul _) _).trans (h0 _)) h4]
  exact funext fun x => map_zero _

include h in
/-- The derivatives of an isometry are rotations. -/
theorem derivMatrix_mem (hj : T'.IsIsometry T j) (x : N) :
    T'.derivMatrix T j x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  h.isBundleMap.mem_specialOrthogonalGroup hj (h.mem_source x)

private theorem sum_lie_carryTangent (hj : T'.IsIsometry T j) (x : N) :
    ∑ i, ⁅h.carryTangent b x i, h.carryTangent c x i⁆ =
      (U x).symm (∑ i, ⁅b (j x) i, c (j x) i⁆) := by
  have h1 := sum_mul_turn (h.derivMatrix_mem hj x)
  simp only [carryTangent, formMap_apply_eq, Ring.lie_def, ← h.symm_mul, Finset.sum_sub_distrib,
    ← map_sum, ← map_sub, h1]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

theorem carry_mem_irreducibles (hA : A ∈ F.irreducibles) : h.carry A ∈ F'.irreducibles :=
  ⟨h.isConnection_carry.2 hA.1, h.isIrreducible_carry hA.2⟩

/-- Tangent vectors are carried to tangent vectors. -/
theorem isConnection_carryTangent (hb : F.IsConnection b) : F'.IsConnection (h.carryTangent b) := by
  have h1 := (h.isConnection_carry.2 hb).sub (h.isConnection_carry.2 isConnection_zero)
  refine (congrArg F'.IsConnection (funext fun x => ?_)).mp h1
  simp [carryTangent, h.carry_apply]

variable (hj : T'.IsIsometry T j)
include hj

/-- **Covariant divergences correspond.** -/
theorem covDivergence_carry (hb : F.forms.IsSmooth b) :
    F'.covDivergence (h.carry A) (h.carryTangent b) = h.carrySection (F.covDivergence A b) := by
  funext x
  have h1 := h.isBundleMap.divergence_eq (fun x _ => h.derivMatrix_mem hj x) (h.mem_source x)
    (hb.isDiffAt (j x))
  have h2 := h.sum_lie_carryTangent hj (b := A) (c := b) x
  have h3 (p q r : ℍ[ℝ]) : ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [carrySection, covDivergence, covDivergence, map_add, ← h2]
  refine (congrArg (· + _) h1).trans ?_
  simp only [h.carry_apply, PiLp.add_apply, h3, Finset.sum_add_distrib, carryTangent]
  abel

variable [T.HasGreen] [T'.HasGreen] (hA : A ∈ F.irreducibles)
include hA

/-- **The inverses of the Laplacians correspond.** -/
private theorem green_carry (hφ : F.IsSmooth φ) (h0 : ∀ y, (φ y).re = 0) :
    F'.green (h.carry A) (h.carrySection φ) = h.carrySection (F.green A φ) := by
  have hg := isSmooth_green (F := F) (A := A) φ
  refine (eq_green (h.isConnection_carry.2 hA.1).1 (h.isIrreducible_carry hA.2)
    (h.isSmooth_carrySection hg) (h.re_carrySection (re_green _)) fun x => ?_).symm
  rw [h.covForm_carry hg, h.covDivergence_carry hj (isSmooth_covForm hA.1.1 hg)]
  exact congrArg (U x).symm (covDivergence_covForm_green hA.1.1 hA.2 hφ h0 _)

/-- The vertical parts correspond. -/
theorem gaugePart_carry (hb : F.IsConnection b) :
    F'.gaugePart (h.carry A) (h.carryTangent b) = h.carrySection (F.gaugePart A b) := by
  rw [gaugePart, h.covDivergence_carry hj hb.1]
  exact h.green_carry hj hA (isSmooth_covDivergence hA.1.1 hb.1)
    fun y => re_covDivergence (hb.1.isDiffAt y) hb.2

/-- **The horizontal parts correspond.** -/
theorem horizontalPart_carry (hb : F.IsConnection b) :
    F'.horizontalPart (h.carry A) (h.carryTangent b) = h.carryTangent (F.horizontalPart A b) := by
  have hg : F.IsSmooth (F.gaugePart A b) := isSmooth_green _
  funext x
  rw [horizontalPart, h.gaugePart_carry hj hA hb, h.covForm_carry hg]
  exact (map_sub _ _ _).symm

/-- **The curvatures of the horizontal vectors correspond.** -/
theorem verticalCurvature_carry (hb : F.IsConnection b) (hc : F.IsConnection c) :
    F'.verticalCurvature (h.carry A) (h.carryTangent b) (h.carryTangent c) =
      h.carrySection (F.verticalCurvature A b c) := by
  have h1 : (fun x => (2 : ℝ) • ∑ i, ⁅h.carryTangent b x i, h.carryTangent c x i⁆) =
      h.carrySection fun y => (2 : ℝ) • ∑ i, ⁅b y i, c y i⁆ := funext fun x => by
    rw [h.sum_lie_carryTangent hj, carrySection, map_smul]
  rw [verticalCurvature, h1]
  exact h.green_carry hj hA ((isSmooth_sum_lie hb.1 hc.1).const_smul 2)
    fun y => imaginary.smul_mem 2 (sum_mem fun i _ => by
      show (⁅b y i, c y i⁆).re = 0
      rw [Ring.lie_def, Quaternion.re_sub, PropertyP.re_mul_comm, sub_self])

theorem horizontalCurvature_carry (hb : F.IsConnection b) (hc : F.IsConnection c) :
    F'.horizontalCurvature (h.carry A) (h.carryTangent b) (h.carryTangent c) =
      h.carrySection (F.horizontalCurvature A b c) := by
  rw [horizontalCurvature, h.horizontalPart_carry hj hA hb, h.horizontalPart_carry hj hA hc]
  exact h.verticalCurvature_carry hj hA (isConnection_horizontalPart hA.1.1 hb)
    (isConnection_horizontalPart hA.1.1 hc)

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
