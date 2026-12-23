/-
The universal forms under equivalences of bundles over isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.HorizontalParts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceForm

/-!
# The forms of points and surfaces under equivalences

An equivalence of bundles over an isometry of closed manifolds carries the forms of points and
surfaces on the irreducible connections of the one bundle to those of the other one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.pointClassForm_carry`: points.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.surfaceForm_carry`: surfaces.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Rotations of two bivectors which correspond. -/
private theorem sum_mul_turn {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {β β' : Fin n → Fin n → ℝ}
    (h : ∀ k l, β k l = ∑ p, ∑ q, R p k * R q l * β' p q) (f : Fin n → Fin n → ℝ) :
    ∑ p, ∑ q, β' p q * ∑ k, ∑ l, R p k * R q l * f k l = ∑ k, ∑ l, β k l * f k l := by
  have h1 := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (y z : Fin n × Fin n) => R y.1 z.1 * R y.2 z.2 * β' y.1 y.2 * f z.1 z.2)
  simp only [Fintype.sum_prod_type] at h1
  simp only [h, Finset.sum_mul, ← h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

namespace QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  (h : F'.IsEquivalence F j U K) (hj : T'.IsIsometry T j)
include h hj

/-- Integrals over manifolds which correspond. -/
theorem integral_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : M → W) :
    ∫ x, f (j x) ∂T'.volume = ∫ y, f y ∂T.volume := by
  have h1 := hj.setIntegral_image (s := univ) (by rw [h.source_eq]) f
  have h2 : j '' univ = univ := eq_univ_of_forall fun y => ⟨_, mem_univ _, h.apply_symm_apply y⟩
  rw [h2, setIntegral_univ, setIntegral_univ] at h1
  exact h1.symm

variable [I.Boundaryless] [T2Space M] [T2Space N] [T.HasGreen] [T'.HasGreen]
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : A ∈ F.irreducibles)
include hA

/-- **The four-form of a point.** -/
theorem pointClassForm_carry [CompactSpace M] {b : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : ∀ i, F.IsConnection (b i)) :
    F'.pointClassForm (h.carry A) (fun i => h.carryTangent (b i)) = F.pointClassForm A b := by
  rw [pointClassForm_apply hA hb, pointClassForm_apply (h.carry_mem_irreducibles hA)
    fun i => h.isConnection_carryTangent (hb i), ← h.integral_comp hj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 (i k : Fin 4) := h.horizontalCurvature_carry hj hA (hb i) (hb k)
  simp only [pointValue, h1, carrySection, LinearIsometryEquiv.inner_map_map]

/-- **The two-form of a surface**, if the derivative carries the bivectors of `β'` to those
of `β`. -/
theorem surfaceForm_carry {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    {β' : N → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ} (hβ : IsClosedBivector T β)
    (hβ' : IsClosedBivector T' β') (hββ' : ∀ x k l, β (j x) k l =
      ∑ p, ∑ q, T'.derivMatrix T j x p k * T'.derivMatrix T j x q l * β' x p q)
    {b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : ∀ i, F.IsConnection (b i)) :
    F'.surfaceForm β' (h.carry A) (fun i => h.carryTangent (b i)) = F.surfaceForm β A b := by
  rw [surfaceForm_eq_surfaceValue hβ hA hb, surfaceForm_eq_surfaceValue hβ'
    (h.carry_mem_irreducibles hA) fun i => h.isConnection_carryTangent (hb i), surfaceValue,
    surfaceValue, ← h.integral_comp hj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 (p q : Fin n) := h.isBundleMap.curvature_eq (fun x _ => h.derivMatrix_mem hj x)
    (h.mem_source x) (hA.1.1.isDiffAt (j x)) p q
  refine Eq.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    congrArg (β' x p q * ·) ?_) (sum_mul_turn (hββ' x) fun k l =>
      ⟪F.horizontalCurvature A (b 0) (b 1) (j x), F.curvature A k l (j x)⟫ -
        2 * ⟪F.horizontalPart A (b 0) (j x) k, F.horizontalPart A (b 1) (j x) l⟫)
  have h2 : F'.curvature (h.carry A) p q x = _ := h1 p q
  rw [h2, h.horizontalCurvature_carry hj hA (hb 0) (hb 1), h.horizontalPart_carry hj hA (hb 0),
    h.horizontalPart_carry hj hA (hb 1), carrySection, carryTangent, carryTangent, formMap_apply_eq,
    formMap_apply_eq, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  exact congrArg (_ - ·) (Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring))

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
