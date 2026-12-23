/-
The integrals of a form over a simplex, transported by the holonomy.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.DeRhamIntegral
import Canon.Lemmas.Gauge.MilnorTorsion.Frames

/-!
# Integrals transported by the holonomy

Let the frame of a flat connection of a compact group on a simplex be `h⁻¹ v_j h`, for an
orthonormal basis `v` of the Lie algebra and a function `h` on the simplex with values in the group.
The integrals of the coordinates of a form `η` are the coordinates in `v` of the integral of
`h η h⁻¹`.

## Main results

* `Gauge.IsReidemeisterTorsion.setIntegral_conj_eq_sum`
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set MeasureTheory Gauge.IsReidemeisterTorsion Manifold.DeRhamPeriods

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.IsReidemeisterTorsion

variable {n r q : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}

/-- A matrix in the Lie algebra conjugated by an element of the group, in an orthonormal basis. -/
theorem IsInvariantInnerProduct.conj_eq_sum (hB : IsInvariantInnerProduct G B)
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (a : G.units)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ Submodule.span ℝ (lieAlgebra G)) :
    a.1.1 * Y * a.1⁻¹.1 = ∑ j, B (a.1⁻¹.1 * v j * a.1.1) Y • (v j : Matrix (Fin n) (Fin n) ℂ) := by
  have h := (hB.conj_basis hG hv a⁻¹).2 Y hY
  simp only [Subgroup.coe_inv, inv_inv] at h
  conv_lhs => rw [← h]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun j _ => by
    congr 1
    simp [mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {A : Connection I M G} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- The integrals of the coordinates of a form in a frame `h⁻¹ v_j h` over a simplex are the
coordinates in `v` of the integral of `h η h⁻¹`. -/
theorem setIntegral_conj_eq_sum (hT : T.IsOfClass I 1) (hA : HasLocalFrames A B r)
    (hFS : IsFrameSystem A B T e g) (hB : IsInvariantInnerProduct G B)
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : η ∈ lieAlgebraForms I M G q) (s : T.Simplex q) {f : (Fin q → ℝ) → M}
    (hf : ∀ x (hx : x ∈ Manifold.affineSimplex q),
      f x = s.toSingular (Manifold.affineSimplex.toStdSimplex ⟨x, hx⟩))
    {h : (Fin q → ℝ) → G.units}
    (he : ∀ x ∈ openAffineSimplex q, ∀ j, e s.1 j (f x) = (h x).1⁻¹.1 * v j * (h x).1.1) :
    ∫ x in Manifold.affineSimplex q, (h x).1.1 * η (f x) (fun j =>
      mfderivWithin 𝓘(ℝ, Fin q → ℝ) I f (Manifold.affineSimplex q) x (Pi.single j (1 : ℝ))) *
        (h x).1⁻¹.1 = ∑ j, integralCochain I B e η s.1 j • (v j : Matrix (Fin n) (Fin n) ℂ) := by
  have hs := mem_faces.2 s.2.1
  have hint := fun j => integrableOn_integrand hT s
    (isOpen_biUnion fun v (_ : v ∈ s.1) => isOpen_openStar T {v}) (range_toSingular_subset s)
    (contDiffWithinAt_frameCoord_simplexFrame hA hFS (isLieForm_of_mem hη _) s j)
  simp_rw [hFS.integralCochain_eq, simplexIntegral, ← integral_smul_const]
  rw [← integral_finsetSum _ fun j _ => (hint j).smul_const _,
    setIntegral_congr_set (openAffineSimplex_ae_eq q),
    setIntegral_congr_set (openAffineSimplex_ae_eq q)]
  refine setIntegral_congr_fun (isOpen_openAffineSimplex q).measurableSet fun x hx => ?_
  have hx' := openAffineSimplex_subset q hx
  have hfr : ∀ y ∈ Manifold.affineSimplex q, f y = readAffine s.toSingular y := fun y hy =>
    (hf y hy).trans (readAffine_of_mem _ hy).symm
  rw [hB.conj_eq_sum hG hv (h x) (hη.2 _ _)]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • (v j : Matrix (Fin n) (Fin n) ℂ)) ?_
  rw [← he x hx, frameCoord_apply, hFS.simplexFrame_self hs (readAffine_mem_openStar s hx),
    ← hfr x hx']
  refine congrArg (fun w => B (e s.1 j (f x)) (η (f x) w)) (funext fun i => ?_)
  exact congrArg (fun L : (Fin q → ℝ) →L[ℝ] E => L (Pi.single i 1))
    (mfderivWithin_congr hfr (hfr x hx'))

/-- The same for the frame of a lift `ℓ` of the simplex to a space `X`, with a function `h` on `X`:
the integrals of the coordinates of `η` are the coordinates of the integral of `h η h⁻¹` along the
lift. -/
theorem setIntegral_lift_eq_sum (hT : T.IsOfClass I 1) (hA : HasLocalFrames A B r)
    (hFS : IsFrameSystem A B T e g) (hB : IsInvariantInnerProduct G B)
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : η ∈ lieAlgebraForms I M G q) (s : T.Simplex q) {X : Type} [TopologicalSpace X]
    {ℓ : C(stdSimplex ℝ (Fin (q + 1)), X)} {h : X → G.units}
    (he : ∀ x : stdSimplex ℝ (Fin (q + 1)), (∀ i, x i ≠ 0) → ∀ j,
      e s.1 j (s.toSingular x) = (h (ℓ x)).1⁻¹.1 * v j * (h (ℓ x)).1.1) :
    ∫ x in Manifold.affineSimplex q, (h (readAffine ℓ x)).1.1 *
        η (readAffine s.toSingular x) (fun j => mfderivWithin 𝓘(ℝ, Fin q → ℝ) I
          (readAffine s.toSingular) (Manifold.affineSimplex q) x (Pi.single j (1 : ℝ))) *
        (h (readAffine ℓ x)).1⁻¹.1 =
      ∑ j, integralCochain I B e η s.1 j • (v j : Matrix (Fin n) (Fin n) ℂ) :=
  setIntegral_conj_eq_sum hT hA hFS hB hG hv hη s (fun _ hx => readAffine_of_mem _ hx)
    fun x hx j => by
      have hx' := openAffineSimplex_subset q hx
      rw [readAffine_of_mem _ hx', readAffine_of_mem _ hx']
      exact he _ (fun i => (hx i).ne') j

end Gauge.IsReidemeisterTorsion
