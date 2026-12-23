/-
Maps between bundles over the cylinders over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification

/-!
# Maps between bundles over cylinders

Smooth linear maps between the fibres of two bundles over orbifolds also are such maps over the
cylinders, where they do not depend on the time.  So an isomorphism of two bundles of quaternion
algebras carries smooth paths of connections to smooth paths.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.cylinder`: products with the line.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isConnectionPath`: paths of connections.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **The product of the line with linear maps** between the fibres. -/
theorem MetricBundle.IsFibreMap.cylinder {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {F : MetricBundle T V}
    {F' : MetricBundle T' V'} {P : X' → V →L[ℝ] V'} (h : F'.IsFibreMap F j P) :
    F'.cylinder.IsFibreMap F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) fun p => P p.2 :=
  fun p hp => by
    obtain ⟨e, Q, he⟩ := h p.2 hp.2
    obtain ⟨L, hL, hL'⟩ := he.exists_read
    exact ⟨_, fun y => Q y.2, he.toIsLift.cylinder p.1,
      ⟨fun y => L y.2, hL.comp (OrbifoldSpace.lift p) contMDiffAt_snd,
        (continuousAt_snd.eventually hL').mono fun _ hy => hy⟩,
      fun hy hy' => he.apply_eq hy.2 (hy'.imp (congrArg Prod.snd) And.right)⟩

/-- **Paths of connections** are carried to such paths. -/
theorem QuaternionBundle.IsBundleMap.isConnectionPath [I.Boundaryless] [I'.Boundaryless]
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : X' → Matrix (Fin n) (Fin n) ℝ} {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U B b) (hs : j.source = univ)
    {A : ℝ → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnectionPath A) :
    F'.IsConnectionPath fun t y => formMap (B y) (U y).symm (A t (j y)) + b y where
  isSmooth := by
    have h1 : F'.IsConnection b := ⟨MetricBundle.isSmooth_iff.2 fun x =>
      h.isSmoothAt_shift (hs ▸ mem_univ x), h.re_eq_zero⟩
    exact (MetricBundle.isSmooth_iff.2 fun p => h.isFibreMap_forms.cylinder.isSmoothAt
      ⟨mem_univ p.1, hs ▸ mem_univ p.2⟩ (hA.isSmooth.isSmoothAt _)).add h1.path.isSmooth
  re_eq_zero t := (h.isConnection hs (hA.isConnection t)).2

end FurtherProofs.Orbifold
