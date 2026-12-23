/-
The derivatives of the two-form of an almost complex structure over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.FormOver
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularCobordism.StructureForm

/-!
# Derivatives of almost complex structures

The self-dual two-form of an almost complex structure over `ℝ × S³` which is locally Lipschitz on
the orbifold of a surface has bounded derivatives off the surface.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isFormOver_structureForm`: the two-form in the frames.
* `FurtherProofs.Orbifold.IsStructureOf.exists_norm_gradient_le`: the bounds.
-/

open scoped Manifold Matrix NNReal Quaternion Topology
open Set SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (fieldForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

variable {V : ℝ → Set ℍ[ℝ]} {G R J : Gram4} {A₀ : PairPath} {S : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

/-- The components of the two-form are those of the almost complex structure in the frames. -/
theorem IsCobordism.isFormOver_structureForm
    (h : IsCobordism V G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hV : ∀ t, ∀ x ∈ V t, (t, x) ∉ S) (hJ : IsOrbifoldComplex S J)
    (ho : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J t x)ᵀ * G t x * J t x = G t x) :
    T.IsFormOver sphereFrame.cylinder
      (fun p => G p.1 (toQuaternion p.2) * J p.1 (toQuaternion p.2)) (fun p => p)
      (structureForm G R J fun q : ConeManifold D => (q.1, toQuaternion q.2))
      {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ V p.1} := by
  intro y _ hy
  have h2 := norm_toQuaternion_coe (toManifold y).2
  have h3 := hV _ _ hy
  refine (productMatrix_structureForm h.isReading hy (hJ.mul_self _ _ h2) (hJ.isPositive _ _ h2 h3)
    (ho _ _ h2 h3)).trans ?_
  exact congrArg Matrix.transpose (congrArg₂ (fun A B => A * Bᵀ) ((Matrix.mul_assoc _ _ _).trans
    (congrArg (· * _) (h.derivMatrix_eq hy).symm)) (h.derivMatrix_eq hy).symm)

/-- **Locally Lipschitz almost complex structures** have bounded derivatives near each point. -/
theorem IsStructureOf.exists_norm_gradient_le (hD : IsStructureOf D S G)
    (h : IsCobordism V G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hV : ∀ t, ∀ x ∈ V t, (t, x) ∉ S) (hJ : IsOrbifoldComplex S J)
    (ho : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (J t x)ᵀ * G t x * J t x = G t x) (q : ConeManifold D) :
    ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 q, toQuaternion z.2 ∈ V z.1 →
      (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun z => fieldForm
        (structureForm G R J (fun q : ConeManifold D => (q.1, toQuaternion q.2)) z)) z ∧
      ‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm
        (structureForm G R J (fun q : ConeManifold D => (q.1, toQuaternion q.2)) z)) z‖ ≤ C := by
  obtain ⟨w, U, ζ, Q, hU, hζ, -, hw⟩ := hD.exists_isRootAt (lift q)
  have h2 : IsOpen {q : ConeManifold D | toQuaternion q.2 ∈ V q.1} := by
    have h3 : Continuous fun q : ConeManifold D => (q.1, toQuaternion q.2) := h.continuous
    convert h.isReading.isOpen.preimage h3 using 1
    ext q
    simp [norm_toQuaternion_coe]
  exact (h.isFormOver_structureForm hV hJ ho).exists_norm_gradient_le h.isOrthonormalOver h2
    (fun p hp => hV _ _ hp) (fun y hy => hD.mem_regular_iff.2 (hV _ _ hy)) hJ hζ
    ((congrArg (cylinderPoint · ∈ U) (proj_lift q)).mp hU) hw

end FurtherProofs.Orbifold
