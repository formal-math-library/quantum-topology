/-
Orthonormal frames of the manifold over the orbifold of a metric with cone angle `π` along a surface
in `ℝ × S³`.
-/
import Canon.Lemmas.Manifold.LocalFramePull
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GivenFrame
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.Frame
import Canon.Lemmas.FurtherProofs.SingularForms.SphereFrame

/-!
# Frames of the manifold over an orbifold

A metric on `ℝ × S³` with cone angle `π` along a surface is a metric on the manifold over the
orbifold.  An orthonormal frame off the surface and a sheet is one of the orthonormal frames of this
manifold.

## Main definition

* `FurtherProofs.Orbifold.liftedFrame`: a frame over `ℝ × S³` on the manifold over the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.exists_frameCover`: the orthonormal frames.
-/

open scoped ContDiff Quaternion Matrix
open Set Manifold SingularInstanton
open Metric (sphere)
open GaugeAnalysis.HopfFlat (coframe coframe_mul)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

/-- Combinations of the frame `(∂/∂t, e₁, e₂, e₃)`. -/
theorem mfderiv_cylinderPoint_sum_frame (c : Fin 4 → ℝ)
    (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint q
      (∑ ν, c ν • sphereFrame.cylinder.frame ν q) =
        (c 0, ∑ a : Fin 3, c a.succ • (toQuaternion q.2 * imUnit a)) := by
  have h1 : Quaternion.linearIsometryEquivTuple.symm (mvfderiv (𝓡 3) (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) q.2
        (∑ a : Fin 3, c a.succ • sphereFrame.frame a q.2)) =
          ∑ a : Fin 3, c a.succ • (toQuaternion q.2 * imUnit a) := by
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => congrArg (_ • ·) ((congrArg _
      (mvfderiv_coe_quatFrame q.2 _)).trans (InstantonKnot.toQuaternion_quatMul _ a))
  exact (congrArg _ (InstantonKnot.sum_smul_cylinderFrame c q)).trans
    ((mfderiv_cylinderPoint_apply _).trans (Prod.ext rfl h1))

theorem cylinderComponents_sum_frame (c : Fin 4 → ℝ)
    (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cylinderComponents q (∑ ν, c ν • sphereFrame.cylinder.frame ν q) = c := by
  have h0 : toQuaternion q.2 ≠ 0 := fun h => by simpa [h] using norm_toQuaternion_coe q.2
  funext ν
  rw [cylinderComponents, mfderiv_cylinderPoint_sum_frame]
  refine Fin.cases rfl (fun a => ?_) ν
  simp only [Fin.cons_succ, map_sum, map_smul, coframe_mul _ h0, smul_eq_mul]
  simp only [inner_eq_components, Fin.sum_univ_three]
  fin_cases a <;> simp [imUnit]

/-- The zeros of the equations form a closed set. -/
theorem isClosed_zeros {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type} [TopologicalSpace M]
    [ChartedSpace K M] (D : ConeStructure J M) : IsClosed D.zeros := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨k, hk⟩ := D.exists_mem_source x
  have h1 := (D.isEquationSystem.isOpen k).mem_nhds hk
  filter_upwards [h1, ((D.isEquationSystem.contMDiffOn k).contMDiffAt h1).continuousAt.eventually_ne
    (mt (D.isEquationSystem.eq_zero_iff hk).1 hx)] with z hz hz' using
    mt (D.isEquationSystem.eq_zero_iff hz).2 hz'

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The points of the manifold over the complement of surface and sheet. -/
def coverComplement (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S P : Set (ℝ × ℍ[ℝ])) :
    Set (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) :=
  {y | cylinderPoint (toManifold y) ∉ S ∪ P}

/-- Smooth functions over the complement. -/
theorem contMDiffAt_of_isSmoothOver {W : ℝ → Set ℍ[ℝ]} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → ℍ[ℝ] → V} (hf : InstantonKnot.IsSmoothOver W f)
    (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1})
    {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : toQuaternion q.2 ∈ W q.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (onCylinder f) q := by
  have h1 : cylinderPoint q ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1} := by
    simpa [cylinderPoint, norm_toQuaternion_coe q.2] using hq
  refine ((hf.contDiffAt (hW.mem_nhds h1)).comp_contMDiffAt
    contMDiff_cylinderPoint.contMDiffAt).congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp [onCylinder, cylinderPoint, norm_toQuaternion_coe z.2]

/-- The frame `(∂/∂t, e₁, e₂, e₃)` turned by the matrices `R` and pulled back to the manifold over
the orbifold. -/
def liftedFrame (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R : Gram4) (μ : Fin 4) :
    (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) →
      TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y :=
  VectorField.mpullback 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) toManifold
    fun q => ∑ ν, onCylinder R q μ ν • sphereFrame.cylinder.frame ν q

variable {y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}

theorem mfderiv_liftedFrame (hy : y ∈ regular) (μ : Fin 4) :
    mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) toManifold y
      (liftedFrame D R μ y) =
        ∑ ν, onCylinder R (toManifold y) μ ν • sphereFrame.cylinder.frame ν (toManifold y) :=
  (isLocalDiffeomorphAt_toManifold hy).mfderiv_mpullback _

theorem mem_sliceComplement {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : cylinderPoint q ∉ S ∪ P) : toQuaternion q.2 ∈ sliceComplement S P q.1 :=
  ⟨norm_toQuaternion_coe q.2, fun h => hq (.inl h), fun h => hq (.inr h)⟩

theorem isLocalFrameOn_liftedFrame (hS : IsClosed (cylinderPoint ⁻¹' S))
    (hP : IsClosed (cylinderPoint ⁻¹' P)) (hR : IsCobordismFrame (sliceComplement S P) G R)
    (hD : coverComplement D S P ⊆ regular) :
    IsLocalFrameOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (liftedFrame D R) (coverComplement D S P) := by
  refine IsLocalFrameOn.mpullback (u := (cylinderPoint ⁻¹' (S ∪ P))ᶜ) ?_
    (hS.union hP).isOpen_compl (fun y hy => hy)
    fun y hy => isLocalDiffeomorphAt_toManifold (hD hy)
  refine InstantonKnot.isLocalFrameOn_sum_smul
    ((InstantonKnot.isLocalFrameOn_cylinderFrame isLocalFrameOn_quatFrame).mono
      (subset_univ _)) (fun μ ν q hq => ?_) fun q hq => (hR.det_pos (mem_sliceComplement hq)).ne'
  exact (contMDiffAt_of_isSmoothOver (hR.isSmoothOver μ ν) (isOpen_sliceComplement hS hP)
    (mem_sliceComplement hq)).contMDiffWithinAt

/-- The orientation of the frame. -/
theorem exists_liftedFrame_eq_sum (hy : y ∈ regular) (hR : 0 < (onCylinder R (toManifold y)).det)
    {T : InstantonKnot.MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) 4}
    (hT : 0 < (T.derivMatrix sphereFrame.cylinder toManifold y).det) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
      ∀ μ, liftedFrame D R μ y = ∑ j, A μ j • T.frame j y := by
  refine ⟨onCylinder R (toManifold y) * (T.derivMatrix sphereFrame.cylinder toManifold y)⁻¹, ?_,
    fun μ => injective_mfderiv_toManifold hy ((mfderiv_liftedFrame hy μ).trans ?_)⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos hR (inv_pos.2 hT)
  · rw [map_sum]
    simp only [map_smul, InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T sphereFrame.cylinder]
    rw [← InstantonKnot.sum_mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT.ne'.isUnit,
      mul_one]

theorem frameLength_sum_frame (c : Fin 4 → ℝ) (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    frameLength G q (∑ ν, c ν • sphereFrame.cylinder.frame ν q) =
      c ⬝ᵥ (onCylinder G q).mulVec c := by
  simp only [frameLength, cylinderComponents_sum_frame, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
    rw [onCylinder]
    ring

/-- Vectors are orthonormal if the lengths of their combinations are those of the coefficients. -/
private theorem apply_eq_one_of_forall {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b : LinearMap.BilinForm ℝ V} {v : Fin n → V} (hb : ∀ i j, b (v i) (v j) = b (v j) (v i))
    (h : ∀ c : Fin n → ℝ, b (∑ i, c i • v i) (∑ i, c i • v i) = c ⬝ᵥ c) (i j : Fin n) :
    b (v i) (v j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 (i : Fin n) : b (v i) (v i) = 1 := by simpa [Pi.single_apply] using h (Pi.single i 1)
  obtain rfl | h3 := eq_or_ne i j
  · rw [h2, Matrix.one_apply_eq]
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_add, LinearMap.add_apply, h2,
      hb j i, add_dotProduct, dotProduct_add, single_one_dotProduct, h3, h3.symm, if_false] at h1
    rw [Matrix.one_apply_ne h3]
    linarith

/-- The frame is orthonormal. -/
theorem apply_liftedFrame {g : (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) →
      LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y)}
    (hg : IsFormAt (frameLength G) g y) (hy : y ∈ regular) (hR : onCylinder R (toManifold y) *
      onCylinder G (toManifold y) * (onCylinder R (toManifold y))ᵀ = 1) (i j : Fin 4) :
    g y (liftedFrame D R i y) (liftedFrame D R j y) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  have h1 (c : Fin 4 → ℝ) : g y (∑ μ, c μ • liftedFrame D R μ y) (∑ μ, c μ • liftedFrame D R μ y) =
      c ⬝ᵥ c := by
    have h2 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) toManifold y
        (∑ μ, c μ • liftedFrame D R μ y) = ∑ ν, Matrix.vecMul c (onCylinder R (toManifold y)) ν •
          sphereFrame.cylinder.frame ν (toManifold y) := by
      rw [map_sum]
      simp only [map_smul, mfderiv_liftedFrame hy, Matrix.vecMul, dotProduct, Finset.sum_smul,
        Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    refine (hg.eq _ hy).trans ((congrArg (frameLength G (toManifold y)) h2).trans ?_)
    rw [frameLength_sum_frame, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hR, Matrix.one_mulVec]
  exact apply_eq_one_of_forall (fun i j => hg.symm _ _) h1 i j

/-- **Orthonormal frames** of the manifold over the orbifold.  One of them lies over the frame
`(∂/∂t, e₁, e₂, e₃)`, turned by the matrices `R`. -/
theorem IsStructureOf.exists_frameCover (hD : IsStructureOf D S G)
    (hP : IsClosed (cylinderPoint ⁻¹' P)) (hR : IsCobordismFrame (sliceComplement S P) G R) :
    ∃ (C : InstantonKnot.FrameCover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) 4) (k : C.Index),
      C.source k = coverComplement D S P ∧ ∀ y ∈ coverComplement D S P, ∀ μ,
        C.frame k μ y = liftedFrame D R μ y := by
  have hS : IsClosed (cylinderPoint ⁻¹' S) := by
    have h1 : cylinderPoint ⁻¹' S = D.zeros := Set.ext fun q => (hD.mem_zeros_iff q).symm
    exact h1 ▸ isClosed_zeros D
  have hreg {y} (hy : y ∈ coverComplement D S P) : y ∈ regular :=
    hD.mem_regular_iff.2 fun h => hy (.inl h)
  obtain ⟨T, hT⟩ := exists_det_pos (D := D) sphereFrame.cylinder
  obtain ⟨g, hg⟩ := hD.exists_isFormAt T
  exact T.exists_frameCover (fun y => (hg y).1.symm) (fun y => (hg y).2)
    (fun X y hX => (hg y).1.contMDiffAt hX)
    ((hS.union hP).isOpen_compl.preimage contMDiff_toManifold.continuous)
    (isLocalFrameOn_liftedFrame hS hP hR fun y hy => hreg hy)
    (fun y hy => exists_liftedFrame_eq_sum (hreg hy) (hR.det_pos (mem_sliceComplement hy))
      (hT y (hreg hy)))
    fun y hy => apply_liftedFrame (hg y).1 (hreg hy) (hR.mul_mul_transpose (mem_sliceComplement hy))

end FurtherProofs.Orbifold
