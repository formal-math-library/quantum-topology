/-
Frames for metrics on the 3-sphere with cone angle `π`, carried by diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PrescribedMetric
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GivenFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ConeOrientation
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalOver

/-!
# Carried frames

A diffeomorphism of the 3-sphere carries the local equations of an orbifold to a link. So it carries
a metric with cone angle `π` along the link to a metric of the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isPositive_carried`: the orientation is kept.
* `FurtherProofs.Orbifold.exists_isGivenOver_of_coneMetric`: the frames of the metric.
* `FurtherProofs.Orbifold.exists_isOrthonormalOver_of_coneMetric`: they are orthonormal.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Manifold SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Given frames of a metric are orthonormal. -/
theorem MetricFrame.IsGivenOver.isOrthonormalOver {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold J ∞ M] {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame J M n}
    {R : M → Matrix (Fin n) (Fin n) ℝ} {r : X → M} {O : Set X} (h : T.IsGivenOver S R r O)
    {G : M → Matrix (Fin n) (Fin n) ℝ} (hG : ∀ x ∈ O, R (r x) * G (r x) * (R (r x))ᵀ = 1) :
    T.IsOrthonormalOver S G r O := by
  intro y hy hO
  rw [h y hy hO]
  exact hG _ hO

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A diffeomorphism of the 3-sphere is one of the orbifolds with cone angle `π` along the zeros of
a function and along those of local equations. -/
private theorem isLocalDiffeomorphAt_symm {ζ : SimpleFunction} {C : ConeStructure (𝓡 3) S3}
    (χ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hC : ∀ k, ∀ y ∈ C.source k,
      IsConformalAt (𝓡 3) (fun y => ζ.toFun (toQuaternion (χ y))) (C.equation k) y)
    (x : ConeSphere ζ) : OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold C) (𝓡 3) (𝓡 3)
      ((toConeSphere ζ).symm.trans χ.symm.toHomeomorph) x := by
  let q : ConeSphere ζ ≃ₜ S3 := (toConeSphere ζ).symm.trans χ.symm.toHomeomorph
  let i : OpenPartialHomeomorph (ConeSphere ζ) (ConeManifold C) := q.toOpenPartialHomeomorph
  obtain ⟨k, hk⟩ := C.exists_mem_source (q x)
  let y : Cover (𝓡 3) (ConeSphere ζ) := lift x
  have hx : ((toConeSphere ζ).symm ∘ DoubleCover.proj) y = (toConeSphere ζ).symm x :=
    congrArg (toConeSphere ζ).symm (proj_lift (I := 𝓡 3) x)
  have h1 : IsConformalAt (𝓡 3) (C.equation k ∘ χ.symm) (fun y => ζ.toFun (toQuaternion y))
      ((toConeSphere ζ).symm x) := by
    have h2 := (hC k _ hk).symm.comp (φ := χ.symm) (x := (toConeSphere ζ).symm x) χ.symm.contMDiff
    exact h2.congr .rfl (.of_forall fun u => by simp)
  obtain ⟨w, hw⟩ := (DoubleCover.isRootAt y).exists_of_isConformalAt
    (g := C.equation k ∘ χ.symm) (by rwa [hx])
  have h3 := hw.postcomp (χ.symm.isLocalDiffeomorph _)
  exact C.isLocalDiffeomorphAt DoubleCover.isFiniteQuotient.isSharp ConeManifold.isSharp (j := i)
    (mem_univ x) (π := q) (π' := id) (fun _ _ => rfl) (injOn_id _)
    ⟨k, w, (congrArg (fun z => χ.symm z ∈ C.source k) hx).mpr hk, h3⟩ (ConeManifold.isCoverAt _)
    rfl rfl

variable {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

section

variable {ζ : SimpleFunction} {T' : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T'}
  {V : Set ℍ[ℝ]} {G B : Gram} {A : Form} (hF : IsSphere V G A B F fun x => x.1)
  (hχ : (sphereOrientation 3).Preserves (sphereOrientation 3) χ)
include hF hχ

private theorem IsSphere.det_carried_pos {y : Cover (𝓡 3) (ConeSphere ζ)} (hy : y ∈ regular) :
    0 < (T'.cover.derivMatrix sphereFrame
      (((toConeSphere ζ).symm.trans χ.symm.toHomeomorph) ∘ proj) y).det := by
  have ho : sphereFrame.IsOriented (sphereOrientation 3) :=
    ⟨finrank_euclideanSpace_fin, frameSign_quatFrame _⟩
  have hd (x : S3) : 0 < (sphereFrame.derivMatrix sphereFrame χ.symm x).det := by
    obtain ⟨-, -, h1⟩ := ho.isPositive ho (j := χ.symm.toHomeomorph.toOpenPartialHomeomorph)
      χ.symm.contMDiff.contMDiffOn χ.contMDiff.contMDiffOn fun x _ => hχ.diffeomorph_symm x
    obtain ⟨B, hB, h2⟩ := h1 x (mem_univ x)
    have h3 : sphereFrame.derivMatrix sphereFrame χ.symm x = B :=
      sphereFrame.eq_of_sum_smul_frame_eq fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ _ _).symm.trans (h2 i)
    rwa [h3]
  have h1 := InstantonKnot.MetricFrame.derivMatrix_comp (T := sphereFrame) (T' := sphereFrame)
    (T'' := T'.cover) (χ.symm.contMDiff.mdifferentiable (by simp) _)
    ((DoubleCover.isRootAt y).eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))
  refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h1).symm
  rw [Matrix.det_mul]
  exact mul_pos (hF.det_derivMatrix_pos hy) (hd _)

/-- **The orientation** of the 3-sphere with a metric with cone angle `π` is that of an orbifold
which is carried to it by a diffeomorphism `χ`. -/
theorem IsSphere.isPositive_carried (hC : ∀ k, ∀ y ∈ C.source k,
      IsConformalAt (𝓡 3) (fun y => ζ.toFun (toQuaternion (χ y))) (C.equation k) y)
    {T : MetricFrame (𝓡 3) (ConeManifold C) 3} (hT : T.IsPositiveOver sphereFrame) :
    T'.IsPositive T (((toConeSphere ζ).symm.trans χ.symm.toHomeomorph :
      ConeSphere ζ ≃ₜ ConeManifold C).toOpenPartialHomeomorph) :=
  (hT.isPositive_part (T' := T') (fun _ hy => hF.det_carried_pos hχ hy) isOpen_univ
    fun x _ => isLocalDiffeomorphAt_symm χ hC x).of_eqOnSource
      ⟨(univ_inter univ).symm, fun _ _ => rfl⟩

end

section

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
  (hA : IsSingularModel Γ A) {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun)
  (g : ConeMetric ζ) (hg : IsOrbifoldMetric Γ g.gram)
  (hχ : (sphereOrientation 3).Preserves (sphereOrientation 3) χ)
  (hC : ∀ k, ∀ y ∈ C.source k,
    IsConformalAt (𝓡 3) (fun y => ζ.toFun (toQuaternion (χ y))) (C.equation k) y)
include hA hζ hg hχ hC

/-- **The frames** of a metric on the 3-sphere with cone angle `π` along a link, on an orbifold
which is carried to that of the metric by a diffeomorphism `χ`. -/
theorem exists_isGivenOver_of_coneMetric :
    ∃ T : MetricFrame (𝓡 3) (ConeManifold C) 3, T.IsPositiveOver sphereFrame ∧
      T.IsGivenOver sphereFrame (fun y => g.frameMatrix (toQuaternion y)) χ
        {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion (χ y) ∈ Γ.complement} := by
  obtain ⟨T', F, hF⟩ : ∃ (T' : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F : QuaternionBundle T'),
      IsSphere Γ.complement g.gram A g.frameMatrix F fun x => x.1 :=
    DoubleCover.exists_isSphere (hζ := hζ) g hg hA
  obtain ⟨T₀, hT₀⟩ := ConeManifold.exists_isPositiveOver C sphereFrame
  let q : ConeSphere ζ ≃ₜ S3 := (toConeSphere ζ).symm.trans χ.symm.toHomeomorph
  have hp (y : Cover (𝓡 3) (ConeSphere ζ)) :
      MDifferentiableAt (𝓡 3) (𝓡 3) ((toConeSphere ζ).symm ∘ proj) y :=
    (DoubleCover.isRootAt y).eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
  obtain ⟨T, hT, -, h1⟩ := hT₀.exists_agreesAt (κ := Unit) (T' := fun _ => T') (q := fun _ => q)
    (fun _ _ hy => hF.det_carried_pos hχ hy) (A := fun _ => univ) (fun _ => isOpen_univ)
    Subsingleton.pairwise (fun _ x _ => isLocalDiffeomorphAt_symm χ hC x) (C := fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => subset_rfl) (O := ∅) isOpen_empty fun _ _ _ h => h.elim
  let j : OpenPartialHomeomorph (ConeSphere ζ) (ConeManifold C) := q.toOpenPartialHomeomorph
  have h2 : T'.IsIdentification T j := .of_forall fun x _ => h1 () x (mem_univ _)
  have h3 (z : ConeManifold C) : (toConeSphere ζ).symm (j.symm z) = χ z :=
    (toConeSphere ζ).symm_apply_apply _
  have h4 : T'.IsGivenOver sphereFrame (fun y => g.frameMatrix (toQuaternion y))
      (toConeSphere ζ).symm {x | x.1 ∈ Γ.complement} := fun y _ hy =>
    (hF.derivMatrix_eq hy).trans (congrArg g.frameMatrix (congrArg Subtype.val
      ((toConeSphere ζ).apply_symm_apply (proj y))).symm)
  exact ⟨T, hT, fun y hy hyΓ => h4.of_isIdentification (T' := T) (j := j.symm) (fun y _ => hp y)
    h2.symm (r' := χ) (fun z _ => h3 z) y hy ⟨mem_univ _, hyΓ⟩⟩

/-- **The orthonormal frames** of a metric on the 3-sphere with cone angle `π` along a link, on an
orbifold which is carried to that of the metric by a diffeomorphism `χ`. -/
theorem exists_isOrthonormalOver_of_coneMetric :
    ∃ T : MetricFrame (𝓡 3) (ConeManifold C) 3, T.IsPositiveOver sphereFrame ∧
      T.IsOrthonormalOver sphereFrame (fun y => g.gram (toQuaternion y)) χ
        {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion (χ y) ∈ Γ.complement} := by
  obtain ⟨T, hT, h⟩ := exists_isGivenOver_of_coneMetric hA hζ g hg hχ hC
  exact ⟨T, hT, h.isOrthonormalOver fun y hy => InstantonKnot.sqrt_inv_mul_mul_transpose
    (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hg hy)⟩

end

end FurtherProofs.Orbifold
