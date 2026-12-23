/-
The bundle of a model connection is locally that of the functions and one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationNear
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Rotor
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedForms
import Canon.Lemmas.FurtherProofs.SingularForms.SphereFrame
import Canon.Lemmas.FurtherProofs.SingularForms.Twisted

/-!
# Model connections and forms

The left-invariant frame of the 3-sphere gives frames of the functions and one-forms on the sphere
as an orbifold, and so isomorphisms with the bundle of a model connection near the points off the
arc.

## Main definition

* `FurtherProofs.Orbifold.sphereRotor`: the frames of the functions and one-forms.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_isConjugation_formAlgebra`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter SingularInstanton Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The unit quaternions which turn the left-invariant frame of the 3-sphere to the frames of an
orbifold over the sphere. -/
def sphereRotor (T : MetricFrame I X 3) (r : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : X) :
    ℍ[ℝ] :=
  rotor (T.cover.derivMatrix sphereFrame (r ∘ proj) (lift x))

/-- The orbifold lies over the 3-sphere, and its frames are positive at the regular points. -/
def MetricFrame.IsOverSphere (T : MetricFrame I X 3)
    (r : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∀ y ∈ (regular : Set (Cover I X)), ContMDiffAt I (𝓡 3) ∞ (r ∘ proj) y ∧
    0 < (T.cover.derivMatrix sphereFrame (r ∘ proj) y).det

variable {T : MetricFrame I X 3} {r : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

theorem MetricFrame.IsOverSphere.isSmoothAt (hr : T.IsOverSphere r) {x : X}
    (hx : (lift x : Cover I X) ∈ regular) (q : ℍ[ℝ]) :
    T.formAlgebra.IsSmoothAt (fun y => sphereRotor T r y * q * (sphereRotor T r y)⁻¹) x :=
  T.isSmoothAt_rotor (fun _ => ⟨(), mem_univ _, fun _ _ => rfl⟩)
    ((isOpen_regular.eventually_mem hx).mono hr) q

/-- Frames with the same orientation are positive as well. -/
theorem MetricFrame.IsOverSphere.of_isPositive [I.Boundaryless] (hr : T.IsOverSphere r)
    {T' : MetricFrame I X 3} (h : T'.IsPositive T (.refl X)) : T'.IsOverSphere r := fun y hy => by
  have he := isLift_refl (I := I) (proj y)
  have h1 : r ∘ proj =ᶠ[𝓝 y] (r ∘ proj) ∘ OpenPartialHomeomorph.refl (Cover I X) := .rfl
  refine ⟨(hr y hy).1, ?_⟩
  rw [InstantonKnot.MetricFrame.derivMatrix_congr h1,
    InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover)
      ((hr y hy).1.mdifferentiableAt (by simp))
      ((he.contMDiffAt (mem_univ y)).mdifferentiableAt (by simp)), Matrix.det_mul]
  exact mul_pos (h.det_pos he (mem_univ y)) (hr y hy).2

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 3}
  {r' : X' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {j : OpenPartialHomeomorph X' X} {x : X'}

/-- Where the frames of two orbifolds over the 3-sphere correspond, so do the unit quaternions. -/
theorem sphereRotor_eq (hr : T.IsOverSphere r) (hj : T'.IsIdentification T j)
    (h : ∀ x ∈ j.source, r (j x) = r' x) (hx : x ∈ j.source)
    (hx' : (lift x : Cover I' X') ∈ regular) : sphereRotor T r (j x) = sphereRotor T' r' x := by
  obtain ⟨e, he⟩ := hj x hx
  have h1 : (e (lift x)) ∈ regular := (he.mem_regular_iff he.lift_mem_source).2 hx'
  have h2 : T'.cover.derivMatrix T.cover e (lift x) = 1 :=
    T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
        ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans
          (by simp [Matrix.one_apply]))
  have h3 : r' ∘ proj =ᶠ[𝓝 (lift x)] (r ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source] with z hz
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he.proj_apply hz,
      h _ (he.proj_mem_source hz)]
  rw [sphereRotor, sphereRotor, InstantonKnot.MetricFrame.derivMatrix_congr h3,
    InstantonKnot.MetricFrame.derivMatrix_comp (T' := T.cover)
      ((hr _ h1).1.mdifferentiableAt (by simp))
      ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)), h2, one_mul, he.apply_lift]

end

/-- The points below regular points form an open set. -/
private theorem isOpen_lift_mem_regular : IsOpen {x : X | (lift x : Cover I X) ∈ regular} := by
  convert isOpenMap_proj (I := I) (X := X) _ isOpen_regular using 1
  ext x
  exact ⟨fun hx => ⟨_, hx, proj_lift x⟩, fun ⟨y, hy, h⟩ => h ▸ lift_mem_regular_iff.2 hy⟩

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram} {A : Form}
  {ζ : SimpleFunction} {T' : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T'}

/-- The points off the link and the arc form an open set. -/
theorem isOpen_coneSphere_complement : IsOpen {x : ConeSphere ζ | x.1 ∈ Γ.complement} := by
  have h : {x : ConeSphere ζ | x.1 ∈ Γ.complement} = Subtype.val ⁻¹' Γ.singularSetᶜ := by
    ext x
    exact and_iff_right (mem_sphere_zero_iff_norm.1 x.2)
  exact h ▸ Γ.isClosed_singularSet.isOpen_compl.preimage continuous_subtype_val

/-- The points off the link and the arc. -/
theorem mem_complement_iff (hζ : IsDefiningFunction Γ ζ.toFun) {x : ConeSphere ζ} :
    x.1 ∈ Γ.complement ↔ ζ.toFun x.1 ≠ 0 ∧ (toConeSphere ζ).symm x ∉ Γ.arc '' Icc 0 1 := by
  have hx := mem_sphere_zero_iff_norm.1 x.2
  have h1 : x.1 ∈ Γ.singularSet ↔
      ζ.toFun x.1 = 0 ∨ (toConeSphere ζ).symm x ∈ Γ.arc '' Icc 0 1 := by
    refine or_congr (hζ.2.1 _ hx).symm
      ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, ?_⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, ?_⟩⟩
    · exact ((toConeSphere ζ).symm_apply_eq.2 (Subtype.ext h)).symm
    · exact congrArg Subtype.val ((toConeSphere ζ).symm_apply_eq.1 h.symm)
  rw [← not_or, ← h1]
  exact and_iff_right hx

/-- **Model connections and forms** have isomorphic bundles near the points off the arc. -/
theorem IsSphere.exists_isConjugation_formAlgebra [I.Boundaryless] [T2Space X]
    (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A)
    (hF : IsSphere Γ.complement G A R F fun x => x.1) (hr : T.IsOverSphere r)
    {j : OpenPartialHomeomorph (ConeSphere ζ) X}
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := 𝓡 3) j x e) {x : ConeSphere ζ}
    (hx : x ∈ j.source) (hxΓ : (toConeSphere ζ).symm x ∉ Γ.arc '' Icc 0 1) :
    ∃ (B : Set (ConeSphere ζ)) (hB : IsOpen B) (g : ConeSphere ζ → ℍ[ℝ]), x ∈ B ∧
      F.IsConjugation T.formAlgebra (j.restrOpen B hB) {y | y.1 ∈ Γ.complement} g ∧
      ContinuousOn (fun y => (sphereRotor T r (j y))⁻¹ * g y)
        (B ∩ {y | y.1 ∈ Γ.complement}) := by
  have hp (y : X) : ‖sphereRotor T r y‖ = 1 := norm_rotor _
  have hreg {y : ConeSphere ζ} (hy : y ∈ j.source) (hyV : y.1 ∈ Γ.complement) :
      (lift (j y) : Cover I X) ∈ regular := by
    obtain ⟨e, he⟩ := hj y hy
    rw [← he.apply_lift, he.mem_regular_iff he.lift_mem_source]
    exact mem_regular_coneSphere hζ (by rwa [proj_lift])
  by_cases hxV : x.1 ∈ Γ.complement
  · obtain ⟨B, hB, hxB, h1⟩ := F.exists_isConjugation_of_mem T.formAlgebra hx (hj x hx)
      ((isOpen_coneSphere_complement.eventually_mem hxV).mono fun y hy => hF.isSmoothAt_const hy) hp
      ((isOpen_lift_mem_regular.eventually_mem (hreg hx hxV)).mono fun y hy => hr.isSmoothAt hy)
      {y | y.1 ∈ Γ.complement}
    refine ⟨B, hB, _, hxB, h1, continuousOn_const (c := 1) |>.congr fun y _ => ?_⟩
    exact inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hp]))
  -- a point of the link
  have hx0 : ζ.toFun x.1 = 0 := by_contra fun h => hxV ((mem_complement_iff hζ).2 ⟨h, hxΓ⟩)
  have hroot {y : Cover (𝓡 3) (ConeSphere ζ)} : y ∈ regular ↔ ζ.toFun (proj y).1 ≠ 0 :=
    DoubleCover.mem_regular_iff.trans ((pow_ne_zero_iff two_ne_zero).symm.trans
      (not_congr (Eq.congr_left (DoubleCover.root_sq y))))
  have hxs : x ∈ singularSet (𝓡 3) (ConeSphere ζ) := fun W hW hi =>
    hroot.1 (DoubleCover.isFiniteQuotient.isSharp _ ⟨W, hW, hi⟩)
      ((congrArg (fun y : ConeSphere ζ => ζ.toFun y.1) (proj_lift x)).trans hx0)
  obtain ⟨e, he⟩ := hj x hx
  refine F.exists_isConjugation_near IsInvolutive.isLocallyDouble
    DoubleCover.isFiniteQuotient.isSharp T.formAlgebra ⟨e, he⟩ ?_
    (.of_forall fun y hy => hF.isSmoothAt_const hy) hp ?_ (hF.isTwistedAt hζ hA hx0)
    (T.isTwistedAt_formAlgebra (he.mem_singularSet_iff.2 hxs))
  · have h1 : IsClosed (Γ.arc '' Icc 0 1) :=
      (isCompact_Icc.image Γ.contMDiff_arc.continuous).isClosed
    have h2 := ((toConeSphere ζ).symm.continuous.comp continuous_proj).continuousAt
      (x := (lift x : Cover (𝓡 3) (ConeSphere ζ))) |>.eventually (h1.isOpen_compl.mem_nhds (by
        rwa [Function.comp_apply, proj_lift]))
    filter_upwards [h2] with y hy
    exact (mem_complement_iff hζ).trans ((and_iff_left hy).trans hroot.symm)
  · filter_upwards [j.open_source.mem_nhds hx] with y hy hyV using hr.isSmoothAt (hreg hy hyV)

end FurtherProofs.Orbifold
