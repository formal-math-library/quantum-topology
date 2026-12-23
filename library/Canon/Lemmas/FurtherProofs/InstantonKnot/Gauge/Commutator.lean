/-
The bracket of two vector fields as the commutator of derivatives, at a point.
-/
import Canon.Lemmas.Manifold.FrameCommutator

/-!
# The bracket of vector fields at a point

The bracket of two vector fields which are smooth at a point `x` differentiates a function which is
twice continuously differentiable at `x` as the commutator of the derivatives along the fields.

## Main results

* `FurtherProofs.InstantonKnot.mdifferentiableAt_frameDeriv`: the derivative along a field is
  differentiable at the point.
* `FurtherProofs.InstantonKnot.mfderiv_mlieBracket_apply_of_contMDiffAt`: the bracket as a
  commutator.
-/

open Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {X : ι → (x : M) → TangentSpace I x} {f : M → V} {x : M} {i j : ι}

omit [FiniteDimensional ℝ E] in
/-- A function read in the chart about the point. -/
private theorem contDiffAt_comp_extChartAt_symm (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have hf' : ContMDiffAt I 𝓘(ℝ, V) 2 f ((extChartAt I x).symm (extChartAt I x x)) :=
    (extChartAt_to_inv (I := I) x).symm ▸ hf
  exact contMDiffAt_iff_contDiffAt.1 (hf'.comp _ ((contMDiffOn_extChartAt_symm (I := I) x)
    |>.contMDiffAt ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds
      (mem_extChartAt_target x))))

/-- A field read in the chart about the point. -/
private theorem differentiableAt_chartVectorField
    (hX : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x) :
    DifferentiableAt ℝ (chartVectorField (X i) x) (extChartAt I x x) := by
  have hX' : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M))
    ((extChartAt I x).symm (extChartAt I x x)) := (extChartAt_to_inv (I := I) x).symm ▸ hX
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 (ContMDiffAt.mpullback_vectorField_preimage
    (m := ∞) (n := ∞) hX' ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)))
    (isInvertible_mfderiv_extChartAt_symm x (mem_extChartAt_target x)) (by simp))).differentiableAt
      (by simp)

omit [FiniteDimensional ℝ E] in
/-- The derivative along a field, read in the chart about the point. -/
private theorem frameDeriv_comp_extChartAt_symm (i : ι) (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) :
    frameDeriv X i f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] fun y =>
      fderiv ℝ (f ∘ (extChartAt I x).symm) y (chartVectorField (X i) x y) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have h1 : ∀ᶠ z in 𝓝 ((extChartAt I x).symm (extChartAt I x x)), ContMDiffAt I 𝓘(ℝ, V) 2 f z := by
    rw [extChartAt_to_inv]
    exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  filter_upwards [(isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x),
    (continuousAt_extChartAt_symm (I := I) x).eventually h1] with y hy hy'
  exact (fderiv_comp_extChartAt_symm_chartVectorField (X i) x hy
    (hy'.mdifferentiableAt (by simp))).symm

/-- **Derivatives along fields are differentiable**, at a point. -/
theorem mdifferentiableAt_frameDeriv
    (hX : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x)
    (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) : MDifferentiableAt I 𝓘(ℝ, V) (frameDeriv X i f) x := by
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ (f ∘ (extChartAt I x).symm) y
      (chartVectorField (X i) x y)) (extChartAt I x x) :=
    (((contDiffAt_comp_extChartAt_symm hf).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).clm_apply (differentiableAt_chartVectorField hX)
  refine MDifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.comp_mdifferentiableAt
    (f := extChartAt I x) hd ((contMDiffAt_extChartAt (I := I) (n := 1)).mdifferentiableAt
      one_ne_zero)) ?_
  filter_upwards [(continuousAt_extChartAt (I := I) x).eventually
    (frameDeriv_comp_extChartAt_symm i hf), extChartAt_source_mem_nhds (I := I) x] with z hz hzs
  rw [Function.comp_apply, ← hz, Function.comp_apply, (extChartAt I x).left_inv hzs]

/-- **The bracket as a commutator**, at a point. -/
theorem mfderiv_mlieBracket_apply_of_contMDiffAt
    (hX : ∀ i, ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x) (i j : ι)
    (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) :
    mfderiv I 𝓘(ℝ, V) f x (VectorField.mlieBracket I (X i) (X j) x) =
      frameDeriv X i (frameDeriv X j f) x - frameDeriv X j (frameDeriv X i f) x := by
  have hy := mem_extChartAt_target (I := I) x
  have hxy : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h2 : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (h2.trans ENat.LEInfty.out)
  have hcomm (k l : ι) : frameDeriv X k (frameDeriv X l f) x =
      fderiv ℝ (fun y => fderiv ℝ (f ∘ (extChartAt I x).symm) y (chartVectorField (X l) x y))
        (extChartAt I x x) (chartVectorField (X k) x (extChartAt I x x)) := by
    have h := fderiv_comp_extChartAt_symm_chartVectorField (X k) x hy (h := frameDeriv X l f)
      (hxy.symm ▸ mdifferentiableAt_frameDeriv (hX l) hf)
    rw [hxy] at h
    rw [← (frameDeriv_comp_extChartAt_symm l hf).fderiv_eq, h]
    rfl
  -- the bracket read in the chart
  have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I x).symm) (V := X i) (W := X j) (x₀ := extChartAt I x x) (n := ∞)
    ((hxy.symm ▸ hX i).mdifferentiableAt (by simp)) ((hxy.symm ▸ hX j).mdifferentiableAt (by simp))
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds hy)) (h2.trans ENat.LEInfty.out)
  have hE (Z W : (x : E) → TangentSpace 𝓘(ℝ, E) x) :
      VectorField.mlieBracket 𝓘(ℝ, E) Z W = VectorField.lieBracket ℝ Z W := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  have hbr : chartVectorField (VectorField.mlieBracket I (X i) (X j)) x (extChartAt I x x) =
      VectorField.lieBracket ℝ (chartVectorField (X i) x) (chartVectorField (X j) x)
        (extChartAt I x x) := hpull.trans (congrFun (hE _ _) _)
  have h3 := fderiv_comp_extChartAt_symm_chartVectorField
    (VectorField.mlieBracket I (X i) (X j)) x hy (h := f)
    (hxy.symm ▸ hf.mdifferentiableAt (by simp))
  rw [hxy] at h3
  rw [← h3, hbr, hcomm i j, hcomm j i]
  exact VectorField.fderiv_apply_lieBracket (F := V) (contDiffAt_comp_extChartAt_symm hf) h2
    (differentiableAt_chartVectorField (hX j)) (differentiableAt_chartVectorField (hX i))

end FurtherProofs.InstantonKnot
