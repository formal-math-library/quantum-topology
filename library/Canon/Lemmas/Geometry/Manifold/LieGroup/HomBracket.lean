/-
Lie brackets of related vector fields and the differential of a homomorphism of Lie groups.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The differential of a homomorphism of Lie groups preserves brackets

Vector fields that correspond under the differential of a smooth map have corresponding brackets.
Applied to left invariant fields this says that the differential at the unit of a smooth
homomorphism of Lie groups, possibly of infinite dimension, is a homomorphism of Lie algebras.

## Main results

* `Manifold.mfderiv_mlieBracket_of_related`: brackets of related vector fields are related.
* `GroupLieAlgebra.mfderiv_map_lie`: the differential of a homomorphism preserves brackets.
-/

open Set Filter VectorField
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']

/-- Vector fields related by a smooth map have related brackets. -/
theorem Manifold.mfderiv_mlieBracket_of_related {f : M → M'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) {V W : Π x : M, TangentSpace 𝓘(ℝ, E) x}
    {V' W' : Π x : M', TangentSpace 𝓘(ℝ, E') x} (x₀ : M)
    (hV : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (V x) = V' (f x))
    (hW : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (W x) = W' (f x))
    (dV : MDiffAt (fun x => (V x : TangentBundle 𝓘(ℝ, E) M)) x₀)
    (dW : MDiffAt (fun x => (W x : TangentBundle 𝓘(ℝ, E) M)) x₀)
    (dV' : MDiffAt (fun x => (V' x : TangentBundle 𝓘(ℝ, E') M')) (f x₀))
    (dW' : MDiffAt (fun x => (W' x : TangentBundle 𝓘(ℝ, E') M')) (f x₀)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x₀ (mlieBracket 𝓘(ℝ, E) V W x₀) =
      mlieBracket 𝓘(ℝ, E') V' W' (f x₀) := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsManifold 𝓘(ℝ, E') 2 M' := IsManifold.of_le (n := ∞) (by norm_cast)
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set ψ := extChartAt 𝓘(ℝ, E') (f x₀) with hψ
  set y₀ : E := φ x₀ with hy₀
  set F : E → E' := ψ ∘ f ∘ φ.symm with hF
  -- the fields read in the charts
  set A : E → E := fun y => mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm V (range 𝓘(ℝ, E)) y with hA
  set B : E → E := fun y => mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm W (range 𝓘(ℝ, E)) y with hB
  set A' : E' → E' := fun y => mpullbackWithin 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm V' (range 𝓘(ℝ, E')) y
    with hA'
  set B' : E' → E' := fun y => mpullbackWithin 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm W' (range 𝓘(ℝ, E')) y
    with hB'
  have hFy₀ : F y₀ = ψ (f x₀) := by simp [hF, hy₀, hφ]
  have hT : φ.target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)
  have hsym : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm y₀ :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt hT
  have hFs : ContDiffAt ℝ ∞ F y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp y₀ ?_ (ContMDiffAt.comp y₀ (hf _) hsym)
    rw [Function.comp_apply, hy₀, hφ, extChartAt_to_inv]
    exact contMDiffAt_extChartAt
  -- differentiability of the fields read in the charts
  have hd : ∀ {U : Π x : M, TangentSpace 𝓘(ℝ, E) x},
      MDiffAt (fun x => (U x : TangentBundle 𝓘(ℝ, E) M)) x₀ → DifferentiableAt ℝ
        (fun y => (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm U (range 𝓘(ℝ, E)) y : E)) y₀ :=
    fun {U} h => by
      have h' := (mdifferentiableWithinAt_univ.2 h).differentiableWithinAt_mpullbackWithin_vectorField
      simp only [preimage_univ, modelWithCornersSelf_coe, range_id, inter_self] at h' ⊢
      exact differentiableWithinAt_univ.1 h'
  have hd' : ∀ {U : Π x : M', TangentSpace 𝓘(ℝ, E') x},
      MDiffAt (fun x => (U x : TangentBundle 𝓘(ℝ, E') M')) (f x₀) → DifferentiableAt ℝ
        (fun y => (mpullbackWithin 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm U (range 𝓘(ℝ, E')) y : E'))
          (F y₀) := fun {U} h => by
      have h' := (mdifferentiableWithinAt_univ.2 h).differentiableWithinAt_mpullbackWithin_vectorField
      simp only [preimage_univ, modelWithCornersSelf_coe, range_id, inter_self, hFy₀] at h' ⊢
      exact differentiableWithinAt_univ.1 h'
  -- the map carries the fields of the source to those of the target
  have hrel : ∀ {U : Π x : M, TangentSpace 𝓘(ℝ, E) x} {U' : Π x : M', TangentSpace 𝓘(ℝ, E') x},
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (U x) = U' (f x)) →
      (fun y => fderiv ℝ F y (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm U (range 𝓘(ℝ, E)) y))
        =ᶠ[𝓝 y₀] fun y => (mpullbackWithin 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm U' (range 𝓘(ℝ, E')) (F y)
          : E') := fun {U U'} hU => by
    have hsrc : ∀ᶠ y in 𝓝 y₀, f (φ.symm y) ∈ ψ.source := by
      have hc : ContinuousAt (f ∘ φ.symm) y₀ := ContinuousAt.comp (by
        rw [hy₀, hφ, extChartAt_to_inv]; exact hf.continuous.continuousAt) hsym.continuousAt
      exact hc.preimage_mem_nhds (by
        rw [Function.comp_apply, hy₀, hφ, extChartAt_to_inv]
        exact extChartAt_source_mem_nhds _)
    filter_upwards [hT, hsrc] with y hy hys
    have ds : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
    have dψ : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') ψ (f (φ.symm y)) :=
      mdifferentiableAt_extChartAt (by simpa [hψ, extChartAt_source] using hys)
    have df : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f (φ.symm y) :=
      (hf _).mdifferentiableAt (by simp)
    have hinv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
        (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm U (range 𝓘(ℝ, E)) y) = U (φ.symm y) := by
      rw [mpullbackWithin_apply, ← mfderivWithin_univ]
      simp only [modelWithCornersSelf_coe, range_id]
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
      simp only [modelWithCornersSelf_coe, range_id] at h
      exact h.self_apply_inverse _
    have hinv' : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ (f (φ.symm y)) (U' (f (φ.symm y))) =
        mpullbackWithin 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm U' (range 𝓘(ℝ, E')) (F y) := by
      have hl : ψ.symm (F y) = f (φ.symm y) := ψ.left_inv hys
      have h := ContinuousLinearMap.inverse_eq
        (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E')) hys)
        (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓘(ℝ, E')) hys)
      rw [mpullbackWithin_apply]
      change _ = (mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm (range 𝓘(ℝ, E'))
        (ψ (f (φ.symm y)))).inverse (U' (ψ.symm (F y)))
      erw [h, hl]
    refine Eq.trans ?_ hinv'
    have hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F y = (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ (f (φ.symm y))).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (φ.symm y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y)) := by
      rw [hF, mfderiv_comp y dψ (df.comp y ds), mfderiv_comp y df ds]
      rfl
    rw [← mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun hdf _).trans ?_
    simp only [ContinuousLinearMap.comp_apply]
    erw [hinv, hU]
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have key : fderiv ℝ F y₀ (lieBracket ℝ A B y₀) = lieBracket ℝ A' B' (F y₀) := by
    have hFd : DifferentiableAt ℝ F y₀ := hFs.differentiableAt (by simp)
    rw [fderiv_apply_lieBracket hFs h2 (hd dW) (hd dV), (hrel hW).fderiv_eq, (hrel hV).fderiv_eq,
      fderiv_fun_comp y₀ (hd' dW') hFd, fderiv_fun_comp y₀ (hd' dV') hFd]
    exact congrArg₂ (· - ·) (congrArg _ (hrel hV).eq_of_nhds)
      (congrArg _ (hrel hW).eq_of_nhds)
  rw [← mlieBracketWithin_univ, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mlieBracketWithin_apply, mfderiv_extChartAt_self, mfderiv_extChartAt_self]
  erw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.inverse_id]
  simp only [preimage_univ, modelWithCornersSelf_coe, range_id, inter_self]
  have hdf₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x₀ = fderiv ℝ F y₀ := by
    rw [MDifferentiableAt.mfderiv ((hf x₀).mdifferentiableAt (by simp))]
    simp [writtenInExtChartAt, hF, hy₀, hφ, hψ]
    rfl
  rw [hdf₀]
  simp only [hA, hB, hA', hB', modelWithCornersSelf_coe, range_id] at key
  rw [hFy₀] at key
  erw [lieBracketWithin_univ, lieBracketWithin_univ]
  exact key

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ M']

variable [Group M] [LieGroup 𝓘(ℝ, E) ∞ M] [Group M'] [LieGroup 𝓘(ℝ, E') ∞ M']

/-- The differential at the unit of a smooth homomorphism of Lie groups preserves brackets. -/
theorem GroupLieAlgebra.mfderiv_map_lie [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) M]
    [LieGroup 𝓘(ℝ, E') (minSmoothness ℝ 3) M'] (φ : M →* M')
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) (v w : GroupLieAlgebra 𝓘(ℝ, E) M) :
    @id E' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ 1 ⁅v, w⁆) =
      ⁅@id (GroupLieAlgebra 𝓘(ℝ, E') M') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ 1 v),
        @id (GroupLieAlgebra 𝓘(ℝ, E') M') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ 1 w)⁆ := by
  have hrel : ∀ (u : GroupLieAlgebra 𝓘(ℝ, E) M) (g : M),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ g (mulInvariantVectorField u g) =
        mulInvariantVectorField
          (@id (GroupLieAlgebra 𝓘(ℝ, E') M') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ 1 u)) (φ g) := fun u g => by
    have hL := (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := g) 1).mdifferentiableAt (by simp)
    have hL' := (contMDiff_mul_left (I := 𝓘(ℝ, E')) (n := ∞) (a := φ g) 1).mdifferentiableAt
      (by simp)
    have h1 := mfderiv_comp_apply_of_eq (I' := 𝓘(ℝ, E)) 1 (g := φ) (f := fun b : M => g * b)
      ((hφ g).mdifferentiableAt (by simp)) hL (mul_one g) u
    have h2 := mfderiv_comp_apply_of_eq (I' := 𝓘(ℝ, E')) 1 (g := fun b : M' => φ g * b) (f := φ)
      hL' ((hφ _).mdifferentiableAt (by simp)) (map_one φ) u
    rw [show (φ : M → M') ∘ (fun b : M => g * b) = (fun b : M' => φ g * b) ∘ φ from
      funext fun b => map_mul φ g b, h2] at h1
    exact h1.symm
  have h := Manifold.mfderiv_mlieBracket_of_related hφ 1 (hrel v) (hrel w)
    (mdifferentiableAt_mulInvariantVectorField v) (mdifferentiableAt_mulInvariantVectorField w)
    (mdifferentiableAt_mulInvariantVectorField _) (mdifferentiableAt_mulInvariantVectorField _)
  rw [map_one] at h
  exact h

end
