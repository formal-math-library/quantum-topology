/-
The field along a parallel of a tube that points into the disc direction.
-/
import Canon.Knot.Tube
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Fields along the parallels of a tube

Along the curve `t ↦ T i (e t, p)`, the parallel of disc coordinate `p` of a tube run at speed
`e`, a vector `w` of the disc gives the smooth field of its images, which has period `2π` in the
circle coordinate and is nowhere tangent to the parallel if `w` is not zero.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The image of the vector `w` of the disc at the point of parameter `t` of the parallel of disc
coordinate `p` of the `i`-th solid torus. -/
def parallelField (T : Tube L) (p w : ℂ) (i : Fin n) (t : ℝ) : TangentBundle (𝓡 3) M :=
  tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) ⟨(t, p), ((0 : ℝ), w)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field lies over the parallel. -/
theorem proj_parallelField (T : Tube L) (p w : ℂ) (i : Fin n) (t : ℝ) :
    (T.parallelField p w i t).proj = T i (t, p) := rfl

/-- The field is smooth. -/
theorem contMDiff_parallelField (T : Tube L) (p w : ℂ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (T.parallelField p w i) := by
  refine ((T.contMDiff i).contMDiff_tangentMap (m := ∞) (by simp)).comp ?_
  have key : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)).tangent ∞
      (fun t : ℝ => (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℂ) ℂ).symm
        ((⟨t, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))) := by
    refine contMDiff_equivTangentBundleProd_symm.comp (ContMDiff.prodMk ?_ contMDiff_const)
    exact Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)
  exact key

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field has period `2π`. -/
theorem periodic_parallelField (T : Tube L) (p w : ℂ) (i : Fin n) :
    Function.Periodic (T.parallelField p w i) (2 * Real.pi) := fun t => by
  have e : T i = T i ∘ Prod.map (fun s : ℝ => s + 2 * Real.pi) (id : ℂ → ℂ) :=
    funext fun q => (T.periodic i q.1 q.2).symm
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + 2 * Real.pi) t
      (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const _)
  have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t + 2 * Real.pi, p) := by
    have hcomp : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        (T i ∘ Prod.map (fun s : ℝ => s + 2 * Real.pi) (id : ℂ → ℂ)) (t, p)
        ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t + 2 * Real.pi, p)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ))) :=
      HasMFDerivAt.comp (t, p) (((T.contMDiff i).mdifferentiable (by simp)) _).hasMFDerivAt
        ((hshift.comp (t, p) (hasMFDerivAt_fst (t, p))).prodMk (hasMFDerivAt_snd (t, p)))
    rw [← e] at hcomp
    exact hcomp.mfderiv.trans (ContinuousLinearMap.ext fun _ => rfl)
  change (⟨_, _⟩ : TangentBundle (𝓡 3) M) = ⟨_, _⟩
  rw [Bundle.TotalSpace.mk.injEq]
  exact ⟨T.periodic i t p, heq_of_eq (congrArg (fun φ => φ ((0 : ℝ), w)) hm.symm)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of the parallel run at speed `e`. -/
theorem mfderiv_parallel_apply (T : Tube L) (p : ℂ) (i : Fin n) (e t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T i (e * s, p)) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (e * t, p) (e, (0 : ℂ)) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => e * s) t (e • ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).const_mul e)
  have h₂ := h₁.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) p t)
  have hc : (fun s => T i (e * s, p)) = T i ∘ fun s : ℝ => (e * s, p) := rfl
  rw [hc, (HasMFDerivAt.comp t (((T.contMDiff i).mdifferentiable (by simp)) _).hasMFDerivAt
    h₂).mfderiv]
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (e * t, p)) ?_
  exact Prod.ext (mul_one e) rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The field of a vector other than zero is nowhere tangent to the parallel, at any speed. -/
theorem parallelField_ne (T : Tube L) {w : ℂ} (hw : w ≠ 0) (p : ℂ) (i : Fin n) (e t c : ℝ) :
    T.parallelField p w i (e * t) ≠
      ⟨T i (e * t, p), c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T i (e * s, p)) t (1 : ℝ)⟩ := fun h => by
  have h1 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  rw [T.mfderiv_parallel_apply p i e t] at h1
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (e * t, p) ((0 : ℝ), w) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (e * t, p) (c • (e, (0 : ℂ))) :=
    h1.trans (map_smul _ _ _).symm
  have h3 := congrArg Prod.snd (T.mfderiv_injective i _ h2)
  simp at h3
  exact hw h3

end Knot.Tube

end
