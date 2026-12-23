/-
Rotations of the coordinates about a sphere in a 3-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Port.Manifold.Curve.Complement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereShell

/-!
# The pole of a sphere

The coordinates about a sphere may be rotated.  So that the line through the pole misses finitely
many given curves, the pole is moved to a point of the sphere outside a set of measure zero.

## Main results

* `InstantonKnot.IsSphereShell.exists_rotation`: the rotation.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {β : EuclideanSpace ℝ (Fin 3) → Y}
  {δ : ℝ}

/-- Radial lines through almost all points of the sphere miss finitely many curves. -/
theorem IsSphereShell.exists_direction (hβ : IsSphereShell o β δ) {n : ℕ} {f : Fin n → ℝ → Y}
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f j)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ s, |s - 1| < δ → ∀ j t, β (s • u) ≠ f j t := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | |‖x‖ - 1| < δ}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  let q := invFunOn β S
  have hq (x) (hx : x ∈ S) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ q (β x) := by
    have h1 := hβ.isLocalDiffeomorphAt x hx
    refine h1.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse_eventuallyEq_right, h1.localInverse_contMDiffAt.continuousAt
      (hS.mem_nhds (by rwa [h1.localInverse_left_inv h1.localInverse_mem_target]))] with y hy hy'
    rw [← hβ.injOn.leftInvOn_invFunOn hy']
    exact congrArg q hy.symm
  let dom : Fin n → Set (ℝ × ℝ) := fun j => {p | f j p.2 ∈ β '' S}
  let F : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j p => p.1 • q (f j p.2)
  have hF (j) (p) (hp : p ∈ dom j) : ContDiffAt ℝ 1 (F j) p := by
    obtain ⟨x, hx, e⟩ := hp
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => q (f j p.2)) p :=
      ContMDiffAt.comp (g := q) p (e ▸ hq x hx)
        ((hf j).comp contDiff_snd.contMDiff).contMDiffAt
    exact (contDiffAt_fst.smul (contMDiffAt_iff_contDiffAt.1 h1)).of_le (by simp)
  have hd : Dense (⋃ j, F j '' dom j)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun j => Port.dimH_image_le_of_contDiffAt (hF j)) ?_
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  obtain ⟨v, hv, hv0⟩ := hd.exists_mem_open isOpen_compl_singleton
    (exists_ne (0 : EuclideanSpace ℝ (Fin 3)))
  have hv1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv1]
  refine ⟨‖v‖⁻¹ • v, hu, fun s hs j t e => ?_⟩
  have hs0 : 0 < s := by linarith [(abs_lt.1 hs).1, hβ.lt_one]
  have hx : s • ‖v‖⁻¹ • v ∈ S := by
    change |‖s • ‖v‖⁻¹ • v‖ - 1| < δ
    rwa [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  refine hv (mem_iUnion.2 ⟨j, (‖v‖ * s⁻¹, t), ⟨_, hx, e⟩, ?_⟩)
  change (‖v‖ * s⁻¹) • q (f j t) = v
  rw [← e, show q (β _) = _ from hβ.injOn.leftInvOn_invFunOn hx, smul_smul, smul_smul,
    inv_mul_cancel_right₀ hs0.ne', mul_inv_cancel₀ hv1, one_smul]

/-- A rotation moves the pole to a given point of the sphere. -/
theorem exists_rotation_pole {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      R (EuclideanSpace.single 2 1) = u ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) R := by
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  suffices ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), R (e 2) = u ∧
      0 < LinearMap.det R.toLinearEquiv.toLinearMap by
    obtain ⟨R, hR, hd⟩ := this
    exact ⟨R, hR, Manifold.Orientation.euclidean_preserves_of_det_pos R.toContinuousLinearEquiv hd⟩
  rcases eq_or_ne (e 2) u with h | h
  · exact ⟨.refl ℝ _, h, by simp⟩
  have hd (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
      LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap = -1 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  have h0 : (ℝ ∙ e 0)ᗮ.reflection (e 2) = e 2 := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      simp [e, EuclideanSpace.inner_single_left]))
  refine ⟨(ℝ ∙ e 0)ᗮ.reflection.trans (ℝ ∙ (e 2 - u))ᗮ.reflection,
    (congrArg (ℝ ∙ (e 2 - u))ᗮ.reflection h0).trans (Submodule.reflection_sub (by simp [e, hu])),
    ?_⟩
  change 0 < LinearMap.det ((ℝ ∙ (e 2 - u))ᗮ.reflection.toLinearMap ∘ₗ
    (ℝ ∙ e 0)ᗮ.reflection.toLinearMap)
  rw [LinearMap.det_comp, hd _ (sub_ne_zero.2 h), hd _ (by simp [e])]
  norm_num

/-- A rotation of the sphere changes its coordinates. -/
theorem IsSphereShell.comp_isometry (hβ : IsSphereShell o β δ)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) R) :
    IsSphereShell o (β ∘ R) δ where
  pos := hβ.pos
  lt_one := hβ.lt_one
  injOn := hβ.injOn.comp R.injective.injOn fun x hx => by simpa using hx
  isLocalDiffeomorphAt x hx := IsLocalDiffeomorphAt.comp (𝓡 3) Y
    (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x)
    (hβ.isLocalDiffeomorphAt (R x) (by simpa using hx))
  preservesAt x hx := Manifold.Orientation.PreservesAt.comp
    (hβ.preservesAt (R x) (by simpa using hx)) (hR x)
    ((hβ.isLocalDiffeomorphAt (R x) (by simpa using hx)).contMDiffAt.mdifferentiableAt (by simp))
    R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt

/-- **The pole may be moved** so that the line through it misses finitely many curves. -/
theorem IsSphereShell.exists_rotation (hβ : IsSphereShell o β δ) {n : ℕ} {f : Fin n → ℝ → Y}
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f j)) :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      IsSphereShell o (β ∘ R) δ ∧ ∀ s, |s| < δ → ∀ j t, β (R !₂[0, 0, 1 + s]) ≠ f j t := by
  obtain ⟨u, hu, h⟩ := hβ.exists_direction hf
  obtain ⟨R, rfl, hR⟩ := exists_rotation_pole hu
  refine ⟨R, hβ.comp_isometry R hR, fun s hs j t => ?_⟩
  have h1 : (!₂[0, 0, 1 + s] : EuclideanSpace ℝ (Fin 3)) =
      (1 + s) • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [h1, map_smul]
  exact h _ (by rwa [add_sub_cancel_left]) j t

end FurtherProofs.InstantonKnot

end
