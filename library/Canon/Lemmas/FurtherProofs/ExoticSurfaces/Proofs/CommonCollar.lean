/-
Surfaces in the four-ball that agree in a collar of the sphere.
-/
import Canon.Knot.CobordismStack
import Canon.Lemmas.FloerApplications.HaydenSundberg.TopologicalIsotopy
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.SlabNorm

/-!
# Surfaces in the four-ball with a common collar

Two surfaces in the ball are topologically isotopic rel boundary.  The same cobordism stacked below
both puts them into the ball of radius `3 / 4` and adds the same piece in the collar outside, so the
new surfaces are topologically isotopic rel boundary as well.

## Main results

* `FurtherProofs.ExoticSurfaces.topologicallyIsotopicRelBoundary_stack`.
-/

open scoped Manifold
open Metric Set Knot Knot.LinkCobordism AlexanderTrick FarFloer.HaydenSundberg

noncomputable section

namespace FurtherProofs.ExoticSurfaces

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map that fixes the ball of radius `1 / 2` and halves the distances to it. -/
private def squeeze (y : E) : E := (1 / 2 + (4 * max ‖y‖ (1 / 2))⁻¹) • y

/-- The radial map that fixes the ball of radius `1 / 2` and doubles the distances to it. -/
private def stretch (y : E) : E := (2 - (2 * max ‖y‖ (1 / 2))⁻¹) • y

private theorem continuous_squeeze : Continuous (squeeze : E → E) := by
  refine Continuous.smul (continuous_const.add (Continuous.inv₀ (by fun_prop) fun y => ?_))
    continuous_id
  have : (1 / 2 : ℝ) ≤ max ‖y‖ (1 / 2) := le_max_right _ _
  linarith

private theorem continuous_stretch : Continuous (stretch : E → E) := by
  refine Continuous.smul (continuous_const.sub (Continuous.inv₀ (by fun_prop) fun y => ?_))
    continuous_id
  have : (1 / 2 : ℝ) ≤ max ‖y‖ (1 / 2) := le_max_right _ _
  linarith

/-- On the rays the first map is `r ↦ r / 2 + 1 / 4` from the radius `1 / 2` on. -/
private theorem squeeze_smul {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 1 / 2 ≤ r) :
    squeeze (r • u) = (r / 2 + 1 / 4) • u := by
  have h : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
  rw [squeeze, h, max_eq_left hr, smul_smul]
  congr 1
  field_simp [show r ≠ 0 by linarith]

/-- On the rays the second map is `r ↦ 2 * r - 1 / 2` from the radius `1 / 2` on. -/
private theorem stretch_smul {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 1 / 2 ≤ r) :
    stretch (r • u) = (2 * r - 1 / 2) • u := by
  have h : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
  rw [stretch, h, max_eq_left hr, smul_smul]
  congr 1
  field_simp [show r ≠ 0 by linarith]

private theorem squeeze_of_norm_le {y : E} (hy : ‖y‖ ≤ 1 / 2) : squeeze y = y := by
  rw [squeeze, max_eq_right hy]
  norm_num

private theorem stretch_of_norm_le {y : E} (hy : ‖y‖ ≤ 1 / 2) : stretch y = y := by
  rw [stretch, max_eq_right hy]
  norm_num

/-- A vector that is not short lies on the ray of a unit vector. -/
private theorem exists_eq_smul {y : E} (hy : 1 / 2 < ‖y‖) : ∃ u : E, ‖u‖ = 1 ∧ y = ‖y‖ • u := by
  have h : ‖y‖ ≠ 0 := by linarith
  exact ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h],
    by rw [smul_smul, mul_inv_cancel₀ h, one_smul]⟩

private theorem stretch_squeeze (y : E) : stretch (squeeze y) = y := by
  rcases le_or_gt ‖y‖ (1 / 2) with hy | hy
  · rw [squeeze_of_norm_le hy, stretch_of_norm_le hy]
  · obtain ⟨u, hu, e⟩ := exists_eq_smul hy
    rw [e, squeeze_smul hu hy.le, stretch_smul hu (by linarith)]
    congr 1
    ring

private theorem squeeze_stretch (y : E) : squeeze (stretch y) = y := by
  rcases le_or_gt ‖y‖ (1 / 2) with hy | hy
  · rw [stretch_of_norm_le hy, squeeze_of_norm_le hy]
  · obtain ⟨u, hu, e⟩ := exists_eq_smul hy
    rw [e, stretch_smul hu hy.le, squeeze_smul hu (by linarith)]
    congr 1
    ring

private theorem norm_squeeze_le {y : E} (hy : ‖y‖ ≤ 1) : ‖squeeze y‖ ≤ 1 := by
  rcases le_or_gt ‖y‖ (1 / 2) with h | h
  · rwa [squeeze_of_norm_le h]
  · obtain ⟨u, hu, e⟩ := exists_eq_smul h
    rw [e, squeeze_smul hu h.le, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

private theorem norm_stretch_le {y : E} (hy : ‖y‖ ≤ 3 / 4) : ‖stretch y‖ ≤ 1 := by
  rcases le_or_gt ‖y‖ (1 / 2) with h | h
  · rw [stretch_of_norm_le h]
    linarith
  · obtain ⟨u, hu, e⟩ := exists_eq_smul h
    rw [e, stretch_smul hu h.le, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

private theorem one_le_norm_stretch {y : E} (hy : 3 / 4 ≤ ‖y‖) : 1 ≤ ‖stretch y‖ := by
  obtain ⟨u, hu, e⟩ := exists_eq_smul (show 1 / 2 < ‖y‖ by linarith)
  rw [e, stretch_smul hu (by linarith), norm_smul, hu, mul_one,
    Real.norm_of_nonneg (by linarith)]
  linarith

/-- A map of the ball moved into the ball of radius `3 / 4`, the identity outside. -/
private def inner (f : closedBall (0 : E) 1 → closedBall (0 : E) 1) (y : E) : E :=
  squeeze (ext f (stretch y))

variable {f : closedBall (0 : E) 1 → closedBall (0 : E) 1}

private theorem inner_of_le (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) {y : E}
    (hy : 3 / 4 ≤ ‖y‖) : inner f y = y := by
  rw [inner, ext_of_one_le hf (one_le_norm_stretch hy), squeeze_stretch]

private theorem norm_inner_le (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) {y : E}
    (hy : ‖y‖ ≤ 1) : ‖inner f y‖ ≤ 1 := by
  rcases le_total ‖y‖ (3 / 4) with h | h
  · exact norm_squeeze_le (norm_ext_le f (norm_stretch_le h))
  · rwa [inner_of_le hf h]

private theorem continuous_inner (hf : Continuous f) : Continuous (inner f) :=
  continuous_squeeze.comp ((continuous_id.add (continuous_disp hf)).comp continuous_stretch)

private theorem inner_inner {f' : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x)
    (hf' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f' x = x) (h : f ∘ f' = id) (y : E) :
    inner f (inner f' y) = y := by
  rw [inner, inner, stretch_squeeze, ← ext_comp hf hf', h, ext_id, squeeze_stretch]

end squeeze

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {L₂ : Link 𝓘(ℝ, E3) E3 0}

/-- A map of the ball that carries one surface into another carries, moved into the smaller ball,
the first surface with its collar into the second one with the same collar. -/
private theorem inner_mem_ballSurface_stack (S : LinkCobordism L₀ L₁) {D D' : LinkCobordism L₁ L₂}
    {f : closedBall (0 : E4) 1 → closedBall (0 : E4) 1}
    (hf : ∀ x : closedBall (0 : E4) 1, ‖(x : E4)‖ = 1 → f x = x)
    (h : ∀ x : closedBall (0 : E4) 1, (x : E4) ∈ D.ballSurface → (f x : E4) ∈ D'.ballSurface)
    {y : E4} (hy : y ∈ (S.stack D).ballSurface) : inner f y ∈ (S.stack D').ballSurface := by
  obtain ⟨⟨x, t⟩, ⟨hx, ht₀, ht₁⟩, rfl⟩ := hy
  simp only at ht₀ ht₁
  have hn (x : E3) : ‖(stereoInv x : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 (stereoInv x).2
  rcases hx with ⟨ht, hx⟩ | ⟨ht, hx⟩
  · replace ht : t ≤ 1 / 2 := ht
    rw [inner_of_le hf]
    · exact ⟨(x, t), ⟨Or.inl ⟨ht, hx⟩, ht₀, ht₁⟩, rfl⟩
    · rw [norm_slabToBall_eq (p := (x, t)) (show t < 2 by linarith)]
      show 3 / 4 ≤ 1 - t / 2
      linarith
  · replace ht : 1 / 2 ≤ t := ht
    have e : stretch (slabToBall (x, t)) = slabToBall (x, 2 * t - 1) := by
      rw [slabToBall, slabToBall]
      simp only
      rw [stretch_smul (hn x) (by linarith)]
      congr 1
      ring
    have hD : slabToBall (x, 2 * t - 1) ∈ D.ballSurface :=
      ⟨(x, 2 * t - 1), ⟨hx, by simp only; linarith, by simp only; linarith⟩, rfl⟩
    have hle : ‖slabToBall (x, 2 * t - 1)‖ ≤ 1 := by
      rw [norm_slabToBall_eq (p := (x, 2 * t - 1)) (show 2 * t - 1 < 2 by linarith)]
      simp only
      linarith
    rw [inner, e, ext_of_norm_le f hle]
    obtain ⟨⟨x', t'⟩, ⟨hx', ht'₀, ht'₁⟩, e'⟩ := h ⟨_, mem_closedBall_zero_iff.2 hle⟩ hD
    simp only at ht'₀ ht'₁
    rw [← e']
    refine ⟨(x', (t' + 1) / 2), ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only
      linarith
    · rwa [show 2 * ((x', (t' + 1) / 2) : E3 × ℝ).2 - 1 = t' by simp only; ring]
    · simp only
      linarith
    · simp only
      linarith
    · rw [slabToBall, slabToBall]
      simp only
      rw [squeeze_smul (hn x') (by linarith)]
      congr 1
      ring

/-- **A common collar.**  Surfaces that are topologically isotopic rel boundary remain so when the
same cobordism is stacked below both. -/
theorem topologicallyIsotopicRelBoundary_stack (S : LinkCobordism L₀ L₁)
    {D D' : LinkCobordism L₁ L₂}
    (h : TopologicallyIsotopicRelBoundary D.ballSurface D'.ballSurface) :
    TopologicallyIsotopicRelBoundary (S.stack D).ballSurface (S.stack D').ballSurface := by
  rw [topologicallyIsotopicRelBoundary_iff_exists_homeomorph] at h ⊢
  obtain ⟨-, hD', f, hf, hfD⟩ := h
  have hf' (x : closedBall (0 : E4) 1) (hx : ‖(x : E4)‖ = 1) : f.symm x = x := by
    rw [Homeomorph.symm_apply_eq, hf x hx]
  have hsub (D : LinkCobordism L₁ L₂) : (S.stack D).ballSurface ⊆ closedBall 0 1 := by
    rintro _ ⟨⟨x, t⟩, ⟨-, ht₀, ht₁⟩, rfl⟩
    simp only at ht₀ ht₁
    rw [mem_closedBall_zero_iff, norm_slabToBall_eq (p := (x, t)) (show t < 2 by linarith)]
    simp only
    linarith
  have hmaps (x : closedBall (0 : E4) 1) (hx : (x : E4) ∈ D.ballSurface) :
      (f x : E4) ∈ D'.ballSurface := hfD ▸ ⟨x, hx, rfl⟩
  have hmaps' (x : closedBall (0 : E4) 1) (hx : (x : E4) ∈ D'.ballSurface) :
      (f.symm x : E4) ∈ D.ballSurface := by
    obtain ⟨z, hz, e⟩ := hfD.symm ▸ hx
    rwa [← show z = f.symm x from (f.eq_symm_apply.2 (Subtype.ext e))]
  let g : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1 :=
    { toFun := fun x => ⟨inner f x, mem_closedBall_zero_iff.2 <|
        norm_inner_le hf (mem_closedBall_zero_iff.1 x.2)⟩
      invFun := fun x => ⟨inner f.symm x, mem_closedBall_zero_iff.2 <|
        norm_inner_le hf' (mem_closedBall_zero_iff.1 x.2)⟩
      left_inv := fun x => Subtype.ext (inner_inner hf' hf (by ext; simp) _)
      right_inv := fun x => Subtype.ext (inner_inner hf hf' (by ext; simp) _)
      continuous_toFun :=
        ((continuous_inner f.continuous).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_inner f.symm.continuous).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨hsub D, hsub D', g, fun x hx => Subtype.ext (inner_of_le hf (by rw [hx]; norm_num)), ?_⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact inner_mem_ballSurface_stack S hf hmaps hx
  · exact ⟨⟨inner f.symm y, mem_closedBall_zero_iff.2 <|
      norm_inner_le hf' (mem_closedBall_zero_iff.1 (hsub D' hy))⟩,
      inner_mem_ballSurface_stack S hf' hmaps' hy, inner_inner hf hf' (by ext; simp) _⟩

end FurtherProofs.ExoticSurfaces

end
