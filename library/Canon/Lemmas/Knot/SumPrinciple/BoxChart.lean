/-
Box charts of a smooth surface of Euclidean three-space through two given points.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Analysis.SmoothPush
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Box charts of a surface through two points

A *box chart* of a set `S` of `ℝ³` inside a set `N` is a smooth injective map `τ` of the whole of
`ℝ³` into `N` with positive Jacobian determinant that flattens `S`: a point `τ x` lies on `S`
exactly when `x` lies on the coordinate plane `x₀ = 0`.

## Main results

* `Knot.IsSurfaceAt.exists_isBoxChart`: a smooth surface has a box chart at each of its points,
  inside any given neighbourhood of the point.
* `Knot.IsBoxChart.exists_of_mem_range`: two box charts with a common point of the surface can
  be merged: a box chart through a point of the first and a point of the second.
* `Knot.exists_isBoxChart_of_isPreconnected`: any two points of a connected relatively open
  piece `U` of a smooth surface lie in one box chart inside a prescribed neighbourhood of `U`.
* `Knot.exists_boxChart`: two distinct points of a connected piece `S ∩ V` (`V` open) of a smooth
  surface lie in a box chart with range inside `V`, at the places `(0, 1, 0)` and `(0, -1, 0)`.
* `Knot.exists_pointPush`: a point of a connected piece `S ∩ V` of a smooth surface can be pushed
  to any other point of the piece by a diffeomorphism onto its image that preserves the surface
  and is the identity off a compact subset of `V`.

The second statement pushes the common point to the other point of the second chart by a
diffeomorphism of `ℝ³` supported in the second chart that preserves the surface
(`SmoothPush.exists_isPush_segment` implanted through the chart); the third follows because the
points that share a box chart with a given point form a relatively open and closed subset of the
piece; the last one precomposes the chart with an affine map of positive determinant that
preserves the first coordinate (`Knot.exists_affine_apply_zero_eq`).
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot

/-- The map `τ` is a *box chart* of the set `S` inside `N`: a smooth injective map of the whole
of `ℝ³` into `N`, with positive Jacobian determinant, such that `τ x` lies on `S` exactly when
`x` lies on the plane `x₀ = 0`. -/
structure IsBoxChart (S N : Set (EuclideanSpace ℝ (Fin 3)))
    (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- A box chart is smooth. -/
  contDiff : ContDiff ℝ ∞ τ
  /-- A box chart is injective. -/
  injective : Function.Injective τ
  /-- The Jacobian determinant of a box chart is positive. -/
  det_pos : ∀ x, 0 < (fderiv ℝ τ x).det
  /-- A box chart flattens the surface onto the plane `x₀ = 0`. -/
  mem_iff : ∀ x, τ x ∈ S ↔ x 0 = 0
  /-- The image of a box chart lies in `N`. -/
  range_subset : range τ ⊆ N

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A differentiable map with a differentiable left inverse has invertible differential. -/
theorem det_fderiv_ne_zero_of_leftInverse {f g : F → F} {x : F}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) (h : ∀ x, g (f x) = x) :
    (fderiv ℝ f x).det ≠ 0 := by
  have h1 : fderiv ℝ (g ∘ f) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := fderiv_comp x hg hf
  have hid : g ∘ f = id := funext h
  rw [hid, fderiv_id] at h1
  have h2 : (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det = 1 := by
    rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, ← h1]
    exact LinearMap.det_id
  intro h0
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

omit [FiniteDimensional ℝ F] in
/-- The Jacobian determinant of a smooth map of a normed space into itself that vanishes nowhere
has constant sign. -/
theorem forall_det_pos_or_forall_det_neg {f : F → F} (hf : ContDiff ℝ ∞ f)
    (hdet : ∀ x, (fderiv ℝ f x).det ≠ 0) :
    (∀ x, 0 < (fderiv ℝ f x).det) ∨ ∀ x, (fderiv ℝ f x).det < 0 := by
  have hc : Continuous fun x => (fderiv ℝ f x).det :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.mp hcon
  obtain ⟨x, hx⟩ := not_forall.mp h1
  obtain ⟨y, hy⟩ := not_forall.mp h2
  rw [not_lt] at hx hy
  have h0 : (0 : ℝ) ∈ range fun x => (fderiv ℝ f x).det :=
    intermediate_value_univ x y hc ⟨hx, hy⟩
  obtain ⟨z, hz⟩ := h0
  exact hdet z hz

end General

namespace IsBoxChart

variable {S N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {τ τ₁ τ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A box chart inside `N` is a box chart inside every larger set. -/
theorem mono (h : IsBoxChart S N τ) (hN : N ⊆ N') : IsBoxChart S N' τ :=
  { h with range_subset := h.range_subset.trans hN }

/-- The image of a box chart is open. -/
theorem isOpen_range (h : IsBoxChart S N τ) : IsOpen (range τ) :=
  (SmoothPush.isOpenMap_of_det_ne_zero h.contDiff fun x => (h.det_pos x).ne').isOpen_range

/-- A box chart followed by a smooth injective map with positive Jacobian determinant that
preserves the surface and the set `N` is a box chart. -/
theorem comp_left (h : IsBoxChart S N τ)
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiff ℝ ∞ Ψ)
    (hinj : Function.Injective Ψ) (hdet : ∀ y, 0 < (fderiv ℝ Ψ y).det)
    (hS : ∀ y, Ψ y ∈ S ↔ y ∈ S) (hN : ∀ y ∈ N, Ψ y ∈ N) : IsBoxChart S N (Ψ ∘ τ) where
  contDiff := hΨ.comp h.contDiff
  injective := hinj.comp h.injective
  det_pos x := by
    have h1 : fderiv ℝ (Ψ ∘ τ) x = (fderiv ℝ Ψ (τ x)).comp (fderiv ℝ τ x) :=
      fderiv_comp x ((hΨ.differentiable (by simp)) (τ x))
        ((h.contDiff.differentiable (by simp)) x)
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdet _) (h.det_pos x)
  mem_iff x := (hS (τ x)).trans (h.mem_iff x)
  range_subset := by
    rintro _ ⟨x, rfl⟩
    exact hN _ (h.range_subset (mem_range_self x))

/-- A box chart composed with a smooth injective map of the source with positive Jacobian
determinant that preserves the plane `x₀ = 0` is a box chart. -/
theorem comp_right (h : IsBoxChart S N τ)
    {ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hρ : ContDiff ℝ ∞ ρ)
    (hinj : Function.Injective ρ) (hdet : ∀ y, 0 < (fderiv ℝ ρ y).det)
    (h0 : ∀ y, ρ y 0 = 0 ↔ y 0 = 0) : IsBoxChart S N (τ ∘ ρ) where
  contDiff := h.contDiff.comp hρ
  injective := h.injective.comp hinj
  det_pos x := by
    have h1 : fderiv ℝ (τ ∘ ρ) x = (fderiv ℝ τ (ρ x)).comp (fderiv ℝ ρ x) :=
      fderiv_comp x ((h.contDiff.differentiable (by simp)) (ρ x))
        ((hρ.differentiable (by simp)) x)
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (h.det_pos _) (hdet x)
  mem_iff x := (h.mem_iff (ρ x)).trans (h0 x)
  range_subset := by
    rintro _ ⟨x, rfl⟩
    exact h.range_subset (mem_range_self (ρ x))

/-- **Moving a point inside a box chart.**  For two points `τ a`, `τ b` of the surface in the
image of a box chart `τ` there is a smooth injective map `Ψ` of `ℝ³` with positive Jacobian
determinant that preserves the surface, is the identity off a compact subset `K` of the image of
`τ`, maps `K` into itself, and takes `τ a` to `τ b`. -/
theorem exists_move (h : IsBoxChart S N τ) {a b : EuclideanSpace ℝ (Fin 3)} (ha : a 0 = 0)
    (hb : b 0 = 0) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ Ψ ∧
      Function.Injective Ψ ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y ∈ S ↔ y ∈ S) ∧
      IsCompact K ∧ K ⊆ range τ ∧ (∀ y, y ∉ K → Ψ y = y) ∧ (∀ y ∈ K, Ψ y ∈ K) ∧
      Ψ (τ a) = τ b := by
  obtain ⟨K, T, hK, -, hT, hTa⟩ :=
    SmoothPush.exists_isPush_segment (a := a) (b := b) isOpen_univ (subset_univ _)
  have hT0 : ∀ z, T z 0 = z 0 := by
    intro z
    obtain ⟨s, hs⟩ := hT.exists_smul z
    rw [hs]
    simp [ha, hb]
  refine ⟨SmoothPush.implant τ T, τ '' K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SmoothPush.contDiff_implant h.contDiff h.injective (fun x => (h.det_pos x).ne')
      hT.contDiff hK hT.eq_self
  · exact SmoothPush.injective_implant h.injective T.injective
  · exact SmoothPush.det_fderiv_implant_pos h.contDiff h.injective h.det_pos hT.contDiff
      hT.det_pos hK hT.eq_self
  · intro y
    by_cases hy : y ∈ range τ
    · obtain ⟨z, rfl⟩ := hy
      rw [SmoothPush.implant_apply h.injective, h.mem_iff, h.mem_iff, hT0]
    · rw [SmoothPush.implant_of_notMem T hy]
  · exact hK.image h.contDiff.continuous
  · exact image_subset_range τ K
  · exact fun y hy => SmoothPush.implant_of_notMem_image h.injective hT.eq_self hy
  · rintro _ ⟨z, hz, rfl⟩
    rw [SmoothPush.implant_apply h.injective]
    refine ⟨T z, ?_, rfl⟩
    by_contra hTz
    have h1 : T z = z := T.injective (hT.eq_self _ hTz)
    exact hTz (h1.symm ▸ hz)
  · rw [SmoothPush.implant_apply h.injective, hTa]

/-- **Merging two box charts.**  If two box charts of `S` inside `N` have a common point `q` of
`S`, then for every point `p` of the first and every point `r` of the second that lies on `S`
there is a box chart of `S` inside `N` through `p` and `r`. -/
theorem exists_of_mem_range (h₁ : IsBoxChart S N τ₁) (h₂ : IsBoxChart S N τ₂)
    {p q r : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range τ₁) (hq₁ : q ∈ range τ₁)
    (hq₂ : q ∈ range τ₂) (hr : r ∈ range τ₂) (hqS : q ∈ S) (hrS : r ∈ S) :
    ∃ τ, IsBoxChart S N τ ∧ p ∈ range τ ∧ r ∈ range τ := by
  by_cases hp₂ : p ∈ range τ₂
  · exact ⟨τ₂, h₂, hp₂, hr⟩
  · obtain ⟨a, rfl⟩ := hq₂
    obtain ⟨b, rfl⟩ := hr
    obtain ⟨x₁, rfl⟩ := hp
    obtain ⟨x₂, hx₂⟩ := hq₁
    obtain ⟨Ψ, K, hΨ, hinj, hdet, hS, -, hKτ, hfix, hKK, hab⟩ :=
      h₂.exists_move ((h₂.mem_iff a).mp hqS) ((h₂.mem_iff b).mp hrS)
    have hN : ∀ y ∈ N, Ψ y ∈ N := by
      intro y hy
      by_cases hyK : y ∈ K
      · exact h₂.range_subset (hKτ (hKK y hyK))
      · rwa [hfix y hyK]
    refine ⟨Ψ ∘ τ₁, h₁.comp_left hΨ hinj hdet hS hN, ⟨x₁, ?_⟩, ⟨x₂, ?_⟩⟩
    · exact hfix _ fun hpK => hp₂ (hKτ hpK)
    · show Ψ (τ₁ x₂) = τ₂ b
      rw [hx₂, hab]

end IsBoxChart

/-- The reflection of `ℝ³` in the plane `x₂ = 0` does not change the first coordinate. -/
theorem reflection_single_two_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection x 0 = x 0 := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp

/-- The reflection of `ℝ³` in the plane `x₂ = 0` has negative determinant. -/
theorem det_reflection_single_two_neg :
    LinearMap.det
      ((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
  have hv : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp at this
  have h1 := (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  rw [show ((Submodule.span ℝ
      {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = _ from rfl, h1]
  norm_num

/-- **Box charts exist locally.**  If `S` is a smooth surface near its point `p`, then inside
every open set `N` containing `p` there is a box chart of `S` whose value at the origin is
`p`. -/
theorem IsSurfaceAt.exists_isBoxChart {S N : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (h : IsSurfaceAt S p) (hp : p ∈ S) (hN : IsOpen N)
    (hpN : p ∈ N) : ∃ τ, IsBoxChart S N τ ∧ τ 0 = p := by
  obtain ⟨φ, hφ, hpφ, hS⟩ := h
  have hφs : ContDiffOn ℝ ∞ φ φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  have hφt : ContDiffOn ℝ ∞ φ.symm φ.target := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  set c : EuclideanSpace ℝ (Fin 3) := φ p with hc
  have hct : c ∈ φ.target := φ.map_source hpφ
  have hc0 : c 0 = 0 := by
    have h1 : c ∈ φ '' (φ.source ∩ S) := ⟨p, ⟨hpφ, hp⟩, rfl⟩
    rw [hS] at h1
    exact h1.2
  have hW : IsOpen (φ.target ∩ φ.symm ⁻¹' N) := φ.isOpen_inter_preimage_symm hN
  have hcW : c ∈ φ.target ∩ φ.symm ⁻¹' N := by
    refine ⟨hct, ?_⟩
    rw [mem_preimage, hc, φ.left_inv hpφ]
    exact hpN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW c hcW
  set B : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univUnitBall with hB
  set u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => B x with hu
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  have hu1 : ∀ x, u x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    B.map_source (mem_univ x)
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => c + ε • u x with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => c).add (hus.const_smul ε)
  have hσball : ∀ x, σ x ∈ ball c ε := by
    intro x
    rw [mem_ball, dist_eq_norm, hσ]
    simp only [add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    have := mem_ball_zero_iff.mp (hu1 x)
    exact mul_lt_of_lt_one_right hε this
  have hσW : ∀ x, σ x ∈ φ.target ∩ φ.symm ⁻¹' N := fun x => hball (hσball x)
  have hσinj : Function.Injective σ := by
    intro x y hxy
    have h1 : ε • u x = ε • u y := add_left_cancel hxy
    have h2 : u x = u y := smul_right_injective _ hε.ne' h1
    exact B.injOn (mem_univ x) (mem_univ y) h2
  have hσ0 : ∀ x, σ x 0 = 0 ↔ x 0 = 0 := by
    intro x
    have h1 : σ x 0 = ε * ((√(1 + ‖x‖ ^ 2))⁻¹ * x 0) := by
      simp only [hσ, hu, hB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, zero_add,
        OpenPartialHomeomorph.univUnitBall_apply]
    have h2 : (√(1 + ‖x‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [h1]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hε.ne'
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h2
        · exact h
    · intro h
      rw [h, mul_zero, mul_zero]
  set τ₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => φ.symm (σ x) with hτ₀
  have hτ₀s : ContDiff ℝ ∞ τ₀ := hφt.comp_contDiff hσs fun x => (hσW x).1
  have hτ₀inj : Function.Injective τ₀ := fun x y hxy =>
    hσinj (φ.symm.injOn (hσW x).1 (hσW y).1 hxy)
  have hτ₀S : ∀ x, τ₀ x ∈ S ↔ x 0 = 0 := by
    intro x
    rw [← hσ0 x]
    constructor
    · intro hx
      have h1 : σ x ∈ φ '' (φ.source ∩ S) :=
        ⟨τ₀ x, ⟨φ.map_target (hσW x).1, hx⟩, φ.right_inv (hσW x).1⟩
      rw [hS] at h1
      exact h1.2
    · intro hx
      have h1 : σ x ∈ φ '' (φ.source ∩ S) := by
        rw [hS]
        exact ⟨(hσW x).1, hx⟩
      obtain ⟨z, ⟨hzs, hzS⟩, hz⟩ := h1
      have h2 : τ₀ x = z := by
        rw [hτ₀]
        simp only
        rw [← hz, φ.left_inv hzs]
      rw [h2]
      exact hzS
  have hτ₀N : range τ₀ ⊆ N := by
    rintro _ ⟨x, rfl⟩
    exact (hσW x).2
  have hτ₀0 : τ₀ 0 = p := by
    rw [hτ₀]
    simp only [hσ, hu, hB, OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero, add_zero]
    exact φ.left_inv hpφ
  -- the differential of `τ₀` is invertible: `τ₀` has a differentiable left inverse
  have hτ₀det : ∀ x, (fderiv ℝ τ₀ x).det ≠ 0 := by
    intro x
    set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      B.symm (ε⁻¹ • (φ y - c)) with hg
    have hgl : ∀ x, g (τ₀ x) = x := by
      intro x
      simp only [hg, hτ₀]
      rw [φ.right_inv (hσW x).1]
      simp only [hσ, add_sub_cancel_left]
      rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      exact B.left_inv (mem_univ x)
    refine det_fderiv_ne_zero_of_leftInverse (g := g) ?_
      ((hτ₀s.differentiable (by simp)) x) hgl
    have h1 : DifferentiableAt ℝ φ (τ₀ x) :=
      (hφs.contDiffAt (φ.open_source.mem_nhds (φ.map_target (hσW x).1))).differentiableAt
        (by simp)
    have h2 : DifferentiableAt ℝ (fun y => ε⁻¹ • (φ y - c)) (τ₀ x) :=
      (h1.sub_const c).const_smul ε⁻¹
    have h3 : ε⁻¹ • (φ (τ₀ x) - c) = u x := by
      simp only [hτ₀]
      rw [φ.right_inv (hσW x).1]
      simp only [hσ, add_sub_cancel_left]
      rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    have h4 : DifferentiableAt ℝ B.symm (ε⁻¹ • (φ (τ₀ x) - c)) := by
      rw [h3]
      exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
        (isOpen_ball.mem_nhds (hu1 x))).differentiableAt (by simp)
    exact h4.comp (τ₀ x) h2
  rcases forall_det_pos_or_forall_det_neg hτ₀s hτ₀det with hpos | hneg
  · exact ⟨τ₀, ⟨hτ₀s, hτ₀inj, hpos, hτ₀S, hτ₀N⟩, hτ₀0⟩
  · set R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection with hR
    have hRs : ContDiff ℝ ∞ R := R.contDiff
    have hτ : ContDiff ℝ ∞ (τ₀ ∘ R) := hτ₀s.comp hRs
    refine ⟨τ₀ ∘ R, ⟨hτ, hτ₀inj.comp R.injective, ?_, ?_, ?_⟩, ?_⟩
    · intro x
      have h1 : fderiv ℝ (τ₀ ∘ R) x = (fderiv ℝ τ₀ (R x)).comp (fderiv ℝ R x) :=
        fderiv_comp x ((hτ₀s.differentiable (by simp)) (R x))
          ((hRs.differentiable (by simp)) x)
      have h2 : fderiv ℝ R x = (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)) := R.toContinuousLinearEquiv.fderiv
      rw [h1, h2, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
      exact mul_pos_of_neg_of_neg (hneg (R x)) det_reflection_single_two_neg
    · intro x
      rw [Function.comp_apply, hτ₀S (R x), hR, reflection_single_two_apply_zero]
    · rintro _ ⟨x, rfl⟩
      exact hτ₀N (mem_range_self (R x))
    · rw [Function.comp_apply, map_zero, hτ₀0]

/-- **A box chart through two points of a connected piece of a surface.**  Let `U` be a
preconnected subset of `S` that is the part of `S` in an open set `O`, let `S` be a smooth
surface near every point of `U`, and let `N` be an open set containing `U`.  Then any two points
of `U` lie in the image of one box chart of `S` inside `N`. -/
theorem exists_isBoxChart_of_isPreconnected {S U N O : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ x ∈ U, IsSurfaceAt S x) (hO : IsOpen O) (hU : U = O ∩ S) (hconn : IsPreconnected U)
    (hN : IsOpen N) (hUN : U ⊆ N) {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ τ, IsBoxChart S N τ ∧ p ∈ range τ ∧ q ∈ range τ := by
  have hUS : U ⊆ S := hU ▸ inter_subset_right
  have hUO : U ⊆ O := hU ▸ inter_subset_left
  -- local charts inside `N ∩ O`
  have hloc : ∀ x ∈ U, ∃ τ, IsBoxChart S (N ∩ O) τ ∧ τ 0 = x := fun x hx =>
    (hS x hx).exists_isBoxChart (hUS hx) (hN.inter hO) ⟨hUN hx, hUO hx⟩
  by_contra hcon
  -- the points sharing a box chart with `p`, and the local charts of the other points
  set u : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ τ ∈ {τ | IsBoxChart S N τ ∧ p ∈ range τ}, range τ with hu
  set v : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ τ ∈ {τ | IsBoxChart S (N ∩ O) τ ∧ ∀ y ∈ range τ ∩ S, ¬ ∃ τ', IsBoxChart S N τ' ∧
      p ∈ range τ' ∧ y ∈ range τ'}, range τ with hv
  have huo : IsOpen u := isOpen_biUnion fun τ hτ => hτ.1.isOpen_range
  have hvo : IsOpen v := isOpen_biUnion fun τ hτ => hτ.1.isOpen_range
  have hpu : p ∈ u := by
    obtain ⟨τ, hτ, hτ0⟩ := hloc p hp
    exact mem_biUnion (x := τ) ⟨hτ.mono inter_subset_left, ⟨0, hτ0⟩⟩ ⟨0, hτ0⟩
  have hcover : U ⊆ u ∪ v := by
    intro x hx
    by_cases hxA : ∃ τ', IsBoxChart S N τ' ∧ p ∈ range τ' ∧ x ∈ range τ'
    · obtain ⟨τ', hτ', hpτ', hxτ'⟩ := hxA
      exact Or.inl (mem_biUnion (x := τ') ⟨hτ', hpτ'⟩ hxτ')
    · obtain ⟨τ, hτ, hτ0⟩ := hloc x hx
      refine Or.inr (mem_biUnion (x := τ) ⟨hτ, ?_⟩ ⟨0, hτ0⟩)
      rintro y ⟨hyτ, hyS⟩ ⟨τ', hτ', hpτ', hyτ'⟩
      exact hxA (hτ'.exists_of_mem_range (hτ.mono inter_subset_left) hpτ' hyτ' hyτ ⟨0, hτ0⟩
        hyS (hUS hx))
  have hqv : q ∈ v := by
    rcases hcover hq with hqu | hqv
    · exfalso
      obtain ⟨τ, ⟨hτ, hpτ⟩, hqτ⟩ := mem_iUnion₂.mp hqu
      exact hcon ⟨τ, hτ, hpτ, hqτ⟩
    · exact hqv
  obtain ⟨y, hyU, hyu, hyv⟩ := hconn u v huo hvo hcover ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  obtain ⟨τ, ⟨hτ, hpτ⟩, hyτ⟩ := mem_iUnion₂.mp hyu
  obtain ⟨τ', ⟨-, hτ'⟩, hyτ'⟩ := mem_iUnion₂.mp hyv
  exact hτ' y ⟨hyτ', hUS hyU⟩ ⟨τ, hτ, hpτ, hyτ⟩

/-- **Normalising two points of a plane.**  For two distinct points `a`, `b` of the plane
`x₀ = 0` of `ℝ³` there is an affine bijection of `ℝ³` with positive determinant that preserves
the first coordinate and takes `(0, 1, 0)` to `a` and `(0, -1, 0)` to `b`, hence the segment
from `(0, 1, 0)` to `(0, -1, 0)` affinely to the segment from `a` to `b`. -/
theorem exists_affine_apply_zero_eq {a b : EuclideanSpace ℝ (Fin 3)} (ha : a 0 = 0)
    (hb : b 0 = 0) (hab : a ≠ b) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ ρ ∧
      Function.Injective ρ ∧ (∀ y, 0 < (fderiv ℝ ρ y).det) ∧ (∀ y, ρ y 0 = y 0) ∧
      ρ !₂[0, 1, 0] = a ∧ ρ !₂[0, -1, 0] = b ∧ Function.Surjective ρ ∧
      ∀ s : ℝ, ρ !₂[0, 1 - 2 * s, 0] = (1 - s) • a + s • b := by
  set u : ℝ := (a 1 - b 1) / 2 with hu
  set v : ℝ := (a 2 - b 2) / 2 with hv
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, u, -v; 0, v, u] with hM
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) with hL
  set c : EuclideanSpace ℝ (Fin 3) := !₂[0, (a 1 + b 1) / 2, (a 2 + b 2) / 2] with hc
  have hdetM : M.det = u ^ 2 + v ^ 2 := by
    rw [hM, Matrix.det_fin_three]
    simp
    ring
  have hpos : 0 < u ^ 2 + v ^ 2 := by
    by_contra hcon
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    apply hab
    ext i
    fin_cases i
    · simp [ha, hb]
    · simp only [hu] at hu0
      simp
      linarith
    · simp only [hv] at hv0
      simp
      linarith
  have hdetL : L.det = u ^ 2 + v ^ 2 := by
    rw [ContinuousLinearMap.det, hL, LinearMap.coe_toContinuousLinearMap,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hdetM]
  have hLapp : ∀ x : EuclideanSpace ℝ (Fin 3),
      L x = !₂[x 0, u * x 1 - v * x 2, v * x 1 + u * x 2] := by
    intro x
    ext i
    fin_cases i <;>
      simp [hL, hM, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    · exact rfl
  have hdet0 : L.det ≠ 0 := by rw [hdetL]; exact hpos.ne'
  refine ⟨fun x => c + L x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add L.contDiff
  · intro x y hxy
    have h1 : L x = L y := add_left_cancel hxy
    exact (L.toContinuousLinearEquivOfDetNeZero hdet0).injective h1
  · intro y
    have h1 : fderiv ℝ (fun x => c + L x) y = L := by
      rw [fderiv_const_add]
      exact L.fderiv
    rw [h1, hdetL]
    exact hpos
  · intro y
    simp [hLapp, hc]
  · ext i
    fin_cases i
    · simp [hLapp, hc, ha]
    · simp [hLapp, hc, hu]
      ring
    · simp [hLapp, hc, hv]
      ring
  · ext i
    fin_cases i
    · simp [hLapp, hc, hb]
    · simp [hLapp, hc, hu]
      ring
    · simp [hLapp, hc, hv]
      ring
  · intro y
    obtain ⟨x, hx⟩ := (L.toContinuousLinearEquivOfDetNeZero hdet0).surjective (y - c)
    refine ⟨x, ?_⟩
    have hx' : L x = y - c := hx
    simp only [hx', add_sub_cancel]
  · intro s
    ext i
    fin_cases i
    · simp [hLapp, hc, ha, hb]
    · simp [hLapp, hc, hu]
      ring
    · simp [hLapp, hc, hv]
      ring

/-- **A box chart through two points, normalised.**  Two distinct points `p`, `q` of a connected
piece `S ∩ V` (`V` open) of a smooth surface `S` of `ℝ³` lie in one box chart of `S` with range
inside `V`, at the places `(0, 1, 0)` and `(0, -1, 0)`. -/
theorem exists_boxChart {S V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hS : ∀ p ∈ S ∩ V, IsSurfaceAt S p) (hconn : IsPreconnected (S ∩ V))
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S ∩ V) (hq : q ∈ S ∩ V) (hpq : p ≠ q) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ κ ∧
      Function.Injective κ ∧ (∀ x, 0 < (fderiv ℝ κ x).det) ∧ (∀ x, κ x ∈ S ↔ x 0 = 0) ∧
      range κ ⊆ V ∧ κ !₂[0, 1, 0] = p ∧ κ !₂[0, -1, 0] = q := by
  obtain ⟨τ, hτ, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ :=
    exists_isBoxChart_of_isPreconnected hS hV (inter_comm S V) hconn hV inter_subset_right hp hq
  have ha : a 0 = 0 := (hτ.mem_iff a).mp hp.1
  have hb : b 0 = 0 := (hτ.mem_iff b).mp hq.1
  have hab : a ≠ b := fun h => hpq (congrArg τ h)
  obtain ⟨ρ, hρ, hinj, hdet, h0, hρa, hρb, -, -⟩ := exists_affine_apply_zero_eq ha hb hab
  have hκ : IsBoxChart S V (τ ∘ ρ) := hτ.comp_right hρ hinj hdet fun y => by rw [h0 y]
  refine ⟨τ ∘ ρ, hκ.contDiff, hκ.injective, hκ.det_pos, hκ.mem_iff, hκ.range_subset, ?_, ?_⟩
  · rw [Function.comp_apply, hρa]
  · rw [Function.comp_apply, hρb]

/-- **Pushing a point along a connected piece of a surface, with compact support.**  For two
points `p`, `q` of a connected piece `S ∩ V` (`V` open) of a smooth surface `S` of `ℝ³` there is
a smooth injective map `Ψ` of `ℝ³` with positive Jacobian determinant that preserves `S`, is the
identity off a compact subset `K` of `V`, maps `K` into itself, and takes `p` to `q`. -/
theorem exists_pointPush {S V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hS : ∀ p ∈ S ∩ V, IsSurfaceAt S p) (hconn : IsPreconnected (S ∩ V))
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S ∩ V) (hq : q ∈ S ∩ V) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))), ContDiff ℝ ∞ Ψ ∧ Function.Injective Ψ ∧
      (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y ∈ S ↔ y ∈ S) ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ y, y ∉ K → Ψ y = y) ∧ (∀ y ∈ K, Ψ y ∈ K) ∧ Ψ p = q := by
  obtain ⟨τ, hτ, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ :=
    exists_isBoxChart_of_isPreconnected hS hV (inter_comm S V) hconn hV inter_subset_right hp hq
  obtain ⟨Ψ, K, hΨ, hinj, hdet, hΨS, hK, hKτ, hfix, hKK, hab⟩ :=
    hτ.exists_move ((hτ.mem_iff a).mp hp.1) ((hτ.mem_iff b).mp hq.1)
  exact ⟨Ψ, K, hΨ, hinj, hdet, hΨS, hK, hKτ.trans hτ.range_subset, hfix, hKK, hab⟩

end Knot
