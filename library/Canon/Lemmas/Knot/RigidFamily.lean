/-
Rigid motions of Euclidean 3-space as ends of families of diffeomorphisms.
-/
import Canon.Lemmas.Knot.FlatEdge
import Canon.Lemmas.Analysis.PlaneRotation

/-!
# Rigid motions as ends of families of diffeomorphisms

A rigid motion `x ↦ A (x - p)` of `ℝ³`, with `A` a rotation, is the end of a smooth family of
diffeomorphisms that starts at the identity: the rotation is a product of two plane rotations,
whose angles are let grow from zero, and the translation is let grow along the segment from `0`
to `p`.

## Main results

* `InnerProductGeometry.exists_rotation_path_fixing`: a smooth path of rotations in one plane
  from the identity to a rotation carrying a unit vector `p` to a unit vector `N`, which fixes
  the vectors orthogonal to that plane.
* `Knot.exists_rigid_family`: for a point `p` and an orthonormal pair `T`, `W` there is a rotation
  `A` carrying `T`, `W` to the first two vectors of the standard basis such that `x ↦ A (x - p)`
  is the end of a family of diffeomorphisms.
* `Knot.IsFlatEdge.map_isometry`: a rigid motion carries a flat edge to a flat edge.
-/

open Set Metric
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A plane rotation fixes the vectors orthogonal to its plane. -/
theorem planeRotation_of_inner_eq_zero {a b x : E} (ha : ⟪a, x⟫_ℝ = 0) (hb : ⟪b, x⟫_ℝ = 0)
    (φ : ℝ) : planeRotation a b φ x = x := by
  rw [planeRotation_apply, ha, hb]
  simp

/-- For unit vectors `N`, `p` and a unit vector `c` orthogonal to `N` there is a rotation in a
plane through `N` that carries `p` to `N`; the second vector `b` of the plane is orthogonal to
every vector that is orthogonal to `N`, `p` and `c`. -/
theorem exists_planeRotation_eq {N p c : E} (hN : ‖N‖ = 1) (hp : ‖p‖ = 1) (hc : ‖c‖ = 1)
    (hNc : ⟪N, c⟫_ℝ = 0) :
    ∃ (b : E) (θ : ℝ), ‖b‖ = 1 ∧ ⟪N, b⟫_ℝ = 0 ∧ planeRotation N b θ p = N ∧
      ∀ x, ⟪N, x⟫_ℝ = 0 → ⟪p, x⟫_ℝ = 0 → ⟪c, x⟫_ℝ = 0 → ⟪b, x⟫_ℝ = 0 := by
  by_cases h1 : p = N
  · refine ⟨c, 0, hc, hNc, ?_, fun x _ _ hx => hx⟩
    rw [planeRotation_zero, h1]
    rfl
  by_cases h2 : p = -N
  · refine ⟨c, Real.pi, hc, hNc, ?_, fun x _ _ hx => hx⟩
    rw [h2, map_neg, planeRotation_left hN hNc, Real.cos_pi, Real.sin_pi]
    simp
  obtain ⟨b, θ, hb, hNb, -, -, hdec⟩ := exists_angle_of_unit hN hp h2 h1
  refine ⟨b, -θ, hb, hNb, ?_, ?_⟩
  · rw [hdec, map_add, map_smul, map_smul, planeRotation_left hN hNb,
      planeRotation_right hb hNb, Real.cos_neg, Real.sin_neg, neg_neg]
    have h := Real.cos_sq_add_sin_sq θ
    match_scalars
    · linear_combination h
    · ring
  · intro x hNx hpx _
    have hs : Real.sin θ ≠ 0 := by
      intro hs
      rw [hs, zero_smul, add_zero] at hdec
      have hc2 : Real.cos θ ^ 2 = 1 := by
        have h := Real.cos_sq_add_sin_sq θ
        rw [hs] at h
        simpa using h
      rcases eq_or_eq_neg_of_sq_eq_sq (Real.cos θ) 1 (by rw [one_pow]; exact hc2) with h | h
      · exact h1 (by rw [hdec, h, one_smul])
      · exact h2 (by rw [hdec, h, neg_one_smul])
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left, hNx, mul_zero,
      zero_add] at hpx
    exact (mul_eq_zero.mp hpx).resolve_left hs

/-- **A smooth path of rotations in one plane carrying one unit vector to another.**  For unit
vectors `N`, `p` and a unit vector `c` orthogonal to `N` there is a family `R s` of linear
isometries, smooth in `(s, x)` together with its inverse family, starting at the identity, with
`R 1 p = N`, all of whose members fix every vector orthogonal to `N`, `p` and `c`. -/
theorem exists_rotation_path_fixing {N p c : E} (hN : ‖N‖ = 1) (hp : ‖p‖ = 1) (hc : ‖c‖ = 1)
    (hNc : ⟪N, c⟫_ℝ = 0) :
    ∃ R : ℝ → E ≃ₗᵢ[ℝ] E, R 0 = LinearIsometryEquiv.refl ℝ E ∧ R 1 p = N ∧
      (ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2) ∧
      (ContDiff ℝ ∞ fun q : ℝ × E => (R q.1).symm q.2) ∧
      ∀ x, ⟪N, x⟫_ℝ = 0 → ⟪p, x⟫_ℝ = 0 → ⟪c, x⟫_ℝ = 0 → ∀ s, R s x = x := by
  obtain ⟨b, θ, hb, hNb, hrot, hfix⟩ := exists_planeRotation_eq hN hp hc hNc
  refine ⟨fun s => planeRotationEquiv N b hN hb hNb (s * θ), ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp
  · simp only [planeRotationEquiv_apply, one_mul]
    exact hrot
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × E => (q.1 * θ, q.2) :=
      (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
    have h2 := (contDiff_planeRotation N b (n := ∞)).comp h1
    have h3 : (fun q : ℝ × E => planeRotationEquiv N b hN hb hNb (q.1 * θ) q.2)
        = fun q : ℝ × E => planeRotation N b (q.1 * θ) q.2 := by
      funext q
      rw [planeRotationEquiv_apply]
    rw [h3]
    exact h2
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × E => (-(q.1 * θ), q.2) :=
      ((contDiff_fst.mul contDiff_const).neg).prodMk contDiff_snd
    have h2 := (contDiff_planeRotation N b (n := ∞)).comp h1
    have h3 : (fun q : ℝ × E => (planeRotationEquiv N b hN hb hNb (q.1 * θ)).symm q.2)
        = fun q : ℝ × E => planeRotation N b (-(q.1 * θ)) q.2 := by
      funext q
      rw [planeRotationEquiv_symm_apply]
    rw [h3]
    exact h2
  · intro x h1 h2 h3 s
    rw [planeRotationEquiv_apply]
    exact planeRotation_of_inner_eq_zero h1 (hfix x h1 h2 h3) _

end InnerProductGeometry

namespace Knot

variable {n : ℕ}

/-- The rigid motion `x ↦ A (x - v)` of `ℝ³`, for a linear isometry `A`, as a
diffeomorphism. -/
def rigidDiffeo (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ
        (Fin 3) where
  toFun x := A (x - v)
  invFun y := A.symm y + v
  left_inv x := by simp
  right_inv y := by simp
  contMDiff_toFun := contMDiff_iff_contDiff.2 (A.contDiff.comp (contDiff_id.sub contDiff_const))
  contMDiff_invFun := contMDiff_iff_contDiff.2 (A.symm.contDiff.add contDiff_const)

/-- The value of a rigid motion. -/
@[simp] theorem rigidDiffeo_apply (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (v x : EuclideanSpace ℝ (Fin 3)) :
    rigidDiffeo A v x = A (x - v) := rfl

/-! ### Rigid normalisation -/

/-- **Rigid normalisation.**  For a point `p` and an orthonormal pair `T`, `W` of `ℝ³` there are
a linear isometry `A` carrying `T` and `W` to the first two vectors of the standard basis and a
family of diffeomorphisms that ends at the rigid motion `x ↦ A (x - p)`. -/
theorem exists_rigid_family (p T W : EuclideanSpace ℝ (Fin 3)) (hT : ‖T‖ = 1) (hW : ‖W‖ = 1)
    (hTW : inner ℝ T W = 0) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
        (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))), IsDiffeoFamily ψ ∧
      (∀ x, ψ 1 x = A (x - p)) ∧ A T = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
      A W = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have hn : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun i
      => by simp
  have h01 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 1
      (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h12 : ⟪(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 2
      (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h10 : ⟪(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0
      (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h20 : ⟪(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0
      (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  obtain ⟨R₁, hR₁0, hR₁1, hR₁s, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path_fixing (hn 0) hT (hn 1) h01
  have hW' : ‖R₁ 1 W‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hW]
  have hTW' : ⟪R₁ 1 W, (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [← hR₁1, LinearIsometryEquiv.inner_map_map, real_inner_comm, hTW]
  obtain ⟨R₂, hR₂0, hR₂1, hR₂s, -, hfix⟩ :=
    InnerProductGeometry.exists_rotation_path_fixing (hn 1) hW' (hn 2) h12
  refine ⟨fun u => rigidDiffeo ((R₁ u).trans (R₂ u)) (u • p), (R₁ 1).trans (R₂ 1), ⟨?_, ?_⟩,
    fun x => ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, q.2 - q.1 • p) :=
      contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul contDiff_const))
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, R₁ q.1 (q.2 - q.1 • p)) :=
      contDiff_fst.prodMk (hR₁s.comp h1)
    exact hR₂s.comp h2
  · ext x
    simp [hR₁0, hR₂0]
  · simp
  · rw [LinearIsometryEquiv.trans_apply, hR₁1]
    exact hfix _ h10 hTW' h20 1
  · rw [LinearIsometryEquiv.trans_apply, hR₂1]

/-- The image of a half-plane under a rigid motion. -/
theorem image_rigid_halfPlane (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (p c T W : EuclideanSpace ℝ (Fin 3)) :
    (fun x => A (x - p)) '' halfPlane c T W = halfPlane (A (c - p)) (A T) (A W) := by
  ext y
  constructor
  · rintro ⟨x, ⟨a, b, ha, rfl⟩, rfl⟩
    refine ⟨a, b, ha, ?_⟩
    simp only [map_sub, map_add, map_smul]
    abel
  · rintro ⟨a, b, ha, rfl⟩
    refine ⟨c + a • W + b • T, ⟨a, b, ha, rfl⟩, ?_⟩
    simp only [map_sub, map_add, map_smul]
    abel

/-- The image of a line under a rigid motion. -/
theorem image_rigid_line (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (p c T : EuclideanSpace ℝ (Fin 3)) :
    (fun x => A (x - p)) '' {x | ∃ b : ℝ, x = c + b • T} =
      {x | ∃ b : ℝ, x = A (c - p) + b • A T} := by
  ext y
  constructor
  · rintro ⟨x, ⟨b, rfl⟩, rfl⟩
    refine ⟨b, ?_⟩
    simp only [map_sub, map_add, map_smul]
    abel
  · rintro ⟨b, rfl⟩
    refine ⟨c + b • T, ⟨b, rfl⟩, ?_⟩
    simp only [map_sub, map_add, map_smul]
    abel

/-- A rigid motion carries the part of a set in a ball to the part of its image in the image
ball. -/
theorem image_rigid_inter_ball (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (p c : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (fun x => A (x - p)) '' S ∩ ball (A (c - p)) ρ = (fun x => A (x - p)) '' (S ∩ ball c ρ) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [mem_ball, LinearIsometryEquiv.dist_map, dist_sub_right] at hy
    exact hy
  · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [mem_ball, LinearIsometryEquiv.dist_map, dist_sub_right]
    exact hxc

/-- **A rigid motion carries a flat edge to a flat edge.** -/
theorem IsFlatEdge.map_isometry {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (h : IsFlatEdge L F j c T W ρ)
        (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3))
        (hΦ : ∀ x, Φ x = A (x - p)) :
    IsFlatEdge (L.mapDiffeo Φ) (Φ '' F) j (Φ c) (A T) (A W) ρ := by
  have hfun : (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = fun x => A (x - p) :=
      funext hΦ
  refine ⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, h.norm_T]
  · rw [LinearIsometryEquiv.norm_map, h.norm_W]
  · rw [LinearIsometryEquiv.inner_map_map, h.inner_TW]
  · rw [hfun, image_rigid_inter_ball, h.surface, ← image_rigid_inter_ball, image_rigid_halfPlane]
  · rw [Link.carrier_mapDiffeo, hfun, image_rigid_inter_ball, h.carrier, ← image_rigid_inter_ball,
      image_rigid_line]
  · obtain ⟨t₀, κ, hκ, ht₀, hd⟩ := h.through
    refine ⟨t₀, κ, hκ, ?_, ?_⟩
    · rw [Link.mapDiffeo_apply, ht₀]
    · have hL : HasDerivAt (L j) (κ • T) t₀ := by
        rw [← hd]
        exact ((L.contDiff j).differentiable (by simp) t₀).hasDerivAt
      have hcomp : HasDerivAt (fun t => A (L j t - p)) (A (κ • T)) t₀ :=
        (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
            (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt t₀
          (hL.sub_const p)
      have hfun' : (L.mapDiffeo Φ j) = fun t => A (L j t - p) := by
        funext t
        rw [Link.mapDiffeo_apply, hΦ]
      rw [hfun', hcomp.deriv, map_smul]

end Knot
