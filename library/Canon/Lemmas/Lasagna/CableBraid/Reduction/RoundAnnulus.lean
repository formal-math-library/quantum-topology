/-
A round annulus as an oriented surface with boundary.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.Orientation.PlaneFrames
import Canon.Lemmas.PlanarDomain.Collar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The round annulus

The closed unit disc less the open disc of radius `1/4` about the centre, with the smooth
structure of the collars of its two circles and the orientation of the plane.  It parametrises the
strands of a braid cobordism, the radius being the time.

## Main definitions and results

* `Lasagna.RoundAnnulus.Ann`: the surface, with its map `coord` to the plane.
* `Lasagna.RoundAnnulus.mem_boundary_iff`: its boundary is made of the two circles.
-/

open Set Function Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.RoundAnnulus

open PlanarDomain

/-- The centre of the hole. -/
def centre : Fin 1 → ℂ := fun _ => 0

/-- The radius of the hole. -/
def holeRadius : Fin 1 → ℝ := fun _ => 1 / 4

theorem holeRadius_pos (i : Fin 1) : 0 < holeRadius i := by norm_num [holeRadius]

theorem centre_lt (i : Fin 1) : ‖centre i‖ + 3 * holeRadius i / 2 < 1 / 2 := by
  norm_num [centre, holeRadius]

theorem centre_sep :
    Pairwise fun i j => 3 * holeRadius i / 2 + 3 * holeRadius j / 2 < ‖centre i - centre j‖ :=
  fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The round annulus `1/4 ≤ ‖z‖ ≤ 1`. -/
abbrev Ann : Type := region centre holeRadius

theorem mem_iff {z : ℂ} : z ∈ region centre holeRadius ↔ 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  simp [mem_region, centre, holeRadius, and_comm]

theorem ne_zero (z : Ann) : (z : ℂ) ≠ 0 := fun e => by
  have h := (mem_iff.1 z.2).1
  rw [e, norm_zero] at h
  norm_num at h

/-- The collar of the two circles. -/
def collar : EuclideanHalfSpace 1 × (Circle ⊕ Circle) → Ann :=
  BordismB.elimCollar (holeCollar holeRadius_pos centre_lt centre_sep 0)
    (outerCollar holeRadius_pos centre_lt)

theorem isPlanarCollar_collar : BordismB.IsPlanarCollar (region centre holeRadius) collar :=
  (isPlanarCollar_holeCollar holeRadius_pos centre_lt centre_sep 0).elim
    (isPlanarCollar_outerCollar holeRadius_pos centre_lt)
    (disjoint_range_holeCollar_outerCollar _ _ _ 0)

theorem cover_collar (z : Ann) :
    (z : ℂ) ∈ interior (region centre holeRadius) ∨ z ∈ range collar := by
  rw [collar, BordismB.range_elimCollar]
  rcases mem_interior_or_mem_range holeRadius_pos centre_lt centre_sep z with h | ⟨i, h⟩ | h
  · exact Or.inl h
  · rw [Subsingleton.elim i 0] at h
    exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Ann :=
  isPlanarCollar_collar.chartedSpace cover_collar

instance isManifold : IsManifold (𝓡∂ 2) ∞ Ann :=
  isPlanarCollar_collar.isManifold cover_collar

instance compactSpace : CompactSpace Ann :=
  isCompact_iff_compactSpace.1 (isCompact_region _ _)

theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : Ann → ℂ) :=
  isPlanarCollar_collar.contMDiff_subtypeVal cover_collar

theorem bijective_mfderiv_val (z : Ann) :
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Ann → ℂ) z) := by
  refine isPlanarCollar_collar.bijective_mfderiv_subtypeVal cover_collar ?_ z
  refine BordismB.bijective_mfderiv_of_inl_of_inr (fun p => ?_) fun p => ?_
  · exact (preserves_holeCollar holeRadius_pos centre_lt centre_sep 0 p).bijective_mfderiv
  · exact (reverses_outerCollar holeRadius_pos centre_lt p).bijective_mfderiv

/-- The boundary is made of the two circles. -/
theorem mem_boundary_iff (z : Ann) :
    z ∈ (𝓡∂ 2).boundary Ann ↔ ‖(z : ℂ)‖ = 1 / 4 ∨ ‖(z : ℂ)‖ = 1 := by
  rw [isPlanarCollar_collar.boundary_eq cover_collar]
  have hc : ∀ s : EuclideanHalfSpace 1, s.1 0 = 0 → halfLineCoord s = 0 := fun s hs => by
    simp [halfLineCoord, hs]
  constructor
  · rintro ⟨⟨s, b | b⟩, hs, rfl⟩
    · refine Or.inl ?_
      change ‖polar (centre 0) (holeRadius 0) (halfLineCoord s, b)‖ = 1 / 4
      rw [hc s hs, ← sub_zero (polar _ _ _)]
      change ‖polar (0 : ℂ) (1 / 4) (0, b) - 0‖ = 1 / 4
      rw [norm_polar_sub 0 (by norm_num), kappa_zero, mul_one]
    · refine Or.inr ?_
      change ‖polar 0 1 (-halfLineCoord s, b)‖ = 1
      rw [hc s hs, neg_zero, norm_polar_zero_one, kappa_zero]
  · intro h
    have hz : (z : ℂ) ∉ openRegion centre holeRadius := by
      rintro ⟨ho, hi⟩
      rcases h with h | h
      · have h0 := hi 0
        simp [centre, holeRadius] at h0
        linarith
      · linarith
    have hs : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
    have hh : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
    rcases mem_openRegion_or_of_mem_region holeRadius_pos z.2 with h' | ⟨i, w, h'⟩ | ⟨w, h'⟩
    · exact absurd h' hz
    · refine ⟨(halfLineMk 0, Sum.inl w), hs, Subtype.ext ?_⟩
      change polar (centre 0) (holeRadius 0) (halfLineCoord (halfLineMk 0), w) = z
      rw [hh, ← Subsingleton.elim i 0]
      exact h'
    · refine ⟨(halfLineMk 0, Sum.inr w), hs, Subtype.ext ?_⟩
      change polar 0 1 (-halfLineCoord (halfLineMk 0), w) = z
      rw [hh, neg_zero]
      exact h'

/-- The coordinates in the plane. -/
def coord (z : Ann) : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr (z : ℂ)

theorem contMDiff_coord : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ coord :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_val

theorem mvfderiv_coord (z : Ann) (v : TangentSpace (𝓡∂ 2) z) :
    mvfderiv (𝓡∂ 2) coord z v = Complex.orthonormalBasisOneI.repr
      (mvfderiv (𝓡∂ 2) (Subtype.val : Ann → ℂ) z v) := by
  have h := (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt
    (x := (z : ℂ))).hasMFDerivAt.comp z ((contMDiff_val.mdifferentiable (by simp)) z).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv v

theorem bijective_mfderiv_coord (z : Ann) : Bijective (mfderiv (𝓡∂ 2) (𝓡 2) coord z) := by
  have h := (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt
    (x := (z : ℂ))).hasMFDerivAt.comp z ((contMDiff_val.mdifferentiable (by simp)) z).hasMFDerivAt
  rw [show coord = Complex.orthonormalBasisOneI.repr ∘ (Subtype.val : Ann → ℂ) from rfl]
  erw [h.mfderiv]
  exact Complex.orthonormalBasisOneI.repr.bijective.comp (bijective_mfderiv_val z)

end Lasagna.RoundAnnulus

end
