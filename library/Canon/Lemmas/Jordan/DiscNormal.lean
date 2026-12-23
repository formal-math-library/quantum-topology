/-
Every embedded closed disc in a round disc of the plane is carried onto a concentric round disc
by a homeomorphism of the plane that fixes the complement of the big disc.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Schoenflies.Radial
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Normal form of an embedded disc in the plane

Let `γ` be a continuous injective map of the closed unit disc into the open disc of radius `R`
about the origin.  The image of the open unit disc is the inside of the Jordan curve
`γ '' sphere 0 1` (`Jordan.inside_image_sphere`).  Composing a radial shrinking, a homeomorphism
that slides a point of the inside to the origin, the isotopy of a Jordan curve around the origin
onto a round circle, and a radial rescaling, we get a homeomorphism of the plane that fixes every
point of norm at least `R` and carries the image of the open unit disc onto the open disc of a
prescribed radius `r < R` (`Jordan.exists_homeomorph_image_ball`).

## Main definitions and statements

* `Jordan.radialProfile`: the piecewise linear profile through `(0, 0)`, `(ρ, r)`, `(R, R)`.
* `Jordan.exists_homeomorph_radial`: a radial homeomorphism of the plane, the identity outside
  the disc of radius `R`, carrying the disc of radius `ρ` onto the disc of radius `r`.
* `Jordan.inside_image_sphere`: the inside of the boundary curve of an embedded disc is the image
  of the open disc.
* `Jordan.exists_homeomorph_image_ball`: the normal form.
* `Jordan.exists_isEmbedding_closedBall`: conversely, every Jordan curve in the plane is the
  boundary curve of an embedded closed disc.
-/

open Set Metric

namespace Jordan

section Radial

/-- The piecewise linear function through `(0, 0)`, `(ρ, r)` and `(R, R)` that is the identity
beyond `R`. -/
noncomputable def radialProfile (ρ r R s : ℝ) : ℝ :=
  if s ≤ ρ then r / ρ * s else if s ≤ R then r + (R - r) / (R - ρ) * (s - ρ) else s

variable {ρ r R : ℝ}

/-- Up to `ρ` the radial profile is the linear function of slope `r / ρ`. -/
theorem radialProfile_of_le {s : ℝ} (h : s ≤ ρ) : radialProfile ρ r R s = r / ρ * s := if_pos h

/-- From `R` on the radial profile is the identity. -/
theorem radialProfile_of_ge (hρR : ρ < R) {s : ℝ} (h : R ≤ s) : radialProfile ρ r R s = s := by
  unfold radialProfile
  rw [if_neg (by linarith)]
  rcases h.eq_or_lt with rfl | h'
  · rw [if_pos le_rfl]
    have : R - ρ ≠ 0 := by linarith
    field_simp
    ring
  · rw [if_neg (by linarith)]

/-- The radial profile is continuous. -/
theorem continuous_radialProfile (hρ : 0 < ρ) (hρR : ρ < R) :
    Continuous (radialProfile ρ r R) := by
  have hne : R - ρ ≠ 0 := by linarith
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const ?_
    intro s hs
    rw [hs]
    field_simp
    ring
  · intro s hs
    have hs' : s = ρ := hs
    rw [hs', if_pos hρR.le]
    field_simp
    ring

/-- The radial profile takes non-negative values at non-negative numbers. -/
theorem radialProfile_nonneg (hρ : 0 < ρ) (hρR : ρ < R) (hr : 0 < r) (hrR : r < R) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ radialProfile ρ r R s := by
  unfold radialProfile
  split_ifs with h1 h2
  · positivity
  · have : 0 ≤ (R - r) / (R - ρ) * (s - ρ) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · exact hs

/-- The profiles through `(ρ, r)` and through `(r, ρ)` are inverse to each other. -/
theorem radialProfile_radialProfile (hρ : 0 < ρ) (hρR : ρ < R) (hr : 0 < r) (hrR : r < R)
    (s : ℝ) : radialProfile r ρ R (radialProfile ρ r R s) = s := by
  have hRρ : 0 < R - ρ := by linarith
  have hRr : 0 < R - r := by linarith
  by_cases h1 : s ≤ ρ
  · have hv : r / ρ * s ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left h1 hr.le
    rw [radialProfile_of_le h1, radialProfile_of_le hv]
    field_simp
  · by_cases h2 : s ≤ R
    · have hpos : 0 < (R - r) / (R - ρ) * (s - ρ) :=
        mul_pos (div_pos hRr hRρ) (by linarith)
      have hle : (R - r) / (R - ρ) * (s - ρ) ≤ R - r := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hRρ]
        exact mul_le_mul_of_nonneg_left (by linarith) hRr.le
      unfold radialProfile
      rw [if_neg h1, if_pos h2, if_neg (by linarith), if_pos (by linarith)]
      field_simp
      ring
    · unfold radialProfile
      rw [if_neg h1, if_neg h2, if_neg (by linarith), if_neg h2]

/-- For `0 < ρ, r < R` there is a homeomorphism of the plane that fixes every point of norm at
least `R` and carries the open disc of radius `ρ` about the origin onto the open disc of radius
`r`. -/
theorem exists_homeomorph_radial (hρ : 0 < ρ) (hρR : ρ < R) (hr : 0 < r) (hrR : r < R) :
    ∃ S : ℂ ≃ₜ ℂ, (∀ z, R ≤ ‖z‖ → S z = z) ∧ S '' ball 0 ρ = ball 0 r := by
  have h0 : ∀ {ρ r : ℝ}, 0 < ρ → radialProfile ρ r R 0 = 0 := fun hρ => by
    rw [radialProfile_of_le hρ.le, mul_zero]
  have hnorm : ∀ {ρ r : ℝ}, 0 < ρ → ρ < R → 0 < r → r < R → ∀ z : ℂ,
      ‖Schoenflies.radialFun 0 (radialProfile ρ r R) z‖ = radialProfile ρ r R ‖z‖ := by
    intro ρ r hρ hρR hr hrR z
    have h := Schoenflies.norm_radialFun_sub (p := (0 : ℂ)) (h0 hρ)
      (fun s hs => radialProfile_nonneg hρ hρR hr hrR hs) z
    rwa [sub_zero, sub_zero] at h
  refine ⟨Schoenflies.radialHomeo 0 (radialProfile ρ r R) (radialProfile r ρ R)
    (continuous_radialProfile hρ hρR) (continuous_radialProfile hr hrR) (h0 hρ) (h0 hr)
    (fun s hs => radialProfile_nonneg hρ hρR hr hrR hs)
    (fun s hs => radialProfile_nonneg hr hrR hρ hρR hs)
    (fun s _ => radialProfile_radialProfile hρ hρR hr hrR s)
    (fun s _ => radialProfile_radialProfile hr hrR hρ hρR s), ?_, ?_⟩
  · intro z hz
    refine Schoenflies.radialFun_eq_self ?_
    rw [sub_zero]
    exact radialProfile_of_ge hρR hz
  · ext w
    simp only [mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      show ‖Schoenflies.radialFun 0 (radialProfile ρ r R) z‖ < r
      rw [hnorm hρ hρR hr hrR, radialProfile_of_le hz.le, div_mul_eq_mul_div, div_lt_iff₀ hρ]
      exact mul_lt_mul_of_pos_left hz hr
    · intro hw
      refine ⟨(Schoenflies.radialHomeo 0 (radialProfile ρ r R) (radialProfile r ρ R)
        (continuous_radialProfile hρ hρR) (continuous_radialProfile hr hrR) (h0 hρ) (h0 hr)
        (fun s hs => radialProfile_nonneg hρ hρR hr hrR hs)
        (fun s hs => radialProfile_nonneg hr hrR hρ hρR hs)
        (fun s _ => radialProfile_radialProfile hρ hρR hr hrR s)
        (fun s _ => radialProfile_radialProfile hr hrR hρ hρR s)).symm w, ?_,
        Homeomorph.apply_symm_apply _ w⟩
      show ‖Schoenflies.radialFun 0 (radialProfile r ρ R) w‖ < ρ
      rw [hnorm hr hrR hρ hρR, radialProfile_of_le hw.le, div_mul_eq_mul_div, div_lt_iff₀ hr]
      exact mul_lt_mul_of_pos_left hw hρ

/-- For a point `p` of the open disc of radius `R` about the origin there is a homeomorphism of
the plane that fixes every point of norm at least `R` and moves `p` to the origin. -/
theorem exists_homeomorph_center {p : ℂ} (hp : ‖p‖ < R) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, R ≤ ‖z‖ → T z = z) ∧ T p = 0 := by
  have hR : 0 < R := (norm_nonneg p).trans_lt hp
  obtain ⟨ρ, hpρ, hρR⟩ := exists_between hp
  have hρ : 0 < ρ := (norm_nonneg p).trans_lt hpρ
  obtain ⟨S, hSfix, hSimg⟩ := exists_homeomorph_radial hρ hρR (r := R / 8) (by positivity)
    (by linarith)
  have hSp : ‖S p‖ < R / 8 := by
    have : S p ∈ S '' ball 0 ρ := mem_image_of_mem _ (mem_ball_zero_iff.2 hpρ)
    rw [hSimg] at this
    exact mem_ball_zero_iff.1 this
  refine ⟨S.trans (Schoenflies.slideHomeo (S p)), fun z hz => ?_, ?_⟩
  · show Schoenflies.slideHomeo (S p) (S z) = z
    rw [hSfix z hz]
    refine Schoenflies.slideHomeo_apply_of_le _ ?_
    have h1 : ‖z‖ - ‖S p‖ ≤ ‖z + S p‖ := by
      have := norm_sub_norm_le z (-(S p))
      rwa [norm_neg, sub_neg_eq_add] at this
    linarith
  · show Schoenflies.slideHomeo (S p) (S p) = 0
    exact Schoenflies.slideHomeo_apply_self _

end Radial

section Disc

variable {γ : ℂ → ℂ}

/-- The unit circle of the plane is the range of the inclusion of `Circle`. -/
theorem range_coe_circle : range (fun ζ : Circle => (ζ : ℂ)) = sphere (0 : ℂ) 1 := by
  have h := range_ofReal_mul_circle one_pos
  simpa only [Complex.ofReal_one, one_mul] using h

/-- The boundary curve of an embedded closed disc is a Jordan curve, and its inside is the image
of the open disc. -/
theorem inside_image_sphere (hc : ContinuousOn γ (closedBall 0 1))
    (hinj : InjOn γ (closedBall 0 1)) : inside (γ '' sphere 0 1) = γ '' ball 0 1 := by
  have hJ : IsJordanCurve (γ '' sphere 0 1) := by
    refine ⟨fun ζ : Circle => γ ζ, hc.comp_continuous continuous_subtype_val fun ζ => ?_,
      fun ζ ζ' h => ?_, ?_⟩
    · exact mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
    · exact Circle.coe_injective (hinj (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)
        (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ').le) h)
    · rw [← range_coe_circle, ← range_comp]
      rfl
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hcomp : IsCompact (γ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc
  have hopen : IsOpen (γ '' ball 0 1) :=
    Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball (hc.mono hsub) (hinj.mono hsub)
  have hconn : IsConnected (γ '' ball 0 1) :=
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ (hc.mono hsub)
  have hbdd : Bornology.IsBounded (γ '' ball 0 1) := hcomp.isBounded.subset (image_mono hsub)
  have hdisj : Disjoint (γ '' ball 0 1) (γ '' sphere 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have hzw : w = z := hinj (sphere_subset_closedBall hw) (hsub hz) hwz
    rw [hzw, mem_sphere_zero_iff_norm] at hw
    rw [mem_ball_zero_iff, hw] at hz
    exact lt_irrefl _ hz
  have hfr : frontier (γ '' ball 0 1) ⊆ γ '' sphere 0 1 := by
    intro y hy
    have hy1 : y ∈ γ '' closedBall 0 1 :=
      closure_minimal (image_mono hsub) hcomp.isClosed hy.1
    obtain ⟨z, hz, rfl⟩ := hy1
    have hy2 : γ z ∉ γ '' ball 0 1 := by
      have := hy.2
      rwa [hopen.interior_eq] at this
    refine ⟨z, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun hlt => hy2 ?_)
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 hlt)
  exact hJ.inside_eq_of_frontier_subset hopen hconn hbdd hfr hdisj

/-- The image of the closed unit disc under a map that is continuous on it is the closure of the
image of the open unit disc. -/
theorem image_closedBall_eq_closure (hc : ContinuousOn γ (closedBall 0 1)) :
    γ '' closedBall 0 1 = closure (γ '' ball 0 1) := by
  refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed)
  rintro _ ⟨z, hz, rfl⟩
  refine ((hc z hz).mono ball_subset_closedBall).mem_closure_image ?_
  rwa [closure_ball (0 : ℂ) one_ne_zero]

/-- **Normal form of an embedded disc.** Let `γ` be continuous and injective on the closed unit
disc of the plane, with values in the open disc of radius `R` about the origin, and let
`0 < r < R`.  Then there is a homeomorphism of the plane that fixes every point of norm at least
`R` and carries the image of the open unit disc onto the open disc of radius `r` about the
origin. -/
theorem exists_homeomorph_image_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : ContinuousOn γ (closedBall 0 1)) (hinj : InjOn γ (closedBall 0 1))
    (hR : MapsTo γ (closedBall 0 1) (ball 0 R)) :
    ∃ Ψ : ℂ ≃ₜ ℂ, (∀ z, R ≤ ‖z‖ → Ψ z = z) ∧ Ψ '' (γ '' ball 0 1) = ball 0 r := by
  have hmem : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hin := inside_image_sphere hc hinj
  -- a homeomorphism moving a point of the image to the origin
  have hp : ‖γ 0‖ < R := mem_ball_zero_iff.1 (hR (mem_closedBall_self zero_le_one))
  obtain ⟨T, hTfix, hTp⟩ := exists_homeomorph_center hp
  have hTball : ∀ z, ‖z‖ < R → ‖T z‖ < R := by
    intro z hz
    by_contra hcon
    have h1 : T (T z) = T z := hTfix _ (not_lt.1 hcon)
    rw [T.injective h1] at hcon
    exact hcon hz
  -- the boundary curve of the moved disc goes around the origin
  have hγ₁ : Continuous fun ζ : Circle => T (γ ζ) :=
    T.continuous.comp (hc.comp_continuous continuous_subtype_val hmem)
  have hinj₁ : Function.Injective fun ζ : Circle => T (γ ζ) := fun ζ ζ' h =>
    Circle.coe_injective (hinj (hmem ζ) (hmem ζ') (T.injective h))
  have hrange : (range fun ζ : Circle => T (γ ζ)) = T '' (γ '' sphere 0 1) := by
    rw [← range_coe_circle, ← range_comp, ← range_comp]
    rfl
  have hin₁ : inside (range fun ζ : Circle => T (γ ζ)) = T '' (γ '' ball 0 1) := by
    rw [hrange, inside_image, hin]
  have hcomp : IsCompact (range fun ζ : Circle => T (γ ζ)) := isCompact_range hγ₁
  have h0 : (0 : ℂ) ∈ inside (range fun ζ : Circle => T (γ ζ)) := by
    rw [hin₁]
    exact ⟨γ 0, mem_image_of_mem _ (mem_ball_self one_pos), hTp⟩
  have hsubR : (range fun ζ : Circle => T (γ ζ)) ⊆ ball 0 R := by
    rintro _ ⟨ζ, rfl⟩
    exact mem_ball_zero_iff.2 (hTball _ (mem_ball_zero_iff.1 (hR (hmem ζ))))
  obtain ⟨b, hbR, hb⟩ := exists_lt_subset_ball hcomp.isClosed hsubR
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (isOpen_inside hcomp.isClosed) 0 h0
  have hball : closedBall (0 : ℂ) (ε / 2) ⊆ inside (range fun ζ : Circle => T (γ ζ)) :=
    (closedBall_subset_ball (by linarith)).trans hεsub
  -- the isotopy onto a round circle
  obtain ⟨K, -, -, hK1, hKsupp⟩ := exists_isotopy_sphere hγ₁ hinj₁ (half_pos hε) hball hb
  have hρ : 0 < 17 * (ε / 2) / 18 := by positivity
  have hρR : 17 * (ε / 2) / 18 < R := by
    have h1 : ((ε / 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) b :=
      inside_subset_closedBall (hb.trans ball_subset_closedBall)
        (hball (mem_closedBall_zero_iff.2 (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])))
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    linarith
  have hKfix : ∀ z, R ≤ ‖z‖ → K 1 z = z := fun z hz =>
    hKsupp 1 z fun h => by
      have := mem_closedBall_zero_iff.1 h.1
      linarith
  have hKimg : K 1 '' inside (range fun ζ : Circle => T (γ ζ)) = ball 0 (17 * (ε / 2) / 18) := by
    rw [← inside_image, hK1, inside_sphere hρ]
  -- the radial rescaling
  obtain ⟨S, hSfix, hSimg⟩ := exists_homeomorph_radial hρ hρR hr hrR
  refine ⟨T.trans ((K 1).trans S), fun z hz => ?_, ?_⟩
  · show S (K 1 (T z)) = z
    rw [hTfix z hz, hKfix z hz, hSfix z hz]
  · show (fun z => S (K 1 (T z))) '' (γ '' ball 0 1) = ball 0 r
    rw [← image_image (fun w => S (K 1 w)) T, ← image_image S (K 1), ← hin₁, hKimg, hSimg]

end Disc

/-- **Every Jordan curve in the plane bounds a disc.** For a continuous injective map `γ` of the
circle into the plane there is a topological embedding of the closed unit disc into the plane
that maps the unit circle onto the curve; its range is the cell of the curve. -/
theorem exists_isEmbedding_closedBall {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) :
    ∃ f : closedBall (0 : ℂ) 1 → ℂ, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = range γ ∧ range f = cell (range γ) := by
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hinj
  have hcell : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell, inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell] at hHc hHinj hHimg
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => H z, ?_, ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hHc)
      fun x y h => Subtype.ext (hHinj x.2 y.2 h)).isEmbedding
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : (z : ℂ) ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 hz
      exact ⟨⟨z, hz'⟩, (hHγ ⟨z, hz'⟩).symm⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, Circle.norm_coe ζ,
        (hHγ ζ)⟩
  · rw [← hHimg]
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩

end Jordan
