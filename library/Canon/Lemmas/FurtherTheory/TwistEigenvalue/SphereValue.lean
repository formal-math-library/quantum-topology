/-
Values of the framed great circles of the 3-sphere.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.EmptyPair
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.TubeScaleLinking
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs
import Canon.WRT.TQFT

/-!
# The framed great circles of the 3-sphere

The band of half width `r` around the great circle of the 3-sphere which turns `k` times is an
unknot of framing `k`.  So its value of `θ_p` is `η μ^k δ`, with `μ = -A³` and `δ = -A² - A⁻²`.

## Main results

* `FurtherTheory.TwistEigenvalue.coreBand`: the band.
* `FurtherTheory.TwistEigenvalue.exists_isPairValue_coreBand`: its value.
* `FurtherTheory.TwistEigenvalue.exists_isExtendedValue_coreBand`,
  `FurtherTheory.TwistEigenvalue.isExtendedValue_sphere_empty`: the values of the 3-sphere with a
  weight, with this band and without a link.
-/

open scoped Manifold ContDiff
open BordismB Set Metric WRT

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- The band of half width `r` around the great circle `t ↦ (e^{it}, 0)` of the 3-sphere, turning
`k` times around it. -/
def coreBand (k : ℤ) (r : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ t s : ℝ, |s| ≤ r ∧ Knot.SphereTube.tubeMap k (t, (s : ℂ)) = x}

/-- The band around the great circle which turns `k` times is a framed link with the value of an
unknot of framing `k`. -/
theorem exists_isPairValue_coreBand (p : ℕ) (A : ℂˣ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    ∃ B : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = coreBand k r ∧
      IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) B
        (eta p A * (((twistFactor A 1 ^ k : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  let D : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, 1⟩
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨K, P, comp, par, e, hK, hP, hm, hc, -⟩ :=
    Diagram.PD.isFramedDiagramOfSphere_unknot 0 o
  let T : Knot.Tube Knot.SphereTube.greatCircle := (Knot.SphereTube.tube k).scale r hr.ne'
  have h := TorusCores.isPairValue_band (m := 1) p A T D o e fun fr =>
    ⟨e.bijective, K, P, comp, par, by
      rw [Kirby.greatCircle_eq_unlink_one_toSphere]; exact hK, hP, hm, hc, fun s => rfl⟩
  refine ⟨T.band (Fin.natAddEmb 0 (m := 1)), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, t, s, hs, rfl⟩
      refine ⟨t, r * s, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hs
      · rw [Complex.ofReal_mul]
        rfl
    · rintro ⟨t, s, hs, rfl⟩
      refine ⟨0, t, r⁻¹ * s, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
        exact inv_mul_le_one_of_le₀ hs hr.le
      · show Knot.SphereTube.tubeMap k (t, (r : ℂ) * ((r⁻¹ * s : ℝ) : ℂ)) = _
        rw [← Complex.ofReal_mul, mul_inv_cancel_left₀ hr.ne']
  · convert h using 2
    have : Unique D.Component := e.unique
    have hcp : ∀ i : Fin 1, (T.corePair i).sphereLinkingNumber 0 1 = k := fun i => by
      rw [Subsingleton.elim i 0]
      exact (Knot.Tube.sphereLinkingNumber_corePair_scale _ 0 hr).trans
        (Knot.SphereTube.sphereLinkingNumber_corePair_tube k)
    rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D rfl, Fintype.prod_unique,
      D.linking_of_numCrossings_eq_zero o rfl, sub_zero, hcp]
    simp

/-- A value of a pair of the 3-sphere gives the 3-sphere of weight `m` a value, the power `κ^m`
times it. -/
theorem exists_isExtendedValue_sphere {p : ℕ} {A : ℂˣ}
    {B : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {v : ℂ}
    (h : IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      B v) (m : ℤ) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
      (L : Set (BordismB.sphere 2).carrier) =
        CGP.UnitBall.s3Diffeo '' (B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, m⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L (kappa p A ^ m * v) := by
  let ψ := CGP.UnitBall.s3Diffeo
  have hψo : (Manifold.sphereOrientation (2 + 1)).Preserves (BordismB.sphere 2).orientation ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let V : TopologicalSpace.Opens (BordismB.sphere 2).carrier := ⊤
  let ι : (BordismB.sphere 2).carrier ≃ₜ V := (Homeomorph.Set.univ _).symm
  have hι : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ι := Manifold.contMDiff_opens_iff.2 contMDiff_id
  have hιo : (BordismB.sphere 2).orientation.Preserves
      ((BordismB.sphere 2).orientation.restrictOpens V) ι :=
    Manifold.Orientation.Preserves.of_inverse
      ((BordismB.sphere 2).orientation.restrictOpens_preserves V) (fun _ => rfl)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
      (hι.mdifferentiable (by norm_num))
  have hB := Skein.FramedLink.coe_map ψ.contMDiff ψ.injective hψo B
  have hL := Skein.FramedLink.coe_map hι ι.injective hιo (B.map ψ)
  refine ⟨B.map ψ, hB, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty), 1,
    fun _ => V, fun _ => v, fun _ => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij,
    iUnion_const _, fun _ => ⟨(BordismB.sphere 2).orientation.restrictOpens V, (B.map ψ).map ι,
      (BordismB.sphere 2).orientation.restrictOpens_preserves V, ?_,
      (h.of_homeomorph ψ.toHomeomorph ψ.contMDiff hψo hB).of_homeomorph ι hι hιo hL⟩, ?_⟩
  · have : ConnectedSpace (BordismB.sphere 2).carrier :=
      isConnected_iff_connectedSpace.1 (_root_.isConnected_sphere hrank 0 zero_le_one)
    exact isConnected_univ
  · rw [hL]
    exact ι.image_eq_preimage_symm _
  · rw [Fin.prod_univ_one]

/-- The 3-sphere of weight `m` without a link has the value `κ^m η`. -/
theorem isExtendedValue_sphere_empty (p : ℕ) (A : ℂˣ) (m : ℤ) :
    IsExtendedValue p A (⟨BordismB.sphere 2, m⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅
      (kappa p A ^ m * eta p A) := by
  obtain ⟨L, hL, h⟩ := exists_isExtendedValue_sphere (isPairValue_empty p A) m
  rwa [show L = ∅ from Skein.FramedLink.ext (hL.trans (image_empty _))] at h

/-- The 3-sphere of weight `m` with the band around the great circle which turns `k` times has
the value `κ^m η μ^k δ`. -/
theorem exists_isExtendedValue_coreBand (p : ℕ) (A : ℂˣ) (k : ℤ) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
      (L : Set (BordismB.sphere 2).carrier) = CGP.UnitBall.s3Diffeo '' coreBand k r ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, m⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L
        (kappa p A ^ m * (eta p A * (((twistFactor A 1 ^ k : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) := by
  obtain ⟨B, hB, h⟩ := exists_isPairValue_coreBand p A k hr
  rw [← hB]
  exact exists_isExtendedValue_sphere h m

end FurtherTheory.TwistEigenvalue
