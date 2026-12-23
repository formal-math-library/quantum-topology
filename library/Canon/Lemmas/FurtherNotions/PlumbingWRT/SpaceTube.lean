/-
A link of the 3-sphere with a meridian as last component, moved into space.
-/
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Skein.SphereProjection

/-!
# A last meridian in space

Let the last component of a link of the 3-sphere be a meridian of a tube around the others.  The
link can be moved into space together with the tube, and the tube in space can be chosen to
preserve orientation.

## Main results

* `FurtherNotions.PlumbingWRT.exists_tube_space`: the link and the tube in space.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric

noncomputable section

namespace FurtherNotions.PlumbingWRT

/-- **A last meridian in space.** If the last component of a link of the 3-sphere is a meridian of
a tube around the other components, the link is isotopic to a link of space of this kind, with
a tube that preserves orientation. -/
theorem exists_tube_space {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (T : Knot.Tube (L.sublink Fin.castSuccEmb)) (j : Fin n)
    (hc : (L.component (Fin.last n)).carrier = (T.meridian j).carrier) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (S : Knot.Tube (K.sublink Fin.castSuccEmb)),
      K.toSphere.IsotopicB L ∧ S.PreservesOrientation (Manifold.Orientation.euclidean 3) ∧
      (K.component (Fin.last n)).carrier = (S.meridian j).carrier := by
  -- the tube, thinned outside its closed solid tori
  set T₁ := (T.squeeze (fun _ => 3 / 4) fun _ => by norm_num).scale 2 two_ne_zero with hT₁
  have hunit : ∀ θ : ℝ, T₁ j (0, Complex.exp (θ * Complex.I)) =
      T j (0, Complex.exp (θ * Complex.I)) := fun θ => by
    have h : Knot.radialShrink (3 / 4) (2 * Complex.exp (θ * Complex.I)) =
        Complex.exp (θ * Complex.I) := by
      have h1 : Complex.normSq (2 * Complex.exp (θ * Complex.I)) = 4 := by
        rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I]
        norm_num
      rw [Knot.radialShrink, h1, show (1 + 3 / 4 * 4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Complex.real_smul]
      push_cast
      ring
    rw [hT₁, Knot.Tube.scale_apply, Knot.Tube.squeeze_apply, Complex.ofReal_ofNat, h]
  have hlt : ∀ w : ℂ, Knot.radialShrink (3 / 4) w ≠ 2 := fun w h => by
    have h1 := Knot.mul_normSq_radialShrink_lt (s := 3 / 4) (by norm_num) w
    rw [h, Complex.normSq_eq_norm_sq] at h1
    norm_num at h1
  -- a point off the link and off the thinned tube
  have hpT : ∀ i q, T₁ i q ≠ T j (0, 2) := fun i q h => hlt _ (T.injective h).2.1
  have hmem : ∀ t, ∃ θ : ℝ, L (Fin.last n) t = T j (0, Complex.exp (θ * Complex.I)) := fun t => by
    have h1 : L (Fin.last n) t ∈ (L.component (Fin.last n)).carrier :=
      Set.mem_iUnion.2 ⟨0, t, rfl⟩
    rw [hc] at h1
    obtain ⟨_, θ, hθ⟩ := Set.mem_iUnion.1 h1
    exact ⟨θ, hθ.symm⟩
  have hpL : ∀ i t, L i t ≠ T j (0, 2) := by
    refine Fin.lastCases (fun t h => ?_) fun i t h => ?_
    · obtain ⟨θ, hθ⟩ := hmem t
      have h1 := congrArg norm (T.injective (hθ.symm.trans h)).2.1
      rw [Complex.norm_exp_ofReal_mul_I] at h1
      norm_num at h1
    · have h1 := (T.injective ((T.core i t).trans h)).2.1
      norm_num at h1
  -- the point is rotated to the pole
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole (T j (0, 2))
  have hpole : ∀ x, x ≠ T j (0, 2) → Manifold.sphereEquiv (R 1) x ≠ Knot.spherePole :=
    fun x hx h => hx ((Manifold.sphereEquiv (R 1)).injective
      (h.trans (Subtype.ext hR1 :
        Manifold.sphereEquiv (R 1) (T j (0, 2)) = Knot.spherePole).symm))
  obtain ⟨K, hK, -⟩ := (L.rotate (R 1)).exists_toSphere_eq fun i t => hpole _ (hpL i t)
  have hKL : ∀ i t, Knot.stereoInv (K i t) = Manifold.sphereEquiv (R 1) (L i t) := fun i t =>
    congrArg (fun L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) =>
      L' i t) hK
  obtain ⟨S, hS⟩ := Knot.Tube.exists_toSphere_eq ((T₁.rotate (R 1)).copy
    (K.sublink Fin.castSuccEmb).toSphere fun i t => hKL _ _) fun i q => hpole _ (hpT i q)
  have hST : ∀ q, Knot.stereoInv (S j q) = Manifold.sphereEquiv (R 1) (T₁ j q) := fun q =>
    congrArg (fun T' : Knot.Tube (K.sublink Fin.castSuccEmb).toSphere => T' j q) hS
  obtain ⟨c, hcS⟩ := S.exists_conjOn_preserves (Manifold.Orientation.euclidean 3)
  refine ⟨K, S.conjOn c, hK ▸ (L.isotopic_rotate_of_path hR0 hRs).symm, hcS, ?_⟩
  have hconj : ∀ θ : ℝ, ∃ θ' : ℝ, S.conjOn c j (0, Complex.exp (θ * Complex.I)) =
      S j (0, Complex.exp (θ' * Complex.I)) ∧ S.conjOn c j (0, Complex.exp (θ' * Complex.I)) =
      S j (0, Complex.exp (θ * Complex.I)) := fun θ => by
    simp only [Knot.Tube.conjOn_apply]
    cases c j
    · exact ⟨θ, rfl, rfl⟩
    · have h : ∀ a : ℝ, Knot.Tube.discConjIf true (0, Complex.exp (a * Complex.I)) =
          (0, Complex.exp ((-a : ℝ) * Complex.I)) := fun a =>
        Prod.ext rfl (by
          show (starRingEnd ℂ) _ = _
          rw [← Complex.exp_conj]
          simp)
      exact ⟨-θ, by rw [h], by rw [h, neg_neg]⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_, t, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨θ, hθ⟩ := hmem t
    obtain ⟨θ', -, h'⟩ := hconj θ
    refine Set.mem_iUnion.2 ⟨0, θ', h'.trans (Knot.stereoInv_injective ?_)⟩
    exact (hST _).trans ((congrArg _ ((hunit θ).trans hθ.symm)).trans (hKL _ t).symm)
  · intro hx
    obtain ⟨_, θ, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨θ', h', -⟩ := hconj θ
    have h1 : T j (0, Complex.exp (θ' * Complex.I)) ∈ (T.meridian j).carrier :=
      Set.mem_iUnion.2 ⟨0, θ', rfl⟩
    rw [← hc] at h1
    obtain ⟨_, t, ht⟩ := Set.mem_iUnion.1 h1
    refine Set.mem_iUnion.2 ⟨0, t, (Knot.stereoInv_injective ?_ : K (Fin.last n) t = _).trans
      h'.symm⟩
    exact (hKL _ t).trans ((congrArg _ (ht.trans (hunit θ').symm)).trans (hST _).symm)

end FurtherNotions.PlumbingWRT
