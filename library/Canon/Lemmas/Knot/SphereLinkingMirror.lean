/-
Linking numbers in the 3-sphere under orientation-reversing diffeomorphisms.
-/
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeFlip

/-!
# The linking numbers of a mirror image

A diffeomorphism of the 3-sphere that reverses the standard orientation, a reflection for
instance, changes the sign of the linking numbers of the components of a link.  The image of an
orientation-preserving tube of the link is a tube of the image link which reverses orientation;
after the conjugation of its disc coordinate it preserves orientation, and its meridian is the
image of the meridian of the first tube run backwards.  In the abelianised fundamental group of
the complement of a component the class of another component is the class of the meridian to the
power the linking number, so the two linking numbers are opposite.

## Main results

* `Knot.Link.sphereLinkingNumber_mapDiffeo_of_reverses`: the linking numbers of the image of a
  link under an orientation-reversing diffeomorphism of the 3-sphere are the opposites of those of
  the link.
-/

open scoped Manifold ContDiff unitInterval EuclideanSpace
open Metric

noncomputable section

namespace Knot.Link

variable {n : ℕ}

open FundamentalGroup in
/-- **An orientation-reversing diffeomorphism changes the sign of the linking numbers.**  The
image of a link of the 3-sphere under a diffeomorphism of the sphere that reverses the standard
orientation has the opposite linking numbers. -/
theorem sphereLinkingNumber_mapDiffeo_of_reverses
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ)
    (i j : Fin n) :
    (L.mapDiffeo Φ).sphereLinkingNumber i j = -L.sphereLinkingNumber i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [sphereLinkingNumber_self, sphereLinkingNumber_self, neg_zero]
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hT1 : (T.mapDiffeo Φ).PreservesOrientation (-Manifold.sphereOrientation 3) :=
    hT.mapDiffeo hΦ
  have hT' : (T.mapDiffeo Φ).conj.PreservesOrientation (Manifold.sphereOrientation 3) :=
    fun k => (T.mapDiffeo Φ).preserves_comp_discConj k (hT1 k)
  have hpos := (Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)
  have hpos' := (Tube.preservesOrientation_sphere_iff (T.mapDiffeo Φ).conj).1 hT' i (0, 0)
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
  have hmemj : ∀ t, L j t ∈ (Set.range (L i))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hij (L.injective hs).1
  let x : ↥(Set.range (L i))ᶜ := ⟨L j 0, hmemj 0⟩
  let b : ↥(Set.range (L i))ᶜ := ⟨T i (0, 1), T.apply_mem_compl_range i 0 one_ne_zero⟩
  let l : Path x x :=
    { toFun := fun s => ⟨L j (2 * Real.pi * s), hmemj _⟩
      continuous_toFun := Continuous.subtype_mk
        ((L.contMDiff j).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x]
      target' := by
        apply Subtype.ext
        have h := L.periodic j 0
        simpa [x] using h }
  let μ : Path b b :=
    { toFun := fun s => ⟨T i (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        T.apply_mem_compl_range i 0 (Complex.exp_ne_zero _)⟩
      continuous_toFun :=
        Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [b]
      target' := by
        apply Subtype.ext
        simp [b, Complex.exp_two_pi_mul_I] }
  let δ : Path x b := PathConnectedSpace.somePath x b
  let e := Tube.complHomeomorph L Φ i
  have h1 := T.abelianization_component_eq_meridian_zpow hij hpos l μ δ (fun _ => rfl)
    (fun _ => rfl)
  -- the meridian of the conjugate tube of the image is the image of the meridian run backwards
  have hμ' : ∀ s : I, ((μ.symm.map e.continuous s : ↥(Set.range (L.mapDiffeo Φ i))ᶜ) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        (T.mapDiffeo Φ).conj i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro s
    change Φ (T i (0, Complex.exp (2 * Real.pi * ((σ s : I) : ℝ) * Complex.I))) =
      Φ (T i (0, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * s * Complex.I))))
    congr 3
    rw [← Complex.exp_conj, unitInterval.coe_symm_eq]
    have h2 : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * (s : ℝ) * Complex.I) =
        2 * (Real.pi : ℂ) * ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast
      ring
    rw [h2, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have h2 := (T.mapDiffeo Φ).conj.abelianization_component_eq_meridian_zpow hij hpos'
    (l.map e.continuous) (μ.symm.map e.continuous) (δ.map e.continuous) (fun _ => rfl) hμ'
  -- the class of the meridian run backwards is the inverse of the class of the meridian
  have h3 : fromPath (Path.Homotopic.Quotient.mk (μ.symm.map e.continuous)) =
      (fromPath (Path.Homotopic.Quotient.mk (μ.map e.continuous)))⁻¹ := rfl
  rw [h3, map_inv, inv_zpow, ← zpow_neg] at h2
  have h4 := (FundamentalGroup.abelianization_mulEquivOfPath_eq_zpow_iff_of_map_bijective
    (e : C(_, _)) (FundamentalGroup.map_homeomorph_bijective e b) l μ δ (l.map e.continuous)
    (μ.map e.continuous) (δ.map e.continuous) (fun _ => rfl) (fun _ => rfl) _).1 h2
  have h5 := T.abelianization_meridian_zpow_injective_sphere i μ (fun _ => rfl) (h4.symm.trans h1)
  exact neg_eq_iff_eq_neg.1 h5

end Knot.Link
