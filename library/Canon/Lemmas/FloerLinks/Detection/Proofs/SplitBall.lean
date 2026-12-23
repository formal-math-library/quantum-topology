/-
A rotated copy of a link of the 3-sphere in three-space, off a given closed set.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Rotating a link away from a closed set

A link of the 3-sphere can be rotated isotopically so that it lies in three-space and the pole
avoids the rotated copy of a given closed proper subset.

## Main results

* `FloerLinks.Detection.exists_rotate_eq_toSphere_notMem`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Knot Knot.Link

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : E4) 1

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

/-- Every link of the 3-sphere has a rotated isotopic copy in three-space with the pole off the
rotated copy of a given closed proper subset. -/
theorem exists_rotate_eq_toSphere_notMem (L : Link (𝓡 3) S3 n) {K : Set S3} (hK : IsClosed K)
    (hne : K ≠ univ) :
    ∃ (k : Link (𝓡 3) E3 n) (A : E4 ≃ₗᵢ[ℝ] E4), L.rotate A = k.toSphere ∧
      L.IsotopicB (L.rotate A) ∧ spherePole ∉ Manifold.sphereEquiv A '' K := by
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).1 hne
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx
  -- a point near `x` off the link and off the point opposite the pole
  let G : Option (Fin n) → ℝ → E4 := fun o t => o.elim (-(spherePole : E4)) fun i => (L i t : E4)
  have hG : ∀ o, ContDiff ℝ 1 (G o) := by
    rintro (_ | i)
    · exact contDiff_const
    · exact (L.contDiff_coe_sphere i).of_le (by simp)
  obtain ⟨p, hp1, hpx, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range hG
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; norm_num) (x := (x : E4))
    (mem_sphere_zero_iff_norm.1 x.2) hδ
  let q : S3 := ⟨p, mem_sphere_zero_iff_norm.2 hp1⟩
  have hqK : q ∉ K := hδK (show dist q x < δ from hpx)
  have hpN : p ≠ -(spherePole : E4) := fun h => hp none ⟨0, h.symm⟩
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (spherePole : E4)) (p := p)
      (mem_sphere_zero_iff_norm.1 spherePole.2) hp1 hpN
  have hiso : L.IsotopicB (L.rotate (R 1)) := by
    have hfam : IsSmoothFamily fun u => L.rotate (R u) := (isSmoothFamily_const L).rotate hRs
    have h := isotopic_of_isSmoothFamily hfam 0 1
    simp only [hR0, rotate_refl] at h
    exact h
  have hmiss : ∀ i t, L.rotate (R 1) i t ≠ spherePole := by
    intro i t h
    refine hp (some i) ⟨t, (R 1).injective ?_⟩
    rw [hR1, ← h]
    rfl
  have hσinj : InjOn (fun y : S3 => stereoProj (y : E4)) {spherePole}ᶜ := fun y hy z hz h => by
    exact (stereoInv_stereoProj_of_ne_spherePole hy).symm.trans
      ((congrArg stereoInv h).trans (stereoInv_stereoProj_of_ne_spherePole hz))
  obtain ⟨k, -, hk⟩ := exists_isSmoothFamily_comp contMDiffOn_stereoProj_coe hσinj
    (injective_mfderiv_of_rightInverse contMDiff_stereoInv contMDiffOn_stereoProj_coe
      fun _ hy => stereoInv_stereoProj_of_ne_spherePole hy)
    (isSmoothFamily_const (L.rotate (R 1))) fun _ => hmiss
  refine ⟨k 0, R 1, ?_, hiso, ?_⟩
  · ext i t
    rw [toSphere_apply, hk, stereoInv_stereoProj_of_ne_spherePole (hmiss i t)]
  · rintro ⟨y, hy, hye⟩
    refine hqK ?_
    rwa [← show y = q from Subtype.ext ((R 1).injective
      ((congrArg Subtype.val hye).trans hR1.symm))]

end FloerLinks.Detection

end
