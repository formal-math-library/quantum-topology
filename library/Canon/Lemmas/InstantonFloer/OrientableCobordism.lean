/-
Almost complex structures on orientable cobordisms in `ℝ × S³`.
-/
import Canon.Lemmas.InstantonFloer.SurfaceManifold
import Canon.Lemmas.InstantonFloer.TurnFieldExtension
import Canon.Lemmas.InstantonFloer.TurnFieldOrientation
import Canon.Lemmas.Manifold.NullHomotopyOnCompact
import Canon.Lemmas.Manifold.Orientation.Homological

/-!
# Almost complex structures on orientable cobordisms

Let `S` be a surface in `ℝ × S³` that is the cylinder over a link for `t ≤ 0` and over another one
for `t ≥ 1`.  An almost complex structure on the pair orients `S`.  Conversely an orientation of `S`
gives a continuous field of unit vectors on `S` that turns its tangent planes.  If no component of
`S` is compact, the field is homotopic to a constant between the two ends, through fields without
zeros.  So it extends to `ℝ × S³` without zeros, and it gives an almost complex structure there.

Compact components have to be excluded, as 2-spheres are not almost complex submanifolds.

## Main result

* `SingularInstanton.nonempty_almostComplexStructure_iff`: **existence.**
-/

open scoped Manifold Quaternion ContDiff Topology
open Metric Matrix Filter Set
open FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

variable {S : Set (ℝ × ℍ[ℝ])} {n₁ n₀ : ℕ}
  {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀}

/-- **Almost complex structures on cobordisms exist exactly if the surface is orientable.**  Let `S`
be a surface in `ℝ × S³` without compact components that is the cylinder over the link `K₁` for
`t ≤ 0` and over the link `K₀` for `t ≥ 1`.  There is an almost complex structure on the cobordism
of pairs `(ℝ × S³, S)` from `(S³, K₁)` to `(S³, K₀)`, as in `AlmostComplexStructure`, for some
fields on the ends, exactly if `S` is orientable. -/
theorem nonempty_almostComplexStructure_iff (hS : IsSurface S)
    (hends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' S) (· = {x | ∃ i θ, x = toQuaternion (K₁ i θ)})
      (· = {x | ∃ i θ, x = toQuaternion (K₀ i θ)}))
    (hc : ∀ p ∈ S, ¬ IsCompact (connectedComponentIn S p)) :
    (∃ (J₁ : TangentField K₁) (J₀ : TangentField K₀), Nonempty (AlmostComplexStructure S J₁ J₀)) ↔
      Nonempty (TopManifold.ROrientation ℤ 2 S) := by
  obtain ⟨_, _, hι⟩ := hS.exists_isEmbeddedSubmanifold
  have := hS.isClosed.locallyCompactSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have ho := Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 2) (M := S)
  rw [finrank_euclideanSpace_fin] at ho
  rw [← ho]
  constructor
  · rintro ⟨J₁, J₀, ⟨j⟩⟩
    have hJ := isAlmostComplex_iff.1 j.isAlmostComplex
    refine nonempty_orientation_of_mapsTo hι hS (J := fun p => j.toFun p.1 p.2) ?_
      (fun p hp => (hJ.2.2.1 p.1 p.2 (hS.1 p hp)).1) hJ.2.2.2
    refine continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => ?_
    refine ((hJ.2.1 μ ν).continuousOn.mono fun p hp h0 => ?_).congr fun p hp => ?_
    · simpa [show p.2 = 0 from h0] using hS.1 p hp
    · simp [hS.1 p hp]
  · rintro ⟨o⟩
    obtain ⟨n, hn⟩ := exists_turnsTangentPlanes hι hS o
    let K : Set S := {q | q.1.1 ∈ Icc (0 : ℝ) 1}
    let K' : Set (ℝ × ℍ[ℝ]) := S ∩ Prod.fst ⁻¹' Icc (0 : ℝ) 1
    have hK' : IsClosed K' := hS.isClosed.inter (isClosed_Icc.preimage continuous_fst)
    have hK : IsCompact K := by
      rw [Subtype.isCompact_iff, show Subtype.val '' K = K' by
        ext p; exact ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨q.2, hq⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩]
      exact (isCompact_Icc.prod (isCompact_sphere (0 : ℍ[ℝ]) 1)).of_isClosed_subset hK'
        fun p hp => ⟨hp.2, mem_sphere_zero_iff_norm.2 (hS.1 p hp.1)⟩
    have hKc (q : S) : ¬ connectedComponent q ⊆ K := fun h => hc q q.2 (by
      rw [connectedComponentIn_eq_image q.2]
      exact (hK.of_isClosed_subset isClosed_connectedComponent h).image continuous_subtype_val)
    have hf : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : S => n q := fun q => by
      obtain ⟨N, O, hO, hqO, hN, hNn⟩ := hn.exists_contDiffOn hS q.2
      refine ((hN.contDiffAt (hO.mem_nhds hqO)).contMDiffAt.comp q
        (hι.contMDiff q)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hO.mem_nhds hqO)]
        with x hx
      exact (hNn x ⟨x.2, hx⟩).symm
    have hf0 (q : S) : n q ≠ 0 := fun h => by simpa [h] using (hn.2 q q.2).1
    obtain ⟨H, c, hH, hc0, hH0, hH1, hHK⟩ := Manifold.exists_homotopy_const (by simp)
      (by simp) hK hKc hf hf0
    obtain ⟨R, hR, hR0, hRn⟩ := Manifold.exists_extension_of_homotopy_const hK'
      (h := fun t x => H (t, ⟨x, x.2.1⟩)) (by fun_prop) hc0 (fun x => hH1 _ x.2.2)
      fun t ht x => hHK t ht _ x.2.2
    exact hn.exists_almostComplexStructure hS hends hR hR0 fun p hp hpt =>
      (hRn ⟨p, hp, hpt⟩).trans (hH0 _)

end SingularInstanton
