/-
The Seifert matrix of the empty link.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The empty link has the empty Seifert matrix

A link without components bounds every closed surface of `ℝ³`.  The round unit sphere, with its
outward unit normal field, is such a surface; it is simply connected, so its first homology is
zero and has the empty basis.  Hence the matrix of size `0` is a Seifert matrix of the empty link.

## Main results

* `Knot.isSurfaceAt_sphere`: the unit sphere of `ℝ³` is a smooth surface near each of its points.
* `Knot.IsSeifertMatrix.isOrientedSurface_sphere`: the unit sphere, with the normal field
  `p ↦ p`, is a compact connected oriented surface whose boundary is the empty link.
* `Knot.isSeifertMatrix_of_empty`: every matrix of size `0` is a Seifert matrix of a link
  without components.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace Knot

/-- The unit sphere of `ℝ³` is a smooth surface near each of its points: it is the level set
`‖x‖² = 1`, and the differential of `x ↦ ‖x‖² - 1` at `p` takes the value `2` on `p`. -/
theorem isSurfaceAt_sphere {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsSurfaceAt (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p := by
  have hnorm : ‖p‖ = 1 := by simpa using hp
  have hf : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1 :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  refine isSurfaceAt_of_levelSet (U := univ) isOpen_univ (mem_univ p)
    (f := fun x => ‖x‖ ^ 2 - 1) hf.contMDiff.contMDiffOn ?_ ?_
  · rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1)
        (2 • innerSL ℝ p) p := by
      simpa using ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).sub_const (1 : ℝ)
    rw [hd.fderiv]
    intro h0
    have h1 : (2 • innerSL ℝ p) p = 0 := by rw [h0]; rfl
    simp [hnorm] at h1
  · ext x
    simp only [mem_inter_iff, mem_sphere_iff_norm, sub_zero, mem_univ, and_true, mem_ofPred_eq]
    constructor
    · intro h; rw [h]; norm_num
    · intro h
      have h2 : ‖x‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h2

/-- The unit sphere of `ℝ³`, with the outward normal field `p ↦ p`, is a compact connected
oriented surface of genus zero whose oriented boundary is the link without components. -/
theorem IsSeifertMatrix.isOrientedSurface_sphere
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    IsSeifertMatrix.IsOrientedSurface L (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) id := by
  have hL : L.carrier = ∅ := by simp [Link.carrier]
  refine ⟨⟨0, Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)⟩,
    fun p hp => isSurfaceAt_sphere hp.1, fun p hp => ?_, contDiff_id,
    fun p hp => by simpa using hp, fun γ w hγ hw => ⟨?_, fun i => i.elim0⟩⟩
  · rw [hL] at hp
    exact hp.elim
  · -- `‖γ s‖² = 1` for `s ≥ 0`, so its derivative from the right vanishes
    have h1 : HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ 0) w) (Ici 0) 0 :=
      hw.norm_sq
    have h2 : HasDerivWithinAt (fun s => ‖γ s‖ ^ 2) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)).congr (fun s hs => ?_) ?_
      · have := hγ s hs
        rw [mem_sphere_iff_norm, sub_zero] at this
        rw [this]; norm_num
      · have := hγ 0 le_rfl
        rw [mem_sphere_iff_norm, sub_zero] at this
        rw [this]; norm_num
    have h3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
    simpa using h3

/-- **The empty link has the empty Seifert matrix.**  Every integer matrix of size `0` is a
Seifert matrix of a link without components in `ℝ³`: the unit sphere is a closed surface, so its
boundary is the empty link, and its first homology is zero, with the empty basis. -/
theorem isSeifertMatrix_of_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (A : Matrix (Fin 0) (Fin 0) ℤ) : IsSeifertMatrix L A := by
  refine ⟨sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, id,
    IsSeifertMatrix.isOrientedSurface_sphere L, ?_⟩
  have hx : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  set x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨_, hx⟩
  set π := FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
  have : Subsingleton (Abelianization π) :=
    (QuotientGroup.mk_surjective (s := commutator π)).subsingleton
  have : Subsingleton (Additive (Abelianization π)) := Additive.ofMul.symm.subsingleton
  exact ⟨x₀, fun i => i.elim0, Module.Basis.empty _, fun i => i.elim0, fun i => i.elim0,
    Filter.Eventually.of_forall fun ε i => i.elim0⟩

end Knot
