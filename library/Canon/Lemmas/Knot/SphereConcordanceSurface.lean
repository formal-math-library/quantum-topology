/-
Concordances of knots of the 3-sphere, read in `ℝ⁴ × ℝ`.
-/
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConcordanceSurface
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Concordances in the 3-sphere as surfaces of `ℝ⁴ × ℝ`

A knot of the unit sphere of `ℝ⁴` is a knot of `ℝ⁴`, and a concordance of two such knots is a
concordance in `ℝ⁴`.  So the lemmas on surfaces of concordances in normed spaces apply.

## Main definitions

* `Knot.Link.coeSphere K`: the link `K` of `S³` as a link of `ℝ⁴`.
* `Knot.coeSphereMap F`: the map `F` into `S³ × ℝ` as a map into `ℝ⁴ × ℝ`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- A link of the 3-sphere as a link of `ℝ⁴`. -/
def Link.coeSphere {n : ℕ} (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) n :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  K.map Subtype.val contMDiff_coe_sphere Subtype.val_injective
    fun x => Manifold.injective_mfderiv_coe_sphere x

theorem Link.carrier_coeSphere {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.coeSphere.carrier = Subtype.val '' K.carrier :=
  Link.carrier_map K _ _ _ _

/-- The velocity of the reversed knot is minus the velocity at the opposite parameter. -/
theorem Link.deriv_coeSphere_reverse (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (s : ℝ) : deriv (K.reverse.coeSphere 0) s = -deriv (K.coeSphere 0) (-s) := by
  have h : (fun r => K.reverse.coeSphere 0 r) = fun r => K.coeSphere 0 (-r) := rfl
  rw [show K.reverse.coeSphere 0 = _ from h, deriv_comp_neg]

/-- A map into `S³ × ℝ` as a map into `ℝ⁴ × ℝ`. -/
def coeSphereMap (F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ :=
  Prod.map Subtype.val id ∘ F

theorem norm_of_mem_range_coeSphereMap
    {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × ℝ} (hp : p ∈ Set.range (coeSphereMap F)) : ‖p.1‖ = 1 := by
  obtain ⟨r, rfl⟩ := hp
  exact mem_sphere_zero_iff_norm.1 (F r).1.2

theorem IsConcordance.coeSphere {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ} (h : IsConcordance K₀ K₁ F) :
    IsConcordance K₀.coeSphere K₁.coeSphere (coeSphereMap F) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  h.map _ _ _

/-- The product annulus of a knot sweeps the cylinder over it. -/
theorem range_coeSphereMap_product (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Set.range (coeSphereMap fun p => (K 0 p.1, p.2)) = {p | p.1 ∈ Subtype.val '' K.carrier} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨K 0 r.1, Set.mem_iUnion.2 ⟨0, r.1, rfl⟩, congrArg Prod.fst hr⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hy
    rw [Subsingleton.elim i 0] at hxy
    exact ⟨(s, t), Prod.ext hxy rfl⟩

end Knot

end
