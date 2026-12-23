/-
The region of a hyperbolic structure with totally geodesic boundary is locally a half-space.
-/
import Canon.Lemmas.GeodesicBoundary.Planes
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry

/-!
# The region of a structure with totally geodesic boundary

Let `D` be the closed convex region of hyperbolic 3-space `H³` that belongs to a hyperbolic
structure with totally geodesic boundary.  For every point `p` of `D` there is a closed half-space,
bounded by one of the planes in the frontier of `D`, that contains `D` and agrees with it near `p`.

## Main results

* `ComparisonTheorems.GeodesicBoundary.eventually_mem_of_re_nonneg`: a convex region that contains the
  plane `Re z = 0` and a point on its positive side contains every point on this side that is
  close to a given point of the plane.
* `ComparisonTheorems.GeodesicBoundary.exists_halfSpace_of_mem_frontier`,
  `ComparisonTheorems.GeodesicBoundary.exists_halfSpace`: the region is a half-space near a frontier
  point, and near any of its points.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

/-- A convex region that contains the plane `Re z = 0` and a point `q` with `Re q > 0` contains
every point with `Re ≥ 0` that is close to a given point of the plane. -/
theorem eventually_mem_of_re_nonneg {D : Set UpperHalfSpace}
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    (hplane : verticalPlane ⊆ D) {q : UpperHalfSpace} (hq : q ∈ D) (hq0 : 0 < q.z.re)
    {a : UpperHalfSpace} (ha : a.z.re = 0) : ∀ᶠ x in 𝓝 a, x ∈ side → x ∈ D := by
  set α : UpperHalfSpace → ℝ := fun x => x.z.re * q.t / (q.z.re * x.t) with hα
  have hc : Tendsto α (𝓝 a) (𝓝 0) := by
    have : ContinuousAt α a := ((continuous_re.mul continuous_const).continuousAt).div
      (continuous_const.mul continuous_snd_coord).continuousAt (mul_pos hq0 a.t_pos).ne'
    simpa [ContinuousAt, hα, ha] using this
  have h1 : ∀ᶠ x in 𝓝 a, α x * x.t < q.t := by
    have := hc.mul (continuous_snd_coord.tendsto a)
    rw [zero_mul] at this
    exact this.eventually_lt_const q.t_pos
  have h2 : ∀ᶠ x in 𝓝 a, 2 * α x * Real.cosh (dist x q) < 1 := by
    have hd : Continuous fun x : UpperHalfSpace => Real.cosh (dist x q) := by fun_prop
    have := (hc.const_mul 2).mul (hd.tendsto a)
    rw [mul_zero, zero_mul] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [h1, h2] with x hx1 hx2 hx
  refine mem_of_convex_of_ratio hconv hplane hq (α := α x) ?_ ?_ hx1 hx2
  · exact div_nonneg (mul_nonneg hx q.t_pos.le) (mul_pos hq0 x.t_pos).le
  · have := x.t_pos.ne'
    simp only [hα]
    field_simp

/-- The reflection of `H³` in the plane `Re z = 0`. -/
theorem exists_reflection : ∃ σ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, (σ p).z.re = -p.z.re := by
  refine ⟨similarity (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)) 1 one_pos 0, fun p => ?_⟩
  rw [similarity_apply_z]
  simp

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- **Near a frontier point the region is a half-space.**  A frontier point `p` lies on a totally
geodesic plane, the image of the plane `Re z = 0` under an isometry `g`, that is contained in the
frontier, and the region lies in the closed half-space `g '' side` bounded by this plane and agrees
with it near `p`. -/
theorem exists_halfSpace_of_mem_frontier {p : UpperHalfSpace} (hp : p ∈ frontier S.domain) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g.symm p ∈ verticalPlane ∧
      (∀ x, g.symm x ∈ verticalPlane → x ∈ frontier S.domain) ∧
      (∀ x ∈ S.domain, g.symm x ∈ side) ∧ ∀ᶠ x in 𝓝 p, g.symm x ∈ side → x ∈ S.domain := by
  -- an isometry that carries the plane `Re z = 0` to the boundary plane through `p`
  obtain ⟨g, hside, hgp, hg⟩ : ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∀ x ∈ S.domain, g.symm x ∈ side) ∧ g.symm p ∈ verticalPlane ∧
      ∀ x, g.symm x ∈ verticalPlane → x ∈ frontier S.domain := by
    obtain ⟨g, ⟨a, ha, rfl⟩, hg⟩ := S.exists_plane p hp
    rcases Checks.GeodesicBoundaryPlanes.one_side S hg with h | h
    · obtain ⟨σ, hσ⟩ := exists_reflection
      have hre : ∀ x, ((σ.trans g).symm x).z.re = -(g.symm x).z.re := by
        intro x
        have := hσ (σ.symm (g.symm x))
        rw [σ.apply_symm_apply] at this
        change (σ.symm (g.symm x)).z.re = _
        linarith
      refine ⟨σ.trans g, fun x hx => ?_, ?_, fun x hx => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := h hx
        change 0 ≤ ((σ.trans g).symm (g b)).z.re
        rw [hre, g.symm_apply_apply]
        exact neg_nonneg.2 hb
      · change ((σ.trans g).symm (g a)).z.re = 0
        rw [hre, g.symm_apply_apply]
        exact neg_eq_zero.2 ha
      · change ((σ.trans g).symm x).z.re = 0 at hx
        rw [hre, neg_eq_zero] at hx
        exact hg ⟨g.symm x, hx, g.apply_symm_apply x⟩
    · refine ⟨g, fun x hx => ?_, ?_, fun x hx => hg ⟨g.symm x, hx, g.apply_symm_apply x⟩⟩
      · obtain ⟨b, hb, rfl⟩ := h hx
        rwa [g.symm_apply_apply]
      · rwa [g.symm_apply_apply]
  refine ⟨g, hgp, hg, hside, ?_⟩
  -- the region, moved so that the plane is `Re z = 0`
  have hplane : verticalPlane ⊆ g ⁻¹' S.domain := fun x hx =>
    S.isClosed.frontier_subset (hg (g x) (by rwa [g.symm_apply_apply]))
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ g ⁻¹' S.domain, 0 < q.z.re := by
    by_contra! h
    obtain ⟨q, hq⟩ := S.interior_nonempty
    have hsub : g ⁻¹' interior S.domain ⊆ {x | x.z.re = 0} := fun x hx => by
      have hx' : g x ∈ S.domain := interior_subset (s := S.domain) hx
      refine le_antisymm (h x hx') ?_
      have := hside (g x) hx'
      rwa [g.symm_apply_apply] at this
    have hmem : g.symm q ∈ interior {x : UpperHalfSpace | x.z.re = 0} :=
      interior_maximal hsub (isOpen_interior.preimage g.continuous)
        (by rwa [mem_preimage, g.apply_symm_apply])
    rw [interior_re_eq] at hmem
    exact hmem
  have key := eventually_mem_of_re_nonneg (convex_preimage g S.convex) hplane hq hq0 hgp
  refine (g.symm.continuous.continuousAt.eventually key).mono fun x hx h => ?_
  have := hx h
  rwa [mem_preimage, g.apply_symm_apply] at this

/-- **Near each of its points the region is a half-space.**  For every point `p` of the region there
is an isometry `g` such that the plane `g '' verticalPlane` is contained in the frontier, and the
region lies in the closed half-space `g '' side` bounded by this plane and agrees with it near
`p`. -/
theorem exists_halfSpace {p : UpperHalfSpace} (hp : p ∈ S.domain) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (∀ x, g.symm x ∈ verticalPlane → x ∈ frontier S.domain) ∧
      (∀ x ∈ S.domain, g.symm x ∈ side) ∧ ∀ᶠ x in 𝓝 p, g.symm x ∈ side → x ∈ S.domain := by
  by_cases hpf : p ∈ frontier S.domain
  · obtain ⟨g, -, h⟩ := exists_halfSpace_of_mem_frontier S hpf
    exact ⟨g, h⟩
  · have hpi : p ∈ interior S.domain := by
      by_contra h
      exact hpf ⟨subset_closure hp, h⟩
    obtain ⟨q, hq⟩ := S.frontier_nonempty
    obtain ⟨g, -, hplane, hside, -⟩ := exists_halfSpace_of_mem_frontier S hq
    exact ⟨g, hplane, hside, (isOpen_interior.eventually_mem hpi).mono
      fun x hx _ => interior_subset hx⟩

/-- If the region lies in the half-space `g '' side` and agrees with it near a point `p`, and the
plane of this half-space is contained in the frontier, then `p` is a frontier point exactly when it
lies on the plane. -/
theorem mem_frontier_iff_of_eventually {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hplane : ∀ x, g.symm x ∈ verticalPlane → x ∈ frontier S.domain)
    (hside : ∀ x ∈ S.domain, g.symm x ∈ side) {p : UpperHalfSpace}
    (hnear : ∀ᶠ x in 𝓝 p, g.symm x ∈ side → x ∈ S.domain) :
    p ∈ frontier S.domain ↔ g.symm p ∈ verticalPlane := by
  refine ⟨fun hp => ?_, hplane p⟩
  by_contra hne
  have hpos : 0 < (g.symm p).z.re :=
    lt_of_le_of_ne (hside p (S.isClosed.frontier_subset hp)) (Ne.symm hne)
  refine hp.2 (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [hnear, g.symm.continuous.continuousAt.preimage_mem_nhds (side_mem_nhds hpos)]
    with x hx hx'
  exact hx hx'

end ComparisonTheorems.GeodesicBoundary
