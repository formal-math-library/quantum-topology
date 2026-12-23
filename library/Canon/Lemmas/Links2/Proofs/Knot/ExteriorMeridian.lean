/-
The meridian in the exterior of an oriented tube, and the meridian of the knot group.
-/
import Canon.Bridge.Proofs.Export.Knot.CollaredTube
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Bridge.Proofs.Knot.TubeTransition
import Canon.Lemmas.Topology.HyperplaneSides
import Canon.Other.Proofs.Knot.ExteriorMeridian
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# The meridian in the exterior of a tube

The proofs take the meridian of an orientation-preserving tube `τ` in the 3-sphere as an element
`exteriorMeridianClass` of the fundamental group of the exterior of the tube.  The official
meridian `Knot.IsTube.meridian` lies in the knot group, the fundamental group of the complement of
the core.  The inclusion of the exterior into this complement induces an isomorphism of the two
groups, and it takes the one meridian to the other, for every tube for which the first is defined.

## Main results

* `Published2.Links.ExteriorMeridian.isOrientationPreservingTube_iff`: the orientation-preserving
  tubes of the proofs are the official ones that extend to an open embedding of `S¹ × ℂ`.
* `Published2.Links.ExteriorMeridian.map_exteriorMeridianClass`: the inclusion takes the meridian
  of the exterior to the official meridian.
* `Published2.Links.ExteriorMeridian.exists_mulEquiv_exteriorMeridianClass`: the inclusion induces
  an isomorphism that matches the two meridians.
-/

noncomputable section

open Set Metric Topology Filter

namespace Published2.Links.ExteriorMeridian

open Canon (SolidTorus SphereThree tubeCore knotExterior knotExteriorToCompl circlePlane)

variable {τ : SolidTorus → SphereThree}

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The map of `ℝ⁴` attached to a map of `S¹ × ℂ` into the sphere. -/
private def cone (f : Circle × ℂ → SphereThree) (w : E4) : E4 :=
  w 0 • (f (circlePlane (Bridge.lastThree w)) : E4)

private theorem preservingAt_cone_of_ne {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (ho : ∀ v : EuclideanSpace ℝ (Fin 3), f (circlePlane v) ≠ SphereThree.northPole →
      Canon.IsOrientationPreservingAt (fun u => Canon.ofSphereThree (f (circlePlane u))) v)
    {u : E4} (hu : 0 < u 0) (hN : f (circlePlane (Bridge.lastThree u)) ≠ SphereThree.northPole) :
    IsOrientationPreservingAt (cone f) u := by
  have hfc : Continuous fun x => f (circlePlane x) := hf.continuous.comp circlePlane.continuous
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | f (circlePlane x) ≠ SphereThree.northPole} ∩ ball (Bridge.lastThree u) Real.pi
  have hU : IsOpen U := (isOpen_compl_singleton.preimage hfc).inter isOpen_ball
  have hc : ContinuousOn (fun x => Canon.ofSphereThree (f (circlePlane x))) U :=
    Canon.continuousOn_ofSphereThree.comp hfc.continuousOn fun x hx => hx.1
  have hi : InjOn (fun x => Canon.ofSphereThree (f (circlePlane x))) U := by
    intro x hx y hy e
    have h := congrArg Canon.toSphereThree e
    simp only [Canon.toSphereThree_ofSphereThree hx.1, Canon.toSphereThree_ofSphereThree hy.1] at h
    exact Canon.injOn_circlePlane _ hx.2 hy.2 (hf.injective h)
  have huU : Bridge.lastThree u ∈ U := ⟨hN, mem_ball_self Real.pi_pos⟩
  refine ((Bridge.preservingAt_radialExtension_iff hU hc hi hu huU).2 (ho _ hN)).congr ?_
  filter_upwards [(Bridge.lastThree.continuous.tendsto u).eventually (hU.mem_nhds huU)] with w hw
  change w 0 • (Canon.toSphereThree (Canon.ofSphereThree (f (circlePlane (Bridge.lastThree w)))) :
    E4) = _
  rw [Canon.toSphereThree_ofSphereThree hw.1]
  rfl

private theorem eq_of_lastThree {w w' : E4} (h0 : w 0 = w' 0)
    (h : Bridge.lastThree w = Bridge.lastThree w') : w = w' := by
  have h2 : ∀ j, Bridge.lastThree w j = Bridge.lastThree w' j := fun j => by rw [h]
  simp only [Bridge.lastThree_apply] at h2
  ext i
  fin_cases i
  · exact h0
  · simpa using h2 0
  · simpa using h2 1
  · simpa using h2 2

private theorem continuous_cone {f : Circle × ℂ → SphereThree} (hf : Continuous f) :
    Continuous (cone f) := by
  have h : Continuous fun w : E4 => (f (circlePlane (Bridge.lastThree w)) : E4) :=
    continuous_subtype_val.comp (hf.comp (circlePlane.continuous.comp Bridge.lastThree.continuous))
  have h0 : Continuous fun w : E4 => w 0 := by fun_prop
  exact h0.smul h

private theorem injOn_cone {f : Circle × ℂ → SphereThree} (hf : Function.Injective f)
    (v : EuclideanSpace ℝ (Fin 3)) :
    InjOn (cone f) {w | 0 < w 0 ∧ Bridge.lastThree w ∈ ball v Real.pi} := by
  intro w hw w' hw' e
  have hn : ∀ x : E4, 0 < x 0 → ‖cone f x‖ = x 0 := fun x hx => by
    rw [cone, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hx.le]
  have h0 : w 0 = w' 0 := by
    rw [← hn w hw.1, ← hn w' hw'.1, e]
  refine eq_of_lastThree h0 (Canon.injOn_circlePlane _ hw.2 hw'.2 (hf (Subtype.ext ?_)))
  have h2 : w 0 • (f (circlePlane (Bridge.lastThree w)) : E4) =
    w 0 • (f (circlePlane (Bridge.lastThree w')) : E4) := by
    conv_rhs => rw [h0]
    exact e
  exact smul_right_injective _ hw.1.ne' h2

private theorem preservingAt_cone {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (ho : ∀ v : EuclideanSpace ℝ (Fin 3), f (circlePlane v) ≠ SphereThree.northPole →
      Canon.IsOrientationPreservingAt (fun u => Canon.ofSphereThree (f (circlePlane u))) v)
    {u : E4} (hu : 0 < u 0) : IsOrientationPreservingAt (cone f) u := by
  have hopen0 : IsOpen {w : E4 | 0 < w 0} := isOpen_lt continuous_const (by fun_prop)
  have hopen : IsOpen {w : E4 | 0 < w 0 ∧ Bridge.lastThree w ∈ ball (Bridge.lastThree u) Real.pi} :=
    hopen0.and (isOpen_ball.preimage Bridge.lastThree.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen u ⟨hu, mem_ball_self Real.pi_pos⟩
  have hinj : InjOn (cone f) (ball u r) := (injOn_cone hf.injective _).mono hball
  by_cases hN : f (circlePlane (Bridge.lastThree u)) = SphereThree.northPole
  · let a : E4 := u + EuclideanSpace.single 1 (r / 8)
    have hau : dist a u = r / 8 := by
      simp [a, dist_eq_norm, abs_of_pos hr]
    have ha : a ∈ ball u r := by rw [mem_ball, hau]; linarith
    have hane : a ≠ u := fun h => by rw [h, dist_self] at hau; linarith
    have haN : f (circlePlane (Bridge.lastThree a)) ≠ SphereThree.northPole := by
      intro h
      refine hane (hinj ha (mem_ball_self hr) ?_)
      rw [cone, cone, h, hN]
      simp [a]
    refine (preservingAt_cone_of_ne hf ho (hball ha).1 haN).of_injOn (δ := r / 4)
      (continuous_cone hf.continuous).continuousOn (hinj.mono (ball_subset_ball' ?_)) ?_
    · rw [hau]; linarith
    · rw [mem_ball, dist_comm, hau]; linarith
  · exact preservingAt_cone_of_ne hf ho hu hN

/-- The orientation-preserving tubes of the proofs are the official orientation-preserving tubes
of their core that extend to an open embedding of `S¹ × ℂ`. -/
theorem isOrientationPreservingTube_iff :
    Canon.IsOrientationPreservingTube τ ↔
      Canon.IsTube τ ∧ Knot.IsPositiveTube (tubeCore τ) τ := by
  refine ⟨fun hτ => ⟨hτ.isTube, Knot.isTube_of_isTube hτ.isTube, ?_⟩, fun h => ?_⟩
  · obtain ⟨f, hf, hτf, ho⟩ := hτ
    intro u hu hu1
    refine (preservingAt_cone hf ho hu).congr ?_
    have hopen : IsOpen {v : E4 | v 2 ^ 2 + v 3 ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hu1] with w hw
    have hw1 : ‖(⟨w 2, w 3⟩ : ℂ)‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith [show w 2 ^ 2 + w 3 ^ 2 < 1 from hw]
    rw [Knot.solidTorusCone, if_pos (le_of_lt hw), hτf, cone]
    congr 4
    simp [Knot.discPoint, max_eq_left hw1, Canon.circlePlane_apply, Bridge.lastThree_apply]
  · exact h.1.isOrientationPreservingTube_of_isTopologicalTube h.2.isTopologicalTube

/-- The meridian in the exterior of an orientation-preserving tube and the official meridian of the
tube agree: the inclusion of the exterior into the complement of the core takes the first to the
second, taken at the point `(1, 1)` of the torus. -/
theorem map_exteriorMeridianClass (hτ : Canon.IsOrientationPreservingTube τ)
    (h : Knot.IsTube (tubeCore τ) τ) :
    FundamentalGroup.map (knotExteriorToCompl τ) (hτ.isTube.exteriorTorusMap (1, 1))
      hτ.exteriorMeridianClass = h.meridian (1, 1) := by
  refine congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (Path.ext (funext fun t => ?_))
  refine Subtype.ext (congrArg τ ?_)
  exact Prod.ext rfl (Subtype.ext (congrArg (fun z : Circle => (z : ℂ))
    (one_mul (Circle.exp (2 * Real.pi * t))).symm))

/-- Every orientation-preserving tube of the proofs is an official orientation-preserving tube of
its core.  The inclusion of its exterior into the complement of the core induces an isomorphism of
fundamental groups, and under this isomorphism the meridian in the exterior corresponds to the
official meridian of the tube at the point `(1, 1)` of the torus. -/
theorem exists_mulEquiv_exteriorMeridianClass (hτ : Canon.IsOrientationPreservingTube τ) :
    ∃ (h : Knot.IsPositiveTube (tubeCore τ) τ)
      (e : FundamentalGroup ↥(knotExterior τ) (hτ.isTube.exteriorTorusMap (1, 1)) ≃*
        FundamentalGroup ↥(tubeCore τ)ᶜ (h.isTube.boundaryTorus (1, 1))),
      (∀ g, e g = FundamentalGroup.map (knotExteriorToCompl τ) _ g) ∧
        e hτ.exteriorMeridianClass = h.isTube.meridian (1, 1) :=
  ⟨(isOrientationPreservingTube_iff.1 hτ).2,
    MulEquiv.ofBijective _ (hτ.isTube.bijective_map_knotExteriorToCompl _), fun _ => rfl,
    map_exteriorMeridianClass hτ _⟩

end Published2.Links.ExteriorMeridian
