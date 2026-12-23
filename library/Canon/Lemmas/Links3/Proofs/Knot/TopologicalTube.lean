/-
Orientation-preserving embeddings of the solid torus in the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.TubeTransition
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Topology.HyperplaneSides

/-!
# Topological tubes are positive tubes of their cores

`Canon.IsTopologicalTube τ` says that `τ` is a topological embedding of the solid torus in the
`3`-sphere with local degree one in the stereographic chart, at the points that do not go to the
pole.  The official `Knot.IsPositiveTube K τ` says that `τ` is a tube of `K` whose extension to the
cone over the sphere has local degree one.  The first holds exactly when the second does for the
core `K` of `τ`.

At the point that goes to the pole the local degree of the cone is that at the points near it.

## Main results

* `TopologicalTube.isPositiveTube_iff`: a positive tube of `K` is a topological tube with core `K`.
-/

noncomputable section

open Set Metric Topology Filter
open Canon (circlePlane solidTorusExtend ofSphereThree toSphereThree)
open Canon.SphereThree (northPole)
open Bridge (lastThree)

namespace Published3.Links.TopologicalTube

/-- Euclidean `3`-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean `4`-space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : E4) 1}

/-- The points of the cylinder coordinates over the interior of the solid torus. -/
def inside : Set E3 := {x | ‖(circlePlane x).2‖ < 1}

/-- The points over the interior of the solid torus form an open set. -/
theorem isOpen_inside : IsOpen inside :=
  isOpen_lt circlePlane.continuous.snd.norm continuous_const

/-- The map in cylinder coordinates is continuous over the solid torus. -/
theorem continuousOn_extend (hν : IsEmbedding ν) :
    ContinuousOn (fun x => solidTorusExtend ν (circlePlane x)) inside :=
  (Canon.continuousOn_solidTorusExtend hν).comp circlePlane.continuous.continuousOn
    fun _ (hx : ‖(circlePlane _).2‖ < 1) => hx.le

/-- The value of the map in cylinder coordinates. -/
theorem extend_apply {x : E3} (hx : x ∈ inside) :
    solidTorusExtend ν (circlePlane x) =
      ν ((circlePlane x).1, ⟨(circlePlane x).2, mem_closedBall_zero_iff.2 (le_of_lt hx)⟩) :=
  Canon.solidTorusExtend_apply ν ((circlePlane x).1, ⟨(circlePlane x).2, _⟩)

/-- The map in cylinder coordinates is injective where the angles differ by less than `2 π`. -/
theorem injOn_extend (hν : IsEmbedding ν) (v : E3) :
    InjOn (fun x => solidTorusExtend ν (circlePlane x)) (inside ∩ ball v Real.pi) := by
  intro x hx y hy e
  have h := hν.injective (((extend_apply hx.1).symm.trans e).trans (extend_apply hy.1))
  exact Canon.injOn_circlePlane v hx.2 hy.2 (Prod.ext (congrArg (fun q => q.1) h)
    (congrArg (fun q => (q.2 : ℂ)) h))

/-- The condition on a point of `ℝ⁴` to lie over the interior of the solid torus. -/
theorem lastThree_mem_inside {w : E4} : lastThree w ∈ inside ↔ w 2 ^ 2 + w 3 ^ 2 < 1 := by
  rw [inside, mem_ofPred, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm]
  simp [circlePlane, Complex.normSq_apply, Bridge.lastThree_apply, sq]

/-- The cone map in cylinder coordinates. -/
theorem solidTorusCone_eq {w : E4} (hw : lastThree w ∈ inside) :
    Knot.solidTorusCone ν w =
      w 0 • (solidTorusExtend ν (circlePlane (lastThree w)) : E4) := by
  have h := lastThree_mem_inside.1 hw
  have hp : ‖(⟨w 2, w 3⟩ : ℂ)‖ ≤ 1 := le_of_lt hw
  rw [Knot.solidTorusCone, if_pos h.le, extend_apply hw]
  refine congrArg (fun q => w 0 • (ν q : E4)) (Prod.ext rfl (Subtype.ext ?_))
  simp [Knot.discPoint, max_eq_left hp, circlePlane, Bridge.lastThree_apply]

/-- Where the map avoids the pole, the cone map has local degree one exactly when the map has
local degree one in the stereographic chart. -/
theorem preservingAt_cone_iff (hν : IsEmbedding ν) {p : E4} (hp0 : 0 < p 0)
    (hp : lastThree p ∈ inside) (hN : solidTorusExtend ν (circlePlane (lastThree p)) ≠ northPole) :
    IsOrientationPreservingAt (Knot.solidTorusCone ν) p ↔
      Canon.IsOrientationPreservingAt
        (fun x => ofSphereThree (solidTorusExtend ν (circlePlane x))) (lastThree p) := by
  let g : E3 → E3 := fun x => ofSphereThree (solidTorusExtend ν (circlePlane x))
  let U : Set E3 := (inside ∩ (fun x => solidTorusExtend ν (circlePlane x)) ⁻¹' {northPole}ᶜ) ∩
    ball (lastThree p) Real.pi
  have hU : IsOpen U := ((continuousOn_extend hν).isOpen_inter_preimage isOpen_inside
    isOpen_compl_singleton).inter isOpen_ball
  have hc : ContinuousOn g U := Canon.continuousOn_ofSphereThree.comp
    ((continuousOn_extend hν).mono fun x hx => hx.1.1) fun x hx => hx.1.2
  have hi : InjOn g U := fun x hx y hy e => by
    have h := congrArg toSphereThree e
    simp only [g, Canon.toSphereThree_ofSphereThree hx.1.2,
      Canon.toSphereThree_ofSphereThree hy.1.2] at h
    exact injOn_extend hν _ ⟨hx.1.1, hx.2⟩ ⟨hy.1.1, hy.2⟩ h
  have hpU : lastThree p ∈ U := ⟨⟨hp, hN⟩, mem_ball_self Real.pi_pos⟩
  refine Iff.trans ?_ (Bridge.preservingAt_radialExtension_iff hU hc hi hp0 hpU)
  have hnear : ∀ᶠ w in 𝓝 p, Knot.solidTorusCone ν w = Bridge.radialExtension g w := by
    filter_upwards [(lastThree.continuous.tendsto p).eventually (hU.mem_nhds hpU)] with w hw
    rw [solidTorusCone_eq hw.1.1, Bridge.radialExtension]
    exact congrArg (fun q : sphere (0 : E4) 1 => w 0 • (q : E4))
      (Canon.toSphereThree_ofSphereThree hw.1.2).symm
  exact ⟨fun h => h.congr hnear, fun h => h.congr (hnear.mono fun _ => Eq.symm)⟩

/-- The cone over a topological tube has local degree one. -/
theorem preservingAt_cone (hν : Canon.IsTopologicalTube ν) {u : E4} (hu0 : 0 < u 0)
    (hu : lastThree u ∈ inside) : IsOrientationPreservingAt (Knot.solidTorusCone ν) u := by
  let W : Set E4 := {w | 0 < w 0} ∩ lastThree ⁻¹' (inside ∩ ball (lastThree u) Real.pi)
  have hW : IsOpen W := (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_inside.inter isOpen_ball).preimage lastThree.continuous)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW u ⟨hu0, hu, mem_ball_self Real.pi_pos⟩
  obtain ⟨p, hp, hN⟩ : ∃ p ∈ ball u (ρ / 3),
      solidTorusExtend ν (circlePlane (lastThree p)) ≠ northPole := by
    by_cases hN : solidTorusExtend ν (circlePlane (lastThree u)) = northPole
    · let e : E4 := PiLp.single 2 1 (ρ / 6)
      have hp : u + e ∈ ball u (ρ / 3) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
          Real.norm_of_nonneg (by linarith)]
        linarith
      refine ⟨_, hp, fun h => ?_⟩
      have h0 := injOn_extend hν.isEmbedding (lastThree u)
        (hball (ball_subset_ball (by linarith) hp)).2 ⟨hu, mem_ball_self Real.pi_pos⟩
        (h.trans hN.symm)
      have h1 : (lastThree (u + e)) 0 = lastThree u 0 := by rw [h0]
      simp [Bridge.lastThree_apply, e] at h1
      linarith
    · exact ⟨u, mem_ball_self (by linarith), hN⟩
  have hpW : p ∈ W := hball (ball_subset_ball (by linarith) hp)
  have hsub : ball p (2 * (ρ / 3)) ⊆ W := fun w hw => hball (by
    have h1 := dist_triangle w p u
    rw [mem_ball] at hw hp ⊢
    linarith)
  refine IsOrientationPreservingAt.of_injOn (a := p) (δ := ρ / 3)
    ((preservingAt_cone_iff hν.isEmbedding hpW.1 hpW.2.1 hN).2 (hν.orientation _ hpW.2.1 hN))
    (ContinuousOn.mono ?_ hsub) (InjOn.mono hsub ?_) (mem_ball_comm.1 hp)
  · have h0 : Continuous fun w : E4 => w 0 := by fun_prop
    have h1 : ContinuousOn (fun w => solidTorusExtend ν (circlePlane (lastThree w))) W :=
      (continuousOn_extend hν.isEmbedding).comp lastThree.continuous.continuousOn
        fun w hw => hw.2.1
    exact (h0.continuousOn.smul (continuous_subtype_val.comp_continuousOn h1)).congr
      fun w hw => solidTorusCone_eq hw.2.1
  · intro w hw w' hw' e
    rw [solidTorusCone_eq hw.2.1, solidTorusCone_eq hw'.2.1] at e
    have h0 : w 0 = w' 0 := by
      have h := congrArg norm e
      rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg (le_of_lt hw.1), Real.norm_of_nonneg (le_of_lt hw'.1)] at h
    rw [h0] at e
    have h1 := injOn_extend hν.isEmbedding (lastThree u) hw.2 hw'.2
      (Subtype.ext (smul_right_injective _ (ne_of_gt hw'.1) e))
    have h2 : ∀ i, lastThree w i = lastThree w' i := fun i => by rw [h1]
    ext i
    fin_cases i
    exacts [h0, h2 0, h2 1, h2 2]

/-- An orientation-preserving tube of a subset `K` of the `3`-sphere is an orientation-preserving
topological embedding of the solid torus whose core is `K`. -/
theorem isPositiveTube_iff {K : Set (sphere (0 : E4) 1)} :
    Knot.IsPositiveTube K ν ↔ Canon.IsTopologicalTube ν ∧ Canon.tubeCore ν = K := by
  have hcore : Canon.tubeCore ν = ν '' {p | (p.2 : ℂ) = 0} := by
    rw [Canon.tubeCore, range_comp]
    refine congrArg (ν '' ·) (Set.ext fun p => ⟨?_, fun hp => ⟨p.1, Prod.ext rfl (Subtype.ext ?_)⟩⟩)
    · rintro ⟨z, rfl⟩
      rfl
    · exact (show (p.2 : ℂ) = 0 from hp).symm
  exact ⟨fun h => ⟨h.isTopologicalTube, hcore.trans h.isTube.2.1⟩, fun h =>
    ⟨Knot.IsTube.of_isEmbedding h.1.isEmbedding (hcore.symm.trans h.2),
      fun u hu0 hu => preservingAt_cone h.1 hu0 (lastThree_mem_inside.2 hu)⟩⟩

end Published3.Links.TopologicalTube
