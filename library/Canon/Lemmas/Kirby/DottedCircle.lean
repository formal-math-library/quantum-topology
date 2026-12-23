/-
One dotted circle presents `S¹ × S³`.
-/
import Canon.Lemmas.Kirby.DottedCircleChart
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Kirby.DottedEmpty
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.Orientation.CircleProdSphere

/-!
# One dotted circle presents `S¹ × S³`

The great circle `{w = 0}` of the 3-sphere bounds the flat disc `{w = 0}` of the 4-ball.  With a
dot on the circle, the neighbourhood `|w| < ε` of the disc is removed from the ball, which
leaves the hollow ball `Kirby.hollowBall {0} ε`, a solid torus `S¹ × D³`; closing it up with a
second copy of `S¹ × D³`, a 3-handle and a 4-handle, gives `S¹ × S³`.

The chart of `Canon.Lemmas.Kirby.DottedCircleChart` becomes a local diffeomorphism of `{w ≠ 0}`
into `S¹ × S³` that maps the hollow ball onto the quarter `y₂ ≥ 0, y₃ ≥ 0`, a submanifold with
corners: the 0-handle without the neighbourhood of the disc.  Followed by the tripling of the
angles in the plane of `(y₂, y₃)` it maps a second hollow ball homeomorphically onto the other
three quarters: the closing piece.  Followed instead by the half turn of this plane it maps the
hollow ball by a local diffeomorphism onto the quarter opposite to the first, and a flow that
pulls the 3-sphere towards the middle of this quarter carries the closing piece into it, so the
closing piece is a smooth copy of the hollow ball.  The hollow ball is connected, so
the first map carries the standard orientation of `ℝ⁴` to one of the two orientations of
`S¹ × S³`.

## Main results

* `Kirby.DottedCircle.image_toProd`, `Kirby.DottedCircle.image_closing`: the images of the
  hollow ball and of its boundary under the two maps.
* `Kirby.DottedCircle.contMDiffAt_toProd_sphereFun`,
  `Kirby.DottedCircle.bijective_mfderiv_toProd_sphereFun`: the chart is smooth with bijective
  differential off the plane `w = 0`.
* `Kirby.DottedCircle.isSmoothCopy_closing`: the closing piece is a smooth copy of the hollow
  ball up to the rounding of corners.
* `Kirby.DottedCircle.exists_orientation_preservesAt`: it carries the standard orientation of
  `ℝ⁴` to an orientation of `S¹ × S³`.
* `Kirby.tube_zero_image_closedBall`: the solid torus of the standard tube of the great circle is
  the set `|w| ≤ √(1/2)` of the sphere.
* `Kirby.exists_isDottedPresentation_greatCircle`, `Kirby.isDottedPresentation_greatCircle`: the
  great circle with framing `0` and a dot presents `S¹ × S³`, with each of its orientations.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Kirby.DottedCircle

open Manifold3.UnknotSurgery (phase norm_phase contDiffAt_phase)

variable {ε : ℝ}

/-- A map of `ℝ⁴` into the unit sphere, together with the phase `w / |w|`, as a map of `ℝ⁴` into
`S¹ × S³`; where either leaves its sphere, a fixed point. -/
def toProd (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (p : EuclideanSpace ℝ (Fin 4)) : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : ‖phase (secondCoord p)‖ = 1 ∧ ‖F p‖ = 1 then
    (⟨phase (secondCoord p), mem_sphere_zero_iff_norm.2 h.1⟩,
      ⟨F p, mem_sphere_zero_iff_norm.2 h.2⟩)
  else (1, ⟨EuclideanSpace.single 0 1, by simp⟩)

/-- The sphere component of the map of the closing piece: the chart followed by the tripling. -/
def closingFun (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  inPlane turn (sphereFun ε p)

/-- The inverse of the chart, as a map of `S¹ × S³` into `ℝ⁴`. -/
def fromProd (ε : ℝ) (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  ballFun ε ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 4)))

/-- The inverse of the map of the closing piece. -/
def fromClosing (ε : ℝ) (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  ballFun ε ((q.1 : ℂ), inPlane turnInv (q.2 : EuclideanSpace ℝ (Fin 4)))

/-- On the hollow ball the second complex coordinate does not vanish. -/
theorem secondCoord_ne_zero (hε0 : 0 < ε) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ hollowBall {0} ε) : secondCoord p ≠ 0 := by
  rw [← norm_pos_iff]
  exact lt_of_lt_of_le hε0 ((mem_hollowBall_iff p).1 hp).2

/-- Off the plane `w = 0` the components of the map into `S¹ × S³` are the phase and the given
map. -/
theorem coe_toProd {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {p : EuclideanSpace ℝ (Fin 4)} (hw : secondCoord p ≠ 0) (hF : ‖F p‖ = 1) :
    ((toProd F p).1 : ℂ) = phase (secondCoord p) ∧
      ((toProd F p).2 : EuclideanSpace ℝ (Fin 4)) = F p := by
  unfold toProd
  rw [dif_pos ⟨norm_phase hw, hF⟩]
  exact ⟨rfl, rfl⟩

/-- The sphere component of the closing map lies on the unit sphere. -/
theorem norm_closingFun (hε0 : 0 < ε) (hε : ε < 1) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖closingFun ε p‖ = 1 := by
  rw [closingFun, norm_inPlane norm_turn, norm_sphereFun hε0 hε]

/-- The inverse undoes the chart off the plane `w = 0`. -/
theorem fromProd_toProd (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hw : secondCoord p ≠ 0) : fromProd ε (toProd (sphereFun ε) p) = p := by
  obtain ⟨e1, e2⟩ := coe_toProd hw (norm_sphereFun hε0 hε p)
  rw [fromProd, e1, e2, ballFun_sphereFun hε0 hε hw]

/-- The inverse undoes the closing map on the hollow ball. -/
theorem fromClosing_toProd (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ hollowBall {0} ε) : fromClosing ε (toProd (closingFun ε) p) = p := by
  obtain ⟨e1, e2⟩ := coe_toProd (secondCoord_ne_zero hε0 hp) (norm_closingFun hε0 hε p)
  obtain ⟨h2, h3, -⟩ := sphereFun_mem_quarter hε0 hε hp
  rw [fromClosing, e1, e2, closingFun,
    inPlane_inPlane (turnInv_turn (ζ := secondCoord (sphereFun ε p)) h2 h3),
    ballFun_sphereFun hε0 hε (secondCoord_ne_zero hε0 hp)]

/-- The chart maps the hollow ball onto the quarter `y₂ ≥ 0`, `y₃ ≥ 0` of `S¹ × S³` and its
boundary onto the boundary of the quarter. -/
theorem image_toProd (hε0 : 0 < ε) (hε : ε < 1) :
    toProd (sphereFun ε) '' hollowBall {0} ε = {q | 0 ≤ q.2.1 2 ∧ 0 ≤ q.2.1 3} ∧
      toProd (sphereFun ε) '' hollowSphere {0} ε =
        {q | (0 ≤ q.2.1 2 ∧ 0 ≤ q.2.1 3) ∧ (q.2.1 2 = 0 ∨ q.2.1 3 = 0)} := by
  have hval : ∀ p ∈ hollowBall {0} ε, (toProd (sphereFun ε) p).2.1 = sphereFun ε p := fun p hp =>
    (coe_toProd (secondCoord_ne_zero hε0 hp) (norm_sphereFun hε0 hε p)).2
  have hback : ∀ q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      0 ≤ q.2.1 2 → 0 ≤ q.2.1 3 →
        fromProd ε q ∈ hollowBall {0} ε ∧ toProd (sphereFun ε) (fromProd ε q) = q := by
    intro q h2 h3
    obtain ⟨hmem, hs, hu⟩ := sphereFun_ballFun hε0 hε (Circle.norm_coe q.1)
      (mem_sphere_zero_iff_norm.1 q.2.2) h2 h3
    obtain ⟨e1, e2⟩ := coe_toProd (secondCoord_ne_zero hε0 hmem) (norm_sphereFun hε0 hε _)
    exact ⟨hmem, Prod.ext (Circle.ext (e1.trans hu)) (Subtype.ext (e2.trans hs))⟩
  refine ⟨ext fun q => ⟨?_, ?_⟩, ext fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, hval p hp]
    exact ⟨(sphereFun_mem_quarter hε0 hε hp).1, (sphereFun_mem_quarter hε0 hε hp).2.1⟩
  · rintro ⟨h2, h3⟩
    exact ⟨_, (hback q h2 h3).1, (hback q h2 h3).2⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ hollowBall {0} ε := ((mem_hollowSphere_iff p).1 hp).1
    obtain ⟨h2, h3, h⟩ := sphereFun_mem_quarter hε0 hε hp'
    rw [mem_ofPred_eq, hval p hp']
    exact ⟨⟨h2, h3⟩, h.2 hp⟩
  · rintro ⟨⟨h2, h3⟩, h⟩
    obtain ⟨hmem, he⟩ := hback q h2 h3
    refine ⟨_, (sphereFun_mem_quarter hε0 hε hmem).2.2.1 ?_, he⟩
    rwa [← hval _ hmem, he]

/-- The closing map maps the hollow ball onto the other three quarters of `S¹ × S³` and its
boundary onto the boundary of the quarter. -/
theorem image_closing (hε0 : 0 < ε) (hε : ε < 1) :
    toProd (closingFun ε) '' hollowBall {0} ε = {q | q.2.1 2 ≤ 0 ∨ q.2.1 3 ≤ 0} ∧
      toProd (closingFun ε) '' hollowSphere {0} ε =
        {q | (0 ≤ q.2.1 2 ∧ 0 ≤ q.2.1 3) ∧ (q.2.1 2 = 0 ∨ q.2.1 3 = 0)} := by
  have hval : ∀ p ∈ hollowBall {0} ε,
      (toProd (closingFun ε) p).2.1 = inPlane turn (sphereFun ε p) := fun p hp =>
    (coe_toProd (secondCoord_ne_zero hε0 hp) (norm_closingFun hε0 hε p)).2
  have hback : ∀ q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      q.2.1 2 ≤ 0 ∨ q.2.1 3 ≤ 0 →
        ∃ p ∈ hollowBall {0} ε, toProd (closingFun ε) p = q := by
    intro q h
    obtain ⟨h2, h3⟩ := turnInv_mem_quarter (ζ := secondCoord q.2.1) h
    obtain ⟨hmem, hs, hu⟩ := sphereFun_ballFun hε0 hε (Circle.norm_coe q.1)
      (y := inPlane turnInv q.2.1)
      ((norm_inPlane norm_turnInv _).trans (mem_sphere_zero_iff_norm.1 q.2.2)) h2 h3
    obtain ⟨e1, e2⟩ := coe_toProd (secondCoord_ne_zero hε0 hmem) (norm_closingFun hε0 hε _)
    refine ⟨_, hmem, Prod.ext (Circle.ext (e1.trans hu)) (Subtype.ext (e2.trans ?_))⟩
    rw [closingFun, hs, inPlane_inPlane (turn_turnInv _)]
  refine ⟨ext fun q => ⟨?_, hback q⟩, ext fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h2, h3, -⟩ := sphereFun_mem_quarter hε0 hε hp
    rw [mem_ofPred_eq, hval p hp]
    exact (turn_mem_sector (ζ := secondCoord (sphereFun ε p)) h2 h3).1
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ hollowBall {0} ε := ((mem_hollowSphere_iff p).1 hp).1
    obtain ⟨h2, h3, h⟩ := sphereFun_mem_quarter hε0 hε hp'
    obtain ⟨hsec, hiff⟩ := turn_mem_sector (ζ := secondCoord (sphereFun ε p)) h2 h3
    have hq := hiff.2 (h.2 hp)
    rw [mem_ofPred_eq, hval p hp']
    exact ⟨hq, hsec.imp (fun h' => le_antisymm h' hq.1) fun h' => le_antisymm h' hq.2⟩
  · rintro ⟨⟨h2, h3⟩, h⟩
    obtain ⟨p, hp, rfl⟩ := hback q (h.imp le_of_eq le_of_eq)
    rw [hval p hp] at h2 h3
    obtain ⟨h2', h3', hiff⟩ := sphereFun_mem_quarter hε0 hε hp
    exact ⟨p, hiff.1 ((turn_mem_sector (ζ := secondCoord (sphereFun ε p)) h2' h3').2.1 ⟨h2, h3⟩),
      rfl⟩

/-- A map of `ℝ⁴` into the sphere that is continuous on the hollow ball gives a continuous map
of the hollow ball into `S¹ × S³`. -/
theorem continuousOn_toProd (hε0 : 0 < ε)
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ContinuousOn F (hollowBall {0} ε)) (hn : ∀ p, ‖F p‖ = 1) :
    ContinuousOn (toProd F) (hollowBall {0} ε) := by
  have h1 : ContinuousOn (fun p => ((toProd F p).1 : ℂ)) (hollowBall {0} ε) := by
    refine ContinuousOn.congr (fun p hp => ?_)
      fun p hp => (coe_toProd (secondCoord_ne_zero hε0 hp) (hn p)).1
    exact ((contDiffAt_phase (secondCoord_ne_zero hε0 hp)).continuousAt.comp
      continuous_secondCoord.continuousAt).continuousWithinAt
  have h2 : ContinuousOn (fun p => ((toProd F p).2 : EuclideanSpace ℝ (Fin 4)))
      (hollowBall {0} ε) :=
    hF.congr fun p hp => (coe_toProd (secondCoord_ne_zero hε0 hp) (hn p)).2
  exact ContinuousOn.prodMk (Circle.isEmbedding_coe.continuousOn_iff.2 h1)
    (Topology.IsEmbedding.subtypeVal.continuousOn_iff.2 h2)

/-- The open region `w ≠ 0` of `ℝ⁴`, which contains the hollow ball. -/
def offPlane : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{p | secondCoord p ≠ 0}, isOpen_ne_fun continuous_secondCoord continuous_const⟩

/-- On an open set off the plane `w = 0` a smooth map into the sphere gives a smooth map into
the manifold `S¹ × S³`. -/
theorem contMDiffAt_toProd (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, secondCoord x ≠ 0) {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiffOn ℝ ∞ F (U : Set (EuclideanSpace ℝ (Fin 4)))) (hn : ∀ p, ‖F p‖ = 1)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ U) :
    ContMDiffAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (toProd F) p := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : U => (x : EuclideanSpace ℝ (Fin 4))) := contMDiff_subtype_val
  have hf1 : ContDiffOn ℝ ∞ (fun p => phase (secondCoord p))
      (U : Set (EuclideanSpace ℝ (Fin 4))) := fun p hp =>
    ((contDiffAt_phase (hU p hp)).comp p contDiff_secondCoord.contDiffAt).contDiffWithinAt
  have hm1 : ∀ x : U, phase (secondCoord x.1) ∈ sphere (0 : ℂ) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 (norm_phase (hU _ x.2))
  have hm2 : ∀ x : U, F x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => mem_sphere_zero_iff_norm.2 (hn _)
  have h1 : ContMDiff (𝓡 4) (𝓡 1) ∞ (fun x : U => (toProd F x.1).1) := by
    have h := (hf1.contMDiffOn.comp_contMDiff hι fun x => x.2).codRestrict_sphere (n := 1) hm1
    have heq : (fun x : U => (toProd F x.1).1) =
        Set.codRestrict (fun x : U => phase (secondCoord x.1)) (sphere (0 : ℂ) 1) hm1 :=
      funext fun x => Circle.ext (coe_toProd (hU _ x.2) (hn _)).1
    rw [heq]
    exact h
  have h2 : ContMDiff (𝓡 4) (𝓡 3) ∞ (fun x : U => (toProd F x.1).2) := by
    have h := (hF.contMDiffOn.comp_contMDiff hι fun x => x.2).codRestrict_sphere (n := 3) hm2
    have heq : (fun x : U => (toProd F x.1).2) =
        Set.codRestrict (fun x : U => F x.1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hm2 :=
      funext fun x => Subtype.ext (coe_toProd (hU _ x.2) (hn _)).2
    rw [heq]
    exact h
  exact Manifold.contMDiffAt_of_eq_on_opens (e := fun x : U => toProd F x.1)
    (h1.prodMk h2) (fun y => rfl) ⟨p, hp⟩

/-- A map on `ℂ × ℝ⁴` that is smooth at the coordinates of a point of `S¹ × S³` gives a map
smooth at this point. -/
theorem contMDiffAt_coords {G : ℂ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : ContDiffAt ℝ ∞ G ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 4)))) :
    ContMDiffAt ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        G ((q.1 : ℂ), (q.2 : EuclideanSpace ℝ (Fin 4)))) q := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc1 : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1 : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst
  have hc2 : ContMDiff ((𝓡 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (q.2 : EuclideanSpace ℝ (Fin 4))) :=
    (contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd
  exact hG.contMDiffAt.comp q ((hc1.prodMk_space hc2) q)

/-- The chart is smooth off the plane `w = 0`. -/
theorem contMDiffAt_toProd_sphereFun (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : secondCoord p ≠ 0) :
    ContMDiffAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (toProd (sphereFun ε)) p :=
  contMDiffAt_toProd offPlane (fun _ hx => hx)
    (fun _ hx => (contDiffAt_sphereFun hε0 hε hx).contDiffWithinAt) (norm_sphereFun hε0 hε) hp

/-- The differential of the chart is bijective off the plane `w = 0`: it has a smooth left
inverse, and the dimensions agree. -/
theorem bijective_mfderiv_toProd_sphereFun (hε0 : 0 < ε) (hε : ε < 1)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : secondCoord p ≠ 0) :
    Function.Bijective (mfderiv (𝓡 4) ((𝓡 1).prod (𝓡 3)) (toProd (sphereFun ε)) p) := by
  refine Manifold.bijective_mfderiv_of_leftInverse (g := fromProd ε)
    ((contMDiffAt_toProd_sphereFun hε0 hε hp).mdifferentiableAt (by simp))
    ((contMDiffAt_coords (G := ballFun ε) (contDiffAt_ballFun hε0 hε ?_)).mdifferentiableAt
      (by simp)) ?_ ?_
  · rw [(coe_toProd hp (norm_sphereFun hε0 hε p)).2]
    exact rootDenom_sphereFun_pos hε0 hε p
  · filter_upwards [offPlane.isOpen.mem_nhds hp] with x hx
    exact fromProd_toProd hε0 hε hx
  · rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]

/-- The sphere component of the smooth copy of the hollow ball inside the closing piece: the chart
followed by the half turn of the plane of `(y₂, y₃)`. -/
def copyFun (ε : ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  inPlane Neg.neg (sphereFun ε p)

/-- The sphere component of the smooth copy lies on the unit sphere. -/
theorem norm_copyFun (hε0 : 0 < ε) (hε : ε < 1) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖copyFun ε p‖ = 1 := by
  rw [copyFun, norm_inPlane norm_neg, norm_sphereFun hε0 hε]

/-- The inverse of the smooth copy undoes it off the plane `w = 0`. -/
theorem ballFun_toProd_copyFun (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hw : secondCoord p ≠ 0) :
    ballFun ε (((toProd (copyFun ε) p).1 : ℂ), inPlane Neg.neg (toProd (copyFun ε) p).2.1) = p := by
  obtain ⟨e1, e2⟩ := coe_toProd hw (norm_copyFun hε0 hε p)
  rw [e1, e2, copyFun, inPlane_inPlane (neg_neg _), ballFun_sphereFun hε0 hε hw]

/-- The smooth copy is smooth with bijective differential off the plane `w = 0`. -/
theorem toProd_copyFun_spec (hε0 : 0 < ε) (hε : ε < 1) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : secondCoord p ≠ 0) :
    ContMDiffAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (toProd (copyFun ε)) p ∧
      Function.Bijective (mfderiv (𝓡 4) ((𝓡 1).prod (𝓡 3)) (toProd (copyFun ε)) p) := by
  have hsm : ContMDiffAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (toProd (copyFun ε)) p :=
    contMDiffAt_toProd offPlane (fun _ hx => hx)
      (fun x hx => ((contDiffAt_inPlane contDiff_neg.contDiffAt).comp x
        (contDiffAt_sphereFun hε0 hε hx)).contDiffWithinAt) (norm_copyFun hε0 hε) hp
  refine ⟨hsm, Manifold.bijective_mfderiv_of_leftInverse
    (g := fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ballFun ε ((q.1 : ℂ), inPlane Neg.neg q.2.1))
    (hsm.mdifferentiableAt (by simp))
    ((contMDiffAt_coords (G := fun z => ballFun ε (z.1, inPlane Neg.neg z.2)) ?_).mdifferentiableAt
      (by simp)) ?_ ?_⟩
  · refine ContDiffAt.comp (g := ballFun ε) _ (contDiffAt_ballFun hε0 hε ?_)
      (contDiffAt_fst.prodMk (ContDiffAt.comp (g := inPlane Neg.neg)
        (f := fun z : ℂ × EuclideanSpace ℝ (Fin 4) => z.2) _
        (contDiffAt_inPlane contDiff_neg.contDiffAt) contDiffAt_snd))
    show 0 < rootDenom ε (inPlane Neg.neg (toProd (copyFun ε) p).2.1)
    rw [(coe_toProd hp (norm_copyFun hε0 hε p)).2, copyFun, inPlane_inPlane (neg_neg _)]
    exact rootDenom_sphereFun_pos hε0 hε p
  · filter_upwards [offPlane.isOpen.mem_nhds hp] with x hx
    exact ballFun_toProd_copyFun hε0 hε hx
  · rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]

/-- The smooth copy fills the quarter `y₂ ≤ 0`, `y₃ ≤ 0`. -/
theorem image_toProd_copyFun (hε0 : 0 < ε) (hε : ε < 1) :
    toProd (copyFun ε) '' hollowBall {0} ε = {q | q.2.1 2 ≤ 0 ∧ q.2.1 3 ≤ 0} := by
  ext q
  refine ⟨?_, fun ⟨h2, h3⟩ => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h2, h3, -⟩ := sphereFun_mem_quarter hε0 hε hp
    rw [mem_ofPred_eq, (coe_toProd (secondCoord_ne_zero hε0 hp) (norm_copyFun hε0 hε p)).2]
    exact ⟨neg_nonpos.2 h2, neg_nonpos.2 h3⟩
  · obtain ⟨hmem, hs, hu⟩ := sphereFun_ballFun hε0 hε (Circle.norm_coe q.1)
      (y := inPlane Neg.neg q.2.1)
      ((norm_inPlane norm_neg _).trans (mem_sphere_zero_iff_norm.1 q.2.2))
      (neg_nonneg.2 h2) (neg_nonneg.2 h3)
    obtain ⟨e1, e2⟩ := coe_toProd (secondCoord_ne_zero hε0 hmem) (norm_copyFun hε0 hε _)
    refine ⟨_, hmem, Prod.ext (Circle.ext (e1.trans hu)) (Subtype.ext (e2.trans ?_))⟩
    rw [copyFun, hs, inPlane_inPlane (neg_neg _)]

/-- The unit vector that bisects the quarter `y₂ ≤ 0`, `y₃ ≤ 0`. -/
def bisector : EuclideanSpace ℝ (Fin 4) := -(√2 / 2) • !₂[0, 0, 1, 1]

/-- The bisector is a unit vector. -/
theorem norm_bisector : ‖bisector‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [bisector, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, div_pow, Real.sq_sqrt]
  norm_num

/-- The last two coordinates of a pulled point of the sphere. -/
theorem pull_bisector_apply (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {i : Fin 4}
    (hi : i = 2 ∨ i = 3) :
    (Manifold.spherePull norm_bisector t y : EuclideanSpace ℝ (Fin 4)) i =
      (Real.cosh t + Real.sinh t * inner ℝ bisector (y : EuclideanSpace ℝ (Fin 4)))⁻¹ *
        ((y : EuclideanSpace ℝ (Fin 4)) i - √2 / 2 * (Real.sinh t +
          (Real.cosh t - 1) * inner ℝ bisector (y : EuclideanSpace ℝ (Fin 4)))) := by
  show Manifold.boostVec bisector (Real.sinh t) (Real.cosh t) (y : EuclideanSpace ℝ (Fin 4)) i = _
  have hb : bisector i = -(√2 / 2) := by rcases hi with rfl | rfl <;> simp [bisector]
  simp only [Manifold.boostVec, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hb]
  ring

/-- A pull in positive time moves the faces `y₂ = 0` and `y₃ = 0` inwards. -/
theorem pull_bisector_neg {t : ℝ} (ht : 0 < t) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {i : Fin 4} (hi : i = 2 ∨ i = 3) (hy : (y : EuclideanSpace ℝ (Fin 4)) i ≤ 0) :
    (Manifold.spherePull norm_bisector t y : EuclideanSpace ℝ (Fin 4)) i < 0 := by
  have hD := Manifold.boost_denom_pos norm_bisector (Real.cosh_sq_sub_sinh_sq t)
    (Real.cosh_pos t) y
  rw [pull_bisector_apply t y hi]
  refine mul_neg_of_pos_of_neg (inv_pos.2 hD) ?_
  have hexp : Real.cosh t - Real.sinh t < 1 := by
    rw [Real.cosh_sub_sinh, Real.exp_lt_one_iff]
    linarith
  have hs := (Manifold.inner_sphere_mem norm_bisector y).1
  have h2 : 0 < Real.sinh t + (Real.cosh t - 1) *
      inner ℝ bisector (y : EuclideanSpace ℝ (Fin 4)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 (Real.one_le_cosh t)) (sub_nonneg.2 hs)]
  nlinarith [mul_pos (div_pos (Real.sqrt_pos.2 two_pos) two_pos) h2]

/-- The pull carries the closing piece into the smooth copy inside it in the time `arsinh 10`. -/
theorem pull_bisector_arsinh (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 2 ≤ 0 ∨ (y : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0) {i : Fin 4}
    (hi : i = 2 ∨ i = 3) :
    (Manifold.spherePull norm_bisector (Real.arsinh 10) y : EuclideanSpace ℝ (Fin 4)) i ≤ 0 := by
  have hD := Manifold.boost_denom_pos norm_bisector
    (Real.cosh_sq_sub_sinh_sq (Real.arsinh 10)) (Real.cosh_pos _) y
  rw [pull_bisector_apply _ y hi]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hD.le) ?_
  have hle : ∀ j, (y : EuclideanSpace ℝ (Fin 4)) j ≤ 1 := fun j =>
    (le_abs_self _).trans ((PiLp.norm_apply_le _ j).trans (mem_sphere_zero_iff_norm.1 y.2).le)
  have hs : inner ℝ bisector (y : EuclideanSpace ℝ (Fin 4)) =
      -(√2 / 2) * ((y : EuclideanSpace ℝ (Fin 4)) 2 + (y : EuclideanSpace ℝ (Fin 4)) 3) := by
    simp [bisector, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_four]
  have hsum : (y : EuclideanSpace ℝ (Fin 4)) 2 + (y : EuclideanSpace ℝ (Fin 4)) 3 ≤ 1 :=
    hy.elim (fun h => by linarith [hle 3]) fun h => by linarith [hle 2]
  have hr : (7 : ℝ) / 10 ≤ √2 / 2 ∧ √2 / 2 ≤ 3 / 4 := by
    have h1 : (14 : ℝ) / 10 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : √2 ≤ 15 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact ⟨by linarith, by linarith⟩
  have hc : Real.cosh (Real.arsinh 10) ≤ 11 := by
    rw [Real.cosh_arsinh]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs1 : -(3 / 4 : ℝ) ≤ inner ℝ bisector (y : EuclideanSpace ℝ (Fin 4)) := by
    rw [hs]
    nlinarith [mul_nonneg (sub_nonneg.2 hsum) (le_trans (by norm_num) hr.1 : (0 : ℝ) ≤ √2 / 2)]
  have h2 : (5 / 2 : ℝ) ≤ 10 + (Real.cosh (Real.arsinh 10) - 1) *
      inner ℝ bisector (y : EuclideanSpace ℝ (Fin 4)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 (Real.one_le_cosh (Real.arsinh 10))) (sub_nonneg.2 hs1)]
  rw [Real.sinh_arsinh]
  nlinarith [mul_le_mul hr.1 h2 (by norm_num) (le_trans (by norm_num) hr.1), hle i]

/-- The pull of the second factor is a smooth flow of `S¹ × S³`. -/
theorem contMDiff_circle_prod_pull {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 3))) ((𝓡 1).prod (𝓡 3)) ∞
      fun q : ℝ × Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (q.2.1, Manifold.spherePull hv q.1 q.2.2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 3))) (𝓡 1) ∞
      (Prod.fst ∘ Prod.snd : ℝ × Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle) :=
    ContMDiff.comp contMDiff_fst contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod (𝓡 3))) (𝓡 3) ∞
      (Prod.snd ∘ Prod.snd : ℝ × Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ContMDiff.comp contMDiff_snd contMDiff_snd
  have h3 := h1.prodMk ((Manifold.contMDiff_spherePull (n := 3) hv).comp
    (contMDiff_fst.prodMk h2))
  convert h3 using 1
  funext q
  simp only [Function.comp_apply]

/-- The closing piece is a smooth copy of the hollow ball: it contains the quarter `y₂ ≤ 0`,
`y₃ ≤ 0`, and the sphere is pulled towards the middle of this quarter. -/
theorem isSmoothCopy_closing (hε0 : 0 < ε) (hε : ε < 1) :
    IsSmoothCopy ((𝓡 1).prod (𝓡 3)) (toProd (closingFun ε) '' hollowBall {0} ε)
      (hollowBall {0} ε) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : ∀ i : Fin 4, Continuous
      fun q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => q.2.1 i := fun i =>
    (contDiff_coord i).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hθ := contMDiff_circle_prod_pull norm_bisector
  rw [(image_closing hε0 hε).1]
  refine ⟨toProd (copyFun ε), fun t q => (q.1, Manifold.spherePull norm_bisector t q.2),
    fun p hp => (toProd_copyFun_spec hε0 hε (secondCoord_ne_zero hε0 hp)).1,
    fun p hp => (toProd_copyFun_spec hε0 hε (secondCoord_ne_zero hε0 hp)).2,
    fun p hp p' hp' h => by
      rw [← ballFun_toProd_copyFun hε0 hε (secondCoord_ne_zero hε0 hp), h,
        ballFun_toProd_copyFun hε0 hε (secondCoord_ne_zero hε0 hp')],
    hθ,
    fun q => by simp only [Manifold.spherePull_zero],
    fun s t q => by simp only [Manifold.spherePull_add],
    fun t ht q hq => ?_, ?_, ?_, Real.arsinh 10, fun q hq => ?_⟩
  · refine interior_maximal
      (t := {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | q.2.1 2 < 0} ∪
        {q | q.2.1 3 < 0})
      (fun z hz => show z.2.1 2 ≤ 0 ∨ z.2.1 3 ≤ 0 from
        Or.elim hz (fun h => Or.inl (le_of_lt (α := ℝ) h)) fun h => Or.inr (le_of_lt (α := ℝ) h))
      ((isOpen_lt (hc 2) continuous_const).union (isOpen_lt (hc 3) continuous_const)) ?_
    exact hq.imp (pull_bisector_neg ht q.2 (Or.inl rfl)) (pull_bisector_neg ht q.2 (Or.inr rfl))
  · rw [image_toProd_copyFun hε0 hε]
    intro t ht q hq
    refine interior_maximal
      (t := {q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | q.2.1 2 < 0} ∩
        {q | q.2.1 3 < 0})
      (fun z hz => show z.2.1 2 ≤ 0 ∧ z.2.1 3 ≤ 0 from ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
      ((isOpen_lt (hc 2) continuous_const).inter (isOpen_lt (hc 3) continuous_const)) ?_
    exact ⟨pull_bisector_neg ht q.2 (Or.inl rfl) hq.1, pull_bisector_neg ht q.2 (Or.inr rfl) hq.2⟩
  · rw [image_toProd_copyFun hε0 hε]
    exact fun q hq => Or.inl hq.1
  · rw [image_toProd_copyFun hε0 hε]
    exact ⟨pull_bisector_arsinh q.2 hq (Or.inl rfl), pull_bisector_arsinh q.2 hq (Or.inr rfl)⟩

/-- For one of the orientations of `S¹ × S³`, the chart carries the standard orientation of
`ℝ⁴` to it at every point of the hollow ball: the differential of the chart is bijective and
the hollow ball is connected. -/
theorem exists_orientation_preservesAt (hdot : IsDotConfiguration ({0} : Set ℂ) ε) (hε : ε < 1) :
    ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      ∀ p ∈ hollowBall {0} ε,
        (Manifold.Orientation.euclidean 4).PreservesAt o (toProd (sphereFun ε)) p := by
  have hε0 := hdot.2.1
  have hp₀ := hdot.single_mem_hollowBall
  have hprop : ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Manifold.Orientation.euclidean 4).PreservesAt o (toProd (sphereFun ε))
          (EuclideanSpace.single 2 1) →
      ∀ p ∈ hollowBall {0} ε,
        (Manifold.Orientation.euclidean 4).PreservesAt o (toProd (sphereFun ε)) p := fun o h p hp =>
    h.of_isPreconnected hdot.isPreconnected_hollowBall
      (fun x hx => (contMDiffAt_toProd_sphereFun hε0 hε (secondCoord_ne_zero hε0 hx)).of_le
        (by simp))
      (fun x hx => bijective_mfderiv_toProd_sphereFun hε0 hε (secondCoord_ne_zero hε0 hx)) hp₀ hp
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 3))
    (bijective_mfderiv_toProd_sphereFun hε0 hε (secondCoord_ne_zero hε0 hp₀)) with h | h
  · exact ⟨_, hprop _ h⟩
  · exact ⟨_, hprop _ h⟩

end Kirby.DottedCircle

namespace Kirby

open DottedCircle

/-- The solid torus of the standard tube of the great circle is the set of the points of the
3-sphere with `|w| ≤ √(1/2)`. -/
theorem tube_zero_image_closedBall (i : Fin 1) :
    Knot.SphereTube.tube 0 i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - 0‖ ≤ √(1 / 2)} := by
  ext x
  have h1 : x ∈ Knot.SphereTube.tube 0 i '' (univ ×ˢ closedBall (0 : ℂ) 1) ↔
      x ∈ (Knot.SphereTube.tube 0).closedTube := by
    unfold Knot.Tube.closedTube
    rw [mem_iUnion]
    exact ⟨fun h => ⟨i, h⟩, fun ⟨j, h⟩ => Subsingleton.elim j i ▸ h⟩
  have h2 : x ∈ (Knot.SphereTube.tube 0).openTube ↔ ¬ (1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2) := by
    rw [← Manifold3.UnknotSurgery.mem_exterior_tube_iff 0 x]
    exact not_not.symm
  rw [h1, Knot.Tube.closedTube_eq, mem_union, mem_iUnion, h2, mem_ofPred_eq, sub_zero,
    Real.le_sqrt (norm_nonneg _) (by norm_num), norm_secondCoord_sq]
  simp only [Manifold3.UnknotSurgery.mem_boundaryTorus_tube_iff, exists_const]
  constructor
  · rintro (h | h)
    · exact (not_le.1 h).le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (not_le.2 h)
    · exact Or.inr h

/-- **One dotted circle presents `S¹ × S³`.**  The great circle of the 3-sphere with framing `0`
and a dot presents `S¹ × S³`, with a suitable orientation: hollowing out the neighbourhood
`|w| < √(1/2)` of the flat disc bounded by the circle leaves a solid torus `S¹ × D³`, which is
mapped onto one half of `S¹ × S³`, and the other half is a second copy of this solid torus. -/
theorem exists_isDottedPresentation_greatCircle :
    ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) univ
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  have hε0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hε : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hS : (fun _ : Fin 1 => (0 : ℂ)) '' univ = {0} := by
    ext a
    simp
  have hdot : IsDotConfiguration ({0} : Set ℂ) √(1 / 2) := by
    refine ⟨finite_singleton 0, hε0, ?_, ?_⟩
    · rintro a rfl
      rw [norm_zero, zero_add]
      exact hε
    · rintro a rfl b rfl hab
      exact (hab rfl).elim
  obtain ⟨o, ho⟩ := exists_orientation_preservesAt hdot hε
  obtain ⟨hX, hXb⟩ := image_toProd hε0 hε
  obtain ⟨hY, hYb⟩ := image_closing hε0 hε
  refine ⟨o, IsDottedPresentation.of_closed ⟨Knot.SphereTube.tube 0, fun _ => 0, √(1 / 2), 0,
    ⟨Fin.elim0, fun i => i.elim0⟩, {0}, √(1 / 2), ?_, hdot, ?_,
    fun i _ => ⟨rfl, tube_zero_image_closedBall i⟩, fun i hi => absurd (mem_univ i) hi, ?_⟩⟩
  · rw [hS]
    exact hdot
  · rw [compl_univ]
    exact range_eq_empty _
  · rw [hS]
    refine exists_maps_of_fin_zero _ {0} _ {0} _ o (toProd (sphereFun √(1 / 2)))
      (toProd (closingFun √(1 / 2)))
      (continuousOn_toProd hε0 (fun p hp => (contDiffAt_sphereFun hε0 hε
        (secondCoord_ne_zero hε0 hp)).continuousAt.continuousWithinAt) (norm_sphereFun hε0 hε))
      (fun p hp p' hp' h => ?_)
      (continuousOn_toProd hε0 (fun p hp => ?_) (norm_closingFun hε0 hε))
      (fun p hp p' hp' h => ?_) ?_ ?_ ?_
      (fun p hp => contMDiffAt_toProd_sphereFun hε0 hε (secondCoord_ne_zero hε0 hp)) ho
      (isSmoothCopy_closing hε0 hε)
    · rw [← fromProd_toProd hε0 hε (secondCoord_ne_zero hε0 hp), h,
        fromProd_toProd hε0 hε (secondCoord_ne_zero hε0 hp')]
    · exact ((continuous_inPlane continuous_turn).continuousAt.comp (contDiffAt_sphereFun hε0 hε
        (secondCoord_ne_zero hε0 hp)).continuousAt).continuousWithinAt
    · rw [← fromClosing_toProd hε0 hε hp, h, fromClosing_toProd hε0 hε hp']
    · rw [hX, hY]
      ext q
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases le_total 0 (q.2.1 2) with h2 | h2
      · rcases le_total 0 (q.2.1 3) with h3 | h3
        · exact Or.inl ⟨h2, h3⟩
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)
    all_goals
      rw [hX, hY]
      first | rw [hXb] | rw [hYb]
      ext q
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1, h.2.imp (fun h' => le_antisymm h' h.1.1) fun h' =>
        le_antisymm h' h.1.2⟩, fun h => ⟨h.1, h.2.imp le_of_eq le_of_eq⟩⟩

/-- **One dotted circle presents `S¹ × S³`**, with each of its orientations: the great circle of
the 3-sphere with framing `0` and a dot presents `S¹ × S³`. -/
theorem isDottedPresentation_greatCircle
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) univ
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o := by
  obtain ⟨o₁, h⟩ := exists_isDottedPresentation_greatCircle
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  rcases Manifold.Orientation.eq_or_eq_neg o o₁ with rfl | rfl
  · exact h
  · exact h.of_diffeomorphic
      (Manifold.Orientation.diffeomorphic_neg_circle_prod_sphere (by norm_num) o₁)

end Kirby
