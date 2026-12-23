import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Kirby.Surgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.TubeTrace

/-!
# Integral surgery by open gluing is surgery on a framed link

A tube of period `2π` and an open tube family of period one read the same map of the solid torus
into the sphere. The maps of a surgery gluing, cut along the tori of radius one, therefore
exhibit the manifold as the Dehn surgery with coefficients `0/1` along that tube, hence, by the
recognition of the boundary of the trace, as the result of surgery on the framed link.

## Main results

* `FurtherProofs.DInvariant.Canon.Link.IsSurgeryGluing.isDehnSurgeryVia`: the gluing as a Dehn
  surgery along the tube.
* `FurtherProofs.DInvariant.Kirby.isSurgery_of_isIntegralSurgery`: integral surgery gives
  `Kirby.IsSurgery`. -/

noncomputable section

open scoped Manifold ContDiff Topology

open Real Set Function Metric

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot _root_.Knot.Tube

variable {n : ℕ} {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- In the sphere the tube of an open tube family is that family read on the solid torus. -/
theorem toSphere_ofPeriodOne_arg (h : L.IsOpenTubeFamily τ)
    (e : Fin n ≃ Fin L.numComponents) (i : Fin n) (a : Circle) (w : ℂ) :
    (ofPeriodOne h e).toSphere i (Complex.arg a, w) =
      Canon.Link.IsOpenTubeFamily.sphereTube τ (e i) (a, w) := by
  show stereoInv (τ (e i) ((2 * π)⁻¹ * Complex.arg a, w)) =
    Canon.toSphereThree (τ (e i) (Complex.arg a / (2 * π), w))
  rw [toSphereThree_eq_stereoInv, inv_mul_eq_div]

/-- In the sphere, the tube of an open tube family at an angle is that family at the point of the
circle with that angle. -/
theorem toSphere_ofPeriodOne_exp (h : L.IsOpenTubeFamily τ)
    (e : Fin n ≃ Fin L.numComponents) (i : Fin n) (t : ℝ) (w : ℂ) :
    (ofPeriodOne h e).toSphere i (t, w) =
      Canon.Link.IsOpenTubeFamily.sphereTube τ (e i) (Circle.exp t, w) := by
  rw [← toSphere_ofPeriodOne_arg h e, apply_arg_exp]

/-- A point of the link of an open tube family lies in the open tube. -/
theorem sphereImage_subset_openTube (h : L.IsOpenTubeFamily τ)
    (e : Fin n ≃ Fin L.numComponents) :
    L.sphereImage ⊆ (ofPeriodOne h e).toSphere.openTube := by
  intro q hq
  obtain ⟨i, a, rfl⟩ := h.mem_sphereImage_iff.1 hq
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [← toSphere_ofPeriodOne_arg h e, apply_mem_openTube_iff]
  simp

end FurtherProofs.DInvariant.Knot.Tube

namespace FurtherProofs.DInvariant.Canon.Link

open _root_.Canon _root_.Canon.Link

open FurtherProofs.DInvariant

open _root_.Knot FurtherProofs.DInvariant.Knot

variable {n : ℕ} {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

namespace IsSurgeryGluing

open _root_.Canon.Link.IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

open IsOpenTubeFamily

/-- A point of a new solid torus off its core is a point of the exterior map. -/
theorem onSolidTorus_eq_toSphere (g : L.IsSurgeryGluing o τ ψ σ)
    (e : Fin n ≃ Fin L.numComponents) (i : Fin n) (a b : Circle) {r : ℝ} (hr : 0 < r) :
    onSolidTorus (σ (e i)) (a, r * b) =
      ψ ((Tube.ofPeriodOne g.tubes e).toSphere i (Complex.arg b, r * a)) := by
  rw [Tube.toSphere_ofPeriodOne_arg, g.onSolidTorus_eq (e i) a b hr]

/-- A surgery gluing, cut along the unit tori, is a Dehn surgery with coefficients `0/1` along
the tube of period `2π`. -/
theorem isDehnSurgeryVia [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ)
    (e : Fin n ≃ Fin L.numComponents) :
    Manifold3.IsDehnSurgeryVia (Tube.ofPeriodOne g.tubes e).toSphere
      (fun _ => 0) (fun _ => 1) (fun q => ψ q)
      (fun i p => onSolidTorus (σ (e i)) (p.2, (p.1 : ℂ))) := by
  set T := (Tube.ofPeriodOne g.tubes e).toSphere with hTdef
  have hout : T.exterior ⊆ L.sphereImageᶜ :=
    compl_subset_compl.2 (Tube.sphereImage_subset_openTube g.tubes e)
  have hT : ∀ i (t : ℝ) (w : ℂ), w ≠ 0 → T i (t, w) ∉ L.sphereImage := fun i t w hw => by
    rw [hTdef, Tube.toSphere_ofPeriodOne_exp]
    exact g.tubes.sphereTube_notMem hw
  have hcirc : ∀ u : Circle, ‖(u : ℂ)‖ = 1 := Circle.norm_coe
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  have hσ : ∀ i, Continuous (σ i) := fun i => continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  refine ⟨fun i u => ⟨Manifold3.tubeCurve T i 0 1 u, Manifold3.tubeCurve_mem_exterior T i 0 1 u⟩,
    fun _ _ => rfl, ?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_,
    fun i u => ?_⟩
  · refine Continuous.isClosedEmbedding ?_ fun p q hpq =>
      Subtype.ext (g.exterior_injective (hout p.2) (hout q.2) hpq)
    exact continuous_iff_continuousAt.2 fun q =>
      (g.exterior_localDiffeomorph q
        (hout q.2)).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
  · refine Continuous.isClosedEmbedding
      ((continuous_onSolidTorus (g.solid_periodic _) (hσ _)).comp (by fun_prop)) fun p q hpq => ?_
    obtain ⟨-, ha, hz⟩ := g.onSolidTorus_injective hpq
    exact Prod.ext (Subtype.ext hz) ha
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hik (e.injective (g.onSolidTorus_injective hq).1).symm
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨k, t, rfl⟩
    · by_cases hx : q ∈ T.exterior
      · exact .inl ⟨⟨q, hx⟩, rfl⟩
      · rw [Tube.exterior, mem_compl_iff, not_not] at hx
        obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
        have hw0 : w ≠ 0 := fun h0 => hq <| g.tubes.mem_sphereImage_iff.2
          ⟨e i, Circle.exp s, by rw [← Tube.toSphere_ofPeriodOne_exp g.tubes e, ← hTdef, h0]⟩
        obtain ⟨r, a, hr, rfl⟩ := exists_polar hw0
        have hr1 : ‖(r : ℂ) * Circle.exp s‖ ≤ 1 := by
          have : r < 1 := by simpa [abs_of_pos hr, hcirc] using hw
          simpa [abs_of_pos hr, hcirc] using this.le
        refine .inr (mem_iUnion.2 ⟨i, (⟨_, mem_closedBall_zero_iff.2 hr1⟩, a), ?_⟩)
        show onSolidTorus (σ (e i)) (a, _) = _
        rw [g.onSolidTorus_eq_toSphere e i a _ hr, ← hTdef, T.apply_arg_exp]
    · obtain ⟨i, rfl⟩ := e.surjective k
      exact .inr (mem_iUnion.2 ⟨i, (⟨0, by simp⟩, (tubeCover (t, 0)).1),
        onSolidTorus_tubeCover (g.solid_periodic _) (t, 0)⟩)
  · ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, ⟨z, a⟩, hza⟩
      have hza' : onSolidTorus (σ (e i)) (a, (z : ℂ)) = ψ q := hza
      have hz0 : (z : ℂ) ≠ 0 := fun h0 => g.core_notMem (e i) _
        ⟨q, hout q.2, by rw [← hza', h0]; rfl⟩
      obtain ⟨r, b, hr, hzb⟩ := exists_polar hz0
      have hr1 : r ≤ 1 := by
        simpa [hzb, abs_of_pos hr, hcirc] using mem_closedBall_zero_iff.1 z.2
      rw [hzb, g.onSolidTorus_eq_toSphere e i a b hr, ← hTdef] at hza'
      have hq := g.exterior_injective (hT _ _ _ (by simp [hr.ne'])) (hout q.2) hza'
      have hr2 : 1 ≤ r := by
        have := T.apply_mem_exterior_iff.1 (hq ▸ q.2)
        simpa [abs_of_pos hr, hcirc] using this
      obtain rfl := le_antisymm hr1 hr2
      refine ⟨q, ?_, rfl⟩
      rw [mem_preimage, ← hq]
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by simp [hcirc]⟩
    · rintro ⟨q, ⟨⟨s, w⟩, ⟨-, hw⟩, hq⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      refine ⟨mem_range_self q, (⟨_, mem_closedBall_zero_iff.2 (hcirc (Circle.exp s)).le⟩,
        ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩), ?_⟩
      show onSolidTorus (σ (e i)) (⟨w, _⟩, _) = _
      have := g.onSolidTorus_eq_toSphere e i ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩ (Circle.exp s)
        one_pos
      rw [Complex.ofReal_one, one_mul, one_mul, ← hTdef, T.apply_arg_exp] at this
      rw [this]
      exact congrArg ψ hq
  · ext x
    constructor
    · rintro ⟨⟨z, a⟩, hz, rfl⟩
      obtain ⟨r, b, hr, hzb⟩ := exists_polar (z := (z : ℂ))
        (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))
      have hr1 : r = 1 := by simpa [hzb, abs_of_pos hr, hcirc] using hz
      subst hr1
      have hmem : T i (Complex.arg b, (a : ℂ)) ∈ T.boundaryTorus i :=
        T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hcirc a⟩
      refine ⟨⟨_, T.boundaryTorus_subset_exterior i hmem⟩, hmem, ?_⟩
      show ψ _ = onSolidTorus (σ (e i)) (a, (z : ℂ))
      rw [hzb, g.onSolidTorus_eq_toSphere e i a b hr, Complex.ofReal_one, one_mul]
    · rintro ⟨q, ⟨⟨s, w⟩, ⟨-, hw⟩, hq⟩, rfl⟩
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      refine ⟨(⟨_, mem_closedBall_zero_iff.2 (hcirc (Circle.exp s)).le⟩,
        ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩), hcirc _, ?_⟩
      show onSolidTorus (σ (e i)) (⟨w, _⟩, _) = _
      have := g.onSolidTorus_eq_toSphere e i ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩ (Circle.exp s)
        one_pos
      rw [Complex.ofReal_one, one_mul, one_mul, ← hTdef, T.apply_arg_exp] at this
      rw [this]
      exact congrArg ψ hq
  · show onSolidTorus (σ (e i)) ((1 : Circle), (u : ℂ)) = _
    have := g.onSolidTorus_eq_toSphere e i 1 u one_pos
    rw [Complex.ofReal_one, one_mul, one_mul, ← hTdef] at this
    rw [this]
    refine congrArg ψ ?_
    simp [Manifold3.tubeCurve]

/-- The exterior map of a surgery gluing preserves, off the link, the orientation of the
sphere as the boundary of the ball. -/
theorem preservesAt_exterior (g : L.IsSurgeryGluing o τ ψ σ) {q : SphereThree}
    (hq : q ∉ L.sphereImage) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.ofOther o) ψ q := by
  rw [Manifold.Orientation.preservesAt_iff_other]
  have h := g.preservesOrientationAt_exterior hq L.isClosed_sphereImage
  rw [← Manifold.toOther_sphereOrientation] at h
  exact h

end IsSurgeryGluing

end FurtherProofs.DInvariant.Canon.Link

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

open FurtherProofs.DInvariant

variable {n : ℕ} {L : Canon.Link} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Canon.ManifoldOrientation (𝓡 3) M}

/-- A result of integral surgery on a link of period one is the result of surgery on the framed
link of period `2π` in the sphere with the same integers. -/
theorem isSurgery_of_isIntegralSurgery {f : Fin L.numComponents → ℤ}
    (h : L.IsIntegralSurgery f o) (e : Fin n ≃ Fin L.numComponents) :
    IsSurgery ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩ M
      (Manifold.Orientation.ofOther o) := by
  obtain ⟨τ, ψ, σ, hτ, g⟩ := h
  refine ⟨inferInstance, (Knot.Tube.ofPeriodOne g.tubes e).toSphere,
    Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ e, ?_⟩
  obtain ⟨φ, hφ⟩ := Trace.exists_homeomorph_boundary_tube _ (g.isDehnSurgeryVia e)
  have hout : ∀ x, x ∉ (Knot.Tube.ofPeriodOne g.tubes e).toSphere.closedTube →
      x ∉ L.sphereImage := fun x hx hm => hx <| by
    rw [Knot.Tube.closedTube_eq]
    exact Or.inl (Knot.Tube.sphereImage_subset_openTube g.tubes e hm)
  exact ⟨φ, ψ, fun x hx => hφ ⟨x, hx⟩, fun x hx =>
      ((g.exterior_localDiffeomorph x (hout x hx)).contMDiffAt).contMDiffWithinAt,
    fun x hx => g.preservesAt_exterior (hout x hx)⟩

end FurtherProofs.DInvariant.Kirby
