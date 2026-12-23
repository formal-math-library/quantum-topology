import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Model
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Fillings.Slopes
import Canon.Lemmas.Links3.Proofs.Knot.TubeExterior
import Canon.Lemmas.Links3.Proofs.Manifold.SolidTorusSurgery
import Canon.Published3.Manifold3.SlopeClass

/-!
# Slopes on a boundary torus, and pairs of surgeries

The loops on the boundary torus in the proof of the cyclic surgery theorem are the official curves
of the slopes, and their classes are the official classes.  The pairs of closed manifolds there,
with a diffeomorphism of the complements of two knots, are Dehn surgeries: the second manifold is
the result of the surgery on the first knot with coefficient `1 / n`, where `n` is the winding
number of a meridian along the second knot.  Every surgery with such a coefficient on a knot in a
closed oriented manifold, where `n` is not zero, comes from a pair.

## Main results

* `Published3.Links.SpherePair.torusPath_apply`, `Published3.Links.SpherePair.torusClass_eq`
* `Published3.Links.SpherePair.isDehnSurgery_iff`,
  `Published3.Links.SpherePair.exists_isDehnSurgery`
* `Published3.Links.SpherePair.exists_gluing`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace Published3.Links.SpherePair

section Slopes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : Manifold3.BoundaryTori M 1) (v : ℤ × ℤ)

/-- The loop of a slope is the official curve of the slope, run through once. -/
theorem torusPath_apply (s : I) :
    Canon.SpherePair.torusPath T v s = T.curve 0 v.1 v.2 (Circle.exp (2 * Real.pi * s)) := by
  have h : ∀ n : ℤ, Circle.exp (2 * Real.pi * (n * s)) = Circle.exp (2 * Real.pi * s) ^ n :=
    fun n => by rw [← Circle.exp_zsmul, zsmul_eq_mul]; ring_nf
  exact congrArg (T.torus 0) (Prod.ext (h v.1) (h v.2))

/-- The class of the loop is the official class of the slope. -/
theorem torusClass_eq : Canon.SpherePair.torusClass T v = slopeClass T 0 v.1 v.2 := by
  have h : Canon.SpherePair.torusPath T v = slopeLoop T 0 v.1 v.2 :=
    Path.ext (funext (torusPath_apply T v))
  rw [Canon.SpherePair.torusClass, h]
  rfl

end Slopes

section Surgery

variable (S : Canon.SpherePair.Gluing)

/-- The second manifold is the result of the surgery along the solid torus of the first tube, with
coefficient `1 / n`. -/
theorem isDehnSurgeryAlong :
    Manifold3.IsDehnSurgeryAlong (fun x : Canon.SolidTorus => S.tube (x.1, x.2)) 1 S.framing
      S.target.carrier := by
  have hpq : IsCoprime (1 : ℤ) S.framing := isCoprime_one_left
  have : SecondCountableTopology S.source.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) _
  refine (Published2.Links.DehnSurgery.isDehnSurgery_ofCoprime_iff
    .of_chartedSpace_euclideanSpace ⟨S.tube, S.tube_isOpenEmbedding, fun _ => rfl⟩ hpq).1 ?_
  have hA : ∀ z u : Circle, Canon.linearGluing 1 S.framing 1 0 (by ring) (z, u) =
      (z * u ^ S.framing, u) := fun z u => by
    change (z ^ (1 : ℤ) * u ^ S.framing, z ^ (-0 : ℤ) * u ^ (1 : ℤ)) = _
    simp
  refine Canon.isDehnSurgery_of_openGluing S.tube_isOpenEmbedding rfl S.dualTube_isOpenEmbedding
    S.contMDiffOn_map.continuousOn S.injOn_map S.image_map
    (Canon.linearGluing 1 S.framing 1 0 (by ring)) (fun t r hr => ?_)
    (Canon.isRepresentedBy_linearGluing _ hpq)
  obtain ⟨z, u⟩ := t
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  rw [hA, S.map_tube_exp _ _ hr, zpow_neg, mul_inv_cancel_right]

/-- The official surgeries on the core of the first tube with coefficient `1 / n`, where `n` is the
winding number of a meridian along the second knot, are the spaces homeomorphic to the second
manifold. -/
theorem isDehnSurgery_iff {L : Knot.Link (𝓡 3) S.source.carrier 1} (T : Knot.Tube L)
    (hT : ∀ t w, T 0 (t, w) = S.tube (Circle.exp t, w)) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnSurgery T (fun _ => 1) (fun _ => S.framing) W ↔
      Nonempty (W ≃ₜ S.target.carrier) := by
  have himg : ∀ P : ℝ → Prop, (fun x : Canon.SolidTorus => S.tube (x.1, x.2)) ''
      {x | P ‖(x.2 : ℂ)‖} = T 0 '' (univ ×ˢ {w | P ‖w‖ ∧ ‖w‖ ≤ 1}) := fun P => by
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨(t, w), ⟨trivial, hw, mem_closedBall_zero_iff.1 w.2⟩, hT t w⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw, hw'⟩, rfl⟩
      exact ⟨(Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw'⟩), hw, (hT t w).symm⟩
  have hext : ((fun x : Canon.SolidTorus => S.tube (x.1, x.2)) '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ =
      T.exterior := by
    rw [himg (· < 1), Knot.Tube.exterior, Knot.Tube.openTube, iUnion_eq_const fun i => by
      rw [Subsingleton.elim i 0]]
    congr! 3
    ext w
    simpa using fun h : ‖w‖ < 1 => h.le
  obtain ⟨-, -, -, c, hc, hfill⟩ := isDehnSurgeryAlong S
  obtain ⟨c, hc, hN⟩ : Manifold3.IsDehnSurgery T (fun _ => 1) (fun _ => S.framing)
      S.target.carrier := by
    refine ⟨fun _ u => Homeomorph.setCongr hext (c u), fun i u => (hc u).trans ?_, ?_⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      rw [Manifold3.tubeCurve, Subsingleton.elim i 0, hT, ← zsmul_eq_mul, Circle.exp_zsmul,
        Circle.exp_arg]
      rfl
    · have h := hfill.of_homeomorph (Homeomorph.setCongr hext)
      rwa [show (fun _ : Fin 1 => Homeomorph.setCongr hext '' _) = fun i =>
        (Subtype.val ⁻¹' T.boundaryTorus i : Set T.exterior) from funext fun i => ?_] at h
      rw [himg (· = 1), Subsingleton.elim i 0, show {w : ℂ | ‖w‖ = 1 ∧ ‖w‖ ≤ 1} =
        Metric.sphere 0 1 from ext fun w => by simpa using fun h : ‖w‖ = 1 => h.le]
      exact Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx =>
        ⟨(Homeomorph.setCongr hext).symm x, hx, Homeomorph.apply_symm_apply _ _⟩
  constructor
  · rintro ⟨c', hc', hW⟩
    obtain rfl : c' = c := funext fun i => funext fun u =>
      Subtype.ext ((hc' i u).trans (hc i u).symm)
    exact hW.nonempty_homeomorph hN
  · rintro ⟨e⟩
    exact ⟨c, hc, hN.of_homeomorph_right e.symm⟩

/-- The first tube of a pair is a tubular neighbourhood of a knot, and the second manifold is the
result of the official surgery on this knot with coefficient `1 / n`. -/
theorem exists_isDehnSurgery : ∃ (L : Knot.Link (𝓡 3) S.source.carrier 1) (T : Knot.Tube L),
    (∀ t w, T 0 (t, w) = S.tube (Circle.exp t, w)) ∧
      Manifold3.IsDehnSurgery T (fun _ => 1) (fun _ => S.framing) S.target.carrier := by
  obtain ⟨L, T, hT⟩ := TubeExterior.exists_tube S.tube_isOpenEmbedding S.tube_isLocalDiffeomorph
  exact ⟨L, T, hT, (isDehnSurgery_iff S T hT _).2 ⟨Homeomorph.refl _⟩⟩

/-- **Every surgery comes from a pair**: for a tubular neighbourhood of a knot in a closed oriented
manifold and `n ≠ 0` there is a pair with this tube as the first one, and the surgeries with
coefficient `1 / n` along the tube are the spaces homeomorphic to its second manifold. -/
theorem exists_gluing {N : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) N.carrier 1}
    (T : Knot.Tube L) {n : ℤ} (hn : n ≠ 0) : ∃ S : Canon.SpherePair.Gluing, S.framing = n ∧
      (⟨S.source, S.tube⟩ : Σ N : Canon.ClosedOrientedManifold 3, Circle × ℂ → N.carrier) =
        ⟨N, T.circleTube 0⟩ ∧
      ∀ (W : Type*) [TopologicalSpace W], Manifold3.IsDehnSurgery T (fun _ => 1) (fun _ => n) W ↔
        Nonempty (W ≃ₜ S.target.carrier) := by
  obtain ⟨S, rfl, hS⟩ := Canon.SpherePair.exists_gluing (T.isOpenEmbedding_circleTube 0)
    (T.isLocalDiffeomorph_circleTube 0) hn
  refine ⟨S, rfl, hS, ?_⟩
  have hT : ∀ t w, T 0 (t, w) = T.circleTube 0 (Circle.exp t, w) := fun t w =>
    (T.circleTube_exp 0 t w).symm
  generalize T.circleTube 0 = τ at hS hT
  cases hS
  exact isDehnSurgery_iff S T hT

end Surgery

end Published3.Links.SpherePair
