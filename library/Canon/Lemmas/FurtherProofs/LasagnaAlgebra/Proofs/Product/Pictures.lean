/-
Pictures of links inside open sets of space, and their translated diagrams.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.FloerLinks.Moved.Foam
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.TranslatedLink

/-!
# Pictures in open sets, translated diagrams

A small shear puts a link in general position, so every open set that contains a link has a
picture of it whose track never leaves that set.  The diagram of a drawn link may be translated,
the chart taking it back, so the place of a diagram in its plane does not depend on the place of
the link.

* `FurtherProofs.LasagnaAlgebra.exists_linkPicture_mem`: pictures in open sets.
* `FurtherProofs.LasagnaAlgebra.translatedPicture`: pictures with translated diagrams.
* `FurtherProofs.LasagnaAlgebra.exists_tail_lt`, `exists_tail_gt`: diagrams pushed to a side.
-/

open Knot FoamCat Set Filter Topology GlFoam
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

open Lasagna.GlTwo (R3)

/-! ## Pictures in open sets -/

/-- **A link has pictures in every open set that contains it**, along tracks of isotopies that
begin at the link. -/
theorem exists_linkPicture_mem {n : ℕ} (L : Link (𝓡 3) R3 n) {Ω : Set R3} (hΩ : IsOpen Ω)
    (hL : ∀ x ∈ L.carrier, x ∈ Ω) :
    ∃ P : LinkPicture L, (∃ (A : Link (𝓡 3) R3 n) (f : L.Isotopy A), P.track.IsTrackOf f) ∧
      ∀ p ∈ P.track.carrier, p.1 ∈ Ω := by
  let w : R3 → R3 := fun v => !₂[v 0 / v 2, v 1 / v 2, 0]
  set e : R3 := EuclideanSpace.single 2 1
  have hwe : w e = 0 := by
    ext j
    fin_cases j <;> simp [w, e]
  have hcw : Continuous fun q : R3 × R3 => q.2 - q.2 2 • q.1 := by fun_prop
  have hev : ∀ᶠ u in 𝓝 (0 : R3), ∀ x ∈ L.carrier, x - x 2 • u ∈ Ω :=
    L.isCompact_carrier.eventually_forall_of_forall_eventually fun x hx =>
      hcw.continuousAt.eventually (hΩ.mem_nhds (by simpa using hL x hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hcont : ContinuousAt w e := by
    have h : ∀ i : Fin 3, ContinuousAt (fun v : R3 => v i / v 2) e := fun i =>
      ((continuous_apply i).comp (PiLp.continuous_ofLp _ _)).continuousAt.div
        ((continuous_apply 2).comp (PiLp.continuous_ofLp _ _)).continuousAt (by simp [e])
    refine (PiLp.continuous_toLp _ _).continuousAt.comp (continuousAt_pi.2 fun j => ?_)
    fin_cases j
    · exact h 0
    · exact h 1
    · exact continuousAt_const
  obtain ⟨W, hW, hWo, heW⟩ := _root_.mem_nhds_iff.1
    ((hcont.eventually (Metric.ball_mem_nhds (w e) hδ)).and
      ((((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp _ _)).continuousAt.eventually
        (isOpen_ne.mem_nhds (show e 2 ≠ 0 by simp [e])))))
  obtain ⟨v, hvW, hv1, hv2, hv3⟩ :=
    (RegularProjection.dense_regular_directions
      (fun i => (L.contDiff i).of_le (WithTop.coe_le_coe.2 le_top))).inter_open_nonempty W hWo
      ⟨e, heW⟩
  have hv : v 2 ≠ 0 := (hW hvW).2
  obtain ⟨L', -, happ, hi1, hi2, hi3⟩ :=
    RegularProjection.exists_isotopic_shear_regular L hv hv1 hv2 hv3
  have hw : ‖w v‖ < δ := by
    have := (hW hvW).1
    simpa [hwe] using this
  obtain ⟨D, h, hD, hA, hdraw⟩ := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf
    (Diagram.PlaneDiagram.isProjectionOf_ofLink L' hi1 hi2 hi3)
  let τ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hτ0 : ∀ t, t ≤ 1 / 3 → τ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hτ1 : ∀ t, 2 / 3 ≤ t → τ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hw2 : w v 2 = 0 := by simp [w]
  have hdiff : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  let g : ℝ → Link (𝓡 3) R3 n := fun u =>
    Link.ofContDiff (fun i t => RegularProjection.shear (w v) u (L i t))
      (fun i => (RegularProjection.shear (w v) u).contDiff.comp (L.contDiff i))
      (fun i t => congrArg (RegularProjection.shear (w v) u) (L.periodic i t))
      (fun i t h0 => by
        rw [RegularProjection.deriv_shear_comp (w v) u (hdiff i t)] at h0
        exact L.deriv_ne_zero i t
          (RegularProjection.shear_injective hw2 u (h0.trans (map_zero _).symm)))
      fun i j s t h => L.injective (RegularProjection.shear_injective hw2 u h)
  have hg : ∀ u i t, g u i t = L i t - u • (L i t 2 • w v) := fun u i t =>
    RegularProjection.shear_apply _ _ _
  have hg0 : g 0 = L := Link.ext fun i t => by rw [hg, zero_smul, sub_zero]
  have hg1 : g 1 = L' := Link.ext fun i t => by
    rw [hg, happ, RegularProjection.shear_apply]
  let f : L.Isotopy L' :=
    { toFun := fun t => g (τ t)
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (by
        show ContDiff ℝ ∞ fun q : ℝ × ℝ => g (τ q.1) i q.2
        simp only [hg]
        have h1 := (L.contDiff i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        exact h1.sub ((hτ.comp contDiff_fst).smul
          (((RegularProjection.coord 2).contDiff.comp h1).smul contDiff_const)))
      start' := ⟨1 / 3, by norm_num, fun t ht => by
        show g (τ t) = L
        rw [hτ0 t ht.le, hg0]⟩
      finish' := ⟨1 / 3, by norm_num, fun t ht => by
        show g (τ t) = g (τ 1)
        rw [hτ1 t (by linarith), hτ1 1 (by norm_num)]⟩
      isReparametrization' := by
        show L'.IsReparametrization (g (τ 1))
        rw [hτ1 1 (by norm_num), hg1]
        exact Link.IsReparametrization.refl L' }
  let T : LinkCobordism L L' := f.track (Equiv.refl _) fun _ _ => rfl
  have hT : T.IsTrackOf f := f.isTrackOf_track _ _
  refine ⟨⟨⟨D, hD, hA, n, L', h, hdraw⟩, T, L, L', f, hT⟩, ⟨L', f, hT⟩, fun p hp => ?_⟩
  obtain ⟨i, s, hs⟩ := Link.mem_carrier.1 (show p.1 ∈ (g (τ p.2)).carrier from hp)
  rw [← hs, hg, smul_comm]
  refine hball _ ?_ _ (Link.apply_mem_carrier _ i s)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  nlinarith [Real.smoothTransition.le_one (3 * p.2 - 1), norm_nonneg (w v),
    Real.smoothTransition.nonneg (3 * p.2 - 1)]

/-! ## Translated diagrams -/

/-- A picture with its diagram translated: the track stays. -/
def translatedPicture {n : ℕ} {L : Link (𝓡 3) R3 n} (P : LinkPicture L) (v : ℝ × ℝ) :
    LinkPicture L :=
  ⟨translatedLink P.target v, P.track, P.isTrack⟩

/-- A diagram translated to the left of the axis. -/
theorem exists_tail_lt (X : DrawnLink) :
    ∃ v : ℝ × ℝ, ∀ e, ((translatedLink X v).diagram.tail e).1 < 0 := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun e => (X.diagram.tail e).1).bddAbove
  refine ⟨(-a - 1, 0), fun e => ?_⟩
  show -a - 1 + (X.diagram.tail e).1 < 0
  linarith [ha ⟨e, rfl⟩]

/-- A diagram translated to the right of the axis. -/
theorem exists_tail_gt (X : DrawnLink) :
    ∃ v : ℝ × ℝ, ∀ e, 0 < ((translatedLink X v).diagram.tail e).1 := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun e => (X.diagram.tail e).1).bddBelow
  refine ⟨(-a + 1, 0), fun e => ?_⟩
  show 0 < -a + 1 + (X.diagram.tail e).1
  linarith [ha ⟨e, rfl⟩]

end FurtherProofs.LasagnaAlgebra

end
