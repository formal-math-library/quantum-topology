/-
Extension of maps to the circle over a connected part of a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.KnotFloer.GenusDetection.PunctureJoin
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.Topology.CircleMapExtension
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Extension of maps to the circle over a connected open set

A smooth map to the unit circle on a neighbourhood of a closed set `A` of a closed connected
oriented surface extends from a neighbourhood of `A` to the surface if the complement of `A` is
connected.

It extends over the complement of finitely many points, chart by chart; these are gathered in one
point, and on a closed surface a map off one point does not turn round it.

## Main results

* `FurtherProofs.PropertyP.exists_extension_of_isPreconnected_compl`
-/

open Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.GenusDetection
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

section Topological

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {A U : Set Y} {f : Y → Circle}

/-- A map to the circle on a neighbourhood of a subset of a compact surface agrees on the subset
with a map of the surface without finitely many points, all off the subset. -/
theorem exists_eqOn_off_finite [T2Space Y] [CompactSpace Y] (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hf : ContinuousOn f U) :
    ∃ (Q : Set Y) (F : Y → Circle), Q.Finite ∧ Disjoint Q A ∧ ContinuousOn F Qᶜ ∧ EqOn F f A := by
  classical
  let Ext : Set Y → Prop := fun C => ∃ (O Q : Set Y) (F : Y → Circle), IsOpen O ∧ closure C ⊆ O ∧
    Q.Finite ∧ Disjoint Q A ∧ ContinuousOn F (O \ Q) ∧ EqOn F f A
  have hstep : ∀ C, A ⊆ C → Ext C → Ext (C ∪ univ) := by
    refine isCompact_univ.induction_on (p := fun s => ∀ C, A ⊆ C → Ext C → Ext (C ∪ s))
      (fun C _ h => by rwa [union_empty]) (fun s t hst ht C hC h => ?_)
      (fun s t hs ht C hC h => union_assoc C s t ▸ ht _ (hC.trans subset_union_left) (hs C hC h))
      fun x _ => ?_
    · obtain ⟨O, Q, F, hO, hCO, h⟩ := ht C hC h
      exact ⟨O, Q, F, hO, (closure_mono (union_subset_union_right C hst)).trans hCO, h⟩
    set φ := chartAt ℂ x
    obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (φ.open_target.mem_nhds (mem_chart_target ℂ x))
    have hball : ball (φ x) R ⊆ φ.target := ball_subset_closedBall.trans hsub
    have hB := φ.isOpen_image_symm_of_subset_target isOpen_ball hball
    have hR2 : closedBall (φ x) (R / 2) ⊆ ball (φ x) R := closedBall_subset_ball (by linarith)
    refine ⟨φ.symm '' closedBall (φ x) (R / 2), ?_, fun C hC h => ?_⟩
    · rw [nhdsWithin_univ]
      exact mem_of_superset ((φ.isOpen_image_symm_of_subset_target isOpen_ball
        ((ball_subset_closedBall.trans hR2).trans hball)).mem_nhds
          ⟨φ x, mem_ball_self (half_pos hR), φ.left_inv (mem_chart_source ℂ x)⟩)
        (image_mono ball_subset_closedBall)
    obtain ⟨O, Q, F, hO, hCO, hQ, hQA, hF, hFf⟩ := h
    obtain ⟨u, hu, hCu, huO⟩ := normal_exists_closure_subset isClosed_closure hO hCO
    have hsymm : ∀ z ∈ φ.target, φ.symm z ∈ Q → z ∈ φ '' (Q ∩ φ.source) := fun z hz hq =>
      ⟨φ.symm z, ⟨hq, φ.map_target hz⟩, φ.right_inv hz⟩
    have hcl : IsClosed (closedBall (φ x) R ∩ φ.symm ⁻¹' closure u) :=
      (φ.continuousOn_symm.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall
        isClosed_closure
    obtain ⟨F', G, hF', hG, hGF, hF'F⟩ := Circle.exists_extension_finite
      (W := φ.target ∩ φ.symm ⁻¹' O) (g := F ∘ φ.symm) (φ.isOpen_inter_preimage_symm hO)
      ((hQ.subset inter_subset_left).image φ)
      (hF.comp (φ.continuousOn_symm.mono fun z hz => hz.1.1)
        fun z hz => ⟨hz.1.2, fun hq => hz.2 (hsymm z hz.1.1 hq)⟩)
      ((isCompact_closedBall (φ x) R).of_isClosed_subset hcl inter_subset_left)
      (fun z hz => ⟨hsub hz.1, huO hz.2⟩) (isCompact_closedBall (φ x) R)
    -- the new map is the old one on `u`
    let F₁ : Y → Circle := fun y => if y ∈ φ.symm '' closedBall (φ x) R then G (φ y) else F y
    have hF₁ : EqOn F₁ F (u \ Q) := fun y hy => by
      simp only [F₁]
      split_ifs with h
      · obtain ⟨z, hz, rfl⟩ := h
        rw [φ.right_inv (hsub hz)]
        refine hGF ⟨⟨hz, subset_closure hy.1⟩, fun ⟨q, hq, e⟩ => hy.2 ?_⟩
        rw [← e, φ.left_inv hq.2]
        exact hq.1
      · rfl
    have hAu : A ⊆ u := hC.trans (subset_closure.trans hCu)
    refine ⟨u ∪ φ.symm '' ball (φ x) R, Q ∪ φ.symm '' (F' ∩ closedBall (φ x) R), F₁,
      hu.union hB, ?_, hQ.union ((hF'.subset inter_subset_left).image _),
      disjoint_union_left.2 ⟨hQA, disjoint_left.2 ?_⟩,
      fun y hy => ContinuousAt.continuousWithinAt ?_,
      fun a ha => (hF₁ ⟨hAu ha, disjoint_right.1 hQA ha⟩).trans (hFf ha)⟩
    · rw [closure_union, ((isCompact_closedBall (φ x) (R / 2)).image_of_continuousOn
        (φ.continuousOn_symm.mono (hR2.trans hball))).isClosed.closure_eq]
      exact union_subset_union hCu (image_mono hR2)
    · rintro _ ⟨z, hz, rfl⟩ hzA
      obtain ⟨q, hq, e⟩ := hF'F ⟨hz.1, hz.2, subset_closure (hAu hzA)⟩
      rw [← e, φ.left_inv hq.2] at hzA
      exact disjoint_left.1 hQA hq.1 hzA
    · have hyQ : y ∉ Q := fun h => hy.2 (Or.inl h)
      rcases hy.1 with hyu | ⟨z, hz, rfl⟩
      · refine (hF.continuousAt ((hO.sdiff hQ.isClosed).mem_nhds
          ⟨huO (subset_closure hyu), hyQ⟩)).congr ?_
        exact (hF₁.eventuallyEq_of_mem ((hu.sdiff hQ.isClosed).mem_nhds ⟨hyu, hyQ⟩)).symm
      · have hzt := hball hz
        have hGz : ContinuousAt G (φ (φ.symm z)) := by
          rw [φ.right_inv hzt]
          exact hG.continuousAt (mem_of_superset ((isOpen_ball.sdiff hF'.isClosed).mem_nhds
            ⟨hz, fun h => hy.2 (Or.inr ⟨z, ⟨h, ball_subset_closedBall hz⟩, rfl⟩)⟩)
              (sdiff_subset_sdiff_left ball_subset_closedBall))
        refine (hGz.comp (φ.continuousAt (φ.map_target hzt))).congr ?_
        filter_upwards [hB.mem_nhds ⟨z, hz, rfl⟩] with y' hy'
        exact (if_pos (image_mono ball_subset_closedBall hy')).symm
  obtain ⟨O, Q, F, hO, hCO, hQ, hQA, hF, hFf⟩ := hstep A Subset.rfl
    ⟨U, ∅, f, hU, hA.closure_eq.symm ▸ hAU, finite_empty, disjoint_bot_left, by simpa using hf,
      fun _ _ => rfl⟩
  rw [union_univ, closure_univ, univ_subset_iff] at hCO
  exact ⟨Q, F, hQ, hQA, by rwa [hCO, ← compl_eq_univ_sdiff] at hF, hFf⟩

/-- On a closed Riemann surface a map to the circle on a neighbourhood of a closed subset with
connected complement agrees on the subset with a map of the whole surface. -/
theorem exists_eqOn_of_isPreconnected_compl [RiemannSurface Y] [CompactSpace Y] (hA : IsClosed A)
    (hU : IsOpen U) (hAU : A ⊆ U) (hf : ContinuousOn f U) (hc : IsPreconnected Aᶜ) :
    ∃ Z : C(Y, Circle), EqOn Z f A := by
  rcases Aᶜ.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · exact ⟨⟨f, continuousOn_univ.1 (hf.mono (compl_empty_iff.1 h ▸ hAU))⟩, fun _ _ => rfl⟩
  obtain ⟨Q, F, hQ, hQA, hF, hFf⟩ := exists_eqOn_off_finite hA hU hAU hf
  obtain ⟨g, hg, hgF⟩ := exists_agree_of_joined hA.isOpen_compl (w := w) (z := w)
    (Q := hQ.toFinset) (fun q hq => ⟨Aᶜ, hc, Subset.rfl,
      disjoint_left.1 hQA (hQ.mem_toFinset.1 hq), Or.inl hw⟩) (by simpa using hF)
  rw [pair_eq_singleton] at hg
  rw [compl_compl] at hgF
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((chartAt ℂ w).open_target.mem_nhds (mem_chart_target ℂ w))
    (((chartAt ℂ w).continuousAt_symm (mem_chart_target ℂ w)).preimage_mem_nhds
      (hA.isOpen_compl.mem_nhds (by rwa [(chartAt ℂ w).left_inv (mem_chart_source ℂ w)]))))
  have hb' := hb.trans inter_subset_left
  have hcw : ∀ ζ, coordCircle w ρ ζ ∈ ({w} : Set Y)ᶜ := fun ζ e => by
    obtain ⟨-, hn⟩ := (mem_range_coordCircle_iff hρ hb').1 ⟨ζ, e⟩
    simp at hn
    linarith
  have hcc : Continuous fun ζ => g (coordCircle w ρ ζ) :=
    hg.comp_continuous ((chartAt ℂ w).continuousOn_symm.comp_continuous (by fun_prop)
      fun ζ => hb' (coordCircle_mem_closedBall w hρ.le ζ)) hcw
  have hdeg : Circle.degree ⟨_, hcc⟩ = 0 := by
    have hcoe : Continuous fun ζ : Circle => (ζ : ℂ) := continuous_subtype_val
    simpa using sum_winding_eq_zero (P := {w}) (h := fun p => (g p : ℂ)) (r := fun _ => ρ)
      (n := fun _ => Circle.degree ⟨_, hcc⟩) (hcoe.comp_continuousOn (by simpa using hg))
      (fun p _ => Circle.coe_ne_zero _) (by simp [hρ, hb']) (by simp)
      (by simpa using hasWinding_degree ⟨_, hcc⟩ fun ζ => rfl)
  obtain ⟨G, hG, hGg⟩ :=
    exists_extend_of_degree_eq_zero (P := ∅) (by simpa using hg) hρ hb' hcc hdeg
  refine ⟨⟨G, continuousOn_univ.1 (by simpa using hG)⟩, fun p hp => ?_⟩
  exact (hGg fun ⟨z, hz, e⟩ => (hb hz).2 (e ▸ hp)).trans ((hgF hp).trans (hFf hp))

end Topological

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

open Jordan (dir coe_dir continuousOn_dir)

/-- **A smooth map to the circle near a closed subset of a closed surface extends to the surface if
the complement of the subset is connected.** -/
theorem exists_extension_of_isPreconnected_compl (o : Manifold.Orientation (𝓡 2) S) {A U : Set S}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (hc : IsPreconnected Aᶜ) {f : S → ℂ}
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f U) (hf1 : ∀ x ∈ U, ‖f x‖ = 1) :
    ∃ F : S → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧ F =ᶠ[𝓝ˢ A] f := by
  have hf0 : ∀ x ∈ U, f x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [hf1 x hx])
  -- the continuous map
  obtain ⟨n, hS⟩ := exists_isOfType o
  obtain ⟨e₁⟩ := hS.nonempty_homeomorph_standard
  obtain ⟨e₂⟩ := Diag.Hyperelliptic.exists_homeomorph_standard n
  let e := e₁.trans e₂
  obtain ⟨Z, hZ⟩ := exists_eqOn_of_isPreconnected_compl (f := dir ∘ f ∘ e.symm)
    (hA.preimage e.symm.continuous) (hU.preimage e.symm.continuous) (preimage_mono hAU)
    (continuousOn_dir.comp (hf.continuousOn.comp e.symm.continuous.continuousOn fun _ h => h)
      fun y hy => hf0 _ hy) (e.symm.isPreconnected_preimage.2 hc)
  let F₀ : S → ℂ := fun x => Z (e x)
  have hF₀ : Continuous F₀ := by fun_prop
  have hF₀A : ∀ x ∈ A, F₀ x = f x := fun x hx => by
    have h := hZ (show e x ∈ e.symm ⁻¹' A by simpa)
    simp only [F₀, h, Function.comp_apply, e.symm_apply_apply]
    rw [coe_dir (hf0 x (hAU hx)), hf1 x (hAU hx)]
    simp
  -- a smooth one near it
  have hO : IsOpen (U ∩ {x | dist (f x) (F₀ x) < 1}) :=
    (continuous_dist.comp_continuousOn (hf.continuousOn.prodMk hF₀.continuousOn))
      |>.isOpen_inter_preimage hU isOpen_Iio
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hO
    fun x hx => ⟨hAU hx, by simp [hF₀A x hx]⟩
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 2) (n := ⊤)
    (t := fun x => {y | y ∈ ball (F₀ x) 1 ∧ (x ∈ closure V → y = f x)})
    (fun x => (convex_ball _ _).inter (convex_singleton _).setOfPred_const_imp) fun x => by
      by_cases hx : x ∈ closure V
      · exact ⟨_, hO.mem_nhds (hVU hx), f, hf.mono inter_subset_left,
          fun y hy => ⟨hy.2, fun _ => rfl⟩⟩
      · exact ⟨_, inter_mem (isClosed_closure.isOpen_compl.mem_nhds hx)
          (hF₀.continuousAt.preimage_mem_nhds (ball_mem_nhds _ one_pos)), fun _ => F₀ x,
          contMDiffOn_const, fun y hy => ⟨mem_ball_comm.1 hy.2, fun h => absurd h hy.1⟩⟩
  have hG0 : ∀ x, G x ≠ 0 := fun x h => by
    have := (hG x).1
    rw [h, mem_ball, dist_comm, dist_zero_right, Circle.norm_coe] at this
    exact lt_irrefl _ this
  refine ⟨fun x => dir (G x), fun x => ?_, fun x => Circle.norm_coe _, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z * ((‖z‖⁻¹ : ℝ) : ℂ)) (G x) :=
      contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_norm ℝ (hG0 x)).inv (norm_ne_zero_iff.2 (hG0 x))))
    refine (h1.contMDiffAt.comp x (G.contMDiff x)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [coe_dir (hG0 y), div_eq_mul_inv]
  · filter_upwards [hV.mem_nhdsSet.2 hAV] with x hx
    have h := (hG x).2 (subset_closure hx)
    rw [coe_dir (hG0 x), h, hf1 x (hVU (subset_closure hx)).1, Complex.ofReal_one, div_one]

end FurtherProofs.PropertyP
