/-
The graphs of the side models as planes in the polyhedron.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.SideTransition

/-!
# Planes in side patches

Where the model is one graph, the graph gives a plane germ of the polyhedron.  At a point of a
triple line beside the sheet of a vertex there is no such germ.

## Main results

* `FurtherTheory.RegionGleam.exists_eventually_graph`: where the model is one graph.
* `FurtherTheory.RegionGleam.IsSidePatch.graph_mem_nhdsWithin`: the germ.
* `FurtherTheory.RegionGleam.IsSidePatch.false_of_planeGerm`: none at the triple lines.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- A point on a graph is the point of the graph over its plane point. -/
theorem eq_graphPoint_of_sideCoord {κ : Fin 3} {σ : ℝ} {q : Fin 4 → ℝ}
    (h : sideCoord κ σ q = 0) : q = graphPoint κ σ (planeCoord q) := by
  obtain ⟨h2, h3⟩ := sideCoord_eq_zero_iff.1 h
  ext i
  fin_cases i <;> simp [graphPoint, planeCoord, h2, h3]

/-- The points of a graph are on it. -/
theorem sideCoord_graphPoint (κ : Fin 3) (σ : ℝ) (u : ℂ) :
    sideCoord κ σ (graphPoint κ σ u) = 0 :=
  sideCoord_eq_zero_iff.2 ⟨rfl, rfl⟩

/-- The closed sheet lies on every graph. -/
theorem InSheet.sideCoord_eq_zero {κ : Fin 3} {q : Fin 4 → ℝ} (h : InSheet κ q) (σ : ℝ) :
    sideCoord κ σ q = 0 :=
  sideCoord_eq_zero_iff.2 ⟨by rw [h.1, h.2.2, mul_zero], h.2.1⟩

/-- The graphs of signs lie in the model. -/
theorem inModel_of_sideCoord {κ : Fin 3} {σ : ℝ} {q : Fin 4 → ℝ} (hσ : |σ| = 1)
    (h : sideCoord κ σ q = 0) : InModel κ q := by
  refine ⟨(sideCoord_eq_zero_iff.1 h).2, ?_⟩
  rw [eq_graphPoint_of_sideCoord h]
  exact spacePart_graphPoint_mem κ hσ _

/-- Off the sheet a point is on one graph only. -/
theorem eq_of_sideCoord {κ : Fin 3} {σ τ : ℝ} {q : Fin 4 → ℝ}
    (hφ : sideFun κ (planeCoord q) ≠ 0) (h : sideCoord κ σ q = 0) (h' : sideCoord κ τ q = 0) :
    σ = τ :=
  mul_right_cancel₀ hφ ((sideCoord_eq_zero_iff.1 h).1.symm.trans (sideCoord_eq_zero_iff.1 h').1)

/-- Off the sheet, where the model consists of two graphs it is locally one of them. -/
theorem exists_eventually_graph {κ : Fin 3} {q : Fin 4 → ℝ} (hq : InModel κ q)
    (hφ : sideFun κ (planeCoord q) < 0)
    (hgood : ∀ᶠ x in 𝓝 q, InModel κ x → |x 2| = -sideFun κ (planeCoord x)) :
    ∃ τ : ℝ, |τ| = 1 ∧ sideCoord κ τ q = 0 ∧
      ∀ᶠ x in 𝓝 q, InModel κ x → sideCoord κ τ x = 0 := by
  have habs := hgood.self_of_nhds hq
  have hne : q 2 ≠ 0 := fun h0 => by rw [h0, abs_zero] at habs; linarith
  rcases hne.lt_or_gt with hlt | hlt
  · refine ⟨1, abs_one, sideCoord_eq_zero_iff.2 ⟨?_, hq.1⟩, ?_⟩
    · rw [abs_of_neg hlt] at habs; linarith
    · filter_upwards [hgood, ((continuous_apply (2 : Fin 4)).tendsto q).eventually
        (Iio_mem_nhds hlt)] with x hx (hlt' : x 2 < 0) hm
      refine sideCoord_eq_zero_iff.2 ⟨?_, hm.1⟩
      have := hx hm
      rw [abs_of_neg hlt'] at this
      linarith
  · refine ⟨-1, by norm_num, sideCoord_eq_zero_iff.2 ⟨?_, hq.1⟩, ?_⟩
    · rw [abs_of_pos hlt] at habs; linarith
    · filter_upwards [hgood, ((continuous_apply (2 : Fin 4)).tendsto q).eventually
        (Ioi_mem_nhds hlt)] with x hx (hlt' : 0 < x 2) hm
      refine sideCoord_eq_zero_iff.2 ⟨?_, hm.1⟩
      have := hx hm
      rw [abs_of_pos hlt'] at this
      linarith

/-- Off the middle sheet of a vertex the model consists of two graphs. -/
theorem eventually_abs_eq_of_ne {κ : Fin 3} {q : Fin 4 → ℝ} (h : κ = 2 → q 0 ≠ q 1) :
    ∀ᶠ x in 𝓝 q, InModel κ x → |x 2| = -sideFun κ (planeCoord x) := by
  by_cases hκ : κ = 2
  · have hopen : IsOpen {y : Fin 4 → ℝ | y 0 ≠ y 1} :=
      isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)
    filter_upwards [hopen.mem_nhds (show q ∈ _ from h hκ)] with x hx hm
    rcases hm.2 with h' | ⟨-, h01, -⟩
    · exact h'
    · exact absurd h01 hx
  · refine Eventually.of_forall fun x hm => ?_
    rcases hm.2 with h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' hκ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {q : Fin 4 → ℝ}

namespace IsSidePatch

/-- Where the model is one graph, small pieces of the graph cover the polyhedron near the
point. -/
theorem graph_mem_nhdsWithin (h : IsSidePatch ω X g κ O) (hq : ‖q‖ < 1) (hO : g q ∈ O) {τ : ℝ}
    (hev : ∀ᶠ x in 𝓝 q, InModel κ x → sideCoord κ τ x = 0) {U : Set ℂ}
    (hU : U ∈ 𝓝 (planeCoord q)) : (g ∘ graphPoint κ τ) '' U ∈ 𝓝[X] g q := by
  have hqc : q ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    closedBall_zero_one_eq ▸ mem_closedBall_zero_iff.2 hq.le
  have hin : g '' Icc (-1) 1 ∈ 𝓝[X] g q :=
    mem_nhdsWithin.2 ⟨O, h.isOpen, hO, fun e he => h.inter_subset_image ⟨he.1, h.subset he.2⟩⟩
  have hcont := h.continuousOn_coord (g q) (mem_image_of_mem g hqc)
  rw [ContinuousWithinAt, h.coord_apply hqc] at hcont
  filter_upwards [nhdsWithin_le_of_mem hin (hcont.eventually (hev.and
    (continuous_planeCoord.continuousAt.preimage_mem_nhds hU))),
    mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hO), self_mem_nhdsWithin] with e ⟨he, hu⟩ heO heX
  obtain ⟨h1, -, h3⟩ := h.coord_spec ⟨heO, h.subset heX⟩
  refine ⟨_, hu, ?_⟩
  rw [Function.comp_apply, ← eq_graphPoint_of_sideCoord
    (he ((h.mem_iff _ h3).1 (h1.symm ▸ heX))), h1]

/-- A point of a triple line beside the sheet of a vertex has no plane germ. -/
theorem false_of_planeGerm (h : IsSidePatch ω X g κ O) (hq : ‖q‖ < 1) (hO : g q ∈ O)
    {τ : ℝ} (hτ : |τ| = 1) (hev : ∀ᶠ x in 𝓝 q, InModel κ x → sideCoord κ τ x = 0)
    (hqg : sideCoord κ τ q = 0) (h' : IsSidePatch ω X g' 2 O') {σ : ℝ} (hσ : |σ| = 1) {v : ℂ}
    (hv : v.re = v.im) (hv0 : v.re < 0) (hvn : ‖graphPoint 2 σ v‖ < 1)
    (he : g' (graphPoint 2 σ v) = g q) : False := by
  obtain ⟨ho, hc, hi, -⟩ := h.graph_spec hτ
  have hum : planeCoord q ∈ graphPoint κ τ ⁻¹' ball 0 1 := by
    rw [mem_preimage, ← eq_graphPoint_of_sideCoord hqg]
    exact mem_ball_zero_iff.2 hq
  obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hum)
  obtain ⟨ho', hc', hi', hm'⟩ := h'.graph_spec hσ
  have hgq : g (graphPoint κ τ (planeCoord q)) = g q := by rw [← eq_graphPoint_of_sideCoord hqg]
  have hcover := plane_image_mem_nhdsWithin (X := X) hρ (hc.mono hρsub) (hi.mono hρsub)
    (fun U hU => by rw [Function.comp_apply, hgq]; exact h.graph_mem_nhdsWithin hq hO hev hU)
    (Φ := g' ∘ graphPoint 2 σ) (u := v)
    (by rw [Function.comp_apply, Function.comp_apply, hgq, he]) ho' (mem_ball_zero_iff.2 hvn)
    hc' hi' hm'
  -- points of the middle sheet tending to the point
  let m : ℝ → Fin 4 → ℝ := fun s => ![v.re, v.im, s * (σ * (2 * v.re)), 0]
  have hφ : sideFun 2 v = 2 * v.re := by
    simp [sideFun, ← hv, min_eq_right hv0.le]
  have hm1 : m 1 = graphPoint 2 σ v := by simp [m, graphPoint, hφ]
  have hmc : Continuous m := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [m] <;> fun_prop
  have hlim : Tendsto m (𝓝[<] 1) (𝓝 (graphPoint 2 σ v)) :=
    (hm1 ▸ hmc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hball : ∀ᶠ s in 𝓝[<] (1 : ℝ), m s ∈ ball (0 : Fin 4 → ℝ) 1 :=
    hlim.eventually_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hvn))
  have hmX : ∀ᶠ s in 𝓝[<] (1 : ℝ), g' (m s) ∈ X := by
    filter_upwards [hball, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs hs01
    refine (h'.mem_iff _ (closedBall_zero_one_eq ▸ ball_subset_closedBall hs)).2
      ⟨rfl, Or.inr ⟨rfl, hv, ?_⟩⟩
    show |s * (σ * (2 * v.re))| ≤ -2 * v.re
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hs01.1, abs_of_neg (by linarith)]
    nlinarith [hs01.2]
  have hlim' : Tendsto (g' ∘ m) (𝓝[<] 1) (𝓝[X] g' (graphPoint 2 σ v)) :=
    tendsto_nhdsWithin_iff.2 ⟨((h'.isPositive.1.continuousOn.continuousAt
      (closedBall_zero_one_eq ▸ closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hvn))).tendsto.comp
        hlim), hmX⟩
  obtain ⟨s, ⟨w, hw, hws⟩, hs, hs1⟩ :=
    ((hlim'.eventually_mem hcover).and (hball.and self_mem_nhdsWithin)).exists
  have e := h'.isPositive.1.1 (closedBall_zero_one_eq ▸ ball_subset_closedBall hw)
    (closedBall_zero_one_eq ▸ ball_subset_closedBall hs) hws
  have hwv : w = v := by
    rw [← planeCoord_graphPoint 2 σ w, e]
    apply Complex.ext <;> simp [m, planeCoord]
  have e2 := congrFun e 2
  simp [graphPoint, m, hwv, hφ] at e2
  have hne : σ * (2 * v.re) ≠ 0 :=
    mul_ne_zero (fun h0 => by simp [h0] at hσ) (by linarith)
  exact absurd (mul_right_cancel₀ hne (e2.symm.trans (one_mul _).symm)) (ne_of_lt hs1)

end IsSidePatch

end FurtherTheory.RegionGleam

end
