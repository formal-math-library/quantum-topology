/-
Fingers to a corner of a full stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.CornerFinger
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsChain
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TrackedStage

/-!
# Fingers to a corner of a full stage

Let two free circles of a full stage be next to one component of the complement of the curves and a
closed set.  A finger of one circle leads through this component to the alpha edge at a corner of
the other one.  It makes an alpha edge between the two circles, off the closed set.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_cornerFinger`: the finger.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.CurveSystem.CurveFrame
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

section General

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H H' : CurveSystem S m k} {F : H.CurveFrame o} {K E : Set S} {d : H.Dart}

/-- A component next to an edge lies in its region. -/
theorem SideIn.mem_regionSet {Z : Set S} {z₀ : S} {a : Bool} {i : Fin m} {u : ℝ} {v : Bool}
    (h : SideIn F Z z₀ a i u v) (hd : F.OnEdge a i u v d) {y : S}
    (hy : y ∈ connectedComponentIn (H.complement \ Z) z₀) :
    y ∈ H.regionSet (dartRegion F.isTransverse d) := by
  obtain ⟨s, hs, hsR⟩ := (h.and hd.dartRegion).exists
  rw [connectedComponentIn_eq hs] at hy
  exact subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans sdiff_subset)
    (mem_connectedComponentIn (connectedComponentIn_subset _ _ hs)) hsR hy

/-- A corner of an edge off a closed set lies in the component next to the edge. -/
theorem SideIn.cornerIn {Z : Set S} (hZ : IsClosed Z) {z₀ : S} {a : Bool} {i : Fin m} {u : ℝ}
    {v : Bool} (h : SideIn F Z z₀ a i u v) (hd : F.OnEdge a i u v d) (hdZ : (d.1 : S) ∉ Z)
    (hfree : ∀ i u v, F.OnEdge a i u v d → F.core a i u ∉ Z) : CornerIn F Z z₀ d := by
  obtain ⟨hu, t, σ, hlt, hft, hdt⟩ := hd
  refine cornerIn_of_sideIn F hZ hdZ hdt (u := u - t) hlt (fun x h1 h2 => ?_) (by simpa)
  have hmem : ∀ y, 0 < sgn σ * (y - t) → sgn σ * (y - t) ≤ sgn σ * (u - t) → y ∉ F.times a i :=
    fun y h1 h2 => by
      rcases h2.lt_or_eq with h2 | h2
      · exact hft y h1 (by linarith)
      · rwa [show y = u from mul_left_cancel₀ (a := sgn σ) (by cases σ <;> simp) (by linarith)]
  have hx := hmem (t + x) (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
  exact ⟨hx, hfree i _ v ⟨hx, t, σ, by rwa [add_sub_cancel_left], fun y h1 h2 =>
    hmem y h1 (by linarith), hdt⟩⟩

end General

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {E K : Set (Capped C H)}

/-- **A finger to a corner of a full stage.** -/
theorem IsFull.exists_cornerFinger (h : IsFull γ w b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) (hE : IsClosed E)
    (hEo : (outer C H)ᶜ ⊆ E) {j : Fin H.genus} (hEb : Disjoint E (range (b j)))
    (hK : IsClosed K) (hfr : frontier K ⊆ (stageSystem γ b w).betaUnion ∪ E) {z₀ : Capped C H}
    (hz₀ : z₀ ∈ K)
    {j₁ : Fin (curveCount C H)} {u : ℝ} {v : Bool}
    (hj : upperIndex C H j₁ = .inr j) (hs : SideIn G E z₀ false j₁ u v)
    {t d : (stageSystem γ b w).Dart} (ht : G.OnEdge false j₁ u v t) (hdE : (d.1 : Capped C H) ∉ E)
    (hd : CornerIn G E z₀ d) :
    ∃ φ : Capped C H ≃ₜ Capped C H, Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
      (∀ z ∈ E, φ z = z) ∧ (∀ l ≠ j, φ ∘ b l = b l) ∧ IsFull γ w b₀ (fun l => φ ∘ b l) ∧
      ∃ (G' : (stageSystem γ (fun l => φ ∘ b l) w).CurveFrame (cappedFrame C H).orientation)
        (x : (stageSystem γ (fun l => φ ∘ b l) w).Dart), (x.1 : Capped C H) = d.1 ∧
        ((G'.edgeStep true x).1 : Capped C H) ∈ range (φ ∘ b j) ∧
        CrossedThrice G' (G'.sideOf true x).1 ∧ EdgeIn G' (φ '' K \ E) x := by
  have hb := h.isFreeSystem
  have hw := capBase_mem hb h.isCapBase
  have hbeta : (stageSystem γ b w).beta j₁ = range (b j) := by
    change range (upperFamily γ b j₁) = _
    rw [upperFamily, hj]
    rfl
  have hbase : ∀ l, w l ∈ E := fun l => hEo fun hl => (h.isCapBase.mem l).1 (.inl hl)
  obtain ⟨j₂, t₂, σ, v', hdt⟩ := G.exists_dartAt true d
  obtain ⟨c, u₁, u₂, hcE, hstrip, hfree, hu₂, hpiece, hc0, hc1, hv₁, hv₂⟩ :=
    exists_cornerChart G hE hbase ht.1 (disjoint_right.1 hEb
      (hbeta ▸ G.core_mem_circle false j₁ u)) hs hdE hd hdt
  have hco : c.chart.source ⊆ outer C H := fun q hq => by_contra fun hqo =>
    disjoint_left.1 hcE hq (hEo hqo)
  obtain ⟨hon, -, hs₂⟩ := hpiece u₂ hu₂ (by simp)
  -- the region
  have hy := hstrip !₂[0, 1 / 2] (by norm_num)
  have hyc := c.symm_mem_stripRegion (v := !₂[0, 1 / 2]) (by norm_num)
  have hst := eq_of_mem_regionSet (hs.mem_regionSet ht hy) hyc
  have hsd := eq_of_mem_regionSet (hs₂.mem_regionSet hon hy) hyc
  have hfar : ∀ l, w l ∉ (stageSystem γ b w).regionSet c.stripRegion := fun l hl =>
    (h.isCapBase.mem l).1 (.inl (regionSet_subset_outer hb.isCapSystem hyc
      (hco (c.symm_mem_source _)) hl))
  obtain ⟨a, ha, hsa, hpar⟩ : ∃ a, G.OnEdge true j₂ u₂ v' a ∧
      dartRegion G.isTransverse a = c.stripRegion ∧
        G.toSquareMap.parity a = !G.toSquareMap.parity t := by
    by_cases hp : G.toSquareMap.parity d = !G.toSquareMap.parity t
    · exact ⟨d, hon, hsd, hp⟩
    · refine ⟨G.edgeStep true d, onEdge_edgeStep hon, (G.dartRegion_edgeStep true d).trans hsd, ?_⟩
      refine (G.toSquareMap.parity_sA d).trans ?_
      revert hp
      cases G.toSquareMap.parity d <;> cases G.toSquareMap.parity t <;> decide
  have hcan : (lineMap G).toMap.CanPush t fun _ : Fin 1 => a :=
    ⟨fun _ => hpar, fun i j hij => absurd (Fin.ext (by omega)) hij,
      fun ⟨l, hl⟩ => hfar l (hst ▸ hl), fun _ ⟨l, hl⟩ => hfar l (hsa ▸ hl), fun i => i.elim0⟩
  have htj : (t.1 : Capped C H) ∈ range (b j) := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    exact hbeta ▸ hd.1 ▸ G.core_mem_circle false j₁ x
  have hfixed : ¬ (lineMap G).fixedB t := fun hx => disjoint_left.1 hb.isCapSystem.disjoint_outer hx
    (range_subset_iff.2 (hb.mem_outer j) htj)
  obtain ⟨φ, FF, -, hφ, hid, hfree', hf, -⟩ := exists_movedFinger_of_chart hb G hw hcan hfixed hco
    (ht.congr hfree) ha hst hsa hc0 hc1 hv₁ hv₂
  have hidE : ∀ z ∈ E, φ z = z := fun z hz => (hid z (disjoint_right.1 hcE hz)).self_of_nhds
  -- the moved set ends at the curves
  have hfr' : frontier (φ '' K) ⊆ (stageSystem γ (fun l => φ ∘ b l) w).betaUnion ∪ E := by
    rw [← φ.image_frontier, betaUnion_stageSystem]
    rintro _ ⟨z, hz, rfl⟩
    rcases betaUnion_stageSystem (γ := γ) (b := b) w ▸ hfr hz with (hz | hz) | hz
    · have hzE := hEo (disjoint_left.1 hb.isCapSystem.disjoint_outer hz)
      exact .inr ((hidE z hzE).symm ▸ hzE)
    · obtain ⟨l, x, rfl⟩ := mem_iUnion.1 hz
      exact .inl (.inr (mem_iUnion.2 ⟨l, x, rfl⟩))
    · exact .inr ((hidE z hz).symm ▸ hz)
  have hroom : connectedComponentIn ((stageSystem γ b w).complement \ E) z₀ ⊆ interior K :=
    subset_interior_of_disjoint_frontier isPreconnected_connectedComponentIn
      (disjoint_left.2 fun z hz hzf => by
        have := connectedComponentIn_subset _ _ hz
        exact (hfr hzf).elim (fun hb => this.1 (.inr hb)) this.2)
      ⟨z₀, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hy⟩), hz₀⟩
  refine ⟨φ, hφ, hidE, fun l hl => funext fun s => ?_, h.of_fingered G hfree' hf hco FF.frame,
    FF.frame, FF.old d, FF.coe_old d, ?_, (FF.insertion_alpha.dartAt hdt).sideOf_eq ▸
      crossedThrice_of_mem_times FF hdt.mem_times, EdgeIn.image (fun l s w' hs => ?_) ?_ hfr'⟩
  · refine (hid _ fun hz => hl ?_).self_of_nhds
    obtain ⟨i₁, hi₁, hβ₁⟩ := exists_beta_eq (γ := γ) (b := b) w l
    obtain rfl := eq_of_mem_source G c (hc0 ▸ G.core_mem_circle false j₁ u₁) hz
      (hβ₁ ▸ mem_range_self s)
    exact Sum.inr_injective (hi₁.symm.trans hj)
  · rw [FF.edgeStep_true_old (f := false) (by rwa [show (false == !v') = v' by cases v' <;> rfl]),
      (FF.dartAt_beta _ _ _).1]
    have := FF.frame.core_mem_circle false j₁ (FF.timeB (xor false (decide (d.2.val % 2 = 0))))
    change _ ∈ range (upperFamily γ (fun l => φ ∘ b l) j₁) at this
    rwa [upperFamily, hj] at this
  · obtain ⟨x, hx, hxu, hxs⟩ := exists_core_eq_of_crossed hf hc1 hv₂ hdt hu₂ hs
    obtain ⟨-, hxE, hxs'⟩ := hpiece x hx hxu.le
    rw [hxs]
    refine ⟨hK.mem_of_tendsto ?_ (hxs'.mono fun _ hs => interior_subset (hroom hs)), hxE⟩
    refine (((G.continuous_band true j₂).comp (continuous_const.prodMk (continuous_const.mul
      continuous_id))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp [CurveFrame.core]
  · rw [FF.coe_old]
    exact hid _ fun hs => by
      linarith [(c.alpha_iff _ hs).1 d.1.2.1, (c.beta_iff _ hs).1 d.1.2.2]

end FurtherProofs.BorderedSlides

end
