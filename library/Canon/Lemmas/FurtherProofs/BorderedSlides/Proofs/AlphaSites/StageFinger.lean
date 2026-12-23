/-
Fingers of based stages with their charts.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Moves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.PokeIso

/-!
# Fingers of based stages with their charts

A finger of the map of a polygonal based stage is made in a chart.  Here the chart and the places of
the darts are kept, so that regions can be followed.

## Main results

* `FurtherProofs.BorderedSlides.exists_stageFinger`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Nice (exists_base_mem_iff)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ b : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H}

/-- **A finger of the map of a polygonal based stage**, with its chart and the places of the
darts. -/
theorem exists_stageFinger (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {L : LineMap} (g : (lineMap G).Iso L) {s a : L.toMap.Dart}
    (hcan₀ : L.toMap.CanPush s fun _ : Fin 1 => a) (hsf₀ : L.toMap.SameFace s a)
    (free₀ : ¬ L.fixedB s) :
    ∃ b', IsBased γ w b₀ b' ρ ∧ IsPolygonal γ w b' ρ ∧
      ∃ (c : (stageSystem γ b (stageBase C H ρ w)).FingerChart (cappedFrame C H).orientation)
        (i j : Fin (curveCount C H)) (u₁ u₂ : ℝ) (v v' : Bool)
        (FF : c.FingerFrame G (stageSystem γ b' (stageBase C H ρ w)) i j u₁ u₂ v v')
        (g' : (lineMap FF.frame).Iso (L.poke hcan₀)),
        c.IsFingered (stageSystem γ b' (stageBase C H ρ w)) ∧
        dartRegion G.isTransverse (g.symm.toEquiv s) = c.stripRegion ∧
        dartRegion G.isTransverse (g.symm.toEquiv a) = c.stripRegion ∧
        G.OnEdge false i u₁ v (g.symm.toEquiv s) ∧ G.OnEdge true j u₂ v' (g.symm.toEquiv a) ∧
        c.chart.symm !₂[0, 0] = G.core false i u₁ ∧ c.chart.symm !₂[0, 1] = G.core true j u₂ ∧
        (∀ d, g'.toEquiv (FF.old d) = .inl (g.toEquiv d)) ∧
        ∀ e f l, g'.toEquiv (FF.new (L.toMap.parity s == !e, f, l)) = .inr (0, e, f, l) := by
  have hcan := g.symm.canPush hcan₀
  have hsf : (lineMap G).toMap.SameFace (g.symm.toEquiv s) (g.symm.toEquiv a) :=
    g.symm.sameFace hsf₀
  have free : ¬ (lineMap G).fixedB (g.symm.toEquiv s) := mt (g.symm.fixedB s).1 free₀
  have hε : (lineMap G).toMap.parity (g.symm.toEquiv s) = L.toMap.parity s := g.symm.parity s
  set t := g.symm.toEquiv s
  obtain ⟨i, u, v, ht⟩ := exists_onEdge_dart G false t
  obtain ⟨j, u', v', ha⟩ := exists_onEdge_dart G true (g.symm.toEquiv a)
  have hw := h.stageBase_mem
  have hit : (t.1 : Capped C H) ∈ (stageSystem γ b (stageBase C H ρ w)).beta i := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    exact G.core_mem_circle false i x
  obtain ⟨j₀, hi⟩ := (h.beta_subset_workSet hit free).1
  have hbase : ∀ l, stageBase C H ρ w l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse t) :=
    fun l hl => hcan.not_marked ⟨l, hl⟩
  have hreg : dartRegion G.isTransverse (g.symm.toEquiv a) = dartRegion G.isTransverse t :=
    Sutured.Nice.dartRegion_eq_of_sameFace G hsf
  obtain ⟨c, u₁, u₂, hsrc, hstrip, hu₁, hu₂, h0, h1, hv, hv'⟩ :=
    h.isFreeSystem.exists_fingerChart G hw (isOpen_workSet C H h.radius_mem.2) sdiff_subset
      (h.diff_subset_complement _) hi ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion)
      (h.regionSet_subset_workSet hbase)
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, himg⟩ := c.exists_push
  obtain ⟨hb', hf⟩ := h.isFreeSystem.of_push Φ G (hsrc.trans sdiff_subset) hK hKc hΦ hΦ0 hout himg
  obtain ⟨F₀⟩ := hb'.exists_frame (stageBase C H ρ w)
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame G F₀ h0 h1 hv hv'
  have h' := h.of_fingered hb' hf fun z hz =>
    (hf.mem_complement_iff_of_notMem fun h => hz.2 (hsrc h)).2 (h.diff_subset_complement _ hz)
  have hbase' : ∀ l, (stageSystem γ b (stageBase C H ρ w)).base l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet c.stripRegion := hstrip.symm ▸ hbase
  have hclos : closure ((stageSystem γ b (stageBase C H ρ w)).regionSet c.stripRegion) ⊆
      (range (stageBase C H ρ w))ᶜ :=
    not_not.1 (mt (exists_base_mem_iff hw _).2 (not_exists.2 hbase'))
  obtain ⟨P, hP⟩ := exists_pokeIso FF hcan hf hw hbase' (ht.congr hu₁) (ha.congr hu₂)
    (fun _ => True) (fun z : Capped C H => z ∈ ⋃ l, range (γ l)) (fun _ _ _ _ => Iff.rfl)
    fun z hz => by
      change z ∈ range (upperFamily γ _ i) at hz
      rw [upperFamily, hi] at hz
      obtain ⟨s, rfl⟩ := hz
      exact fun hx => Set.disjoint_left.1 hb'.isCapSystem.disjoint_outer hx (hb'.mem_outer j₀ s)
  have hg' : ∀ x, (g.symm.poke hcan₀).symm.toEquiv
      (P.symm.toEquiv (FF.dartMap (G.toSquareMap.parity t) x)) =
        (g.symm.poke hcan₀).symm.toEquiv x := fun x =>
    congrArg _ (P.toEquiv.symm_apply_eq.2 (hP x).symm)
  refine ⟨_, h', fun R hR => ?_, c, i, j, u₁, u₂, v, v', FF,
    P.symm.trans (g.symm.poke hcan₀).symm, hf, hstrip.symm, hreg.trans hstrip.symm, ht.congr hu₁,
    ha.congr hu₂, h0, h1, fun d => hg' (.inl d), fun e f l => ?_⟩
  · exact Sutured.Nice.nonempty_homeomorph_ball_of_fingered (hsrc.trans h.workSet_subset) hclos hf
      G FF.frame (h.nonempty_homeomorph_of_closure_subset hp)
      (not_not.1 (mt (exists_base_mem_iff h'.stageBase_mem R).2 (not_exists.2 hR)))
  · rw [← hε]
    exact hg' (.inr (0, e, f, l))

end FurtherProofs.BorderedSlides
