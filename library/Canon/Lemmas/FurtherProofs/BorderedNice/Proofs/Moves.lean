/-
Fingers of the maps of polygonal based stages.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Moves
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Based

/-!
# The maps of based stages and their moves

The system of a based stage gives a map with fixed lines: all lower circles and those of the cap
are fixed, and a face is marked when its region has a base point.  A finger of this map off the
fixed lines is made in the working set, so it leads to a polygonal based stage with the changed map.

## Main definitions

* `FurtherProofs.BorderedNice.lineMap`: the map of a stage.
* `FurtherProofs.BorderedNice.IsModelled`: the maps of polygonal based stages.

## Main results

* `FurtherProofs.BorderedNice.IsModelled.poke`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.CurveSystem.CurveFrame (tendsto_sgn_mul eventually_sgn_mul_pos)
open Canon.Floer.Heegaard.Examples (E2)
open Sutured.Nice (LineMap)

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H}

/-- The map with fixed lines of a stage: the lower circles and those of the cap are fixed. -/
def lineMap {b : Fin H.genus → Circle → Capped C H} {m : ℕ} {w : Fin m → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) : LineMap :=
  ⟨G.toSquareMap, fun _ => True,
    fun d : (stageSystem γ b w).Dart => (d.1 : Capped C H) ∈ ⋃ l, range (γ l)⟩

/-- The maps of polygonal based stages, up to renaming. -/
def IsModelled (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ : Fin H.genus → Circle → Capped C H) (ρ : ℝ) (L : LineMap) : Prop :=
  ∃ b, IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ ∧
    ∃ G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation,
      Nonempty ((lineMap G).Iso L)

variable {b : Fin H.genus → Circle → Capped C H}

/-- A beta circle through a point off those of the cap is a free circle in the working set. -/
theorem IsBased.beta_subset_workSet (h : IsBased γ w b₀ b ρ) {i : Fin (curveCount C H)}
    {p : Capped C H}
    (hp : p ∈ (stageSystem γ b (stageBase C H ρ w)).beta i) (hc : p ∉ ⋃ l, range (γ l)) :
    (∃ j, upperIndex C H i = .inr j) ∧
      (stageSystem γ b (stageBase C H ρ w)).beta i ⊆ workSet C H ρ := by
  change p ∈ range (upperFamily γ b i) at hp
  show _ ∧ range (upperFamily γ b i) ⊆ workSet C H ρ
  rcases hx : upperIndex C H i with x | j
  · rw [upperFamily, hx] at hp
    exact absurd (mem_iUnion.2 ⟨x, hp⟩) hc
  · rw [upperFamily, hx]
    refine ⟨⟨j, rfl⟩, range_subset_iff.2 fun t => ⟨h.isFreeSystem.mem_outer j t, fun hs => ?_⟩⟩
    exact Set.disjoint_left.1 (h.disjoint_segment j) hs (mem_range_self t)

/-- The open set of the marking holds the working set. -/
theorem IsBased.workSet_subset (h : IsBased γ w b₀ b ρ) :
    workSet C H ρ ⊆ (range (stageBase C H ρ w))ᶜ := by
  rintro z hz ⟨l, rfl⟩
  cases l using Fin.cases with
  | zero => exact hz.2 ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩
  | succ l => exact (h.isCapBase.mem l).1 (.inl hz.1)

/-- An edge of a dart. -/
theorem exists_onEdge_dart {n : ℕ} {w : Fin n → Capped C H}
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) (a : Bool)
    (d : (stageSystem γ b w).Dart) : ∃ i u v, G.OnEdge a i u v d := by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt a d
  obtain ⟨x, hx, hpos⟩ :=
    (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and (eventually_sgn_mul_pos σ)).exists
  exact ⟨i, _, v, hx hpos⟩

/-- The regions whose closure misses the base points of a polygonal stage are discs. -/
theorem IsBased.nonempty_homeomorph_of_closure_subset (h : IsBased γ w b₀ b ρ)
    (hp : IsPolygonal γ w b ρ) (R : (stageSystem γ b (stageBase C H ρ w)).Region)
    (hR : closure ((stageSystem γ b (stageBase C H ρ w)).regionSet R) ⊆
      (range (stageBase C H ρ w))ᶜ) :
    Nonempty ((stageSystem γ b (stageBase C H ρ w)).regionSet R ≃ₜ Metric.ball (0 : E2) 1) :=
  hp R fun l hl => (exists_base_mem_iff h.stageBase_mem R).1 ⟨l, hl⟩ hR

/-- **A finger of a model** leads to a model. -/
theorem IsModelled.poke {L : LineMap} (hL : IsModelled γ w b₀ ρ L) {t₀ a₀ : L.toMap.Dart}
    (hcan₀ : L.toMap.CanPush t₀ fun _ : Fin 1 => a₀) (hsf₀ : L.toMap.SameFace t₀ a₀)
    (free₀ : ¬ L.fixedB t₀) : IsModelled γ w b₀ ρ (L.poke hcan₀) := by
  obtain ⟨b, h, hpoly, G, ⟨g⟩⟩ := hL
  set t := g.symm.toEquiv t₀
  set a := g.symm.toEquiv a₀
  have hcan := g.symm.canPush hcan₀
  have hsf : (lineMap G).toMap.SameFace t a := g.symm.sameFace hsf₀
  have free : ¬ (lineMap G).fixedB t := mt (g.symm.fixedB t₀).1 free₀
  obtain ⟨i, u, v, ht⟩ := exists_onEdge_dart G false t
  obtain ⟨j, u', v', ha⟩ := exists_onEdge_dart G true a
  have hw := h.stageBase_mem
  have hit : (t.1 : Capped C H) ∈ (stageSystem γ b (stageBase C H ρ w)).beta i := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    exact G.core_mem_circle false i x
  obtain ⟨j₀, hi⟩ := (h.beta_subset_workSet hit free).1
  have hbase : ∀ l, stageBase C H ρ w l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse t) :=
    fun l hl => hcan.not_marked ⟨l, hl⟩
  have hreg : dartRegion G.isTransverse a = dartRegion G.isTransverse t :=
    Sutured.Nice.dartRegion_eq_of_sameFace G hsf
  obtain ⟨b', c, u₁, u₂, hb', hf, hsrc, hstrip, hu₁, hu₂, hcurve, ⟨FF⟩⟩ :=
    h.isFreeSystem.exists_finger G hw (isOpen_workSet C H h.radius_mem.2) sdiff_subset
      (h.diff_subset_complement _) hi ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion)
      (h.regionSet_subset_workSet hbase)
  have hbase' : ∀ l, (stageSystem γ b (stageBase C H ρ w)).base l ∉
      (stageSystem γ b (stageBase C H ρ w)).regionSet c.stripRegion := hstrip.symm ▸ hbase
  have h' := h.of_fingered hb' hf hcurve
  have hclos : closure ((stageSystem γ b (stageBase C H ρ w)).regionSet c.stripRegion) ⊆
      (range (stageBase C H ρ w))ᶜ :=
    not_not.1 (mt (exists_base_mem_iff hw _).2 (not_exists.2 hbase'))
  refine ⟨b', h', fun R hR => ?_, FF.frame, ?_⟩
  · exact Sutured.Nice.nonempty_homeomorph_ball_of_fingered (hsrc.trans h.workSet_subset) hclos hf
      G FF.frame (h.nonempty_homeomorph_of_closure_subset hpoly)
      (not_not.1 (mt (exists_base_mem_iff h'.stageBase_mem R).2 (not_exists.2 hR)))
  · obtain ⟨P⟩ := Sutured.Nice.nonempty_pokeIso FF hcan hf hw hbase' (ht.congr hu₁) (ha.congr hu₂)
      (fun _ => True) (fun z : Capped C H => z ∈ ⋃ l, range (γ l)) (fun _ _ _ _ => Iff.rfl)
      fun z hz => by
        change z ∈ range (upperFamily γ b' i) at hz
        rw [upperFamily, hi] at hz
        obtain ⟨s, rfl⟩ := hz
        exact fun hx => Set.disjoint_left.1 hb'.isCapSystem.disjoint_outer hx (hb'.mem_outer j₀ s)
    exact ⟨P.symm.trans (g.symm.poke hcan₀).symm⟩

end FurtherProofs.BorderedNice
