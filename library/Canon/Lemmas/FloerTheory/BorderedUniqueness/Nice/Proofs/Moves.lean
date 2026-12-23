/-
Fingers and slides of the maps of polygonal based stages.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Slide
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.Slide.MapIso

/-!
# The maps of based stages and their moves

The system of a based stage gives a map with fixed lines: all lower circles and the collar are
fixed, and a face is marked when its region has a base point.  A finger or a slide of this map
off the fixed lines is made in the working set, so it leads to a polygonal based stage with the
changed map.

## Main definitions

* `FloerTheory.BorderedUniqueness.Nice.lineMap`: the map of a stage.
* `FloerTheory.BorderedUniqueness.Nice.IsModelled`: the maps of polygonal based stages.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsModelled.finger`,
  `FloerTheory.BorderedUniqueness.Nice.IsModelled.slide`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.CurveSystem.CurveFrame (tendsto_sgn_mul eventually_sgn_mul_pos)
open Canon.Floer.Heegaard.Examples (E2)
open Sutured.Nice (LineMap BetaFinger BetaSlide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

attribute [local implicit_reducible] CurveFrame.toSquareMap SquareMap.slide LineMap.slideOver

/-- The regions without base points are those whose closure misses the base points. -/
theorem exists_base_mem_iff {S : Type*} [TopologicalSpace S] {m k : ℕ} {C : CurveSystem S m k}
    (hw : ∀ l, C.base l ∈ C.complement) (R : C.Region) :
    (∃ l, C.base l ∈ C.regionSet R) ↔ ¬ closure (C.regionSet R) ⊆ (range C.base)ᶜ := by
  refine ⟨fun ⟨l, hl⟩ h => h (subset_closure hl) (mem_range_self l), fun h => ?_⟩
  obtain ⟨_, hz, hzc⟩ := not_subset.1 h
  obtain ⟨l, rfl⟩ := not_not.1 hzc
  refine ⟨l, ?_⟩
  obtain ⟨⟨z, hzm⟩, hzR⟩ := ConnectedComponents.surjective_coe R
  have he := regionSet_eq_connectedComponentIn (mem_regionSet.2 ⟨hzm, hzR⟩)
  rw [he] at hz ⊢
  exact Sutured.Nice.closure_connectedComponentIn_inter_subset ⟨hz, hw l⟩

variable {H : AnalyticBorderedDiagram torusCircle} {T : Type*} [TopologicalSpace T]
  {Θ : C(outer H, T)} {ρ : ℝ}

/-- The map with fixed lines of a stage: the lower circles and the collar are fixed. -/
def lineMap {b : Fin H.genus → Circle → Capped H} {k : ℕ} {w : Fin k → Capped H}
    (G : (stageSystem b w).CurveFrame (cappedFrame H).orientation) : LineMap :=
  ⟨G.toSquareMap, fun _ => True,
    fun d : (stageSystem b w).Dart => (d.1 : Capped H) ∈ range (collar H)⟩

/-- The maps of polygonal based stages, up to renaming. -/
def IsModelled (Θ : C(outer H, T)) (ρ : ℝ) (L : LineMap) : Prop :=
  ∃ b, IsBased b Θ ρ ∧ IsPolygonal b ρ ∧
    ∃ G : (stageSystem b (stageBase H ρ)).CurveFrame (cappedFrame H).orientation,
      Nonempty ((lineMap G).Iso L)

variable {b : Fin H.genus → Circle → Capped H}

/-- A beta circle through a point off the collar is a free circle in the working set. -/
theorem IsBased.beta_subset_workSet (h : IsBased b Θ ρ) {i : Fin (curveCount H)} {p : Capped H}
    (hp : p ∈ (stageSystem b (stageBase H ρ)).beta i) (hc : p ∉ range (collar H)) :
    (∃ j, upperIndex cap H i = .inr j) ∧
      (stageSystem b (stageBase H ρ)).beta i ⊆ workSet H ρ := by
  change p ∈ range (upperFamily b i) at hp
  show _ ∧ range (upperFamily b i) ⊆ workSet H ρ
  rcases hx : upperIndex cap H i with x | j
  · rw [upperFamily, hx] at hp
    exact absurd hp hc
  · rw [upperFamily, hx]
    refine ⟨⟨j, rfl⟩, range_subset_iff.2 fun t => ⟨h.isFreeSystem.mem_outer j t, fun hs => ?_⟩⟩
    exact Set.disjoint_left.1 (h.disjoint_segment j) hs (mem_range_self t)

/-- The open set of the marking holds the working set. -/
theorem IsBased.workSet_subset (h : IsBased b Θ ρ) :
    workSet H ρ ⊆ (range (stageBase H ρ))ᶜ := by
  rintro z hz ⟨l, rfl⟩
  fin_cases l
  · exact hz.2 ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩
  · exact (gluedBasepoint_mem H).1 (.inl hz.1)

/-- An edge of a dart. -/
theorem exists_onEdge_dart {k : ℕ} {w : Fin k → Capped H}
    (G : (stageSystem b w).CurveFrame (cappedFrame H).orientation) (a : Bool)
    (d : (stageSystem b w).Dart) : ∃ i u v, G.OnEdge a i u v d := by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt a d
  obtain ⟨x, hx, hpos⟩ :=
    (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and (eventually_sgn_mul_pos σ)).exists
  exact ⟨i, _, v, hx hpos⟩

/-- The regions whose closure misses the base points of a polygonal stage are discs. -/
theorem IsBased.nonempty_homeomorph_of_closure_subset (h : IsBased b Θ ρ) (hp : IsPolygonal b ρ)
    (R : (stageSystem b (stageBase H ρ)).Region)
    (hR : closure ((stageSystem b (stageBase H ρ)).regionSet R) ⊆ (range (stageBase H ρ))ᶜ) :
    Nonempty ((stageSystem b (stageBase H ρ)).regionSet R ≃ₜ Metric.ball (0 : E2) 1) :=
  hp R fun l hl => (exists_base_mem_iff h.stageBase_mem R).1 ⟨l, hl⟩ hR

/-- **A finger of a model** leads to a model. -/
theorem IsModelled.finger {L L' : LineMap} (hL : IsModelled Θ ρ L) (hb : BetaFinger L L') :
    IsModelled Θ ρ L' := by
  obtain ⟨b, h, hpoly, G, ⟨g⟩⟩ := hL
  obtain ⟨L₁, hb₁, ⟨g₁⟩⟩ := g.exists_betaFinger hb
  rcases hb₁ with ⟨hcan, hsf, free, -⟩
  rename_i t a
  obtain ⟨i, u, v, ht⟩ := exists_onEdge_dart G false t
  obtain ⟨j, u', v', ha⟩ := exists_onEdge_dart G true a
  have hw := h.stageBase_mem
  have hit : (t.1 : Capped H) ∈ (stageSystem b (stageBase H ρ)).beta i := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    exact G.core_mem_circle false i x
  obtain ⟨j₀, hi⟩ := (h.beta_subset_workSet hit free).1
  have hbase : ∀ l, stageBase H ρ l ∉
      (stageSystem b (stageBase H ρ)).regionSet (dartRegion G.isTransverse t) :=
    fun l hl => hcan.not_marked ⟨l, hl⟩
  have hreg : dartRegion G.isTransverse a = dartRegion G.isTransverse t :=
    Sutured.Nice.dartRegion_eq_of_sameFace G hsf
  obtain ⟨b', c, u₁, u₂, hb', hf, hsrc, hstrip, hu₁, hu₂, hcurve, ⟨FF⟩⟩ :=
    h.isFreeSystem.exists_finger G hw (isOpen_workSet H h.radius_mem.2) sdiff_subset
      (h.diff_subset_complement _) hi ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion)
      (h.regionSet_subset_workSet hbase)
  have hbase' : ∀ l, (stageSystem b (stageBase H ρ)).base l ∉
      (stageSystem b (stageBase H ρ)).regionSet c.stripRegion := hstrip.symm ▸ hbase
  have h' := h.of_fingered hb' hf hcurve
  have hclos : closure ((stageSystem b (stageBase H ρ)).regionSet c.stripRegion) ⊆
      (range (stageBase H ρ))ᶜ :=
    not_not.1 (mt (exists_base_mem_iff hw _).2 (not_exists.2 hbase'))
  refine ⟨b', h', fun R hR => ?_, FF.frame, ?_⟩
  · exact Sutured.Nice.nonempty_homeomorph_ball_of_fingered (hsrc.trans h.workSet_subset) hclos hf
      G FF.frame (h.nonempty_homeomorph_of_closure_subset hpoly)
      (not_not.1 (mt (exists_base_mem_iff h'.stageBase_mem R).2 (not_exists.2 hR)))
  · obtain ⟨P⟩ := Sutured.Nice.nonempty_pokeIso FF hcan hf hw hbase' (ht.congr hu₁) (ha.congr hu₂)
      (fun _ => True) (fun z : Capped H => z ∈ range (collar H)) (fun _ _ _ _ => Iff.rfl)
      fun z hz => by
        change z ∈ range (upperFamily b' i) at hz
        rw [upperFamily, hi] at hz
        obtain ⟨s, rfl⟩ := hz
        rintro ⟨x, hx⟩
        exact collar_notMem_outer H x (hx ▸ hb'.mem_outer j₀ s)
    exact ⟨P.symm.trans g₁⟩

/-- **A slide of a model** leads to a model. -/
theorem IsModelled.slide {L L' : LineMap} (hL : IsModelled Θ ρ L) (hb : BetaSlide L L') :
    IsModelled Θ ρ L' := by
  obtain ⟨b, h, hpoly, G, ⟨g⟩⟩ := hL
  obtain ⟨L₁, hb₁, ⟨g₁⟩⟩ := FarFloer.Sutured.exists_betaSlide_of_iso g hb
  rcases hb₁ with ⟨hcan, free, free_side⟩
  rename_i t e
  have hw := h.stageBase_mem
  have hfree : ∀ d : (stageSystem b (stageBase H ρ)).Dart, (d.1 : Capped H) ∉ range (collar H) →
      (stageSystem b (stageBase H ρ)).beta (G.sideOf false d).1 ⊆ workSet H ρ := by
    intro d hd
    obtain ⟨i, u, σ, v, hdat⟩ := G.exists_dartAt false d
    rw [hdat.sideOf_eq]
    refine (h.beta_subset_workSet ?_ hd).2
    rw [hdat.1]
    exact G.core_mem_circle false i u
  have hside : ∀ x ∈ G.toSquareMap.side e,
      (stageSystem b (stageBase H ρ)).regionSet (dartRegion G.isTransverse x) ⊆ workSet H ρ :=
    fun x hx => h.regionSet_subset_workSet fun l hl => hcan.not_marked_side x hx ⟨l, hl⟩
  obtain ⟨site, G₁, t', e', hte, -, -, hends, hsub⟩ :=
    Sutured.Nice.exists_site_in hw hcan (isOpen_workSet H h.radius_mem.2) (hfree t free)
      (hfree e (free_side e (SquareMap.self_mem_side e))) hside
  let A : (stageSystem b (stageBase H ρ)).Dart → Prop := fun _ => True
  let B : (stageSystem b (stageBase H ρ)).Dart → Prop :=
    fun d => (d.1 : Capped H) ∈ range (collar H)
  -- the slide named by the ends of the site
  obtain ⟨hcan', ⟨g₂⟩⟩ : ∃ h' : G₁.toSquareMap.CanSlide t' e', Nonempty (LineMap.Iso
      ((⟨G₁.toSquareMap, A, B⟩ : LineMap).slideOver h')
      ((⟨G.toSquareMap, A, B⟩ : LineMap).slideOver hcan)) := by
    let I := Sutured.Nice.frameIso G G₁ (A := A) (B := B) (A' := A) (B' := B)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
    rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(FarFloer.Sutured.squareIso I).canSlide hcan,
        ⟨(FarFloer.Sutured.slideOverIso I hcan).symm⟩⟩
    · exact ⟨(FarFloer.Sutured.squareIso I).canSlide hcan.sB,
        ⟨((FarFloer.Sutured.slideOverSwapIso hcan).trans
          (FarFloer.Sutured.slideOverIso I hcan.sB)).symm⟩⟩
  obtain ⟨eb⟩ := Sutured.Nice.nonempty_ball_homeomorph_ball
  have hdisc : ∀ z ∈ (stageSystem b (stageBase H ρ)).complement,
      closure (connectedComponentIn (stageSystem b (stageBase H ρ)).complement z) ⊆
        (range (stageBase H ρ))ᶜ →
      Nonempty (connectedComponentIn (stageSystem b (stageBase H ρ)).complement z ≃ₜ
        Metric.ball (0 : ℂ) 1) := by
    intro z hz hcl
    obtain ⟨R, -, hR⟩ := Sutured.Nice.exists_regionSet_eq hz
    obtain ⟨φ⟩ := h.nonempty_homeomorph_of_closure_subset hpoly R (hR.symm ▸ hcl)
    exact ⟨(Homeomorph.setCongr hR.symm).trans (φ.trans eb.symm)⟩
  have hin : Sutured.Nice.IsSlideIn site G₁ t' e' (range (stageBase H ρ))ᶜ :=
    ⟨hends, hcan', fun d => exists_base_mem_iff hw _, hdisc, hsub.trans h.workSet_subset⟩
  obtain ⟨b', h', hcirc⟩ := h.exists_slid G site hsub
  obtain ⟨G₂⟩ := h'.isFreeSystem.exists_frame (stageBase H ρ)
  obtain ⟨g₃⟩ := FarFloer.Sutured.nonempty_slideIso hin G₂ (fun _ => Equiv.refl _) hcirc
    (fun d => exists_base_mem_iff h'.stageBase_mem _) (A := fun _ => True)
    (B := fun z : Capped H => z ∈ range (collar H))
    (fun _ _ _ _ _ => Iff.rfl) fun p hp hc => by
      obtain ⟨x, rfl⟩ := hc
      exact collar_notMem_outer H x (hsub hp).1
  refine ⟨b', h', fun R hR => ?_, G₂, ⟨(g₃.symm.trans g₂).trans g₁⟩⟩
  obtain ⟨⟨z, hz⟩, hzR⟩ := ConnectedComponents.surjective_coe R
  have hset := regionSet_eq_connectedComponentIn (mem_regionSet.2 ⟨hz, hzR⟩)
  have hcompl : site.slidSystem.complement = (stageSystem b' (stageBase H ρ)).complement := by
    show (site.slidSystem.circleUnion true ∪ site.slidSystem.circleUnion false)ᶜ =
      ((stageSystem b' (stageBase H ρ)).circleUnion true ∪
        (stageSystem b' (stageBase H ρ)).circleUnion false)ᶜ
    rw [Sutured.Nice.circleUnion_renumber (fun _ => Equiv.refl _) hcirc,
      Sutured.Nice.circleUnion_renumber (fun _ => Equiv.refl _) hcirc]
  rw [hset, ← hcompl]
  obtain ⟨φ⟩ := hin.disc_slid (hcompl.symm ▸ hz) (by
    rw [hcompl, ← hset]
    exact not_not.1 (mt (exists_base_mem_iff h'.stageBase_mem R).2 (not_exists.2 hR)))
  exact ⟨φ.trans eb⟩

end FloerTheory.BorderedUniqueness.Nice
