/-
The bordered diagram of a stage of bigons and squares is admissible.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Bordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.CornerCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.UnmarkedFaces

/-!
# Admissibility of the diagram of a stage

A periodic domain of the bordered diagram gives the faces of the stage a weight, zero on the side
of the cap and balanced at the crossings off the collar.  When the unmarked faces are bigons and
squares, a drop of a non-negative weight across a lower circle would spread without crossing the
collar to a marked face, so there is none, and then every part off the upper circles makes the
weight vanish.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsBased.isAdmissible_bordered`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open FloerTheory.BorderedUniqueness.Stabilised (exists_crossingChart_pullback)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {H : AnalyticBorderedDiagram torusCircle} {T : Type*} [TopologicalSpace T]
  {Θ : C(outer H, T)} {ρ : ℝ} {b : Fin H.genus → Circle → Capped H}

/-- A weight balanced off fixed darts drops nowhere across alpha edges, if the unmarked faces
have two pairs at most and every set closed along edges and across free beta edges has a marked
dart. -/
theorem weight_le_fA (M : SquareMap) (φ : M.Dart → ℤ) (fixed : M.Dart → Prop)
    (hfixed : ∀ x, fixed (M.sB x) ↔ fixed x)
    (hφA : ∀ x, φ (M.sA x) = φ x) (hφB : ∀ x, φ (M.sB x) = φ x)
    (hvertex : ∀ x, ¬fixed x → φ x - φ (M.fA x) = φ (M.fB x) - φ (M.fA (M.fB x)))
    (hpos : ∀ x, 0 ≤ φ x) (hzero : ∀ x, M.marked x → φ x = 0)
    (hcomm : ∀ x, ¬M.marked x → M.sA (M.sB x) = M.sB (M.sA x))
    (hreach : ∀ X : Set M.Dart, X.Nonempty → (∀ x ∈ X, M.sA x ∈ X ∧ M.sB x ∈ X) →
      (∀ x ∈ X, ¬fixed x → M.fB x ∈ X) → ∃ x ∈ X, M.marked x)
    (x : M.Dart) : φ x ≤ φ (M.fA x) := by
  by_contra hx
  set high : M.Dart → Prop := fun x => φ (M.fA x) < φ x with hhigh
  have highA : ∀ x, high x → high (M.sA x) := fun x h => by
    simpa only [hhigh, hφA, ← M.sA_fA] using h
  have highB : ∀ x, ¬fixed x → high x → high (M.fB x) := fun x hf h => by
    simp only [hhigh] at h ⊢
    have := hvertex x hf
    omega
  have hnm : ∀ x, high x ∨ high (M.sB x) → ¬M.marked x := fun x h hm => by
    have h0 := hzero x hm
    have h1 := hpos (M.fA x)
    have h2 := hpos (M.fA (M.sB x))
    rcases h with h | h <;> simp only [hhigh, hφB] at h <;> omega
  obtain ⟨y, hy, hm⟩ := hreach {x | high x ∨ high (M.sB x)} ⟨x, .inl (not_le.1 hx)⟩
    (fun y hy => by
      refine ⟨?_, ?_⟩
      · rcases hy with h | h
        · exact .inl (highA y h)
        · exact .inr (hcomm y (hnm y (.inr h)) ▸ highA _ h)
      · rcases hy with h | h
        · exact .inr ((M.sB_sB y).symm ▸ h)
        · exact .inl h)
    fun y hy hf => by
      rcases hy with h | h
      · exact .inl (highB y hf h)
      · exact .inr ((M.sB_fB y).symm ▸ highB _ (mt (hfixed y).1 hf) h)
  exact hnm y hy hm

namespace IsBased

variable (h : IsBased b Θ ρ)
  (G : (stageSystem b (stageBase H ρ)).CurveFrame (cappedFrame H).orientation)
include h

/-- **The diagram of a polygonal based stage of bigons and squares is admissible.** -/
theorem isAdmissible_bordered (hp : IsPolygonal b ρ)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2) :
    h.isFreeSystem.bordered.IsAdmissible := by
  classical
  have hb := h.isFreeSystem
  set D := hb.bordered
  intro nd hnd hnd0
  set B : Set H.Surface := ⋃ j, range (pulled b j)
  obtain ⟨r₀, hr₀, hout₀⟩ := hb.exists_sideRadius
  set r := min r₀ ρ
  have hr : r ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_min hr₀.1 h.radius_mem.1, (min_le_left _ _).trans_lt hr₀.2⟩
  have hout : ∀ j t, pulled b j t ∉ H.endChart.symm '' closedBall 0 r := fun j t h' =>
    hout₀ j t (image_mono (closedBall_subset_closedBall (min_le_left _ _)) h')
  set f := sideMap H hr
  have hA : ∀ y ∈ f.source,
      f y ∈ (stageSystem b (stageBase H ρ)).alphaUnion ↔ y ∈ H.alphaSet := fun y hy => by
    rw [alphaUnion_stageSystem]
    exact sideMap_mem_lower_iff H hr hy
  have hB : ∀ y ∈ f.source,
      f y ∈ (stageSystem b (stageBase H ρ)).betaUnion ↔ y ∈ B := fun y hy =>
    hb.sideMap_mem_upper_iff hr hout _ hy
  have hcompl : ∀ y ∈ f.source, f y ∈ (stageSystem b (stageBase H ρ)).complement ↔
      y ∈ (H.alphaSet ∪ B)ᶜ := fun y hy => not_congr (or_congr (hA y hy) (hB y hy))
  have hnd1 : ∀ y ∉ H.alphaSet ∪ B, ∀ z ∈ connectedComponentIn (H.alphaSet ∪ B)ᶜ y,
      nd z = nd y := fun y hy z hz => hnd.1 y ⟨mem_univ _, hy⟩ z
    ((compl_eq_univ_sdiff (H.alphaSet ∪ B)) ▸ hz)
  -- the weight, zero on the side of the cap
  let N : Capped H → ℤ := fun z => if z ∈ outer H then nd (f.symm z) else 0
  have hN : ∀ {R : (stageSystem b (stageBase H ρ)).Region} {z z' : Capped H},
      z ∈ (stageSystem b (stageBase H ρ)).regionSet R →
      z' ∈ (stageSystem b (stageBase H ρ)).regionSet R → N z = N z' := by
    intro R z z' hz hz'
    by_cases ho : z ∈ outer H
    · have hsub : (stageSystem b (stageBase H ρ)).regionSet R ⊆ f.target :=
        regionSet_subset_outer hz ho
      have ho' : z' ∈ outer H := hsub hz'
      simp only [N, ho, ho', if_true]
      have hcoff : ∀ y ∈ (stageSystem b (stageBase H ρ)).regionSet R,
          f.symm y ∈ (H.alphaSet ∪ B)ᶜ := fun y hy => (hcompl _ (f.map_target (hsub hy))).1
        (by rw [f.right_inv (hsub hy)]; exact regionSet_subset_complement R hy)
      have hpre : IsPreconnected ((stageSystem b (stageBase H ρ)).regionSet R) := by
        rw [regionSet_eq_connectedComponentIn hz]
        exact isPreconnected_connectedComponentIn
      exact (hnd1 _ (hcoff z hz) _ ((hpre.image _ (f.continuousOn_symm.mono hsub))
        |>.subset_connectedComponentIn (mem_image_of_mem _ hz)
          (by rintro _ ⟨y, hy, rfl⟩; exact hcoff y hy) (mem_image_of_mem _ hz'))).symm
    · have ho' : z' ∉ outer H := fun hc => ho (regionSet_subset_outer hz' hc hz)
      simp only [N, ho, ho', if_false]
  let φ : (stageSystem b (stageBase H ρ)).Dart → ℤ := fun d =>
    N ((dartChart G.isTransverse d.1).chart.symm (quadrant d.2))
  have hφ : ∀ {d z}, z ∈ (stageSystem b (stageBase H ρ)).regionSet (dartRegion G.isTransverse d) →
      φ d = N z := fun {d z} hz => hN (mem_regionSet.2 ⟨_, rfl⟩) hz
  have hφedge : ∀ a d, φ (G.edgeStep a d) = φ d := fun a d =>
    hφ ((congrArg (stageSystem b (stageBase H ρ)).regionSet
      (CurveFrame.dartRegion_edgeStep (F := G) a d)).symm.subset (mem_regionSet.2 ⟨_, rfl⟩))
  have hoff : ∀ {z}, z ∈ (stageSystem b (stageBase H ρ)).complement → z ∈ outer H →
      f.symm z ∉ H.alphaSet ∪ B := fun {z} hz ho => (hcompl _ (f.map_target ho)).1
    (by rw [f.right_inv ho]; exact hz)
  have hNpos : ∀ {z}, z ∈ (stageSystem b (stageBase H ρ)).complement → 0 ≤ N z := fun {z} hz => by
    simp only [N]
    split_ifs with ho
    exacts [hnd0 _ (hoff hz ho), le_rfl]
  have hpos : ∀ d, 0 ≤ φ d := fun d =>
    hNpos (regionSet_subset_complement _ (mem_regionSet.2 ⟨_, rfl⟩ :
      _ ∈ (stageSystem b (stageBase H ρ)).regionSet (dartRegion G.isTransverse d)))
  have hzero : ∀ d, G.toSquareMap.marked d → φ d = 0 := by
    rintro d ⟨l, hl⟩
    rw [hφ hl]
    fin_cases l
    · have hr0 : 0 < r := by linarith [hr.1]
      set κ := (r - 1 / 2) / r
      have hκ0 : 0 < κ := div_pos (by linarith [hr.1]) hr0
      have hκr : r * κ = r - 1 / 2 := by simp only [κ]; field_simp
      set t := 1 / 2 + (1 / 4 : ℝ) * κ
      have ht : t ∈ Ioc (1 / 2 : ℝ) ρ := by
        constructor <;> simp only [t]
        · linarith
        · nlinarith [min_le_right r₀ ρ, hr.1]
      have hy : f (H.endChart.symm (((1 / 4 : ℝ) : ℂ) * 1)) = segPoint H t := by
        rw [sideMap_polar H hr ⟨by norm_num, by linarith [hr.1]⟩ norm_one, mul_one]
        rfl
      have hyp : H.endChart.symm (((1 / 4 : ℝ) : ℂ) * 1) ≠ H.puncture := fun e => by
        have h0 := congrArg H.endChart e
        rw [H.endChart.right_inv (mem_endChart_target H (by simp; norm_num)),
          H.endChart_spec.2.1] at h0
        norm_num at h0
      rw [hN hl (subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
        ((continuousOn_segPoint H h.radius_mem.2).mono Ioc_subset_Icc_self))
        (h.segment_subset_complement _) ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ hl
        (mem_image_of_mem _ ht))]
      simp only [N]
      rw [if_pos (segPoint_mem H ⟨ht.1, ht.2.trans_lt h.radius_mem.2⟩).1, ← hy,
        f.left_inv (show H.endChart.symm (((1 / 4 : ℝ) : ℂ) * 1) ∈ f.source from hyp)]
      refine hnd.2.1 _ ⟨1 / 2, by norm_num, ?_⟩
      refine (H.shrunkChart_symm_apply (r := 1 / 2) (by norm_num) _).trans ?_
      norm_num
    · exact if_neg fun ho => (gluedBasepoint_mem H).1 (.inl ho)
  -- balanced at the crossings off the collar
  have hvertex : ∀ d : (stageSystem b (stageBase H ρ)).Dart,
      (d.1 : Capped H) ∉ range (collar H) →
      φ d - φ ((stageSystem b (stageBase H ρ)).flipDart true d) =
        φ ((stageSystem b (stageBase H ρ)).flipDart false d) -
          φ ((stageSystem b (stageBase H ρ)).flipDart true
            ((stageSystem b (stageBase H ρ)).flipDart false d)) := by
    rintro ⟨p, q⟩ hpc
    have hpo : (p : Capped H) ∈ f.target :=
      not_not.1 fun ho => hpc ((h.crossing_mem_collar_iff p).2 ho)
    have hys := f.map_target hpo
    obtain ⟨c₀, hc₀, hcorner⟩ := exists_dartQuarters G.isTransverse p
    rw [← f.right_inv hpo] at hc₀
    obtain ⟨c, hc, hpoint⟩ := exists_crossingChart_pullback hA hB hys hc₀
    choose v hv hvs hv' using hpoint
    have hpAB : f.symm p ∈ H.alphaSet ∩ B :=
      ⟨(hA _ hys).1 ((f.right_inv hpo).symm ▸ p.2.1), (hB _ hys).1 ((f.right_inv hpo).symm ▸ p.2.2)⟩
    have hsum := hnd.2.2 _ hpAB c hc v hv
    rw [sum_neg_one_pow_mul_quarter fun j => nd (v j)] at hsum
    have hval : ∀ j : ZMod 4, φ (p, j) = nd (v j) := fun j => by
      rw [hφ (hcorner j (hv' j))]
      show (if f (v j) ∈ outer H then nd (f.symm (f (v j))) else 0) = nd (v j)
      exact (if_pos (show f (v j) ∈ outer H from f.map_source (hvs j))).trans
        (congrArg nd (f.left_inv (hvs j)))
    have h0 := hval 0
    have h1 := hval 1
    have h2 := hval 2
    have h3 := hval 3
    fin_cases q <;> simp [flipDart, flipSide] <;> omega
  have hcomm : ∀ x, ¬G.toSquareMap.marked x →
      G.toSquareMap.sA (G.toSquareMap.sB x) = G.toSquareMap.sB (G.toSquareMap.sA x) :=
    fun x hx => sA_sB_eq_of_half_le_two _ (hhalf x hx)
  have hle := weight_le_fA G.toSquareMap φ (fun d => (d.1 : Capped H) ∈ range (collar H))
    (fun d => by
      obtain ⟨i, hi, hi'⟩ := FarFloer.Sutured.exists_circle_edgeStep G false d
      exact h.mem_collar_iff hi' hi)
    (hφedge true) (hφedge false) hvertex hpos hzero hcomm
    fun X hX hs hf => h.exists_based_dart_free G hp X hX
      (fun a d hd => by cases a; exacts [(hs d hd).2, (hs d hd).1]) hf
  have hflip : ∀ d, φ ((stageSystem b (stageBase H ρ)).flipDart true d) = φ d := fun d =>
    le_antisymm ((hle _).trans_eq (congrArg φ (G.toSquareMap.fA_fA d))) (hle d)
  -- so the weight vanishes
  have : Finite (stageSystem b (stageBase H ρ)).crossings := G.finite_crossings.to_subtype
  have hm : 0 < curveCount H := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 H.genus)
  have hsurj := G.exists_dartRegion_eq_of_crossed hm (h.times_nonempty G)
  have : Finite (stageSystem b (stageBase H ρ)).Region := Finite.of_surjective _ hsurj
  have hφ0 : ∀ d, φ d = 0 := fun d => by
    by_contra hd
    obtain ⟨d', hd', hm'⟩ := G.exists_based_dart false h.closure_complement_eq hp h.stageBase_mem
      (fun z hz => (h.existsUnique_base z hz).exists) {d | φ d ≠ 0} ⟨d, hd⟩
      (fun a d hd e => hd ((hφedge a d).symm.trans e))
      fun d hd e => hd ((hflip d).symm.trans e)
    exact hd' (hzero d' hm')
  intro y hy
  change y ∉ H.alphaSet ∪ B at hy
  have hys : y ∈ f.source := fun e => hy (.inl (.inl (.inl e)))
  have hfy := (hcompl y hys).2 hy
  obtain ⟨d, hd⟩ := hsurj (ConnectedComponents.mk ⟨f y, hfy⟩)
  have h0 := (hφ (d := d) (show f y ∈ _ by rw [hd]; exact mem_regionSet.2 ⟨_, rfl⟩)).symm.trans
    (hφ0 d)
  simpa [N, f.left_inv hys, show f y ∈ outer H from f.map_source hys] using h0

end IsBased

end FloerTheory.BorderedUniqueness.Nice
