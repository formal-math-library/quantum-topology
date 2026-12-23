/-
A further face at the end of a strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.CornerFinger
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.FirstStrip
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsChain
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Wider
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FingerEdges
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RegionInside
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TrackedStage

/-!
# A further face at the end of a strip

An alpha edge between two free circles lies in a closed set between these circles.  A finger of the
second circle along the edge and the first circle cuts a square off the face beyond the edge.  If
the finger misses the rim of a wider closed set, then the square lies in this set.

## Main results

* `FurtherProofs.BorderedSlides.exists_cutSquare`: the finger that cuts off a square.
* `FurtherProofs.BorderedSlides.IsTrackedStage.lengthen`: a further face at the end of a strip.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open Sutured.Nice (LineMap poked)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap SquareMap.push LineMap.poke

/-- **A finger along two edges cuts off a square.** -/
theorem square_of_push {M : SquareMap} {x : M.Dart}
    (h : M.CanPush (M.sA x) fun _ : Fin 1 => M.sA (M.sB x)) (h₁ : M.sA x ≠ M.sB x)
    (h₂ : M.sB x ≠ M.fA x) (h₃ : M.sA x ≠ M.fB x) :
    (poked h).sA (.inl x) = .inl (M.sA x) ∧ (poked h).sB (.inl x) = .inl (M.sB x) ∧
      (poked h).sB (.inl (M.sA x)) = (poked h).sA (.inl (M.sB x)) := by
  refine ⟨SquareMap.push_sA_inl h ?_, SquareMap.push_sB_inl h ?_,
    (SquareMap.push_sB_betaEnd h true false).trans ?_⟩
  · rintro ⟨⟨i, _ | _, _ | _⟩, he⟩
    · exact h₁ ((congrArg M.sA he).symm.trans (M.sA_sA _))
    · have := congrArg M.parity he
      simp [SquareMap.alphaEnd] at this
    · exact M.sB_ne_self x ((M.sA_sA _).symm.trans he)
    · exact h₂ ((M.sA_sA _).symm.trans ((M.fA_fA _).symm.trans (congrArg M.fA he)))
  · rintro ⟨⟨_ | _, _ | _⟩, he⟩
    · exact h₁ ((M.sB_sB _).symm.trans (congrArg M.sB he))
    · have := congrArg M.parity he
      simp [SquareMap.betaEnd] at this
    · exact M.sA_ne_self x he
    · exact h₃ ((M.fB_fB _).symm.trans (congrArg M.fB he))
  · have := SquareMap.push_sA_alphaEnd h 0 true false
    rw [show SquareMap.alphaEnd (fun _ : Fin 1 => M.sA (M.sB x)) (0, true, false) = M.sB x from
      M.sA_sA _] at this
    exact this.symm

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {D : CurveSystem S m k}

/-- An edge lies in a closed set that holds the region beyond it. -/
theorem core_mem_of_regionSet_subset {F : D.CurveFrame o} {X : Set S} (hX : IsClosed X) {e : Bool}
    {d : D.Dart} (h : D.regionSet (dartRegion F.isTransverse (D.flipDart e d)) ⊆ X) {l : Fin m}
    {u : ℝ} {v : Bool} (hu : F.OnEdge e l u v d) : F.core e l u ∈ X := by
  have hlim : Tendsto (fun s => F.band e l (u, sgn (!v) * s)) (𝓝[>] 0) (𝓝 (F.core e l u)) := by
    refine (((F.continuous_band e l).comp (continuous_const.prodMk (continuous_const.mul
      continuous_id))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp [CurveFrame.core]
  exact hX.mem_of_tendsto hlim (hu.flip_side.dartRegion.mono fun _ hs => h hs)

end General

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- A homeomorphism that is the identity off the side of the diagram moves both sets. -/
theorem IsWider.image {i j : Fin H.genus} {K K' : Set (Capped C H)} (h : IsWider b i j K K')
    (φ : Capped C H ≃ₜ Capped C H) (hφ : ∀ z ∉ outer C H, φ z = z) :
    IsWider (fun l => φ ∘ b l) i j (φ '' K) (φ '' K') where
  subset := image_mono h.subset
  subset_outer := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hn
    exact hn ((φ.injective (hφ _ hn)).symm ▸ h.subset_outer hz)
  isClosed := φ.isClosedMap _ h.isClosed
  isPreconnected_compl := by
    rw [← image_compl_eq φ.bijective]
    exact h.isPreconnected_compl.image _ φ.continuous.continuousOn
  circles_subset := by
    rw [range_comp, range_comp, ← image_union]
    exact image_mono h.circles_subset
  exists_rim := by
    obtain ⟨T, hT, hKT, hfr⟩ := h.exists_rim
    refine ⟨φ '' T, φ.isClosedMap _ hT, (disjoint_image_iff φ.injective).2 hKT, ?_⟩
    rw [range_comp, range_comp, ← image_union, ← image_union, ← φ.image_frontier]
    exact image_mono hfr

/-- The free circle of a dart goes on along its edge. -/
theorem core_mem_range {G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation}
    {d : (stageSystem γ b w).Dart} {i : Fin H.genus} (hd : (d.1 : Capped C H) ∈ range (b i))
    {l : Fin (curveCount C H)} {u : ℝ} {v : Bool} (h : G.OnEdge false l u v d) (s : ℝ) :
    G.core false l s ∈ range (b i) := by
  obtain ⟨-, t, σ, -, -, ht⟩ := h
  obtain ⟨l', -, hl'⟩ := exists_beta_eq (γ := γ) (b := b) w i
  rw [← hl'] at hd ⊢
  obtain ⟨t', ht'⟩ : ∃ t', G.core false l' t' = d.1 := (G.range_core false l').symm.subset hd
  obtain ⟨rfl, -⟩ := G.eq_of_core_eq (ht'.trans ht.1)
  exact G.core_mem_circle false l' s

/-- The free circle of a dart goes on at the other end of its edge. -/
theorem edgeStep_mem_range {G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation}
    {d : (stageSystem γ b w).Dart} {i : Fin H.genus} (hd : (d.1 : Capped C H) ∈ range (b i)) :
    ((G.edgeStep false d).1 : Capped C H) ∈ range (b i) := by
  obtain ⟨l, u, v, h⟩ := exists_onEdge_dart G false d
  obtain ⟨-, t, σ, -, -, ht⟩ := onEdge_edgeStep h
  exact ht.1 ▸ core_mem_range hd h t

/-- **The finger that cuts off a square.**  The alpha edge of `x` leads from the free circle `i` to
the free circle `j` inside `K`.  A finger of the circle `j` along this edge and along the circle `i`
cuts a square off the face of `x`, and it misses the rim of the wider set `K'`.  If the alpha edge
of `x` stays in the moved set `K'` off the rim, then so does the square. -/
theorem exists_cutSquare {U K K' : Set (Capped C H)}
    {Q : (Fin H.genus → Circle → Capped C H) → Prop} (hQ : IsStageClass γ w b₀ U Q)
    (hcr : ∀ {b}, Q b → IsCrossed b) (hb : Q b) {i j : Fin H.genus} (hij : i ≠ j)
    (hW : IsWider b i j K K') (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {x : (stageSystem γ b w).Dart} (hI : (x.1 : Capped C H) ∈ range (b i))
    (hJ : ((G.edgeStep true x).1 : Capped C H) ∈ range (b j))
    (hα : ∀ l u v, G.OnEdge true l u v x → G.core true l u ∈ K)
    (hback : G.edgeStep false x ≠ (stageSystem γ b w).flipDart true x)
    (hcan : (lineMap G).toMap.CanPush (G.edgeStep true x)
      fun _ : Fin 1 => G.edgeStep true (G.edgeStep false x)) :
    ∃ (φ : Capped C H ≃ₜ Capped C H)
      (c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation)
      (l₁ l₂ : Fin (curveCount C H)) (u₁ u₂ : ℝ) (v₁ v₂ : Bool)
      (FF : c.FingerFrame G (stageSystem γ (fun l => φ ∘ b l) w) l₁ l₂ u₁ u₂ v₁ v₂)
      (P : ((lineMap G).poke hcan).Iso (lineMap FF.frame)),
      Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧ Q (fun l => φ ∘ b l) ∧
      (∀ l ≠ j, φ ∘ b l = b l) ∧ (∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, φ y = y) ∧
      (∀ z ∈ frontier K' \ (range (b i) ∪ range (b j)), z ∉ c.chart.source) ∧
      c.IsFingered (stageSystem γ (fun l => φ ∘ b l) w) ∧
      c.chart.symm !₂[0, 1] = G.core true l₂ u₂ ∧
      (∀ᶠ z in 𝓝[>] 0, G.band true l₂ (u₂, sgn v₂ * z) ∈ c.chart.source ∧
        c.chart (G.band true l₂ (u₂, sgn v₂ * z)) 1 < 1) ∧
      (∀ d, P.toEquiv (.inl d) = FF.old d) ∧
      (∀ l x, Tracking.pokeSide hcan (fun d => (d.1 : Capped C H) ∈ range (b l)) x →
        ((P.toEquiv x).1 : Capped C H) ∈ range (φ ∘ b l)) ∧
      (∀ {X : Set (Capped C H)} {p : (stageSystem γ b w).Dart → Prop}, IsClosed X →
        (∀ d d', p d → dartRegion G.isTransverse d' = dartRegion G.isTransverse d → p d') →
        (∀ d, p d → (stageSystem γ b w).regionSet (dartRegion G.isTransverse d) ⊆ X) →
        (p ((lineMap G).toMap.fA (G.edgeStep true (G.edgeStep false x))) →
          p (G.edgeStep true x)) → ∀ x, pokeInside hcan p x →
          (stageSystem γ (fun l => φ ∘ b l) w).regionSet
            (dartRegion FF.frame.isTransverse (P.toEquiv x)) ⊆ φ '' X) ∧
      ((FF.old x).1 : Capped C H) ∈ range (φ ∘ b i) ∧
      ((FF.frame.edgeStep true (FF.old x)).1 : Capped C H) ∈ range (φ ∘ b j) ∧
      FF.frame.edgeStep false (FF.frame.edgeStep true (FF.old x)) =
        FF.frame.edgeStep true (FF.frame.edgeStep false (FF.old x)) ∧
      (EdgeIn FF.frame (φ '' K' ∩ (K ∪ φ '' K)) (FF.old x) →
        (stageSystem γ (fun l => φ ∘ b l) w).regionSet
          (dartRegion FF.frame.isTransverse (FF.old x)) ⊆ φ '' K') := by
  obtain ⟨T, hT, hKT, hfr⟩ := hW.exists_rim
  have hfree := hQ.isFreeSystem hb
  set E := T ∪ Uᶜ ∪ range w
  have hE : IsClosed E := (hT.union hQ.isOpen.isClosed_compl).union (finite_range w).isClosed
  have hoff : ∀ z ∈ K, z ∉ (stageSystem γ b w).complement → z ∉ E := by
    rintro z hz hzc ((h | h) | ⟨l, rfl⟩)
    · exact Set.disjoint_left.1 hKT hz h
    · exact hzc (hQ.diff_subset hb ⟨hW.subset_outer (hW.subset hz), h⟩)
    · exact hzc (hQ.base_mem hb l)
  have hcirc : ∀ z ∈ range (b i) ∪ range (b j), z ∉ E := fun z hz =>
    hoff z (hW.circles_subset hz) fun hc => hc (.inr ((betaUnion_stageSystem w).symm ▸
      .inr (mem_iUnion.2 (hz.elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩))))
  have hIB := edgeStep_mem_range (G := G) hI
  -- the finger leads through the component of the corner of `x`
  obtain ⟨z₀, h₀⟩ := exists_cornerIn G hE (hcirc _ (.inl hI))
  have h₁ := h₀.edgeStep hE (a := true) (hcirc _ (.inr hJ)) fun l u v h =>
    hoff _ (hα l u v h) fun hc => hc (.inl (G.core_mem_circleUnion true l u))
  have h₂ := h₀.edgeStep hE (a := false) (hcirc _ (.inl hIB)) fun l u v h =>
    hcirc _ (.inl (core_mem_range hI h u))
  obtain ⟨l₁, u, v₁, ht⟩ := exists_onEdge_dart G false (G.edgeStep true x)
  have hs := h₁.sideIn hE (fun l u v h => hcirc _ (.inr (core_mem_range hJ h u))) ht
  obtain ⟨l₂, t, σ, v₂, hd⟩ := G.exists_dartAt true (G.edgeStep false x)
  obtain ⟨c, u₁, u₂, hcE, hstrip, hu₁, hlt, hnear, h0, h1, hv₁, hv₂⟩ :=
    exists_cornerChart G hE (fun l => .inr ⟨l, rfl⟩) ht.1 (hcirc _ (.inr (core_mem_range hJ ht u)))
      hs (hcirc _ (.inl hIB)) h₂ hd
  have hcU : c.chart.source ⊆ U := fun z hz => by_contra fun h =>
    Set.disjoint_left.1 hcE hz (.inl (.inr h))
  have hreg : dartRegion G.isTransverse x = c.stripRegion := by
    obtain ⟨s, hsc, hsR⟩ := (hs.and ht.dartRegion).exists
    refine (eq_of_mem_regionSet (c.symm_mem_stripRegion (v := !₂[0, 1 / 2]) (by norm_num)) ?_).symm
    rw [← G.dartRegion_edgeStep true, regionSet_eq_connectedComponentIn hsR]
    exact connectedComponentIn_mono _ sdiff_subset
      (connectedComponentIn_eq hsc ▸ hstrip !₂[0, 1 / 2] (by norm_num))
  have free : ¬ (lineMap G).fixedB (G.edgeStep true x) := fun h =>
    Set.disjoint_left.1 hfree.isCapSystem.disjoint_outer h (hW.subset_outer
      (hW.subset (hW.circles_subset (.inr hJ))))
  obtain ⟨φ, FF, P, hφ, hid, hfree', hf, hP, hside, hlab⟩ := exists_movedFinger_of_chart hfree G
    (hQ.base_mem hb) hcan free (hcU.trans hQ.subset) (ht.congr hu₁)
    (onEdge_edgeStep (hnear u₂ hlt (by simp)).1)
    ((G.dartRegion_edgeStep true x).trans hreg) ((G.dartRegion_edgeStep true _).trans
      ((G.dartRegion_edgeStep false x).trans hreg)) h0 h1 hv₁ hv₂
  have hQ' : Q fun l => φ ∘ b l := hQ.of_fingered hb hfree' G FF.frame hf hcU
    (fun l hl => hcan.not_marked ⟨l, ((G.dartRegion_edgeStep true x).trans hreg).symm ▸ hl⟩)
    fun z hz => (hf.mem_complement_iff_of_notMem fun h => hz.2 (hcU h)).2 (hQ.diff_subset hb hz)
  have hφ0 : ∀ z ∉ c.chart.source, φ z = z := fun z hz => (hid z hz).self_of_nhds
  have hothers : ∀ l ≠ j, φ ∘ b l = b l := fun l hl => funext fun s => hφ0 _ fun hs => by
    obtain ⟨l', -, hl'⟩ := exists_beta_eq (γ := γ) (b := b) w l
    obtain rfl := eq_of_mem_source G c (h0 ▸ G.core_mem_circle false l₁ u₁) hs
      (hl' ▸ mem_range_self s)
    exact Set.disjoint_left.1 (hfree.disjoint hl) (hl'.subset (G.core_mem_circle false l' u))
      (core_mem_range hJ ht u)
  have hdis := Set.disjoint_left.1 (hfree.disjoint hij)
  -- the face of `x` is a square
  obtain ⟨s₁, s₂, s₃⟩ := square_of_push (M := G.toSquareMap) hcan
    (fun e : G.edgeStep true x = G.edgeStep false x => hdis hIB (e ▸ hJ)) hback
    (fun e => hdis hI ((congrArg (fun d => (d.1 : Capped C H) ∈ range (b j)) e).mp hJ))
  have e₁ : FF.frame.edgeStep true (FF.old x) = FF.old (G.edgeStep true x) := by
    rw [← hP x, ← hP (G.edgeStep true x)]
    exact (P.sA _).trans (congrArg P.toEquiv s₁)
  have e₂ : FF.frame.edgeStep false (FF.old x) = FF.old (G.edgeStep false x) := by
    rw [← hP x, ← hP (G.edgeStep false x)]
    exact (P.sB _).trans (congrArg P.toEquiv s₂)
  have e₃ : FF.frame.edgeStep false (FF.frame.edgeStep true (FF.old x)) =
      FF.frame.edgeStep true (FF.frame.edgeStep false (FF.old x)) := by
    rw [e₁, e₂, ← hP (G.edgeStep true x), ← hP (G.edgeStep false x)]
    exact (P.sB _).trans ((congrArg P.toEquiv s₃).trans (P.sA _).symm)
  have c₁ : ((FF.old x).1 : Capped C H) ∈ range (φ ∘ b i) := hP x ▸ hside i (.inl x) hI
  have c₂ : ((FF.frame.edgeStep true (FF.old x)).1 : Capped C H) ∈ range (φ ∘ b j) :=
    e₁ ▸ hP (G.edgeStep true x) ▸ hside j (.inl (G.edgeStep true x)) hJ
  refine ⟨φ, c, l₁, l₂, u₁, u₂, v₁, v₂, FF, P, hφ, hQ', hothers, hid, fun z hz h =>
    Set.disjoint_left.1 hcE h (.inl (.inl ((hfr hz.1).resolve_left hz.2))), hf, h1, hv₂, hP, hside,
    hlab, c₁, c₂, e₃, fun hα' => ?_⟩
  have hW' := hW.image φ fun z hz => hφ0 z fun h => hz (hQ.subset (hcU h))
  have c₃ := edgeStep_mem_range (G := FF.frame) c₁
  have c₄ : ((FF.frame.edgeStep true (FF.frame.edgeStep false (FF.old x))).1 : Capped C H) ∈
      range (φ ∘ b j) := e₃ ▸ edgeStep_mem_range (b := fun l => φ ∘ b l) (i := j) c₂
  -- its second alpha edge is off the rim and so in the moved set
  have hfix : ∀ z ∈ T, φ z = z := fun z hz => hφ0 z fun h =>
    Set.disjoint_left.1 hcE h (.inl (.inl hz))
  have hoffT : ∀ z ∈ φ '' K, z ∉ T := by
    rintro _ ⟨z, hz, rfl⟩ h
    exact Set.disjoint_left.1 hKT hz (φ.injective (hfix _ h) ▸ h)
  have hω : ∀ l u v, FF.frame.OnEdge true l u v (FF.frame.edgeStep false (FF.old x)) →
      FF.frame.core true l u ∉ T := fun l u v h hT' => by
    obtain ⟨y, hy1, hy2, hy⟩ := exists_core_eq_of_crossed hf h1 hv₂ hd hlt (e₂ ▸ h)
    exact (hnear y hy1 hy2.le).2.1 (.inl (.inl (hy ▸ hT')))
  have hfr' : frontier (φ '' K') ⊆
      (stageSystem γ (fun l => φ ∘ b l) w).betaUnion ∪ T := by
    rw [← φ.image_frontier, betaUnion_stageSystem]
    rintro _ ⟨z, hz, rfl⟩
    rcases hfr hz with (⟨s, rfl⟩ | ⟨s, rfl⟩) | h
    · exact .inl (.inr (mem_iUnion.2 ⟨i, s, rfl⟩))
    · exact .inl (.inr (mem_iUnion.2 ⟨j, s, rfl⟩))
    · exact .inr ((hfix z h).symm ▸ h)
  have hω' : ∀ l u v, FF.frame.OnEdge true l u v (FF.frame.edgeStep false (FF.old x)) →
      FF.frame.core true l u ∈ φ '' K' := fun l u v h =>
    mem_of_onEdge_edgeStep FF.frame hT hW'.isClosed hfr'
      (hoffT _ (hW'.circles_subset (.inl c₁))) (hoffT _ (hW'.circles_subset (.inl c₃)))
      (fun l u v h => ⟨(hα' l u v h).1,
        (hα' l u v h).2.elim (fun hk => Set.disjoint_left.1 hKT hk) (hoffT _)⟩)
      (fun l u v h => hoffT _ (hW'.circles_subset (.inl (core_mem_range c₁ h u)))) hω h
  -- all edges of the square are in the moved set
  have hedges : ∀ {d : (stageSystem γ (fun l => φ ∘ b l) w).Dart} {l : Fin H.genus},
      (d.1 : Capped C H) ∈ range (φ ∘ b l) → range (φ ∘ b l) ⊆ φ '' K' →
      (∀ l u v, FF.frame.OnEdge true l u v d → FF.frame.core true l u ∈ φ '' K') →
      (d.1 : Capped C H) ∈ φ '' K' ∧
        ∀ a l u v, FF.frame.OnEdge a l u v d → FF.frame.core a l u ∈ φ '' K' := fun hd hl h =>
    ⟨hl hd, fun a => by cases a; exacts [fun l' u v h' => hl (core_mem_range hd h' u), h]⟩
  have hi' := subset_union_left.trans (hW'.circles_subset.trans hW'.subset)
  have hj' := subset_union_right.trans (hW'.circles_subset.trans hW'.subset)
  have hbase : ∀ l, w l ∉ (stageSystem γ (fun l => φ ∘ b l) w).regionSet
      (dartRegion FF.frame.isTransverse (FF.old x)) := fun l hl =>
    hcan.not_marked ((G.toSquareMap.marked_sA x).2 ((P.marked (.inl x)).1 ⟨l, hP x ▸ hl⟩))
  refine regionSet_subset_of_edges (F := FF.frame) (fun d hd => ?_)
    (fun a l => hfree'.times_nonempty (hcr hQ') FF.frame a l) hW'.isPreconnected_compl
    (fun h => collar_notMem_outer C H 1 (hW'.subset_outer h))
    (fun h => collar_notMem_outer C H 1 (hQ.subset (hQ.region_subset hQ' _ hbase h)))
  have hsame : FF.frame.toSquareMap.SameFace (FF.old x) d :=
    ((FF.frame.sameFace_of_isDisc (hQ.disc hQ' _ hbase) hd).mem_iff
      (T := {y | FF.frame.toSquareMap.SameFace (FF.old x) y}) fun f y hy => hy.tail
        (f.casesOn (.inr rfl) (.inl rfl))).1 Relation.ReflTransGen.refl
  have hother : ∀ {d l u v}, FF.frame.OnEdge true l u v (FF.frame.edgeStep true d) →
      FF.frame.OnEdge true l u v d := fun {d _ _ _} h =>
    FF.frame.involutive_edgeStep true d ▸ onEdge_edgeStep h
  rcases eq_of_sameFace_of_square e₃ hsame with rfl | rfl | rfl | rfl
  · exact hedges c₁ hi' fun l u v h => (hα' l u v h).1
  · exact hedges c₂ hj' fun l u v h => (hα' l u v (hother h)).1
  · exact hedges c₃ hi' hω'
  · exact hedges c₄ hj' fun l u v h => hω' l u v (hother h)

/-- **A further face at the end of a strip.**  A labelled face is beyond the edge of `x` from the
circle `i` to the circle `j`, but neither the face of `x` nor the one beyond the next edge is
labelled.  Then the square that the finger cuts off gets the label, in a wider set. -/
theorem IsTrackedStage.lengthen {U K K' : Set (Capped C H)}
    {Q : (Fin H.genus → Circle → Capped C H) → Prop} (hQ : IsStageClass γ w b₀ U Q)
    (hcr : ∀ {b}, Q b → IsCrossed b) (hK : IsClosed K) {i j : Fin H.genus} (hij : i ≠ j)
    (hW : IsWider b₀ i j K K') {L : LineMap} {p pI pJ : L.toMap.Dart → Prop}
    (hL : IsTrackedStage γ w b₀ Q K i j L p pI pJ)
    (hface : ∀ {x y}, L.toMap.SameFace x y → p x → p y) (hmark : ∀ x, p x → ¬ L.toMap.marked x)
    {x : L.toMap.Dart}
    (h : L.toMap.CanPush (L.toMap.sA x) fun _ : Fin 1 => L.toMap.sA (L.toMap.sB x))
    (hA : p (L.toMap.fA x)) (hx : ¬ p x) (hB : ¬ p (L.toMap.fA (L.toMap.sB x))) (hI : pI x)
    (hJ : pJ (L.toMap.sA x)) :
    IsTrackedStage γ w b₀ Q K' i j (L.poke h)
      (fun y => pokeInside h p y ∨ (poked h).SameFace (.inl x) y) (Tracking.pokeSide h pI)
      (Tracking.pokeSide h pJ) := by
  suffices key : ∀ {t a : L.toMap.Dart}, t = L.toMap.sA x → a = L.toMap.sA (L.toMap.sB x) →
      ∀ h : L.toMap.CanPush t fun _ : Fin 1 => a, IsTrackedStage γ w b₀ Q K' i j (L.poke h)
        (fun y => pokeInside h p y ∨ (poked h).SameFace (.inl x) y) (Tracking.pokeSide h pI)
        (Tracking.pokeSide h pJ) from key rfl rfl h
  clear h
  intro t a ht ha h
  obtain ⟨φ, hφ, hb, G, g, hp, hI', hJ'⟩ := hL
  obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
  obtain rfl : t = g.toEquiv (G.edgeStep true x) := ht.trans (g.sA x)
  obtain rfl : a = g.toEquiv (G.edgeStep true (G.edgeStep false x)) :=
    ha.trans ((congrArg L.toMap.sA (g.sB x)).trans (g.sA _))
  have hid : ∀ z ∉ outer C H, φ z = z := by
    obtain ⟨F, -, -, -, rfl, K₀, -, hK₀, hout⟩ := hφ
    exact fun z hz => hout 1 z fun h => hz (hK₀ h)
  obtain ⟨Φ, rfl⟩ := hφ.exists_diffeomorph
  have hcan : (lineMap G).toMap.CanPush (G.edgeStep true x)
      fun _ : Fin 1 => G.edgeStep true (G.edgeStep false x) :=
    canPush_beyond (M := G.toSquareMap) fun e =>
      h.not_marked ((g.marked _).2 ((G.toSquareMap.marked_sA x).2 e))
  have hKc : IsClosed (Φ '' K) := Φ.toHomeomorph.isClosedMap K hK
  have hA' : p (g.toEquiv ((stageSystem γ (fun l => Φ ∘ b₀ l) w).flipDart true x)) :=
    (g.fA x) ▸ hA
  obtain ⟨φ, _, _, _, _, _, _, _, FF, P, hφ', hQ', -, -, -, -, -, -, hP, hside, hlab, -, -, -,
    hsq⟩ := exists_cutSquare hQ hcr hb hij (hW.image Φ.toHomeomorph hid) G (x := x) (hI' x hI)
      (hJ' _ (g.sA x ▸ hJ))
      (fun l u v hu => core_mem_of_regionSet_subset hKc (hp _ hA') hu)
      (fun e => hx (hface (SquareMap.sameFace_sB _).symm ((congrArg p (g.sB x)).mpr
        ((congrArg (fun d => p (g.toEquiv d)) e).mpr hA')))) hcan
  have hlab' := hlab hKc (p := fun y => p (g.toEquiv y)) (fun d d' hd hdd => ?_) hp fun hx' => ?_
  · set e := P.symm.trans (g.poke hcan)
    have he : ∀ y, e.toEquiv (P.toEquiv y) = (g.poke hcan).toEquiv y := fun y =>
      congrArg (g.poke hcan).toEquiv (P.toEquiv.symm_apply_apply y)
    have hcircle : ∀ {l : Fin H.genus} {q : L.toMap.Dart → Prop},
        (∀ d, q (g.toEquiv d) → (d.1 : Capped C H) ∈ range (Φ ∘ b₀ l)) →
        ∀ d, Tracking.pokeSide h q (e.toEquiv d) → (d.1 : Capped C H) ∈ range (φ ∘ Φ ∘ b₀ l) := by
      intro l q hq d hd
      obtain ⟨y, rfl⟩ := P.toEquiv.surjective d
      refine hside l y ?_
      have hy := (pokeSide_iso g hcan q y).1 (he y ▸ hd)
      rcases y with y | ⟨r, e, f, _ | _⟩
      exacts [hq _ hy, hq _ hy, hq _ hy]
    refine ⟨φ ∘ Φ, hφ'.comp hφ, hQ', FF.frame, e, fun d hd => ?_, hcircle hI', hcircle hJ'⟩
    obtain ⟨y, rfl⟩ := P.toEquiv.surjective d
    rw [image_comp]
    rcases hd with hd | hd
    · exact (hlab' y ((pokeInside_iso g hcan p y).1 (he y ▸ hd))).trans
        (image_mono (image_mono hW.subset))
    -- the new face
    have hxy : (lineMap FF.frame).toMap.SameFace (P.toEquiv (.inl x)) (P.toEquiv y) := by
      have hxy : (L.poke h).toMap.SameFace (e.toEquiv (P.toEquiv (.inl x)))
        (e.toEquiv (P.toEquiv y)) := (he (.inl x)).symm ▸ hd
      have := e.symm.sameFace hxy
      rwa [show ∀ z, e.symm.toEquiv (e.toEquiv z) = z from e.toEquiv.symm_apply_apply,
        show ∀ z, e.symm.toEquiv (e.toEquiv z) = z from e.toEquiv.symm_apply_apply] at this
    rw [Sutured.Nice.dartRegion_eq_of_sameFace FF.frame hxy, hP]
    suffices hK' : EdgeIn FF.frame (φ '' (Φ '' K)) (FF.old x) from
      hsq fun l u v hu => ⟨image_mono (image_mono hW.subset) (hK' l u v hu), .inr (hK' l u v hu)⟩
    refine fun l u v hu => core_mem_of_regionSet_subset (φ.isClosedMap _ hKc) ?_ hu
    exact (congrArg (fun d => dartRegion FF.frame.isTransverse d) ((hP _).trans
      (FF.old_flipDart true x))) ▸ hlab' (.inl _) hA'
  · refine hface (g.sameFace (x := d) (y := d') ?_) hd
    exact ((G.sameFace_of_isDisc (hQ.disc hb _ fun l hl => hmark _ hd ((g.marked d).2 ⟨l, hl⟩))
      hdd).mem_iff (T := {y | (lineMap G).toMap.SameFace d y}) fun f y hy => hy.tail
        (f.casesOn (.inr rfl) (.inl rfl))).1 Relation.ReflTransGen.refl
  · refine absurd (hface (SquareMap.sameFace_sA _).symm ?_) hB
    rw [L.toMap.sA_fA, g.sB, g.sA, g.fA]
    exact hx'

end FurtherProofs.BorderedSlides

end
