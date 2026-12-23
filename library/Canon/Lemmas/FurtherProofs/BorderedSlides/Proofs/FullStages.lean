/-
Stages whose regions on the side of the diagram are all discs.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Moves

/-!
# Full stages

The algorithm for bordered diagrams leaves the region of the basepoint alone.  Before it starts, a
diagram can be prepared without regard to the basepoint: in a full stage all regions on the side of
the diagram are discs and none of them is marked, so a free edge can be pushed across any of them.
A short segment from the collar makes a based stage out of a full one.

## Main definitions

* `FurtherProofs.BorderedSlides.IsFull`: the full stages.
* `FurtherProofs.BorderedSlides.IsFullModelled`: their maps, up to renaming.

## Main results

* `FurtherProofs.BorderedSlides.exists_isFull`: fingers lead to a full stage.
* `FurtherProofs.BorderedSlides.IsFullModelled.poke`: fingers keep full stages.
* `FurtherProofs.BorderedSlides.IsFull.exists_isBased`: full stages are based.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open FloerTheory.BorderedUniqueness.Nice (exists_base_mem_iff)
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- A full stage: free circles with all crossings and base points on the side of the cap, such that
the regions on the side of the diagram are discs. -/
structure IsFull (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ b : Fin H.genus → Circle → Capped C H) : Prop where
  /-- The free circles make a stage. -/
  isFreeSystem : IsFreeSystem γ b₀ b
  /-- All curves have crossings. -/
  isCrossed : IsCrossed b
  /-- The base points on the side of the cap. -/
  isCapBase : IsCapBase γ w
  /-- The other regions are discs. -/
  disc : ∀ R : (stageSystem γ b w).Region, (∀ l, w l ∉ (stageSystem γ b w).regionSet R) →
    Nonempty ((stageSystem γ b w).regionSet R ≃ₜ Metric.ball (0 : E2) 1)

section Regions

variable (hb : IsFreeSystem γ b₀ b) (hw : IsCapBase γ w)
include hb hw

/-- The base points are off the curves. -/
theorem capBase_mem (l : Fin n) : w l ∈ (stageSystem γ b w).complement :=
  ((hb.capSide_inter_complement w).symm.subset (hw.mem l)).2

/-- A region without base points is on the side of the diagram. -/
theorem regionSet_subset_outer_of_base {R : (stageSystem γ b w).Region}
    (hR : ∀ l, w l ∉ (stageSystem γ b w).regionSet R) :
    (stageSystem γ b w).regionSet R ⊆ outer C H := by
  obtain ⟨⟨z, hz⟩, hzR⟩ := ConnectedComponents.surjective_coe R
  have hmem : z ∈ (stageSystem γ b w).regionSet R := mem_regionSet.2 ⟨hz, hzR⟩
  refine regionSet_subset_outer hb.isCapSystem hmem (by_contra fun hno => ?_)
  have hsub := hb.regionSet_subset_capCell hmem hno
  obtain ⟨l, hl⟩ := hw.exists_mem z (hsub hmem)
  refine hR l (subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn ?_
    (mem_connectedComponentIn (hsub hmem)) hmem hl)
  exact (connectedComponentIn_subset _ _).trans
    ((hb.capSide_inter_complement w).symm.subset.trans inter_subset_right)

end Regions

/-- After a finger all curves still have crossings. -/
theorem isCrossed_of_isFingered (hc : IsCrossed b) {b' : Fin H.genus → Circle → Capped C H}
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation}
    (hf : c.IsFingered (stageSystem γ b' w)) : IsCrossed b' where
  lower i hi := by
    obtain ⟨p, hp, j, hj⟩ := hc.lower i hi
    exact ⟨p, hp, j, IsFreeSystem.mem_range_of_fingered hf
      (mem_iUnion.2 ⟨lowerIndex C H i, hp⟩) hj⟩
  free j := by
    obtain ⟨p, hp, hl⟩ := hc.free j
    exact ⟨p, IsFreeSystem.mem_range_of_fingered hf hl hp, hl⟩

/-- **Fingers make every region on the side of the diagram a disc.** -/
theorem exists_isFull (hb : IsFreeSystem γ b₀ b) (hc : IsCrossed b) (hw : IsCapBase γ w) :
    ∃ b', IsFull γ w b₀ b' := by
  suffices key : ∀ n, ∀ b, IsFreeSystem γ b₀ b → IsCrossed b →
      ∀ G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation,
        G.faceCount - Nat.card (stageSystem γ b w).Region = n → ∃ b', IsFull γ w b₀ b' by
    obtain ⟨G⟩ := hb.exists_frame w
    exact key _ b hb hc G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hb hc G hn
  have hm : 0 < curveCount C H := Nat.add_pos_right _ (Nat.add_pos_left hb.isCapSystem.pos _)
  have hne := hb.times_nonempty hc G
  by_cases hbad : ∀ d d', dartRegion G.isTransverse d = dartRegion G.isTransverse d' →
      (∀ l, w l ∉ (stageSystem γ b w).regionSet (dartRegion G.isTransverse d)) →
      G.SameFace d d'
  · refine ⟨b, hb, hc, hw, fun R hR => ?_⟩
    let w₁ : Fin 1 → Capped C H := fun _ => segPoint C H (3 / 4)
    let G₁ : (stageSystem γ b w₁).CurveFrame (cappedFrame C H).orientation :=
      ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
    refine G₁.nonempty_homeomorph_ball_of_sameFace (isSurfaceOfType_capped C H) rfl hm
      (fun z hz => ⟨0, ?_⟩) hne fun d d' hd hd' => hbad d d' (hd.trans hd'.symm) (hd ▸ hR)
    rw [alphaUnion_stageSystem] at hz ⊢
    exact (isPreconnected_compl_lowerCircle C H).1.subset_connectedComponentIn hz Subset.rfl
      (segPoint_mem C H (by norm_num)).2
  push Not at hbad
  obtain ⟨t₀, a₀, hR₀, hfree, hta₀⟩ := hbad
  set R := dartRegion G.isTransverse t₀ with hRdef
  have hRU := regionSet_subset_outer_of_base hb hw hfree
  obtain ⟨i, j₀, u, v, hi, hu, hv⟩ := hb.exists_free_side G hRU
  obtain ⟨t, ht⟩ := G.exists_onEdge hu (hne false i) v
  have htR : dartRegion G.isTransverse t = R := G.sideMem_unique ht.dartRegion hv
  obtain ⟨a, haR, hta⟩ : ∃ a, dartRegion G.isTransverse a = R ∧ ¬G.SameFace t a := by
    by_cases hh : G.SameFace t t₀
    · exact ⟨a₀, hR₀.symm, fun hh' => hta₀ (hh.symm.trans hh')⟩
    · exact ⟨t₀, rfl, hh⟩
  obtain ⟨j, u', v', ha⟩ := exists_onEdge_dart G true a
  obtain ⟨b', c, u₁, u₂, hb', hf, -, -, hu₁, hu₂, -, ⟨FF⟩⟩ :=
    hb.exists_finger G (capBase_mem hb hw) (isOpen_outer C H) Subset.rfl (by simp)
      hi hu ha.1 hv (haR ▸ ha.dartRegion) hRU
  have hc' := isCrossed_of_isFingered hc hf
  have hle := FF.faceCount_le (ht.congr hu₁) (ha.congr hu₂) hta
  have := hb'.finite_region hc' w
  have hlt := FF.card_region_lt hf
  have hle' := FF.frame.card_region_le_faceCount hm (hb'.times_nonempty hc' FF.frame)
  exact ih _ (by omega) b' hb' hc' FF.frame rfl

/-- The maps of full stages, up to renaming. -/
def IsFullModelled (γ : Fin C.genus → Circle → Capped C H) (w : Fin n → Capped C H)
    (b₀ : Fin H.genus → Circle → Capped C H) (L : LineMap) : Prop :=
  ∃ b, IsFull γ w b₀ b ∧ ∃ G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation,
    Nonempty ((lineMap G).Iso L)

/-- The regions whose closure misses the base points of a full stage are discs. -/
theorem IsFull.nonempty_homeomorph_of_closure_subset (h : IsFull γ w b₀ b)
    (R : (stageSystem γ b w).Region)
    (hR : closure ((stageSystem γ b w).regionSet R) ⊆ (range w)ᶜ) :
    Nonempty ((stageSystem γ b w).regionSet R ≃ₜ Metric.ball (0 : E2) 1) :=
  h.disc R fun l hl => hR (subset_closure hl) (mem_range_self l)

/-- A finger across a region on the side of the diagram leads to a full stage. -/
theorem IsFull.of_fingered (h : IsFull γ w b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {b' : Fin H.genus → Circle → Capped C H} (hb' : IsFreeSystem γ b₀ b')
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation}
    (hf : c.IsFingered (stageSystem γ b' w)) (hsrc : c.chart.source ⊆ outer C H)
    (G' : (stageSystem γ b' w).CurveFrame (cappedFrame C H).orientation) :
    IsFull γ w b₀ b' := by
  have hout : outer C H ⊆ (range w)ᶜ := by
    rintro z hz ⟨l, rfl⟩
    exact (h.isCapBase.mem l).1 (.inl hz)
  have hbase : ∀ l, (stageSystem γ b w).base l ∉
      (stageSystem γ b w).regionSet c.stripRegion := fun l hl =>
    (h.isCapBase.mem l).1 (.inl (regionSet_subset_outer h.isFreeSystem.isCapSystem
      (c.symm_mem_stripRegion (v := !₂[0, 1 / 2]) (by norm_num)) (hsrc (c.symm_mem_source _)) hl))
  have hwc := capBase_mem h.isFreeSystem h.isCapBase
  have hclos : closure ((stageSystem γ b w).regionSet c.stripRegion) ⊆ (range w)ᶜ :=
    not_not.1 (mt (exists_base_mem_iff hwc _).2 (not_exists.2 hbase))
  refine ⟨hb', isCrossed_of_isFingered h.isCrossed hf, h.isCapBase, fun R hR => ?_⟩
  exact Sutured.Nice.nonempty_homeomorph_ball_of_fingered (hsrc.trans hout) hclos hf G G'
    h.nonempty_homeomorph_of_closure_subset (not_not.1 (mt
      (exists_base_mem_iff (capBase_mem hb' h.isCapBase) R).2 (not_exists.2 hR)))

/-- **A finger of the map of a full stage** leads to the map of a full stage. -/
theorem IsFullModelled.poke {L : LineMap} (hL : IsFullModelled γ w b₀ L) {t₀ a₀ : L.toMap.Dart}
    (hcan₀ : L.toMap.CanPush t₀ fun _ : Fin 1 => a₀) (hsf₀ : L.toMap.SameFace t₀ a₀)
    (free₀ : ¬ L.fixedB t₀) : IsFullModelled γ w b₀ (L.poke hcan₀) := by
  obtain ⟨b, h, G, ⟨g⟩⟩ := hL
  set t := g.symm.toEquiv t₀
  set a := g.symm.toEquiv a₀
  have hcan := g.symm.canPush hcan₀
  have hsf : (lineMap G).toMap.SameFace t a := g.symm.sameFace hsf₀
  have free : ¬ (lineMap G).fixedB t := mt (g.symm.fixedB t₀).1 free₀
  obtain ⟨i, u, v, ht⟩ := exists_onEdge_dart G false t
  obtain ⟨j, u', v', ha⟩ := exists_onEdge_dart G true a
  have hb := h.isFreeSystem
  have hit : (t.1 : Capped C H) ∈ (stageSystem γ b w).beta i := by
    obtain ⟨-, x, σ, -, -, hd⟩ := ht
    rw [hd.1]
    exact G.core_mem_circle false i x
  obtain ⟨j₀, hi⟩ : ∃ j₀, upperIndex C H i = .inr j₀ := by
    change _ ∈ range (upperFamily γ b i) at hit
    rcases hx : upperIndex C H i with x | j
    · rw [upperFamily, hx] at hit
      exact absurd (mem_iUnion.2 ⟨x, hit⟩) free
    · exact ⟨j, rfl⟩
  have hbase : ∀ l, w l ∉ (stageSystem γ b w).regionSet (dartRegion G.isTransverse t) :=
    fun l hl => hcan.not_marked ⟨l, hl⟩
  have hreg : dartRegion G.isTransverse a = dartRegion G.isTransverse t :=
    Sutured.Nice.dartRegion_eq_of_sameFace G hsf
  obtain ⟨b', c, u₁, u₂, hb', hf, hsrc, hstrip, hu₁, hu₂, -, ⟨FF⟩⟩ :=
    hb.exists_finger G (capBase_mem hb h.isCapBase) (isOpen_outer C H) Subset.rfl (by simp)
      hi ht.1 ha.1 ht.dartRegion (hreg ▸ ha.dartRegion)
      (regionSet_subset_outer_of_base hb h.isCapBase hbase)
  have hbase' : ∀ l, (stageSystem γ b w).base l ∉
      (stageSystem γ b w).regionSet c.stripRegion := hstrip.symm ▸ hbase
  refine ⟨b', h.of_fingered G hb' hf hsrc FF.frame, FF.frame, ?_⟩
  obtain ⟨P⟩ := Sutured.Nice.nonempty_pokeIso FF hcan hf (capBase_mem hb h.isCapBase) hbase'
    (ht.congr hu₁) (ha.congr hu₂) (fun _ => True) (fun z : Capped C H => z ∈ ⋃ l, range (γ l))
    (fun _ _ _ _ => Iff.rfl) fun z hz => by
      change z ∈ range (upperFamily γ b' i) at hz
      rw [upperFamily, hi] at hz
      obtain ⟨s, rfl⟩ := hz
      exact fun hx => Set.disjoint_left.1 hb'.isCapSystem.disjoint_outer hx (hb'.mem_outer j₀ s)
  exact ⟨P.symm.trans (g.symm.poke hcan₀).symm⟩

/-- **Full stages are based**: a short segment from the collar misses the free circles. -/
theorem IsFull.exists_isBased (h : IsFull γ w b₀ b) :
    ∃ ρ, IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ := by
  obtain ⟨ρ, hρ, hd⟩ := h.isFreeSystem.exists_radius
  exact ⟨ρ, ⟨h.isFreeSystem, h.isCrossed, h.isCapBase, hρ, hd⟩, fun R hR =>
    h.disc R fun l => hR l.succ⟩

end FurtherProofs.BorderedSlides
