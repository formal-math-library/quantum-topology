/-
The sectors at the puncture on the map of a stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Niceness
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.CollarChart
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.PositiveQuarters
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageDomains

/-!
# Sectors on the map of a stage

At the end of an arc the collar separates the two sectors beside the end from two quadrants on the
side of the cap.  So a domain of the bordered diagram of a based stage has its value in a sector at
a dart there.

## Main definitions

* `FurtherProofs.BorderedNice.IsSectorDart`: the darts of a sector.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_isSectorDart`: each sector has a dart.
* `FurtherProofs.BorderedNice.IsBased.dartValue_of_isSectorDart`: the value there.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3 FloerAnalysis FloerTheory.BorderedPairing
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}

/-- A dart of the sector `j` at the puncture: at the crossing of the collar with the ray of an end
beside the sector, with the parity of the sector there.  The opposite quadrant has the same parity,
and one of the two is on the side of the cap, so marked; if the dart is marked, both are. -/
def IsSectorDart (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (j : Fin (4 * k + 1)) (d : (stageSystem γ b w).Dart) : Prop :=
  ∃ q : Fin (4 * k), (d.1 : Capped C H) = collar C H (Circle.exp (H.angle q)) ∧
    j = cond (G.toSquareMap.parity d) q.succ q.castSucc ∧
    (G.toSquareMap.marked d → G.toSquareMap.marked (G.toSquareMap.fA (G.toSquareMap.fB d)))

/-- Two darts of one parity at one crossing are equal or opposite. -/
theorem eq_or_opposite (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {d d' : (stageSystem γ b w).Dart} (hp : d.1 = d'.1)
    (hpar : G.toSquareMap.parity d' = G.toSquareMap.parity d) :
    d' = d ∨ d' = G.toSquareMap.fA (G.toSquareMap.fB d) := by
  rcases (atCrossing_iff G).2 hp with e | e | e | e
  · exact .inl e
  · rw [e, G.toSquareMap.parity_fA] at hpar
    exact absurd hpar (Bool.not_ne_self _)
  · rw [e, G.toSquareMap.parity_fB] at hpar
    exact absurd hpar (Bool.not_ne_self _)
  · exact .inr e

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)

/-- The regions of the diagram go into regions of the stage. -/
theorem side_mem_regionSet_iff {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    {a a' : h.isFreeSystem.bordered.Surface}
    (ha : a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)
    (ha' : a' ∈ connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a) :
    h.side a' ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R ↔
      h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
  have hoff := connectedComponentIn_subset
    (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a
  have hpre := isPreconnected_connectedComponentIn.image h.side (h.side.continuousOn.mono
    fun y hy => h.ne_puncture (hoff hy) : ContinuousOn h.side (connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a))
  have hsub : h.side '' connectedComponentIn
      (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a ⊆
        (stageSystem γ b (stageBase C H ρ w)).complement := by
    rintro _ ⟨y, hy, rfl⟩
    exact (h.side_mem_complement_iff (h.ne_puncture (hoff hy))).2 (hoff hy)
  have hmem := mem_image_of_mem h.side (mem_connectedComponentIn (show a ∈
    (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ from ha))
  exact ⟨fun hR => subset_regionSet_of_isPreconnected hpre hsub (mem_image_of_mem _ ha') hR hmem,
    fun hR => subset_regionSet_of_isPreconnected hpre hsub hmem hR (mem_image_of_mem _ ha')⟩

/-- A region with a point of a sector close to the puncture contains the sector. -/
theorem side_sectorPoint_mem {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    {j : Fin (4 * k + 1)} {t θ : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hθ : InSector H.angle j θ)
    (hR : h.side (H.endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
      (stageSystem γ b (stageBase C H ρ w)).regionSet R) :
    h.side (h.isFreeSystem.bordered.sectorPoint j) ∈
      (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
  classical
  have hs : (h.isFreeSystem.bordered.endChart.symm (((2 * t : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I)) : H.Surface) =
        H.endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    refine (H.shrunkChart_symm_apply (r := 1 / 2) (by norm_num) _).trans (congrArg _ ?_)
    push_cast
    ring
  have he := (apply_inSector h.isFreeSystem.bordered (j := j) (r := 2 * t) (θ := θ)
    (n := fun a => if h.side a ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R then 1 else 0)
    (fun a ha a' ha' => if_congr (h.side_mem_regionSet_iff ha ha') rfl rfl)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hθ).2
  by_contra hno
  rw [if_neg hno, if_pos (hs ▸ hR)] at he
  exact one_ne_zero he

/-- At the end of an arc the collar has for each parity a quadrant in a sector and an opposite one
on the side of the cap. -/
theorem exists_collar_dart (q : Fin (4 * k)) (v : Bool) :
    ∃ d : (stageSystem γ b (stageBase C H ρ w)).Dart,
      (d.1 : Capped C H) = collar C H (Circle.exp (H.angle q)) ∧ G.toSquareMap.parity d = v ∧
      h.side (h.isFreeSystem.bordered.sectorPoint (cond v q.succ q.castSucc)) ∈
        (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d) ∧
      ¬ (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse
        (G.toSquareMap.fA (G.toSquareMap.fB d))) ⊆ outer C H := by
  have hγ := h.isFreeSystem.isCapSystem
  obtain ⟨Ψ, hΨ, hax, ⟨t₀, ht₀, θ₀, hθ₀, hm₀⟩, ⟨y₁, hy₁, hm₁⟩, ⟨y₂, hy₂, hm₂⟩,
      t₃, ht₃, θ₃, hθ₃, hm₃⟩ :=
    BorderedRigid.exists_collar_chart_of_isClosed h.sideRadius_mem hγ (B := ⋃ j, range (b j))
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (h.isFreeSystem.isSmoothEmbedding j).isEmbedding.continuous).isClosed)
      (iUnion_subset fun j => range_subset_iff.2 (h.isFreeSystem.mem_outer j)) q one_half_pos
  set p : (stageSystem γ b (stageBase C H ρ w)).crossings :=
    ⟨_, collar_end_mem_crossings hγ (stageBase C H ρ w) q⟩ with hp
  obtain ⟨Ψ₀, hΨ₀, hax₀, hq₀⟩ := exists_straightening_crossingChart (F := cappedFrame C H)
    (dartChart G.isTransverse p)
  have hax' : ∀ z ∈ Ψ.source,
      (z ∈ (stageSystem γ b (stageBase C H ρ w)).alphaUnion ↔ (Ψ z).im = 0) ∧
      (z ∈ (stageSystem γ b (stageBase C H ρ w)).betaUnion ↔ (Ψ z).re = 0) := by
    rwa [alphaUnion_stageSystem, betaUnion_stageSystem]
  have key : ∀ j : ZMod 4, ∃ i : ZMod 4, (i = j ∨ i = j + 2) ∧
      cornerSet (CornerChart.onUniv Ψ) j ⊆ (stageSystem γ b (stageBase C H ρ w)).regionSet
        (dartRegion G.isTransverse (p, i)) := by
    intro j
    obtain ⟨i, hi, x, hx, hx₀⟩ := exists_quarter_inter hΨ hΨ₀ hax' hax₀ j
    obtain ⟨hxs, hxq⟩ := hq₀ i x hx₀
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax'
    exact ⟨i, hi, subset_regionSet_of_isPreconnected (hc.isPreconnected_cornerSet j)
      (fun z hz => (hc.cornerSet_subset j hz).2) hx
      (mem_regionSet_dartRegion G.isTransverse (p, i) hxs hxq)⟩
  -- a quadrant in a sector and one of the same parity on the side of the cap are opposite
  have hopp : ∀ {i i' : ZMod 4} {j : Fin (4 * k + 1)} {y : Capped C H},
      h.side (h.isFreeSystem.bordered.sectorPoint j) ∈
        (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse (p, i)) →
      y ∉ outer C H → y ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet
        (dartRegion G.isTransverse (p, i')) → i' = i ∨ i' = i + 2 →
      ¬ (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse
        (G.toSquareMap.fA (G.toSquareMap.fB (p, i)))) ⊆ outer C H := by
    intro i i' j y hx hy hyi hii ho
    have hxo := h.side.map_source (h.ne_puncture (h.isFreeSystem.bordered.sectorPoint_notMem j))
    rcases hii with rfl | rfl
    · exact hy (regionSet_subset_outer hγ hx hxo hyi)
    · have hf : ∀ i : ZMod 4, flipSide true (flipSide false i) = (i + 2 : ZMod 4) := by decide
      refine hy (ho ?_)
      rwa [show G.toSquareMap.fA (G.toSquareMap.fB (p, i)) = (p, (i + 2 : ZMod 4)) from
        congrArg (Prod.mk p) (hf i)]
  have hpar : ∀ i : ZMod 4, G.toSquareMap.parity (p, i) = decide (i.val % 2 = 1) := fun _ => rfl
  cases v
  · obtain ⟨i, hi, hsub⟩ := key 0
    obtain ⟨i', hi', hsub'⟩ := key 2
    have hmem := h.side_sectorPoint_mem ht₀ hθ₀ (hsub hm₀)
    refine ⟨(p, i), rfl, ?_, hmem, hopp hmem hy₂ (hsub' hm₂) ?_⟩
    · rcases hi with rfl | rfl <;> exact (hpar _).trans (by decide)
    · rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> decide
  · obtain ⟨i, hi, hsub⟩ := key 3
    obtain ⟨i', hi', hsub'⟩ := key 1
    have hmem := h.side_sectorPoint_mem ht₃ hθ₃ (hsub hm₃)
    refine ⟨(p, i), rfl, ?_, hmem, hopp hmem hy₁ (hsub' hm₁) ?_⟩
    · rcases hi with rfl | rfl <;> exact (hpar _).trans (by decide)
    · rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> decide

include h in
/-- A dart of a region that is not on the side of the diagram is marked. -/
theorem marked_of_not_subset {d : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hd : ¬ (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse d) ⊆
      outer C H) : G.toSquareMap.marked d := by
  by_contra hm
  exact hd ((h.regionSet_subset_workSet fun l hl => hm ⟨l, hl⟩).trans sdiff_subset)

include h in
/-- **Each sector has a dart.** -/
theorem exists_isSectorDart (j : Fin (4 * k + 1)) : ∃ d, IsSectorDart G j d := by
  obtain ⟨q, v, rfl⟩ : ∃ (q : Fin (4 * k)) (v : Bool), j = cond v q.succ q.castSucc := by
    have hk := h.isFreeSystem.isCapSystem.pos
    by_cases hj : (j : ℕ) < 4 * k
    · exact ⟨⟨j, hj⟩, false, rfl⟩
    · exact ⟨⟨4 * k - 1, by omega⟩, true, Fin.ext (by simp; omega)⟩
  obtain ⟨d, hp, rfl, -, hcap⟩ := h.exists_collar_dart G q v
  exact ⟨d, q, hp, rfl, fun _ => h.marked_of_not_subset G hcap⟩

omit h in
/-- The darts of a sector are off the free crossings. -/
theorem notMem_outer_of_isSectorDart {j : Fin (4 * k + 1)}
    {d : (stageSystem γ b (stageBase C H ρ w)).Dart} (hd : IsSectorDart G j d) :
    (d.1 : Capped C H) ∉ outer C H := by
  obtain ⟨q, hp, -⟩ := hd
  exact hp ▸ collar_notMem_outer C H _

/-- **The value in a sector** of a function on the regions that vanishes at the basepoint. -/
theorem dartValue_of_isSectorDart {f : h.isFreeSystem.bordered.Surface → ℤ}
    (hf : ∀ a ∉ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet,
      ∀ b' ∈ connectedComponentIn
        (h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet)ᶜ a, f b' = f a)
    (hbase : ∀ a ∈ h.isFreeSystem.bordered.baseRay, f a = 0) {j : Fin (4 * k + 1)}
    {d : (stageSystem γ b (stageBase C H ρ w)).Dart} (hd : IsSectorDart G j d) :
    h.dartValue G f d = f (h.isFreeSystem.bordered.sectorPoint j) := by
  obtain ⟨q, hp, rfl, hm⟩ := hd
  obtain ⟨d', hp', hpar, hmem, hcap⟩ := h.exists_collar_dart G q (G.toSquareMap.parity d)
  have hval := (h.dartValue_eq G hf hmem).trans (h.sideValue_side f
    (h.ne_puncture (h.isFreeSystem.bordered.sectorPoint_notMem _)))
  rcases eq_or_opposite G (Subtype.ext (hp'.trans hp.symm)) hpar.symm with rfl | hdd
  · exact hval
  · have hmd := h.marked_of_not_subset G (hdd ▸ hcap)
    have hdd' : G.toSquareMap.fA (G.toSquareMap.fB d) = d' := by
      rw [hdd, ← G.toSquareMap.fA_fB, G.toSquareMap.fA_fA, G.toSquareMap.fB_fB]
    rw [h.dartValue_of_marked G hf hbase hmd, ← hval,
      h.dartValue_of_marked G hf hbase (hdd' ▸ hm hmd)]

end IsBased

end FurtherProofs.BorderedNice
