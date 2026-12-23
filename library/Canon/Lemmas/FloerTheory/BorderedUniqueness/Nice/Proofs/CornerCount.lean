/-
The corners of a region as the darts of a region of a system of curves.
-/
import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Bridge.Proofs.Sutured.Nice.ShrinkChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Corners

/-!
# Corners are darts

A map of an open part of a surface into a surface with a system of curves carries two sets to
the curves of the two families.  Then at a crossing of the sets the quarters of any crossing
chart match the darts there, and a region has as many corners as the region of the system to
which it goes has darts at crossings in the image of the map.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.exists_quarter_dart`: quarters match darts.
* `FloerTheory.BorderedUniqueness.Nice.hasCorners_of_darts`: corners are darts.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function HeegaardFloer Manifold3 BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FloerTheory.BorderedUniqueness.Stabilised

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [TopologicalSpace Y] {m k : ℕ} {C : CurveSystem X m k}
  {o : Canon.ManifoldOrientation (𝓡 2) X} (hT : C.IsTransverse o) {f : OpenPartialHomeomorph Y X}
  {A B : Set Y} (hA : ∀ y ∈ f.source, f y ∈ C.alphaUnion ↔ y ∈ A)
  (hB : ∀ y ∈ f.source, f y ∈ C.betaUnion ↔ y ∈ B)

/-- At a crossing some crossing chart of the two families has its quarters in the regions of the
darts with their numbers. -/
theorem exists_dartQuarters (q : C.crossings) :
    ∃ c, IsCrossingChart univ C.alphaUnion C.betaUnion (q : X) c ∧
      ∀ j, cornerSet c j ⊆ C.regionSet (dartRegion hT (q, j)) := by
  set d := dartChart hT q
  obtain ⟨e, hes, het, he0, here, heim, heq⟩ := exists_planeBallChart
  set Φ : OpenPartialHomeomorph X ℂ := d.chart.trans e with hΦ
  have hΦs : Φ.source = d.chart.source := by simp [hΦ, hes]
  refine ⟨FloerAnalysis.CornerChart.onUniv Φ, ?_, fun j => ?_⟩
  · refine FloerAnalysis.CornerChart.isCrossingChart_onUniv (by simp [hΦ, het, d.target_eq])
      (hΦs ▸ d.mem_source) ?_ fun x hx => ?_
    · show e (d.chart (q : X)) = 0
      rw [(congrArg d.chart d.symm_zero).symm.trans (d.chart.right_inv (d.mem_target _)), he0]
    · rw [hΦs] at hx
      exact ⟨(d.alpha_iff x hx).trans (heim _).symm, (d.beta_iff x hx).trans (here _).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine mem_regionSet_dartRegion hT (q, j) (d.chart.map_target (d.mem_target _)) ?_
    show d.chart (d.chart.symm (e.symm w)) ∈ _
    rw [d.chart.right_inv (d.mem_target _)]
    refine (heq j _).1 ?_
    rw [e.right_inv (het ▸ sector_subset_ball j hw)]
    exact hw

include hA hB

/-- The quarters at a crossing in the source match the darts at its image, by a permutation. -/
theorem exists_quarter_dart {p : Y} (hp : p ∈ f.source) (q : C.crossings) (hq : (q : X) = f p)
    {c : OpenPartialHomeomorph (univ : Set Y) ℂ} (hc : IsCrossingChart univ A B p c) :
    ∃ π : ZMod 4 → ZMod 4, Bijective π ∧ ∀ j, ∃ v ∈ cornerSet c j, v ∈ f.source ∧
      f v ∈ C.regionSet (dartRegion hT (q, π j)) := by
  obtain ⟨c₀, hc₀, hcorner⟩ := exists_dartQuarters hT q
  rw [hq] at hc₀
  have hA' : ∀ x ∈ f.symm.source, f.symm x ∈ A ↔ x ∈ C.alphaUnion := fun x hx => by
    rw [← hA _ (f.map_target hx), f.right_inv hx]
  have hB' : ∀ x ∈ f.symm.source, f.symm x ∈ B ↔ x ∈ C.betaUnion := fun x hx => by
    rw [← hB _ (f.map_target hx), f.right_inv hx]
  -- the chart pushed forward and that of the dart
  obtain ⟨c₂, hc₂, hpoint⟩ := exists_crossingChart_pullback (f := f.symm) hA' hB'
    (f.map_source hp) (show IsCrossingChart univ A B (f.symm (f p)) c by rwa [f.left_inv hp])
  obtain ⟨r, e₁, e₂, hr, -, h₁, h₂, hsigns⟩ := FloerAnalysis.CornerChart.exists_signs hc₂ hc₀
  refine ⟨FloerAnalysis.CornerChart.quarterFlip e₁ e₂, ?_, fun j => ?_⟩
  · have key : ∀ a b : Bool, Bijective (FloerAnalysis.CornerChart.quarterFlip
        (bif a then 1 else -1) (bif b then 1 else -1)) := by decide
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    exacts [key true true, key true false, key false true, key false false]
  set j₀ := FloerAnalysis.CornerChart.quarterFlip e₁ e₂ j
  obtain ⟨z, hzj, hzr⟩ := exists_mem_sector_inter_ball j hr
  obtain ⟨hs, hre, him⟩ := hsigns z hzr
  have hw : c₀ (c₂.symm z) ∈ sector j₀ := FloerAnalysis.CornerChart.mem_sector_quarterFlip h₁ h₂
    hzj (mem_ball_zero_iff.1 (hc₀.1 ▸ c₀.map_source hs)) (hre (re_ne_zero_of_mem_sector hzj))
    (him (im_ne_zero_of_mem_sector hzj))
  obtain ⟨v, hv, hvt, hv'⟩ := hpoint j
  refine ⟨f.symm v, hv', f.map_target hvt, ?_⟩
  rw [f.right_inv hvt]
  have hsub : cornerSet c₂ j ⊆ C.complement :=
    (hc₂.cornerSet_subset j).trans_eq (compl_eq_univ_sdiff _).symm
  refine subset_regionSet_of_isPreconnected (hc₂.isPreconnected_cornerSet j) hsub
    ⟨z, hzj, rfl⟩ ?_ hv
  exact hcorner j₀ ⟨_, hw, congrArg Subtype.val (c₀.left_inv hs)⟩

/-- **A region has as many corners as its image has darts in the image of the map.** -/
theorem hasCorners_of_darts (hAB : A ∩ B ⊆ f.source) {y₀ : Y} {R : C.Region}
    (hR : ∀ y ∈ f.source, y ∈ connectedComponentIn (A ∪ B)ᶜ y₀ ↔ f y ∈ C.regionSet R)
    {n : ℕ} (hn : {d : C.Dart | dartRegion hT d = R ∧ (d.1 : X) ∈ f.target}.encard = n) :
    HasCorners A B n (connectedComponentIn (A ∪ B)ᶜ y₀) := by
  intro c hc
  have hcr : ∀ p : (A ∩ B : Set Y), f p ∈ C.crossings := fun p =>
    ⟨(hA _ (hAB p.2)).2 p.2.1, (hB _ (hAB p.2)).2 p.2.2⟩
  choose π hπ hpoint using fun p : (A ∩ B : Set Y) =>
    exists_quarter_dart hT hA hB (hAB p.2) ⟨f p, hcr p⟩ rfl (hc p)
  let ψ : (A ∩ B : Set Y) × ZMod 4 → C.Dart := fun e => (⟨f e.1, hcr e.1⟩, π e.1 e.2)
  have hψ : Injective ψ := by
    rintro ⟨p, i⟩ ⟨p', i'⟩ h
    obtain rfl : p = p' := Subtype.ext (f.injOn (hAB p.2) (hAB p'.2)
      (congrArg (fun d : C.Dart => (d.1 : X)) h))
    exact congrArg (Prod.mk p) ((hπ p).1 (congrArg Prod.snd h))
  have hiff : ∀ e : (A ∩ B : Set Y) × ZMod 4,
      cornerSet (c e.1) e.2 ⊆ connectedComponentIn (A ∪ B)ᶜ y₀ ↔ dartRegion hT (ψ e) = R := by
    rintro ⟨p, i⟩
    obtain ⟨v, hv, hvs, hv'⟩ := hpoint p i
    refine ⟨fun h => eq_of_mem_regionSet hv' ((hR v hvs).1 (h hv)), fun h => ?_⟩
    have hvR : v ∈ connectedComponentIn (A ∪ B)ᶜ y₀ := (hR v hvs).2 (h ▸ hv')
    rw [connectedComponentIn_eq hvR]
    exact ((hc p).isPreconnected_cornerSet i).subset_connectedComponentIn hv
      (((hc p).cornerSet_subset i).trans_eq (compl_eq_univ_sdiff _).symm)
  have himage : ψ '' {e : (A ∩ B : Set Y) × ZMod 4 |
      cornerSet (c e.1) e.2 ⊆ connectedComponentIn (A ∪ B)ᶜ y₀} =
        {d : C.Dart | dartRegion hT d = R ∧ (d.1 : X) ∈ f.target} := by
    ext d
    refine ⟨?_, fun ⟨hdR, hdt⟩ => ?_⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨(hiff e).1 he, f.map_source (hAB e.1.2)⟩
    · have hback := f.right_inv hdt
      have hp : f.symm d.1 ∈ A ∩ B := ⟨(hA _ (f.map_target hdt)).1 (hback.symm ▸ d.1.2.1),
        (hB _ (f.map_target hdt)).1 (hback.symm ▸ d.1.2.2)⟩
      obtain ⟨i, hi⟩ := (hπ ⟨_, hp⟩).2 d.2
      have he : ψ (⟨_, hp⟩, i) = d := Prod.ext (Subtype.ext hback) hi
      exact ⟨_, (hiff _).2 (he.symm ▸ hdR), he⟩
  rw [← hn, ← himage, hψ.injOn.encard_image]

end FloerTheory.BorderedUniqueness.Nice
