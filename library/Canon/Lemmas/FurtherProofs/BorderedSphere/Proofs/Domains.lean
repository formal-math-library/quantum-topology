/-
Periodic domains of a bordered diagram with a sphere as boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Corners
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.SurfaceSystem

/-!
# Periodic domains and the puncture

For a diagram with sphere boundary the puncture is an isolated point of the α-curves.  So the
periodic domains of the bordered diagram are those of its circles with the puncture as basepoint,
and admissibility, provincial admissibility and that of the closed diagram are the same.

## Main results

* `FurtherProofs.BorderedSphere.isAdmissible_iff`: the closed diagram.
* `FurtherProofs.BorderedSphere.isAdmissible_of_isProvinciallyAdmissible`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function HeegaardFloer BorderedFloer Manifold3

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} (H : AnalyticBorderedDiagram Z)

/-- The chart at the puncture is connected, with and without the puncture, and off the circles. -/
theorem endChart_source_spec : IsPreconnected H.endChart.source ∧
    IsPreconnected (H.endChart.source \ {H.puncture}) ∧
      H.endChart.source ⊆ ((⋃ i, range (H.alpha i)) ∪ H.betaSet)ᶜ := by
  have hc : IsPreconnected H.endChart.source := by
    rw [← H.endChart.symm_image_target_eq_source, H.endChart_spec.2.2.1]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (H.endChart_spec.2.2.1 ▸ H.endChart.continuousOn_symm)
  refine ⟨hc, Canon.isPreconnected_diff_singleton (E := ℂ) ?_ H.endChart.open_source hc _,
    fun x hx h => ?_⟩
  · rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  · rcases h with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [Set.disjoint_left.1 (H.circle_spec.2.1 i).2 hi hx,
      Set.disjoint_left.1 (H.circle_spec.1 i).2 hi hx]

/-- Off the puncture the α-set is that of the α-circles. -/
theorem mem_alphaSet_iff {x : H.Surface} (hx : x ≠ H.puncture) :
    x ∈ H.alphaSet ↔ x ∈ ⋃ i, range (H.alpha i) := by
  rw [alphaSet_eq]
  exact or_iff_right hx

variable {H}

/-- Alternating sums at a crossing do not see the puncture. -/
theorem alternatingSum_eq_zero {A A' B : Set H.Surface} {φ ψ : H.Surface → ℤ} {q : H.Surface}
    (hq : q ≠ H.puncture) (hA : ∀ x, x ≠ H.puncture → (x ∈ A ↔ x ∈ A'))
    (hφ : ∀ x ∈ univ \ (A ∪ B), ∀ y ∈ connectedComponentIn (univ \ (A ∪ B)) x, φ y = φ x)
    (hψ : ∀ x, x ≠ H.puncture → ψ x = φ x)
    (h : ∀ c, IsCrossingChart univ A' B q c → ∀ v : ZMod 4 → H.Surface,
      (∀ j, v j ∈ cornerSet c j) → ∑ j : ZMod 4, (-1) ^ j.val * ψ (v j) = 0)
    {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} (hc : IsCrossingChart univ A B q c)
    {v : ZMod 4 → H.Surface} (hv : ∀ j, v j ∈ cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * φ (v j) = 0 := by
  let f : OpenPartialHomeomorph H.Surface H.Surface :=
    .ofSet {H.puncture}ᶜ isOpen_compl_singleton
  obtain ⟨c₂, hc₂, hpoint⟩ :=
    FloerTheory.BorderedUniqueness.Stabilised.exists_crossingChart_pullback (f := f) (A := A')
      (B := B) (A' := A) (B' := B) (fun x hx => hA x hx) (fun x _ => Iff.rfl) (p := q) hq hc
  choose w hw hws hwc using hpoint
  rw [← h c₂ hc₂ w hw]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hψ _ (hws j)]
  exact congrArg (_ * ·) (hφ _ (hc.cornerSet_subset j (hwc j)) _
    ((hc.isPreconnected_cornerSet j).subset_connectedComponentIn (hwc j)
      (hc.cornerSet_subset j) (hv j)))

/-- A periodic domain of the circles is one of the bordered diagram. -/
theorem isPeriodicDomain_of_closed {φ : H.Surface → ℤ}
    (h : IsPeriodicDomain univ (⋃ i, range (H.alpha i)) H.betaSet {H.puncture} φ) :
    H.IsPeriodicDomain φ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsub : (⋃ i, range (H.alpha i)) ⊆ H.alphaSet := by
    rw [alphaSet_eq]
    exact subset_union_right
  have hmono : univ \ (H.alphaSet ∪ H.betaSet) ⊆ univ \ ((⋃ i, range (H.alpha i)) ∪ H.betaSet) :=
    sdiff_subset_sdiff_right (union_subset_union_left _ hsub)
  obtain ⟨hc, -, hoff⟩ := endChart_source_spec H
  have hreg : ∀ x ∈ univ \ (H.alphaSet ∪ H.betaSet),
      ∀ y ∈ connectedComponentIn (univ \ (H.alphaSet ∪ H.betaSet)) x, φ y = φ x :=
    fun x hx y hy => h1 x (hmono hx) y (connectedComponentIn_mono x hmono hy)
  refine ⟨hreg, fun y hy => ?_, fun q hq c hcc v hv => ?_⟩
  · have hp := H.endChart_spec.1
    rw [← compl_eq_univ_sdiff] at h1
    rw [h1 _ (hoff hp) y (hc.subset_connectedComponentIn hp hoff
      (DomainFiniteness.baseRay_subset H hy).1)]
    exact h2 _ rfl
  · have hqp : q ≠ H.puncture := fun e => (puncture_notMem H).2 (e ▸ hq.2)
    exact alternatingSum_eq_zero hqp (fun x hx => mem_alphaSet_iff H hx) hreg (fun _ _ => rfl)
      (fun c' hc' v' hv' => h3 q ⟨(mem_alphaSet_iff H hqp).1 hq.1, hq.2⟩ c' hc' v' hv') hcc hv

section

variable {n : H.Surface → ℤ} (hn : ∀ x ∈ univ \ (H.alphaSet ∪ H.betaSet),
  ∀ y ∈ connectedComponentIn (univ \ (H.alphaSet ∪ H.betaSet)) x, n y = n x)
  (h0 : ∀ y ∈ H.baseRay, n y = 0)
include hn h0

/-- A function on the regions that is zero along the direction of the basepoint vanishes near the
puncture. -/
theorem eq_zero_of_mem_source : ∀ y ∈ H.endChart.source \ {H.puncture}, n y = 0 := by
  obtain ⟨-, hc, hoff⟩ := endChart_source_spec H
  set b := H.endChart.symm ((1 / 2 : ℝ) : ℂ)
  have hb : b ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨hbs, hba⟩ := DomainFiniteness.baseRay_subset H hb
  have hsub : H.endChart.source \ {H.puncture} ⊆ univ \ (H.alphaSet ∪ H.betaSet) := fun y hy =>
    ⟨mem_univ _, fun h' => hoff hy.1 (h'.imp_left (mem_alphaSet_iff H hy.2).1)⟩
  have hbp : b ∈ H.endChart.source \ {H.puncture} :=
    ⟨hbs, fun e => hba ((alphaSet_eq H).symm ▸ .inl e)⟩
  exact fun y hy => (hn b (hsub hbp) y (hc.subset_connectedComponentIn hbp hsub hy)).trans
    (h0 b hb)

/-- Read as zero at the puncture it is a function on the regions of the circles. -/
theorem indicator_eq_on_closed_regions : ∀ x ∈ univ \ ((⋃ i, range (H.alpha i)) ∪ H.betaSet),
    ∀ y ∈ connectedComponentIn (univ \ ((⋃ i, range (H.alpha i)) ∪ H.betaSet)) x,
      ({H.puncture}ᶜ : Set H.Surface).indicator n y =
        ({H.puncture}ᶜ : Set H.Surface).indicator n x := by
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  set U : Set H.Surface := univ \ ((⋃ i, range (H.alpha i)) ∪ H.betaSet) with hU
  have hUo : IsOpen U := by
    rw [hU, ← compl_eq_univ_sdiff]
    exact ((isCompact_iUnion fun i => isCompact_range
      (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed.union
        (DomainFiniteness.isClosed_betaSet H)).isOpen_compl
  have hcompl : U \ {H.puncture} ⊆ univ \ (H.alphaSet ∪ H.betaSet) := fun y hy =>
    ⟨mem_univ _, fun h' => hy.1.2 (h'.imp_left (mem_alphaSet_iff H hy.2).1)⟩
  intro x hx y hy
  have hR := connectedComponentIn_subset U x
  have hxR := mem_connectedComponentIn hx
  have hc := Canon.isPreconnected_diff_singleton (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) hUo.connectedComponentIn
    (isPreconnected_connectedComponentIn (x := x)) H.puncture
  have hsame : ∀ z ∈ connectedComponentIn U x \ {H.puncture},
      ∀ z' ∈ connectedComponentIn U x \ {H.puncture}, n z = n z' := fun z hz z' hz' =>
    hn z' (hcompl ⟨hR hz'.1, hz'.2⟩) z
      (hc.subset_connectedComponentIn hz' (fun w hw => hcompl ⟨hR hw.1, hw.2⟩) hz)
  have hzero : H.puncture ∈ connectedComponentIn U x →
      ∀ z ∈ connectedComponentIn U x, ({H.puncture}ᶜ : Set H.Surface).indicator n z = 0 := by
    intro hp z hz
    obtain ⟨hc₀, -, hoff⟩ := endChart_source_spec H
    rw [indicator_apply_eq_zero]
    intro hzp
    set b := H.endChart.symm ((1 / 2 : ℝ) : ℂ)
    obtain ⟨hbs, hba⟩ := DomainFiniteness.baseRay_subset H (a := b) ⟨1 / 2, by norm_num, rfl⟩
    have hbp : b ≠ H.puncture := fun e => hba ((alphaSet_eq H).symm ▸ .inl e)
    have hb : b ∈ connectedComponentIn U x := by
      rw [connectedComponentIn_eq hp]
      exact hc₀.subset_connectedComponentIn H.endChart_spec.1
        (hoff.trans (compl_eq_univ_sdiff _).subset) hbs
    rw [hsame z ⟨hz, hzp⟩ b ⟨hb, hbp⟩, eq_zero_of_mem_source hn h0 b ⟨hbs, hbp⟩]
  by_cases hp : H.puncture ∈ connectedComponentIn U x
  · rw [hzero hp y hy, hzero hp x hxR]
  · have hne : ∀ z ∈ connectedComponentIn U x, z ∈ ({H.puncture}ᶜ : Set H.Surface) :=
      fun z hz e => hp (e ▸ hz)
    rw [indicator_of_mem (hne y hy), indicator_of_mem (hne x hxR)]
    exact hsame y ⟨hy, hne y hy⟩ x ⟨hxR, hne x hxR⟩

end

/-- A periodic domain of the bordered diagram, read as zero at the puncture, is one of the
circles. -/
theorem isPeriodicDomain_closed {n : H.Surface → ℤ} (h : H.IsPeriodicDomain n) :
    IsPeriodicDomain univ (⋃ i, range (H.alpha i)) H.betaSet {H.puncture}
      (({H.puncture}ᶜ : Set H.Surface).indicator n) := by
  have hreg := indicator_eq_on_closed_regions h.1 h.2.1
  refine ⟨hreg, fun y hy => indicator_of_notMem (not_not.2 hy) n, fun q hq c hcc v hv => ?_⟩
  have hqp : q ≠ H.puncture := fun e => (puncture_notMem H).2 (e ▸ hq.2)
  exact alternatingSum_eq_zero hqp (fun x hx => (mem_alphaSet_iff H hx).symm) hreg
    (fun x hx => (indicator_of_mem (s := ({H.puncture}ᶜ : Set H.Surface)) hx n).symm)
    (fun c' hc' v' hv' => h.2.2 q ⟨(mem_alphaSet_iff H hqp).2 hq.1, hq.2⟩ c' hc' v' hv') hcc hv

/-- **The closed diagram**: admissibility of the diagram is that of its circles with the puncture
as basepoint. -/
theorem isAdmissible_iff : H.IsAdmissible ↔
    IsAdmissibleDiagram univ (alphaCircle H) H.beta {H.puncture} := by
  have hα : circleSet (alphaCircle H) = ⋃ i, range (H.alpha i) :=
    (finCongr (Nat.zero_add H.alphaCount)).surjective.iUnion_comp fun i => range (H.alpha i)
  unfold IsAdmissibleDiagram
  rw [hα, show circleSet H.beta = H.betaSet from rfl]
  have hoff : ∀ y, y ≠ H.puncture → (y ∉ H.alphaSet ∪ H.betaSet ↔
      y ∈ univ \ ((⋃ i, range (H.alpha i)) ∪ H.betaSet)) := fun y hy => by
    rw [← compl_eq_univ_sdiff]
    exact not_congr (or_congr_left (mem_alphaSet_iff H hy))
  have hne : ∀ y, y ∉ H.alphaSet ∪ H.betaSet → y ≠ H.puncture := fun y hy e =>
    hy (.inl ((alphaSet_eq H).symm ▸ .inl e))
  constructor
  · intro ha φ hφ h0 y hy
    rcases eq_or_ne y H.puncture with rfl | hyp
    · exact hφ.2.1 _ rfl
    · exact ha φ (isPeriodicDomain_of_closed hφ)
        (fun z hz => h0 z ((hoff z (hne z hz)).1 hz)) y ((hoff y hyp).2 hy)
  · intro ha n hn h0 y hy
    have h := ha _ (isPeriodicDomain_closed hn) (fun z hz => ?_) y ((hoff y (hne y hy)).1 hy)
    · rwa [indicator_of_mem (show y ∈ ({H.puncture}ᶜ : Set H.Surface) from hne y hy)] at h
    · exact indicator_apply_nonneg fun hz' => h0 z ((hoff z hz').2 hz)

/-- A provincially admissible diagram with sphere boundary is admissible. -/
theorem isAdmissible_of_isProvinciallyAdmissible (h : H.IsProvinciallyAdmissible) :
    H.IsAdmissible := fun n hn h0 => h n hn (fun y hy => eq_zero_of_mem_source hn.1 hn.2.1 y
      ⟨hy.1, fun e => hy.2 ((alphaSet_eq H).symm ▸ .inl e)⟩) h0

end FurtherProofs.BorderedSphere

end
