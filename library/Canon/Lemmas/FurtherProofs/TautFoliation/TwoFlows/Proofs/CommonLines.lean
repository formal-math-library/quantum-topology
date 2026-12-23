/-
Two flows that agree with a third one near discs and lines.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.MiddleForced
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.TurningExists
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.DiscPair

/-!
# Flows that agree near discs and lines

A flow has discs across it, and lines from disc to disc.  Two flows that agree with it near the
discs and near some of these lines are a pair of flows with discs.

## Main definitions

* `RimField.FlowDiscs.HasLongReturns`: an orbit that comes from chart to chart has been far away.

## Main results

* `RimField.FlowDiscs.exists_discPair`: the pair of flows;
* `RimField.FlowDiscs.HasLongReturns.of_eqOn`: long returns of a flow that agrees with another one.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowDiscs

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

section Lines

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  {D F : FlowDiscs M N} {i j : Fin N}

/-- An orbit that comes from a chart to a chart has been at the distance `d` from its start, unless
it has not left the chart. -/
def HasLongReturns {E : Type*} [NormedAddCommGroup E] (D : FlowDiscs M N) (e : M → E) (d : ℝ) :
    Prop :=
  ∀ i j, ∀ x ∈ (D.chart i).source, ∀ t ≥ 0, D.flow t x ∈ (D.chart j).source →
    (i = j ∧ D.chart i (D.flow t x) = D.chart i x + t • EuclideanSpace.single 2 1) ∨
      ∃ s ∈ Icc 0 t, d ≤ dist (e (D.flow s x)) (e x)

theorem disc_eq_of_chart_eq (hF : F.chart = D.chart) :
    F.disc = D.disc ∧ F.openDisc = D.openDisc ∧ F.planePoint = D.planePoint := by
  refine ⟨?_, ?_, ?_⟩ <;> ext
  · simp only [disc, hF]
  · simp only [openDisc, hF]
  · simp only [planePoint, hF]

/-- Flows that agree along a line have the same line. -/
theorem IsLine.congr {x : M} {t : ℝ} (h : D.IsLine i j x t) (hF : F.chart = D.chart)
    (hflow : ∀ s ∈ Icc 0 t, F.flow s x = D.flow s x) : F.IsLine i j x t := by
  obtain ⟨hx, ht, htx, hno⟩ := h
  obtain ⟨h1, h2, -⟩ := disc_eq_of_chart_eq hF
  refine ⟨h2 ▸ hx, ht, ?_, fun s hs k => ?_⟩
  · rwa [h2, hflow t ⟨ht.le, le_rfl⟩]
  · rw [h1, hflow s ⟨hs.1.le, hs.2.le⟩]
    exact hno s hs k

/-- Flows that agree along a line from a rim have the same line. -/
theorem HasRimLine.congr {τ : ℝ} {w : ℂ} (h : D.HasRimLine τ i w) (hF : F.chart = D.chart)
    (hflow : ∀ s ∈ Icc 0 τ, F.flow s (D.planePoint i w) = D.flow s (D.planePoint i w)) :
    F.HasRimLine τ i w := by
  obtain ⟨t, ht, j, hj, hno⟩ := h
  obtain ⟨h1, h2, h3⟩ := disc_eq_of_chart_eq hF
  refine ⟨t, ht, j, ?_, fun s hs k => ?_⟩
  · rwa [h2, h3, hflow t ⟨ht.1.le, ht.2⟩]
  · rw [h1, h3, hflow s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    exact hno s hs k

end Lines

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : ℕ}

/-- A flow that agrees with another one near its charts has long returns if the other one does. -/
theorem HasLongReturns.of_eqOn {E : Type*} [NormedAddCommGroup E] {e : M → E} {X : M → Space}
    {φ : ℝ → M → M} {F : FlowDiscs M N} {d τ : ℝ} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hfar : ∀ i j, i ≠ j → ∀ x ∈ (F.chart i).source, ∀ y ∈ (F.chart j).source, d ≤ dist (e x) (e y))
    (hF : ∀ i, ∀ x ∈ (F.chart i).source, ∀ y, dist (e y) (e x) < d → F.field y = X y)
    (hleave : ∀ i, ∀ x ∈ (F.chart i).source, ∃ t ∈ Icc 0 τ, d ≤ dist (e (φ t x)) (e x))
    (hret : ∀ i, ∀ x ∈ (F.chart i).source, ∀ t, |t| ≤ τ → φ t x ∈ (F.chart i).source →
      F.chart i (φ t x) = F.chart i x + t • EuclideanSpace.single 2 1) :
    F.HasLongReturns e d := fun i j x hx t ht hxt => by
  rcases ne_or_eq i j with hij | rfl
  · exact .inr ⟨t, ⟨ht, le_rfl⟩, hfar j i hij.symm _ hxt x hx⟩
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  have heq : ∀ s ∈ Icc 0 t, F.flow s x = φ s x := fun s hs =>
    Canon.Sutured.flow_eq_of_field_eq hX F.isFlow hφ fun u hu => by
      rw [uIcc_of_le hs.1] at hu
      exact hF i x hx _ (h u ⟨hu.1, hu.2.trans hs.2⟩)
  have htτ : t ≤ τ := by
    by_contra! hlt
    obtain ⟨s, hs, hs1⟩ := hleave i x hx
    have hst : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hlt.le⟩
    exact (h s hst).not_ge (by rwa [heq s hst])
  have h1 := heq t ⟨ht, le_rfl⟩
  rw [h1] at hxt ⊢
  exact ⟨rfl, hret i x hx t (by rwa [abs_of_nonneg ht]) hxt⟩

variable [CompactSpace M]

/-- Two fields that agree with the field of a flow with discs near the discs and near lines between
them are a pair of flows with discs. -/
theorem exists_discPair (D : FlowDiscs M N) {τ : ℝ}
    (hrec : ∀ V : Set M, IsOpen V → V.Nonempty → ∀ T, ∃ x ∈ V, ∃ t ≥ T, D.flow t x ∈ V) {m : ℕ}
    (hm : m ≠ 0) (hrim : ∀ i, ∀ w : ℂ, w ^ m = 1 ∨ w ^ m = -1 →
      D.HasRimLine τ i w ∧ D.reverse.HasRimLine τ i w) {Z : Set M}
    (hZw : ∀ i, ∀ w : ℂ, w ^ m = 1 ∨ w ^ m = -1 → D.planePoint i w ∈ Z)
    (hZl : ∀ i j x t, D.IsLine i j x t → ∃ y ∈ Z, ∃ t ≤ 2 * τ, D.IsLine i j y t) {Y Y' : M → Space}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    (hY' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y' x⟩ : TangentBundle (𝓡 3) M)) {U : Set M}
    (hU : IsOpen U) (hYU : EqOn Y D.field U) (hYU' : EqOn Y' D.field U)
    (hsource : ∀ i, (D.chart i).source ⊆ U)
    (hZU : ∀ x ∈ Z, ∀ t ∈ Icc (-(2 * τ)) (2 * τ), D.flow t x ∈ U)
    (hset : ∀ B : FlowBoxes M N, B.chart = D.chart → B.halfHeight = D.halfHeight →
      B.field = Y ∨ B.field = Y' → (∀ i, B.turning i = turningFunction m 1) →
        B.Settles ∧ B.reverse.Settles) :
    ∃ P : DiscPair M N, P.discs.chart = D.chart ∧ P.discs.halfHeight = D.halfHeight ∧
      P.discs.field = Y ∧ P.partner.field = Y' := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  obtain ⟨ψ', hψ'⟩ := exists_isFlowOf hY'
  have hzero {w : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hw : w ∈ rimZeros (turningFunction m 1) σ) :
      w ^ m = 1 ∨ w ^ m = -1 := by
    rw [rimZeros_turningFunction hm norm_one hσ] at hw
    exact hσ.imp (fun h => by simpa [h] using hw) fun h => by simpa [h] using hw
  have hagree : ∀ z ∈ Z, ∀ t ∈ Icc (-(2 * τ)) (2 * τ), ψ t z = D.flow t z := fun z hz t ht => by
    refine (Canon.Sutured.flow_eq_of_field_eq hY D.isFlow hψ fun u hu =>
      (hYU (hZU z hz u ?_)).symm).symm
    rcases le_total 0 t with h2 | h2
    · rw [uIcc_of_le h2] at hu
      exact ⟨by linarith [hu.1, ht.2], hu.2.trans ht.2⟩
    · rw [uIcc_of_ge h2] at hu
      exact ⟨ht.1.trans hu.1, by linarith [hu.2, ht.1]⟩
  have hmem : ∀ z ∈ Z, ∀ t ∈ Icc (-(2 * τ)) (2 * τ), ψ t z ∈ U := fun z hz t ht =>
    (hagree z hz t ht).symm ▸ hZU z hz t ht
  have hI : ∀ s ∈ Icc 0 τ, s ∈ Icc (-(2 * τ)) (2 * τ) := fun s hs =>
    ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  let F : FlowDiscs M N :=
    { D with
      field := Y
      flow := ψ
      isFlow := hψ
      contMDiff_field := hY
      vertical := fun i x hx => by
        rw [hYU (hsource i hx)]
        exact D.vertical i x hx }
  let G : F.Partner :=
    { field := Y'
      flow := ψ'
      isFlow := hψ'
      contMDiff_field := hY'
      vertical := fun i x hx => by
        rw [hYU' (hsource i hx)]
        exact D.vertical i x hx }
  refine ⟨{
    discs := F
    partner := G
    turning := fun _ => turningFunction m 1
    common := U
    isTurning := fun _ => isTurning_turningFunction hm norm_one
    isOpen_common := hU
    source_subset := hsource
    eqOn := fun x hx => (hYU' hx).trans (hYU hx).symm
    settles := fun B hB ht => hset B (congrArg FlowDiscs.chart hB :)
      (congrArg FlowDiscs.halfHeight hB :) (.inl (congrArg FlowDiscs.field hB :)) (congrFun ht)
    settles_partner := fun B hB ht => hset B (congrArg FlowDiscs.chart hB :)
      (congrArg FlowDiscs.halfHeight hB :) (.inr (congrArg FlowDiscs.field hB :)) (congrFun ht)
    hasRimLine := fun i w hw => ⟨τ, ?_, ?_⟩
    hasRimLine_reverse := fun i w hw => ⟨τ, ?_, ?_⟩
    reflTransGen := fun i j hij => ?_ }, rfl, rfl, rfl, rfl⟩
  · exact (hrim i w (hzero (.inr rfl) hw)).1.congr rfl fun s hs =>
      hagree _ (hZw i w (hzero (.inr rfl) hw)) s (hI s hs)
  · exact fun s hs => hmem _ (hZw i w (hzero (.inr rfl) hw)) s (hI s hs)
  · refine (hrim i w (hzero (.inl rfl) hw)).2.congr rfl fun s hs => ?_
    rw [D.planePoint_reverse]
    exact hagree _ (hZw i w (hzero (.inl rfl) hw)) (-s) (neg_mem_Icc_iff.2 (by simpa using hI s hs))
  · exact fun s hs => hmem _ (hZw i w (hzero (.inl rfl) hw)) (-s)
      (neg_mem_Icc_iff.2 (by simpa using hI s hs))
  · obtain ⟨x, t, hx, hxU⟩ := hij
    have h1 : D.IsLine i j x t := hx.congr rfl fun s hs =>
      (Canon.Sutured.flow_eq_of_field_eq D.contMDiff_field hψ D.isFlow fun u hu => by
        rw [uIcc_of_le hs.1] at hu
        exact hYU (hxU u ⟨hu.1, hu.2.trans hs.2⟩)).symm
    refine Relation.ReflTransGen.mono (fun k l h => ?_) _ _ (h1.reflTransGen hrec)
    obtain ⟨y, s, h⟩ := h
    obtain ⟨y, hy, s, hs, h⟩ := hZl k l y s h
    have h2 : ∀ u ∈ Icc 0 s, u ∈ Icc (-(2 * τ)) (2 * τ) := fun u hu =>
      ⟨by linarith [hu.1, hu.2], hu.2.trans hs⟩
    exact ⟨y, s, h.congr rfl fun u hu => hagree y hy u (h2 u hu), fun u hu => hmem y hy u (h2 u hu)⟩

end FurtherProofs.TautFoliation.RimField.FlowDiscs

end
