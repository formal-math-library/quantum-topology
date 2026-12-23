/-
Cocycles of a level of a height flow, extended along the orbits.
-/
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Extending a cocycle from a level along the orbits

Below a level of a height flow a point either reaches the level, or it is near such points only
with crossing points near the traces of the zeros that lie above it, the points of the level whose
orbits descend to these zeros.  So a local cocycle of the level with a potential on a compact set
that contains the traces extends to any set below the level over whose points the zeros are
finitely many: it is pulled back by the crossing point where there is one and is trivial
elsewhere.

## Main results

* `Sutured.IsHeightFlow.eventually_levelPoint_mem_of_zeros`: the crossing points near a point
  that does not reach the level.
* `Sutured.IsHeightFlow.exists_levelExtension`: the extended cocycle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology FloerAnalysis

noncomputable section

namespace Sutured.IsHeightFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  (h : IsHeightFlow v g Θ)

include h

/-- Near a point below the level whose orbit never reaches it, the crossing points are in any
open set that contains the traces of the zeros above the height `b`. -/
theorem eventually_levelPoint_mem_of_zeros (hne : ∀ q, g q = 0 → v q ≠ 0) {y₀ : M} {b : ℝ}
    (hy₀ : g y₀ ≤ 0) (hb : b < g y₀) (hfin : {p | v p = 0 ∧ g p ∈ Icc b 0}.Finite)
    (hno : ¬∃ t, g (Θ t y₀) = 0) {O : Set M} (hO : IsOpen O)
    (hmem : ∀ q p, g q = 0 → v p = 0 → g p ∈ Icc b 0 →
      Tendsto (fun t => Θ t q) atBot (𝓝 p) → q ∈ O) :
    ∀ᶠ y in 𝓝 y₀, (∃ t, g (Θ t y) = 0) → levelPoint g Θ 0 y ∈ O := by
  have hgc := h.contMDiff_height.continuous
  set A := {q | g q = 0} ∩ Oᶜ
  have hA : IsCompact A := ((isClosed_eq hgc continuous_const).inter hO.isClosed_compl).isCompact
  -- outside `O` the orbits of the level descend to the height `b` in bounded time
  have hdown : ∀ q ∈ A, ∃ t, g (Θ t q) = b := fun q ⟨(hq : g q = 0), hqO⟩ => by
    rcases h.exists_time_or_tendsto_atBot (hne q hq) (c := b) (by linarith)
      (by rwa [hq]) with h' | ⟨p, hp, hpI, hlim⟩
    · exact h'
    · exact absurd (hmem q p hq hp (hq ▸ hpI) hlim) hqO
  obtain ⟨m, hm⟩ := hA.bddBelow_image (f := levelTime g Θ b) fun q hq =>
    (h.continuousAt_levelTime (hne q hq.1) (hdown q hq)).continuousWithinAt
  by_contra hnot
  have hfreq : ∃ᶠ y in 𝓝 y₀, 0 ≤ g (Θ (-m) y) := by
    refine ((not_eventually.1 hnot).and_eventually
      ((hgc.tendsto y₀).eventually (eventually_gt_nhds hb))).mono fun y ⟨hy, hby⟩ => ?_
    obtain ⟨hR, hyO⟩ := Classical.not_imp.1 hy
    set s := levelTime g Θ 0 y
    set q := Θ s y with hq
    have hqA : q ∈ A := ⟨apply_levelTime hR, hyO⟩
    have hb' : g (Θ (levelTime g Θ b q) q) = b := apply_levelTime (hdown q hqA)
    have hlt : levelTime g Θ b q < -s := lt_of_not_ge fun hle => by
      have h1 := h.monotone_height q hle
      simp only [hq, h.flow_neg_flow] at h1
      linarith
    have hs : s ≤ -m := by linarith [hm ⟨q, hqA, rfl⟩]
    exact (apply_levelTime hR).ge.trans (h.monotone_height y hs)
  have h0 : (0 : ℝ) ≤ g (Θ (-m) y₀) :=
    (isClosed_le continuous_const (hgc.comp (h.continuous_time (-m)))).mem_of_frequently_of_tendsto
      hfreq tendsto_id
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := -m)
    (hgc.comp (h.continuous_orbit y₀)).continuousOn
    (mem_uIcc_of_le (by simpa [h.map_zero] using hy₀) h0)
  exact hno ⟨t, ht⟩

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- **The extension.**  A local cocycle of the level with a potential on a compact set containing
the traces is, after a change by a potential, the restriction of one on `Y`. -/
theorem exists_levelExtension {e : X → M} (he : IsEmbedding e) (hr : range e = {q | g q = 0})
    (hne : ∀ q, g q = 0 → v q ≠ 0) {φ : X → X → G} (hφ : IsLocalCocycle φ) {K : Set X}
    (hK : IsCompact K) (hφK : Killed φ K) {Y : Set M} (hXY : ∀ x, e x ∈ Y)
    (hY : ∀ y ∈ Y, g y ≤ 0 ∧ ∃ b < g y, {p | v p = 0 ∧ g p ∈ Icc b 0}.Finite ∧
      ∀ q p, g q = 0 → v p = 0 → g p ∈ Icc b 0 → Tendsto (fun t => Θ t q) atBot (𝓝 p) →
        q ∈ e '' K) :
    ∃ (ψ : Y → Y → G) (u : X → G), IsLocalCocycle ψ ∧
      ∀ x y, ψ ⟨e x, hXY x⟩ ⟨e y, hXY y⟩ = (u x)⁻¹ * φ x y * u y := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ _ => 1, fun _ => 1,
      ⟨fun _ => rfl, fun _ => by simp⟩, fun x => isEmptyElim x⟩
  have := he.isInducing.regularSpace
  obtain ⟨N, hN, hKN, u, hu⟩ := hφK.exists_isOpen hφ hK
  set φ' : X → X → G := fun x y => (u x)⁻¹ * φ x y * u y
  have hφ' : IsLocalCocycle φ' := ⟨fun x => by simp [φ', hφ.self], fun x =>
    (hφ.trans x).mono fun y hy => hy.mono fun z hz => by simp [φ', hz, mul_assoc]⟩
  obtain ⟨O, hO, hON⟩ := he.isInducing.isOpen_iff.1 hN
  let R : Y → Prop := fun y => ∃ t, g (Θ t y) = 0
  let ρ : Y → X := fun y => invFun e (levelPoint g Θ 0 y)
  have hρ : ∀ y, R y → e (ρ y) = levelPoint g Θ 0 y := fun y hy => invFun_eq
    (show levelPoint g Θ 0 y ∈ range e from hr.symm.subset (height_levelPoint hy))
  have hnz : ∀ y, R y → v (y : M) ≠ 0 := fun y ⟨t, ht⟩ h0 =>
    hne _ (by rwa [h.flow_of_eq_zero h0] at ht) h0
  have hopen : ∀ y, R y → ∀ᶠ y' in 𝓝 y, R y' := fun y hy =>
    ((continuous_subtype_val.tendsto y).eventually
      (h.eventually_levelTime_mem (hnz y hy) hy one_pos)).mono fun _ hy' => hy'.1
  have hρc : ∀ y, R y → Tendsto ρ (𝓝 y) (𝓝 (ρ y)) := fun y hy => by
    rw [he.tendsto_nhds_iff, hρ y hy]
    refine ((h.continuousAt_flow_levelTime (hnz y hy) hy).tendsto.comp
      (continuous_subtype_val.tendsto y)).congr' ?_
    exact (hopen y hy).mono fun y' hy' => (hρ y' hy').symm
  let ψ : Y → Y → G := fun y y' => if R y ∧ R y' then φ' (ρ y) (ρ y') else 1
  refine ⟨ψ, u, ⟨fun y => ?_, fun y => ?_⟩, fun x y => ?_⟩
  · by_cases hy : R y <;> simp [ψ, hy, hφ'.self]
  · by_cases hy : R y
    · filter_upwards [hopen y hy, (hρc y hy).eventually (hφ'.trans (ρ y))] with y' hy' htr
      filter_upwards [hopen y' hy', (hρc y' hy').eventually htr] with y'' hy'' htr'
      simpa [ψ, hy, hy', hy''] using htr'
    · obtain ⟨hy0, b, hb, hfin, hmem⟩ := hY y y.2
      have hnear : ∀ᶠ y' in 𝓝 y, R y' → levelPoint g Θ 0 y' ∈ O :=
        (continuous_subtype_val.tendsto y).eventually <|
          h.eventually_levelPoint_mem_of_zeros hne hy0 hb hfin hy hO fun q p h1 h2 h3 h4 => by
            obtain ⟨x, hx, rfl⟩ := hmem q p h1 h2 h3 h4
            exact hON.symm.subset (hKN hx)
      filter_upwards [hnear] with y' hy'O
      by_cases hy' : R y'
      · have hρN : ρ y' ∈ N := by
          rw [← hON]
          show e (ρ y') ∈ O
          rw [hρ y' hy']
          exact hy'O hy'
        filter_upwards [hopen y' hy', (hρc y' hy').eventually (hu _ hρN)] with y'' hy'' h2
        simp [ψ, φ', hy, hy', hy'', h2, mul_assoc]
      · exact Eventually.of_forall fun _ => by simp [ψ, hy, hy']
  · have hlev : ∀ x, R ⟨e x, hXY x⟩ ∧ ρ ⟨e x, hXY x⟩ = x := fun x => by
      have hx : g (e x) = 0 := hr.subset (mem_range_self x)
      have hR : R ⟨e x, hXY x⟩ := ⟨0, by rw [h.map_zero]; exact hx⟩
      refine ⟨hR, he.injective ((hρ _ hR).trans ?_)⟩
      exact h.levelPoint_self (hnz _ hR) hx
    simp only [ψ, (hlev x).1, (hlev y).1, (hlev x).2, (hlev y).2, and_self, if_true, φ']

end Sutured.IsHeightFlow

end
