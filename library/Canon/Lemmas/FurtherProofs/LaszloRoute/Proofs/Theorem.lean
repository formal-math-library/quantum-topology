/-
Hitchin's connection is the connection of Tsuchiya, Ueno and Yamada: the conclusion.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.CovariantSections
import Canon.Lemmas.FurtherProofs.LaszloRoute.HorizontalLines
import Canon.Lemmas.FurtherProofs.LaszloRoute.Proofs.FlatBundles
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniqueness

/-!
# Hitchin's connection and the connection of the vacua

Comparisons of vacua with sections over families of markings identify theta functions with vacua.
As the Hitchin connections move the sections of horizontal vacua by numbers, the identifications
carry them to the connection of the vacua.

## Main results

* `LaszloRoute.exists_unique_isThetaIdentification`: the identifications.
* `LaszloRoute.carriesHitchinToWZW`: the connections.
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn QuantisationTheory
open FurtherProofs.LaszloSection

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}

/-- **The identification of theta functions with vacua exists and is unique up to a number.** -/
theorem exists_unique_isThetaIdentification {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {κ : Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparison Q hN h hh κ) (k : ℕ+) :
    ∃ e, Q.IsThetaIdentification hN k h hh e ∧
      (∀ s, IsSectionOf hN k h κ (vacuaForm hN k (mirrorMarking h) (e s)) s.1) ∧
      ∀ e', Q.IsThetaIdentification hN k h hh e' → ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e' s = a • e s := by
  have := (LaszloCone.hasConeCharts (d := 0) Q.two_le_genus Q.rank_pos).preconnectedSpace
    Q.two_le_genus Q.rank_pos
  have := (hasFlatVerlindeBundles hN Q).finiteDimensional k h hh
  have : NeZero N := ⟨Q.rank_pos.ne'⟩
  obtain ⟨e, he, hes⟩ := hκ.exists_isThetaIdentification k
  exact ⟨e, he, hes, fun e' he' => exists_smul_eq_of_isThetaIdentification he he' fun ρ =>
    (exists_glues Q.two_le_genus hh ρ.1).imp fun w hw => by rwa [holonomy_of_eq_value]⟩

variable {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  {e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}

/-- The vacua of theta functions that Hitchin's connection moves by numbers along a path are, up to
numbers, horizontal near each time. -/
theorem exists_isHorizontalAt_smul (hu : Q.IsProjectiveHitchinConnection k u)
    (he : ∀ h hh, Q.IsThetaIdentification hN k h hh (e h hh))
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {s : ∀ t, Q.verlindeFibre k (c t) (hc.1 t)} (hs : ∀ t, (s t).1 ≠ 0 ∧ ∃ a : ℂ, ∀ p,
      HasDerivAt (fun τ => (s τ).1 p)
        (u (c t) (markingVelocity c t) (s t).1 p + a * (s t).1 p) t) (t₀ : ℝ) :
    ∃ a : ℝ → ℂ, ∀ᶠ t in 𝓝 t₀, IsHorizontalAt hN k (fun t => mirrorMarking (c t))
      (fun τ => a τ • vacuaForm hN k (mirrorMarking (c τ)) (e (c τ) (hc.1 τ) (s τ))) t := by
  obtain ⟨W, κ, ht₀, hκ⟩ := exists_comparisonFamily Q hN hc.1 hc.2 t₀
  obtain ⟨ψ, hψ⟩ := (LaszloHitchin.movesVacua (LaszloRigidity.isRigid hN Q k)
    hu.hasHeatLaws).exists_isHorizontalAt hc hκ (fun t => ⟨(s t).2, (hs t).1⟩)
      (fun t => (hs t).2) ht₀
  have h1 : ∀ᶠ t in 𝓝 t₀, ∃ r : ℂ,
      r • vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s t)) = ψ t := by
    filter_upwards [hψ, hκ.isOpen.mem_nhds ht₀] with t ht htW
    have hW := hκ.isComparison hc.2 htW
    obtain ⟨e₁, he₁, h1, h2⟩ := exists_unique_isThetaIdentification hW k
    obtain ⟨a, ha, hae⟩ := h2 _ (he (c t) (hc.1 t))
    have h4 := (LaszloVacuum.hasVacua hW k _ (s t).2).unique
      ⟨(e₁ (s t)).2, h1 (s t)⟩ ⟨ht.2.1.1, ht.1⟩
    exact ⟨a⁻¹, by rw [← h4, hae]; exact inv_smul_smul₀ ha _⟩
  obtain ⟨a, ha⟩ := Filter.skolem.1 h1
  exact ⟨a, (hψ.and ha.eventually_nhds).mono fun t ht => ht.1.2.congr ht.2⟩

/-- **The identifications carry Hitchin's connection to the connection of the vacua.** -/
theorem carriesHitchinToWZW (hu : Q.IsProjectiveHitchinConnection k u)
    (he : ∀ h hh, Q.IsThetaIdentification hN k h hh (e h hh)) :
    CarriesHitchinToWZW Q hN k u hu e := by
  refine carriesHitchinToWZW_of (fun c hc t₀ => ?_) (fun S s hs hS c hc t₀ =>
    exists_isHorizontalAt_smul hu he hc (fun t => ?_) t₀) fun h hh x hx => ?_
  · obtain ⟨U, d, F, ht, hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (c := c) (t₀ := t₀)
      (.of_forall hc.1) (.of_forall fun t x i j => (hc.2 x i j).contDiffAt)
    exact ⟨d, F, (hF.isOpen.eventually_mem ht).mono fun t ht => hF.isFrameAt ht⟩
  · simp only [hs]
    exact ⟨(hS.1 (c t) (hc.1 t)).2, hS.2.2 c hc t⟩
  · obtain ⟨S, hS, hSh, -⟩ := (hasFlatVerlindeBundles hN Q).hasSmoothFlatSections hu.hasHeatLaws h
      hh x.1 x.2 fun h0 => hx (Subtype.ext h0)
    exact ⟨S, fun h hh => ⟨S h, (hS.1 h hh).1⟩, fun h hh => rfl, hS, Subtype.ext hSh⟩

end LaszloRoute

end
