/-
Continuation maps of one pointed diagram compose.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TwoFamilies

/-!
# Continuation maps of one pointed diagram

Continuation maps between paths that are regular in low index compose up to chain homotopy.

## Main results

* `FurtherProofs.FloerNaturality.comp_joining`: continuation maps compose.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- An order of domains is a strong antichain. -/
theorem HasDomainOrder.hasStrongDomainAntichain {D : PointedDiagram} {S : Set D.Generator}
    (h : HasDomainOrder D S) : HasStrongDomainAntichain D S :=
  fun x hx y hy φ φ' f f' μ hμ hμ' hf hf' => h x hx y hy φ φ' f f' μ μ hμ hμ' hf hf' le_rfl

/-- A joining is one for data with the same metric and a smaller open set. -/
theorem IsLowRegularJoining.of_subset {D : PointedDiagram} {A A' : AnalyticData D}
    (hmet : A'.metric = A.metric) (hV : A'.nearDiagonal ⊆ A.nearDiagonal) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set D.Generator} {K : ℝ → D.target.Path D.d} {J J' : D.target.Path D.d} {T : ℝ}
    (H : IsLowRegularJoining A p S K J J' T) : IsLowRegularJoining A' p S K J J' T :=
  ⟨H.joins, fun t => A'.toNearlySymmetricData.isPath_of_subset hV (hmet ▸ H.isPath t), H.bot, H.top,
    H.members⟩

/-- A closed set of generators with an order of domains has the antichains for every flavour. -/
theorem HasDomainOrder.isDiscSetting {D : PointedDiagram} {f : Flavour} {S : Set D.Generator}
    (hord : HasDomainOrder D S) (hS : IsClassClosed D S) :
    FurtherProofs.FloerNaturality.IsDiscSetting D f S :=
  ⟨hS, hord.hasStrongDomainAntichain.hasDomainAntichain, fun _ => hord.hasStrongDomainAntichain⟩

end FurtherTheory.FloerNaturality

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {f : Flavour} {S : Set D.Generator}

/-- **Continuation maps compose** up to chain homotopy. -/
theorem comp_joining [Fact (1 ≤ (3 : ℝ≥0∞))] {A : AnalyticData D} (hk : D.k = 1) (m : Fin D.k)
    (hS : IsDiscSetting D f S) {P P' P'' : D.target.Path D.d} {K K' K'' : ℝ → D.target.Path D.d}
    {T T' T'' : ℝ} (h : IsLowRegularJoining A 3 S K P P' T)
    (h' : IsLowRegularJoining A 3 S K' P' P'' T') (h'' : IsLowRegularJoining A 3 S K'' P P'' T'') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m P S) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (setCount D m P'' S) f.levels)
      (levelMap (stripCount D m (fun s t => K' t s) S) f.levels ∘ₗ
        levelMap (stripCount D m (fun s t => K t s) S) f.levels)
      (levelMap (stripCount D m (fun s t => K'' t s) S) f.levels) := by
  obtain ⟨G, u, hG, Δ, θ, θ', S', W, hθ, hθ', hSS, hSS', hmet, hV⟩ :=
    exists_isWaveTranslate_twoFamilies A hk hS.closed
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hS' : IsDiscSetting (((twoFamilies D).addFamily hG).pair 0 2 (by decide)) f S' :=
    IsDiscSetting.of_isWaveTranslate (hij := by decide) (by decide) (by decide) hS W hθ hSS
  obtain ⟨J, h₁, h₂, hφ⟩ := exists_bijective_isTriangleMap Δ (by decide) (by decide) (by decide)
    W.swap hk hθ' hS' hSS' m
  have C := isTriangleCorner_of_isWaveTranslate Δ (by decide) (by decide) (by decide) W.swap hk hθ'
    hS' hSS' m h₁ h₂
  have hsub : ∀ {K : ℝ → D.target.Path D.d} {J J' : D.target.Path D.d} {T : ℝ},
      IsLowRegularJoining A 3 S K J J' T →
        IsLowRegularJoining (Δ.pairData 0 1 (by decide)) 3 S K J J' T :=
    IsLowRegularJoining.of_subset hmet hV
  obtain ⟨φ, hφ, hbij⟩ := hφ P (hsub h).isPath_bot h.bot
  exact C.comp_joining hp hp' hS'.strong hS.strong (hsub h).isPath_bot h.bot hφ hbij (hsub h)
    (hsub h') (hsub h'')

end FurtherProofs.FloerNaturality
