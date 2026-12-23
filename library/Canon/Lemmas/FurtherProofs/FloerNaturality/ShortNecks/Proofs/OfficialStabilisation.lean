/-
Official stabilisations on short necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialJoined
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialMap

/-!
# Stabilisations on short necks

For every small size the diagram of a stabilisation with a long neck is read on the surface of the
model of a short neck, and on this neck the chain map of the stabilisation is `x ↦ x × {c}`.

## Main results

* `FurtherProofs.FloerNaturality.exists_isShortNeck_homMk_stabilisation`: the reading, the short
  neck and the chain map.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {n n' : FloerVertex X f s} {hd : 0 < n.diagram.genus + 1 - 1}
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {h : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
  (hp : K.IsPlacedBy ε n'.diagram J' h) (hlong : IsLongNeck K ε s J')
  (N : NeckPlace (AnalyticBridge.pointed n.diagram hd))
  (hN : (N.coord.coord 0).source = K.chart.symm '' ball 0 1 ∧
    ∀ x ∈ (N.coord.coord 0).source, N.coord.coord 0 x = 4 * K.chart x)
  {N₁ : NeckPlace (AnalyticBridge.pointed n.diagram hd)} {r : ℝ}
  (hr : IsShrunkCoordinate N₁.coord N.coord r)
  {S : Set (AnalyticBridge.pointed n.diagram hd).Generator}
  (hS : ∀ x, x ∈ S ↔ ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1)

include hp hlong hN hr in
/-- **Stabilisations on short necks.**  For every small `l` the diagram of a stabilisation with a
long neck is read on the surface of the model of size `l` at a concentric disc, old circles as old
ones and new ones as those of the torus.  Its chain map is `x ↦ x × {c}` for all regular paths near
a short neck, followed by the identification of their complexes with that of the new vertex. -/
theorem exists_isShortNeck_homMk_stabilisation {U : Set AngleTorus}
    (hU : ∀ y ∈ U, 3 ≤ ‖centredLift y‖) :
    ∃ (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (B : ℝ≥0) (l₀ : ℝ), IsTorusStructure P ∧ 0 < l₀ ∧
      ∀ l < l₀, ∀ (c : BoundaryCoordinates n.diagram.Surface 1)
        (hc : IsShrunkCoordinate c N₁.coord l),
      ∃ (κ : (N₁.model hc).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface)
        (H : IsDiagramMarking (N₁.model hc) n'.diagram κ)
        (hread : ReadsGenerators n'.diagram s κ (N₁.generators hc S))
        (q : PositiveDatum (D := N₁.model hc) (N₁.generators hc S)),
        (∀ x ∉ (N.coord.coord 0).source, κ (oldMap c x) = h (K.oldPart ε x)) ∧
        (κ ∘ newMap c) '' range torusLower = h '' (K.newPart ε '' range K.lowerCircle) ∧
        (κ ∘ newMap c) '' range torusUpper = h '' (K.newPart ε '' range K.upperCircle) ∧
        IsShortNeck N₁ hc (AnalyticBridge.data n.diagram hd) n.path U B l P q.surface q.data
          q.path ∧
        ∀ {ψ : n.Chains →ₗ[ZMod 2] n'.Chains}, IsStabilisationChainMap n n' K ε J' ψ →
        ∀ (hψ : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential ψ)
          (H₀ : IsDiagramMarking (AnalyticBridge.pointed n.diagram hd) n.diagram
            (Diffeomorph.refl 𝓘(ℝ, ℂ) n.diagram.Surface ∞))
          (m : Fin (N₁.model hc).k) (hk : (N₁.model hc).k = 1)
          (hS' : IsClassClosed (N₁.model hc) (N₁.generators hc S))
          (hord : HasDomainOrder (N₁.model hc) (N₁.generators hc S)),
          ∀ᶠ p : LowPath q.data 3 (N₁.generators hc S) q.surface in q.near, ∃ hσ,
            VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') ψ hψ ≫
                (H.vertexIso hread m).hom =
              (H₀.vertexIso (n := n) (readsGenerators_refl hS) (0 : Fin 1)).hom ≫
                VariableComplex.homMk (C := lowComplex (D := AnalyticBridge.pointed n.diagram hd)
                  (0 : Fin 1) f S H₀.surface (H₀.vertexDatum S).2.1)
                  (C' := lowComplex m f (N₁.generators hc S) q.surface p.1) (neckMap N₁ hc S f)
                    hσ ≫
                (transport (D := N₁.model hc) m f hk hS' hord
                  (⟨q.data, p⟩ : PathDatum (N₁.generators hc S) q.surface)
                  (H.vertexDatum (N₁.generators hc S))).hom := by
  obtain ⟨P, B, l₀, hP, hl₀, hl⟩ := exists_isJoined_official K N hN hr hS ε (fun ε' hε' => by
    obtain ⟨η, hη, hdiscs⟩ := hlong.2.2 ε' ε'.2.1 hε'
    obtain rfl := Subtype.ext hη
    exact fun x' ⟨x, hx, hxx⟩ y' ⟨y, hy, hyy⟩ => (hdiscs x hx y hy x' y' hxx hyy).2.1) hU
  refine ⟨P, B, l₀, hP, hl₀, fun l hll c hc₁ => ?_⟩
  obtain ⟨φ, ho, p, q, hpX, hpJ, hold, hlower, hupper, hq, hj⟩ := hl l hll c hc₁
  have hc := isShrunkCoordinate_trans hr hc₁
  obtain ⟨κ, hκ, H⟩ := exists_isDiagramMarking_of_isPlacedBy hp hc ho hold hlower hupper
  have hcopy : IsCopy (H.path J') p.path := by
    obtain ⟨X', A, Q, h1, h2⟩ := p
    obtain rfl : X' = _ := hpX
    obtain rfl := eq_of_heq hpJ
    exact isCopy_of_isPlacedBy hp hc hκ H ho
  refine ⟨κ, H, readsGenerators_of_isPlacedBy hp hc hold hlower hupper hS hκ H, q,
    fun x hx => (hκ _).trans (congrArg h (hold x hx)), ?_, ?_, hq,
    fun hψ hψ' H₀ m hk hS' hord => homMk_stabilisation hp hlong hc hold hlower hupper hS hκ H hj
      hcopy hψ hψ' H₀ m hk hS' hord⟩
  · rw [← hlower, ← image_comp]
    exact congrArg (· '' range torusLower) (funext fun y => hκ _)
  · rw [← hupper, ← image_comp]
    exact congrArg (· '' range torusUpper) (funext fun y => hκ _)

end FurtherProofs.FloerNaturality

end
