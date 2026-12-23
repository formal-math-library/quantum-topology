import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelNeighbourhood
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelPresentation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelRealised

/-!
# The named curves and the relations on every surface

On a closed oriented surface of genus three or more every configuration of a chain with a chain
neighbourhood has the named curves of Wajnryb's presentation, and its twists satisfy the
relations: the standard surface has both, and configurations are carried onto one another.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_homeoModEquiv_model`
* `FurtherProofs.DInvariant.Surface.Wajnryb.isRealised_and_relations`
-/

noncomputable section

open Set Function

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- The mapping class group of the surface is that of the standard surface, the twists of the
configuration going to twists of the standard configuration. -/
theorem exists_homeoModEquiv_model (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    ∃ (D : Canon.StandardSurface.TwistPairs g)
      (E : HomeoMod (Canon.StandardSurface.closedOriented g).orientation
        (∅ : Set (Canon.HandlebodyProfile.Surface g)) ≃* HomeoMod Sg.orientation (∅ : Set S)),
      ∀ i ≤ 2 * g, E (D.twist i) = T (Fin.ofNat _ i) := by
  obtain ⟨C, D', N₀, hN₀, hC, -⟩ :=
    Canon.StandardSurface.exists_isChainNeighbourhood_stdCurve hg
  obtain ⟨D⟩ := Canon.StandardSurface.exists_twistPairs (g := g) (by omega)
  set M := Canon.StandardSurface.closedOriented g
  have hstd := Canon.StandardSurface.isCurveChain_stdCurve (g := g) (by omega)
  set c₀ := update (Canon.StandardSurface.stdCurve g) 0 C
  have hc₀ : IsCurveChain fun i : Fin (2 * g) => c₀ (i + 1) := by
    simpa only [c₀, update_of_ne (Nat.succ_ne_zero _)] using hstd
  have ht : ∀ i ≤ 2 * g, IsLeftDehnTwist M.orientation (c₀ i) (D.twist i) := fun i hi => by
    rcases eq_or_ne i 0 with rfl | h
    · rw [show c₀ 0 = C from update_self _ _ _]
      exact (D.isLeftDehnTwist 0 hi).of_isotopic hC.symm
    · rw [show c₀ i = _ from update_of_ne h _ _]
      exact D.isLeftDehnTwist i hi
  obtain ⟨E, hE, -⟩ := M.exists_homeoModEquiv_configuration Sg (by omega) hc₀ hN₀ hc hN
  exact ⟨D, E, fun i hi => hE i hi (D.twist i) (T (Fin.ofNat _ i)) (ht i hi)
    (by simpa only [val_ofNat hi] using hT (Fin.ofNat _ i))⟩

/-- **The true relations.** In genus three and more every configuration has the named curves of
the presentation and its twists satisfy the relations. -/
theorem isRealised_and_relations (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    IsRealised Sg.orientation g c d (FreeGroup.lift T) ∧
      Relations g fun i => T (Fin.ofNat _ i) := by
  obtain ⟨C, D', N₀, hN₀, hC, hD'⟩ :=
    Canon.StandardSurface.exists_isChainNeighbourhood_stdCurve hg
  obtain ⟨D⟩ := Canon.StandardSurface.exists_twistPairs (g := g) (by omega)
  set M := Canon.StandardSurface.closedOriented g
  have hstd := Canon.StandardSurface.isCurveChain_stdCurve (g := g) (by omega)
  refine ⟨(D.isRealised hg).transport (Sm := M) hg hstd
    (Canon.StandardSurface.isSimpleClosedCurve_stdCurve (by omega) (Nat.zero_le _))
    (fun i hi h4 h2 => Canon.StandardSurface.disjoint_stdCurve_zero (by omega)
      (Nat.one_le_iff_ne_zero.2 hi) h4 h2)
    (Canon.StandardSurface.crossOnce_stdCurve_zero (by omega)) hN₀ hC hD' (fun i => ?_) hc hN
    (fun i => by rw [FreeGroup.lift_apply_of]; exact hT i), ?_⟩
  · show IsLeftDehnTwist (Canon.StandardSurface.leftOrientation g) _ (D.twistHom (FreeGroup.of i))
    rw [Canon.StandardSurface.TwistPairs.twistHom, FreeGroup.lift_apply_of]
    exact D.isLeftDehnTwist i (by omega)
  obtain ⟨D₁, E, hE⟩ := exists_homeoModEquiv_model Sg hg hc hN hT
  refine Relations.of_injective E.symm.toMonoidHom E.symm.injective
    ((D₁.relations hg).congr fun i hi => ?_)
  show E.symm (T _) = _
  rw [← hE i hi]
  exact E.symm_apply_apply _

end FurtherProofs.DInvariant.Surface.Wajnryb

end
