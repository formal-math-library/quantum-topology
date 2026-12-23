/-
Finitely many marked bundles over a foam with tetrahedral points carry instantons of index zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FinitelyMany
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.FiniteBundles

/-!
# Finitely many marked bundles over foams with tetrahedral points

Let a cobordism of foams be a cone near finitely many points.  If the data are good, then the
instantons of index zero with given limits live on finitely many marked bundles, up to isomorphism.

## Main result

* `InstantonWeb.CylinderCobordism.IsConical.exists_finset`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {N₀ : ModTwoSlice} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)}

local instance : BorelSpace M := ⟨rfl⟩

/-- **Finitely many marked bundles** with the limits `α` and `β` carry instantons of index zero. -/
theorem IsConical.exists_finset [Finite ι] (h : X.IsConical hX N₀ q e r O C 2)
    (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
    (haf : Official.IsFree a) (hbf : Official.IsFree b) (hg : X.IsGoodUpTo 0)
    (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w') :
    ∃ s : Finset (MarkedConnection X.atlas U₄ w₄),
      (∀ c ∈ s, X.left.IsAsymptotic c α (Iic (-1)) ∧ X.right.IsAsymptotic c β (Ici 2)) ∧
      (∀ c ∈ s, ∀ c' ∈ s, c.SameBundle c' → c = c') ∧
      ∀ {c}, X.left.IsAsymptotic c α (Iic (-1)) → X.right.IsAsymptotic c β (Ici 2) →
        ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c I → ∃ c' ∈ s, c'.SameBundle c := by
  refine exists_finset_of_seq fun c hα hβ hc => ?_
  obtain ⟨T, T', δ, m, m', Q, C₀, hC₀, hW, hQC, hR, hT, hT', hN, hδ, hC₀C, hQ1, hQ, hQδ, h1⟩ :=
    exists_models (ha := ha) (hb := hb) (hX := hX) h.isMarkedRegion hg hα hβ hc
  choose hr x z hz using h1
  have := Fintype.ofFinite ι
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  obtain ⟨k, n, hkn, h2⟩ := (h.isConical_bundle haf hbf hT hT' hN hδ.le m).exists_areIsomorphicAlong
    one_lt_two hC₀ hW hC₀C hQ (fun i => by rw [hQ1]; exact .of_forall fun _ => rfl) (hPC₀ := hQC) hr
      hδ hQδ (fun n => h.isConeAt (m' n).isConnection (m' n).isIsometry (m' n).isBundleMap) hz
  exact ⟨k, n, hkn, h.isMarkedRegion.sameBundle hδ.le m (m' k) (m' n) hδ.le h2⟩

end InstantonWeb.CylinderCobordism
