/-
The homotopy law for two good data on one cobordism of foams with tetrahedral points.
-/
import Canon.Lemmas.FurtherProofs.Webs.ConicalChainLaw
import Canon.Lemmas.FurtherProofs.Webs.HomotopyTotals

/-!
# The homotopy law for cobordisms of foams with tetrahedral points

Two good data on one cobordism of foams have atlases, metrics and perturbations of their own.  If
their bifolds are isomorphic off the points at which the foam is a cone, then their maps of chains
are homotopic.

## Main result

* `InstantonWeb.CylinderCobordism.IsConical.exists_homotopy_chainMap`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

open OrbifoldSpace

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hY : ∀ i, Convex ℝ (Y.atlas.domain i)}
  {ι : Type} [Fintype ι] {N₀ : ModTwoSlice} [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)]
  {s₀ : Finset (Move (𝓡 3) N₀.datum.Slice)} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)} {q' : ι → Bifold Y.atlas}
  {e' : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r' : ι → ℝ}
  {O' : Opens (Bifold Y.atlas)}

local instance : BorelSpace M := ⟨rfl⟩

/-- **The homotopy law** for two good data on foams which are the same off their tetrahedral
points. -/
theorem IsConical.exists_homotopy_chainMap [Finite a.CriticalClass] [Finite b.CriticalClass]
    (hXc : X.IsConical hX N₀ q e r O C 2)
    (hYc : Y.IsConical hY N₀ q' e' r' O' (identity Y.atlas X.atlas ⁻¹' C) 2)
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) N₀.datum.Slice)) s₀)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (haf : Official.IsFree a) (hbf : Official.IsFree b) (hg : X.IsGoodUpTo 0) (hg' : Y.IsGoodUpTo 0)
    (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
    (hq : ∀ i, identity Y.atlas X.atlas (q' i) = q i)
    (hp : ∀ {α β}, α.IsReduced → β.IsReduced → ∀ {c}, X.left.IsAsymptotic c α (Iic (-1)) →
      X.right.IsAsymptotic c β (Ici 2) → ∃ d, ArePartners ha hb hX hY O' α β c d)
    (hp' : ∀ {α β}, α.IsReduced → β.IsReduced → ∀ {d}, Y.left.IsAsymptotic d α (Iic (-1)) →
      Y.right.IsAsymptotic d β (Ici 2) → ∃ c, ArePartners ha hb hX hY O' α β c d) :
    ∃ H, X.chainMap + Y.chainMap = H ∘ₗ a.differential + b.differential ∘ₗ H := by
  obtain ⟨A, hA⟩ := a.exists_finset_sameBundle
  obtain ⟨B, hB⟩ := b.exists_finset_sameBundle
  choose s hs hs' hsI using hXc.exists_finset ha hb haf hbf hg
  choose t ht ht' htI using hYc.exists_finset ha hb haf hbf hg'
  choose f hf using fun (α : A) (β : B) (c : s α β) =>
    hp (hA.1 α α.2) (hB.1 β β.2) (hs α β c c.2).1 (hs α β c c.2).2
  choose g hg'' using fun (α : A) (β : B) (d : t α β) =>
    hp' (hA.1 α α.2) (hB.1 β β.2) (ht α β d d.2).1 (ht α β d d.2).2
  have hc (α : A) (β : B) (i k : s α β) (h : i.1.SameBundle k) : i = k :=
    Subtype.ext (hs' α β i i.2 k k.2 h)
  have hd (α : A) (β : B) (i k : t α β) (h : i.1.SameBundle k) : i = k :=
    Subtype.ext (ht' α β i i.2 k k.2 h)
  have hI (α : A) (β : B) {c₁} (hα : X.left.IsAsymptotic c₁ α.1 (Iic (-1)))
      (hβ : X.right.IsAsymptotic c₁ β.1 (Ici 2)) {I} (h1 : X.IsInstanton I) (h2 : X.HasIndex I 0)
      (h3 : X.IsOn c₁ I) : ∃ i : s α β, i.1.SameBundle c₁ :=
    have ⟨c', hc', h4⟩ := hsI α β hα hβ h1 h2 h3
    ⟨⟨c', hc'⟩, h4⟩
  have hI' (α : A) (β : B) {d₁} (hα : Y.left.IsAsymptotic d₁ α.1 (Iic (-1)))
      (hβ : Y.right.IsAsymptotic d₁ β.1 (Ici 2)) {I} (h1 : Y.IsInstanton I) (h2 : Y.HasIndex I 0)
      (h3 : Y.IsOn d₁ I) : ∃ i : t α β, i.1.SameBundle d₁ :=
    have ⟨d', hd', h4⟩ := htI α β hα hβ h1 h2 h3
    ⟨⟨d', hd'⟩, h4⟩
  choose H hH using fun (α : A) (β : B) => exists_homotopy_sum (α := α.1) (β := β.1) hs₀ haf hbf hXc
    hYc hN₀ hq hg hg' (c := Sum.elim (fun i : s α β => i.1) (g α β))
      (d := Sum.elim (f α β) fun i : t α β => i.1) (Sum.rec (hf α β) (hg'' α β)) (hc α β) (hd α β)
        (hI α β) (hI' α β)
  refine ⟨∑ α, ∑ β, H α β, ?_⟩
  rw [(chainMap_eq_sum_sum ha hb hX hA hB (c := fun α β (i : s α β) => i.1)
      (fun α β i => hs α β i i.2) hc hI fun α β i =>
        hXc.finite_onBundle haf hbf hg ha hb (hs α β i i.2).1 (hs α β i i.2).2).2,
    (chainMap_eq_sum_sum ha hb hY hA hB (c := fun α β (i : t α β) => i.1)
      (fun α β i => ht α β i i.2) hd hI' fun α β i =>
        hYc.finite_onBundle haf hbf hg' ha hb (ht α β i i.2).1 (ht α β i i.2).2).2]
  simp_rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hH α β).trans ?_
  exact LinearMap.ext fun x => by simp [Finset.sum_add_distrib]

end InstantonWeb.CylinderCobordism
