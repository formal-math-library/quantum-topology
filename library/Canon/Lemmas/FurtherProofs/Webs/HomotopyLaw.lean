/-
The homotopy law for two good data on one cobordism of foams.
-/
import Canon.Lemmas.FurtherProofs.Webs.ChainLaw
import Canon.Lemmas.FurtherProofs.Webs.HomotopyOn
import Canon.Lemmas.FurtherProofs.Webs.PairedBundles

/-!
# The homotopy law

Two good data on one cobordism of foams, with metrics, perturbations and atlases of their own, give
maps of chains which are homotopic.  For this the marked bundles in the charts of the two atlases
are paired.

## Main result

* `InstantonWeb.CylinderCobordism.exists_homotopy_chainMap`
-/

open scoped Manifold ContDiff
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

/-- The map of chains is the sum over a family of marked bundles which are not isomorphic. -/
private theorem chainMap_eq_sum_univ [Finite b.CriticalClass] {κ : Type*} [Fintype κ]
    {s : Finset (MarkedConnection X.atlas U₄ w₄)} {c : κ → MarkedConnection X.atlas U₄ w₄}
    (hs : ∀ T, X.IsInstanton T → X.HasIndex T 0 → ∃ d ∈ s, X.IsOn d T)
    (hcs : ∀ d ∈ s, ∃ i, (c i).SameBundle d) (hc : ∀ i k, (c i).SameBundle (c k) → i = k)
    (hf : ∀ x y, Finite (X.ModuliSpace x y)) : X.chainMap = ∑ i, X.chainMapOn (c i) := by
  refine X.chainMap_eq_sum (fun T hT hT' => ?_) fun _ _ x y => ?_
  · obtain ⟨d, hd, hdT⟩ := hs T hT hT'
    obtain ⟨i, hi⟩ := hcs d hd
    have h1 := hi.trans (c'' := T.1) hdT
    exact ⟨i, ⟨Finset.mem_univ i, h1⟩, fun k hk => hc k i (.trans (c' := T.1) hk.2 h1.symm)⟩
  · have := hf x y
    infer_instance

end Sum

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  [Finite a.CriticalClass] [Finite b.CriticalClass] (haf : Official.IsFree a)
  (hbf : Official.IsFree b) (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {C : Set (Bifold X.atlas)}
  (hC : X.IsMarkedRegion C) (hM : HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold X.atlas))
  (hY : ∀ i, Convex ℝ (Y.atlas.domain i))
  (hI : ∀ x : Bifold X.atlas, ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x})
include ha hb haf hbf hX hC hM hY hI

/-- **The homotopy law** for two good data on one cobordism of foams. -/
theorem exists_homotopy_chainMap (hg : X.IsGoodUpTo 1) (hg' : Y.IsGoodUpTo 1)
    (h : X.atlas.HasLifts Y.atlas) (h' : Y.atlas.HasLifts X.atlas) :
    ∃ H, X.chainMap + Y.chainMap = H ∘ₗ a.differential + b.differential ∘ₗ H := by
  have hg₀ : X.IsGoodUpTo 0 := fun T hT d hd => hg T hT d (hd.trans zero_le_one)
  have hg₀' : Y.IsGoodUpTo 0 := fun T hT d hd => hg' T hT d (hd.trans zero_le_one)
  have hC' := hC.of_hasLifts h h'
  have hM' := BifoldAtlas.HasLifts.hasIndexStep h h' hM
  have hI' (y : Bifold Y.atlas) (hy : IsClopenOnStrata 𝓘(ℝ, Coord 4) {y}) :=
    hI y (BifoldAtlas.HasLifts.isClopenOnStrata h' h hy)
  obtain ⟨s, hs, hs'⟩ := exists_finset ha hb hX hC hM hI hg₀
  obtain ⟨t, ht, ht'⟩ := exists_finset ha hb hY hC' hM' hI' hg₀'
  have hf := (chainMap_comp_differential ha hb haf hbf hX hC hM hI hg).1
  have hf' := (chainMap_comp_differential ha hb haf hbf hY hC' hM' hI' hg').1
  obtain ⟨κ, _, c, d, hcd, hc, hd, hcs, hdt⟩ := exists_pairs h h' hX hY
    (p := fun α β => α.IsReduced ∧ β.IsReduced) (fun _ _ => id)
      (fun c hc => have ⟨α, β, hα, hβ, h1⟩ := hs c hc; ⟨α, β, ⟨hα, hβ⟩, h1⟩)
        fun d hd => have ⟨α, β, hα, hβ, h1⟩ := ht d hd; ⟨α, β, ⟨hα, hβ⟩, h1⟩
  have h1 (i) : ∃ H, X.chainMapOn (c i) + Y.chainMapOn (d i) =
      H ∘ₗ a.differential + b.differential ∘ₗ H := by
    obtain ⟨α, β, -, hα, hβ, hα', hβ', R, hcR, hdR, hRα, hRβ⟩ := hcd i
    exact exists_homotopy_chainMapOn ha hb haf hbf hX hC hM hY hI hg₀ hg₀' hcR hdR hα hβ hα' hβ' hRα
      hRβ
  choose H hH using h1
  refine ⟨∑ i, H i, ?_⟩
  rw [chainMap_eq_sum_univ hs' hcs hc hf, chainMap_eq_sum_univ ht' hdt hd hf',
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hH i, Finset.sum_add_distrib]
  exact LinearMap.ext fun x => by simp

end InstantonWeb.CylinderCobordism
