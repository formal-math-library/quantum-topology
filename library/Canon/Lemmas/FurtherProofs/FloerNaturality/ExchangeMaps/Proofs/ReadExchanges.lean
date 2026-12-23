/-
Exchanges of handlebodies, read on the surface of a diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ReadFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeTops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.RelatedTops

/-!
# Exchanges of handlebodies on a diagram

Let a based surface be read on a Riemann surface. Circles that read complete systems of one
handlebody are related. Those of two exchanged handlebodies and of the third one have good spans of
windings, and every admissible diagram of the two exchanged ones has a top generator.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsReadBy.areEquivalentFamilies`.
* `FurtherProofs.FloerNaturality.IsExchangeSystem.hasExchangeSpan`.
* `FurtherProofs.FloerNaturality.IsExchangeSystem.hasTopClass`.
* `FurtherProofs.FloerNaturality.IsGuardedFamily.hasTopClass_of_isExchangeSystem`: for all guarded
  families.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FloerAnalysis.BDC FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Reading

variable {F : BasedSurface} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {w : S} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {n : ℕ} {V : Body F} {γ γ' : Fin n → Circle → S}

/-- Families that read complete systems of one handlebody are related. -/
theorem Body.IsReadBy.areEquivalentFamilies (h : V.IsReadBy d γ) (h' : V.IsReadBy d γ')
    (hd : F.IsReadOn w d) (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hγ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i)) :
    AreEquivalentFamilies w γ γ' := by
  obtain ⟨a, ha, hr⟩ := h
  obtain ⟨a', ha', hr'⟩ := h'
  have hw : d.symm F.point = w := by rw [← hd.map_point, d.symm_apply_apply]
  have hi : ∀ s : Set S, d.symm '' (d '' s) = s := fun s => by
    rw [← image_comp]
    simp
  exact hw ▸ ha.areEquivalentFamilies ha' d.symm hγ hγ' (fun i => by rw [hr, hi])
    fun i => by rw [hr', hi]

omit [RiemannSurface S] [Nonempty S] in
/-- The winding along a circle that bounds in a handlebody. -/
theorem Body.IsReadBy.degree_mem (h : V.IsReadBy d γ) {x : SimpleClosedCurve (𝓡 2) F}
    (hx : V.Bounds x) {δ : C(Circle, S)} (hδ : Topology.IsEmbedding δ)
    (hr : d '' range δ = x.range) : degree δ ∈ windingSpan (range (range ∘ γ)) := by
  have h1 := h.comp_pullback_mem hx.degree_mem
  obtain ⟨ε, hε⟩ := exists_degree_eq_smul hδ
    (γ' := (d.symm.toHomeomorph : C(F, S)).comp (curveMap x))
    (d.symm.toHomeomorph.isEmbedding.comp (isEmbedding_curveMap x)) (by
      refine Eq.trans ?_ (range_comp d.symm (curveMap x)).symm
      rw [range_curveMap, ← hr, ← image_comp]
      simp)
  rw [hε, ← degree_comp_pullback]
  exact Submodule.smul_mem _ _ h1

variable [CompactSpace S] {X Y : Body F} {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
  {a b b' : Fin n → Circle → S}

/-- An exchange of handlebodies, read on a Riemann surface. -/
theorem IsExchangeSystem.isDualExchange (h : IsExchangeSystem V X Y x y) (ha : V.IsReadBy d a)
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hr : ∀ i, d '' range (b i) = (x i).range) (hr' : ∀ i, d '' range (b' i) = (y i).range) :
    IsDualExchange a b b' where
  disjoint i j hij := by
    have := h.disjoint i j hij
    rw [← hr, ← hr'] at this
    exact (disjoint_image_iff d.injective).1 this
  exchange i := by
    rcases h.exchange i with he | ⟨hy, ht, p, hp⟩
    · exact .inl (d.injective.image_injective ((hr i).trans (he.trans (hr' i).symm)))
    · refine .inr ⟨fun δ hδ => ha.degree_mem hy (hδ ▸ (hb' i).isEmbedding) (hδ ▸ hr' i),
        fun s t e => crossingSign_ne_zero_iff.2 ?_, d.symm p, ?_⟩
      · exact MinusParity.crosses_of_isTransverse (C := { Surface := S }) (n := 1)
          (α := fun _ => x i) (β := fun _ => y i) (fun _ _ => ht) d.symm (a := fun _ => b i)
          (b := fun _ => b' i) (fun _ => hb i) (fun _ => by rw [← hr, ← image_comp]; simp)
          (fun _ => hb' i) (fun _ => by rw [← hr', ← image_comp]; simp) 0 0 s t e
      · refine d.injective.image_injective ?_
        refine (image_inter d.injective).trans ((congrArg₂ _ (hr i) (hr' i)).trans (hp.trans ?_))
        exact (congrArg _ (d.apply_symm_apply p)).symm.trans image_singleton.symm

omit [Nonempty S] [CompactSpace S] in
/-- A complete system, read on a Riemann surface, is a system. -/
theorem Body.IsReadBy.isSystem (h : V.IsReadBy d γ) (hd : F.IsReadOn w d)
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) : MOV.IsSystem {w} γ := by
  obtain ⟨x, hx, hr⟩ := h
  have hw : d.symm F.point = w := by rw [← hd.map_point, d.symm_apply_apply]
  exact hw ▸ hx.isOfSystem.isSystem d.symm hγ fun i => by
    rw [hr, ← image_comp]
    simp

omit [Nonempty S] [CompactSpace S] in
/-- A complete system, read on a Riemann surface, is an attaching family. -/
theorem Body.IsReadBy.isAttachingFamily (h : V.IsReadBy d γ) (hd : F.IsReadOn w d)
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) : IsAttachingFamily γ w := by
  have := h.isSystem hd hγ
  refine ⟨hγ, this.disjoint, this.isPreconnected_compl, fun hw => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw
  exact disjoint_left.1 (this.disjoint_avoid i) hi rfl

/-- **Exchanged handlebodies have good spans**, read on a Riemann surface. -/
theorem IsExchangeSystem.hasExchangeSpan (h : IsExchangeSystem V X Y x y) (hd : F.IsReadOn w d)
    (ha : V.IsReadBy d a) (hb : X.IsReadBy d b) (hb' : Y.IsReadBy d b')
    (hsa : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hsb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hsb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i)) : HasExchangeSpan a b b' := by
  choose c hc hcr using fun i => Sutured.Slides.exists_circle_of_curve d (x i)
  choose c' hc' hcr' using fun i => Sutured.Slides.exists_circle_of_curve d (y i)
  have hX : X.IsReadBy d c := ⟨x, h.left, fun i => (hcr i).symm⟩
  have hY : Y.IsReadBy d c' := ⟨y, h.right, fun i => (hcr' i).symm⟩
  have hspan := (h.isDualExchange ha hc hc' hcr hcr').hasExchangeSpan
    (h.left.isOfType.of_homeomorph d.symm.toHomeomorph) (ha.isAttachingFamily hd hsa)
    (hX.isAttachingFamily hd hc) (hY.isAttachingFamily hd hc')
  have e := FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies
    (hX.areEquivalentFamilies hb hd hc hsb)
  have e' := FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies
    (hY.areEquivalentFamilies hb' hd hc' hsb')
  exact ⟨e ▸ e' ▸ hspan.span, e ▸ e' ▸ hspan.pure⟩

end Reading

section Top

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Complete systems with another name for the number of circles. -/
theorem isCompleteSystem_comp_cast {F : BasedSurface} {V : Body F} : ∀ {n n' : ℕ} (h : n = n')
    {x : Fin n' → SimpleClosedCurve (𝓡 2) F}, V.IsCompleteSystem x →
      V.IsCompleteSystem fun i => x (Fin.cast h i)
  | _, _, rfl, _, hx => hx

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **Every admissible diagram of two exchanged handlebodies** has each property that handles and
changes keep. -/
theorem IsExchangeSystem.holds_of_isAdmissible {Q : ∀ D : PointedDiagram, Fin D.k → Prop}
    (hQ : IsKeptByHandles Q) (hQ' : IsKeptByChanges Q) {F : BasedSurface} {n : ℕ} {V X Y : Body F}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsExchangeSystem V X Y x y) (hk : E.k = 1)
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (E.w m) d) {c c' : CircleFamily E}
    (hX : X.IsReadBy d c) (hY : Y.IsReadBy d c')
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hc' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hl : AreEquivalentFamilies (E.w m) c E.lower) (hu : AreEquivalentFamilies (E.w m) c' E.upper)
    (hE : E.IsAdmissible) : Q E m := by
  obtain ⟨E₀, m₀, d₀, hk₀, hd₀, hX₀, hY₀, hE₀, ht₀⟩ := h.haveDiagram hQ
  obtain ⟨a, b, hab, hdd, hadm, ht, ha, hb⟩ := hQ'.exists_families hk₀ hk (d.trans d₀.symm)
    (hd.isOrientationPreservingOn hd₀)
    ((congrArg d₀.symm (hd.map_point.trans hd₀.map_point.symm)).trans (d₀.symm_apply_apply _)) hE₀
    ht₀
  have hread : ∀ {V : Body F} {γ : Fin E₀.d → Circle → E₀.Surface} {c : CircleFamily E},
      V.IsReadBy d₀ γ → (∀ i, d.trans d₀.symm ∘ c i = γ (Fin.cast hdd i)) → V.IsReadBy d c := by
    rintro V γ c ⟨x, hx, hr⟩ hc
    refine ⟨_, isCompleteSystem_comp_cast hdd hx, fun i => ?_⟩
    rw [hr, ← hc, ← range_comp, ← range_comp]
    exact congrArg range (funext fun t => d₀.apply_symm_apply _)
  have hE' : AreFamilies E ![E.lower, E.upper] := areFamilies_pair (isDiagramFamily_lower E)
    (isDiagramFamily_upper E) E.transverse
  have hsm := fun i => (hab.isDiagramFamily i).isSmoothEmbedding
  obtain rfl : E.d = n := by
    have := (h.left.isOfType.of_homeomorph d.symm.toHomeomorph).genus_unique E.isOfType
    have := E.d_add_one
    omega
  have h' : IsExchangeSystem Y X Y x y := ⟨h.left, h.right, h.disjoint, fun i =>
    (h.exchange i).imp_right fun h2 => ⟨h.right.isOfSystem.2.2.2.2.1 i, h2.2⟩⟩
  have hspan := h'.hasExchangeSpan hd (hread hY₀ hb) (hread hX₀ ha) (hread hY₀ hb) (hsm 1) (hsm 0)
    (hsm 1)
  exact hQ'.of_areEquivalentFamilies hk hadm ht hE' hE
    (((hread hX₀ ha).areEquivalentFamilies hX hd (hsm 0) hc).trans hl)
    (((hread hY₀ hb).areEquivalentFamilies hY hd (hsm 1) hc').trans hu) hspan

/-- **Every admissible diagram of two exchanged handlebodies has a top generator.** -/
theorem IsExchangeSystem.hasTopClass {F : BasedSurface} {n : ℕ} {V X Y : Body F}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsExchangeSystem V X Y x y) (hk : E.k = 1)
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (E.w m) d) {c c' : CircleFamily E}
    (hX : X.IsReadBy d c) (hY : Y.IsReadBy d c')
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hc' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hl : AreEquivalentFamilies (E.w m) c E.lower) (hu : AreEquivalentFamilies (E.w m) c' E.upper)
    (hE : E.IsAdmissible) : HasTopClass E m :=
  h.holds_of_isAdmissible isKeptByHandles_hasTopClass isKeptByChanges_hasTopClass hk hd hX hY hc hc'
    hl hu hE

variable {ι : Type*} {N : ℕ} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {β : ι → CircleFamily E}
  {o i j : ι} {c : Fin N → CircleFamily E} {σ : Fin N → ι}

/-- **The top generators of an exchange**, for all guarded families. -/
theorem IsGuardedFamily.hasTopClass_of_isExchangeSystem (hg : IsGuardedFamily χ m β o c σ)
    (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0) (hβ : ∀ i, MOV.IsSystem {E.w m} (β i))
    (hi : i ≠ o) (hj : j ≠ o) {F : BasedSurface} {n : ℕ} {V X Y : Body F}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (h : IsExchangeSystem V X Y x y)
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (E.w m) d) (hX : X.IsReadBy d (β i))
    (hY : Y.IsReadBy d (β j)) {a a' : Fin N} (ha : σ a = i) (ha' : σ a' = j) (haa : a ≠ a') :
    HasTopClass (hg.areFamilies.pair haa) m :=
  h.hasTopClass (E := hg.areFamilies.pair haa) hk hd hX hY (hβ i).isSmoothEmbedding
    (hβ j).isSmoothEmbedding (ha ▸ hg.joined a) (ha' ▸ hg.joined a')
    (hg.isAdmissible_upper hk hχ (ha ▸ hi) (ha' ▸ hj) haa)

end Top

end FurtherProofs.FloerNaturality
