/-
Thin ribbons about loops are free pages of the diagrams on surfaces that contain them.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.CarriedRibbon
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.Proofs.ThinPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.CommonSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TwistPage

/-!
# Thin ribbons as free pages of diagrams

Near some loops a surface in a three-manifold is the surface of a diagram, and each circle of the
diagram crosses one of the loops once.  Then the thin ribbons about the loops are free pages of the
diagram.

## Main results

* `FurtherProofs.ContactClass.IsLoopSystem.eventually_hasFreePage`: the free pages.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open HeegaardFloer.ModelDisk
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {κ : Type*}
  {g : κ → ℝ → S} {w : S} {χ : ℂ → S} {r : κ × Bool → ℂ} {T : κ → ℝ × ℝ → S} {c : κ → ℝ} {V : Set S}
  {ε ρ : ℝ} {f : S → ℝ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- The circles of one kind of a diagram, numbered by the loops that they cross, are dual to the
loops. -/
theorem isDualFamily_of_diagram {g : κ → ℝ → D.Surface} {T : κ → ℝ × ℝ → D.Surface}
    {a : Fin (D.genus + 1 - 1) → Circle → D.Surface} {b : κ ≃ Fin (D.genus + 1 - 1)}
    (hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ a i))
    (hd : Pairwise fun i k => Disjoint (range (D.inclusion ∘ a i)) (range (D.inclusion ∘ a k)))
    (hc : IsConnected (⋃ i, range (a i))ᶜ)
    (hg : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ range (a (b i)) ↔ i = k ∧ u = 1 / 2)
    (hT : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T k p ∈ range (a (b k)) ↔
      p.2 = c k * (p.1 - 1 / 2)) :
    IsDualFamily g T b c a where
  isSmoothEmbedding i := PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure
    (fun u => rfl) (hs i)
  disjoint i k hik := (disjoint_image_iff D.isDiagram.complexStructure.isEmbedding.injective).1
    (by rw [← range_comp, ← range_comp]; exact hd hik)
  isPreconnected_compl := hc.isPreconnected
  injective := b.injective
  mem_iff i k u hu := by
    obtain ⟨l, rfl⟩ := b.surjective i
    rw [hg l k u hu, b.injective.eq_iff]
  eventually_mem_iff := hT

/-- **Thin ribbons are free pages** of the diagrams whose surfaces contain them and whose circles
cross the loops once each. -/
theorem IsLoopSystem.eventually_hasFreePage [Nonempty κ] (h : IsLoopSystem (E := ℂ) g w χ r T)
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) V ε ρ f) (hρ : 0 < ρ) (hε : 0 < ε)
    (hc : ∀ k, 0 < c k) (hT : ∀ k, HasLocalDegree (fun z : ℂ => T k (z.re, z.im)) (1 / 2) 1)
    {n : ℕ} {H₁ H₂ : Set M} {φ : S → M} (hφ : IsSurfaceComplexStructure o n H₁ H₂ φ)
    (hD : ∀ᶠ x in 𝓝ˢ (φ '' ⋃ k, g k '' Icc 0 1), x ∈ D.upperBody ↔ x ∈ H₂)
    (hw : D.inclusion D.basepoint = φ w) {a b : κ ≃ Fin (D.genus + 1 - 1)}
    (ha : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1,
      φ (g k u) ∈ range (D.inclusion ∘ D.lower (a i)) ↔ i = k ∧ u = 1 / 2)
    (hb : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1,
      φ (g k u) ∈ range (D.inclusion ∘ D.upper (b i)) ↔ i = k ∧ u = 1 / 2)
    (haT : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
      φ (T k p) ∈ range (D.inclusion ∘ D.lower (a k)) ↔ p.2 = c k * (p.1 - 1 / 2))
    (hbT : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
      φ (T k p) ∈ range (D.inclusion ∘ D.upper (b k)) ↔ p.2 = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      HasFreePage D (φ '' {x ∈ V | f x < t}) fun k => φ ∘ ribbonStrip (T k) (c k) t := by
  have hS := D.isDiagram.complexStructure
  have : CompactSpace D.Surface := by
    have hH := hS.isHeegaardSplitting
    have := hH.compactSpace
    refine ⟨hS.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, hS.range_eq]
    exact (hH.isClosed_fst.inter hH.isClosed_snd).isCompact
  obtain ⟨O, hO, hgO, hOD⟩ := eventually_nhdsSet_iff_exists.1 hD
  obtain ⟨e, he, hpos, heφ⟩ := exists_surfaceMap hφ hS hO hOD
  have hN : IsOpen (φ ⁻¹' O) := hO.preimage hφ.contMDiff.continuous
  have hgN : (⋃ k, g k '' Icc 0 1) ⊆ φ ⁻¹' O := image_subset_iff.1 hgO
  generalize φ ⁻¹' O = N at he hpos heφ hN hgN
  have hi : InjOn e N := fun x hx y hy hxy =>
    hφ.isEmbedding.injective (by rw [← heφ x hx, ← heφ y hy, hxy])
  have hel : ∀ x ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e x := fun x hx => by
    have := SmoothEmbedding.isManifold_real S
    have := SmoothEmbedding.isManifold_real D.Surface
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hN.mem_nhds hx) fun y hy => he.contMDiffAt (hN.mem_nhds hy))
      (L.toContinuousLinearEquivOfDetNeZero (hpos x hx).ne').bijective
  have : Nonempty S := ⟨w⟩
  have hwN : w ∈ N := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact hgN (mem_iUnion.2 ⟨k, 0, by simp, h.apply_zero k⟩)
  have hgN' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ N := fun k u hu =>
    hgN (mem_iUnion.2 ⟨k, mem_image_of_mem _ hu⟩)
  have hTN : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T k p ∈ N := fun k =>
    (h.isLocalDiffeomorphAt_strip k).contMDiffAt.continuousAt.eventually
      (hN.mem_nhds (h.apply_half k ▸ hgN' k _ (by norm_num)))
  obtain ⟨g', hg', hg'N, hgg'⟩ := h.exists_forall_mem hN hgN
  obtain ⟨V', ε', ρ', f', hρ', hε', hf', hV'⟩ := hf.exists_carried hρ hε hN hgN hel hi
  have hΓ : e '' (⋃ k, g k '' Icc 0 1) = ⋃ k, (e ∘ g' k) '' Icc 0 1 := by
    rw [image_iUnion]
    exact iUnion_congr fun k => by rw [image_comp, (hgg' k).image_eq]
  rw [hΓ] at hf'
  -- the circles on the surface of the diagram
  have hmem : ∀ x ∈ N, ∀ γ : Circle → D.Surface, e x ∈ range γ ↔ φ x ∈ range (D.inclusion ∘ γ) :=
    fun x hx γ => by rw [← heφ x hx, range_comp, hS.isEmbedding.injective.mem_set_image]
  have hP := D.isDiagram.isPointed
  have ha' : IsDualFamily (fun k => e ∘ g' k) (fun k => e ∘ T k) a c D.lower :=
    isDualFamily_of_diagram D.isDiagram.lower_isSmoothEmbedding hP.lower_disjoint
      (isConnected_compl_circles D).1 (fun i k u hu => by
        rw [comp_apply, hgg' k hu, hmem _ (hgN' k u hu), ha i k u hu]) fun k => by
        filter_upwards [haT k, hTN k] with p hp hpN
        rw [comp_apply, hmem _ hpN, hp]
  let b' : Fin (D.genus + 1 - 1) → Circle → D.Surface := fun i => D.upper (b (a.symm i))
  have hb' : IsDualFamily (fun k => e ∘ g' k) (fun k => e ∘ T k) a 0 b' :=
    isDualFamily_of_diagram (fun i => D.isDiagram.upper_isSmoothEmbedding _)
      (fun i k hik => hP.upper_disjoint fun h1 => hik (by simpa using h1)) (by
        have h1 := (isConnected_compl_circles D).2
        rwa [← (a.symm.trans b).surjective.iUnion_comp] at h1) (fun i k u hu => by
        rw [comp_apply, hgg' k hu, hmem _ (hgN' k u hu), ← hb i k u hu]
        simp [b']) fun k => by
        filter_upwards [hbT k, hTN k] with p hp hpN
        rw [comp_apply, hmem _ hpN, Pi.zero_apply, zero_mul, ← hp]
        simp [b']
  have hT' : ∀ k, HasLocalDegree (fun z : ℂ => (e ∘ T k) (z.re, z.im)) (1 / 2) 1 := fun k => by
    have h1 : ((1 / 2 : ℂ).re, (1 / 2 : ℂ).im) = ((1 / 2 : ℝ), (0 : ℝ)) := by norm_num
    have h2 : T k ((1 / 2 : ℂ).re, (1 / 2 : ℂ).im) ∈ N := h1 ▸ (hTN k).self_of_nhds
    refine hasLocalDegree_comp (hT k) ?_ ((hel _ h2).mdifferentiableAt (by simp))
      (eventually_of_mem (hN.mem_nhds h2) fun x hx => (hel x hx).contMDiffAt.continuousAt)
      (hpos _ h2)
    obtain ⟨Φ, hΦ, hΦT⟩ := h.isLocalDiffeomorphAt_strip k
    have h3 : Continuous fun z : ℂ => (z.re, z.im) := by fun_prop
    filter_upwards [h3.continuousAt.eventually (h1 ▸ Φ.open_source.mem_nhds hΦ)] with z hz
    exact ContinuousAt.comp (f := fun z : ℂ => (z.re, z.im))
      ((Φ.toOpenPartialHomeomorph.continuousOn.congr hΦT).continuousAt (Φ.open_source.mem_nhds hz))
      h3.continuousAt
  have hid : IsOrientationPreservingOn (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) univ := fun x _ => by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    exact one_pos.trans_eq LinearMap.det_id.symm
  have : Finite κ := Finite.of_equiv _ a.symm
  have hTNt : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ∀ z ∈ closedStrip, ribbonStrip (T k) (c k) t z ∈ N :=
    eventually_all.2 fun k => eventually_ribbonStrip_mem (hc k) (hTN k)
  filter_upwards [(hg'.carried hg'N hel hi).eventually_isFreePage hf' hρ' hε' ha' hb' hc hT', hV',
    hTNt, hf.eventually_mem hε isClosed_univ hN (by simpa using hgN)] with t h1 h2 h3 h4
  let G : Fin (D.genus + 1 - 1) → ℂ → D.Surface := fun i =>
    e ∘ ribbonStrip (T (a.symm i)) (c (a.symm i)) t
  have h5 := (h1 G fun k => by simp [G]; rfl).hasFreePage (D := D) (ι := D.inclusion) a.injective
    ha'.disjoint (Diffeomorph.refl _ _ _) hid (fun x => rfl) (hS.isEmbedding.injective
      (hw.trans (heφ w hwN).symm)) rfl (by
        rw [← (a.symm.trans b).surjective.range_comp]
        rfl)
  have h6 : φ '' {x ∈ V | f x < t} = D.inclusion '' {y ∈ V' | f' y < t} := by
    rw [h2, image_image]
    exact (image_congr fun x hx => heφ x (h4 x ⟨hx.1, mem_univ x⟩ hx.2.le)).symm
  rw [h6]
  refine h5.congr fun k z hz => ?_
  simp only [G, comp_apply, Equiv.symm_apply_apply]
  exact (heφ _ (h3 k z hz)).symm

end FurtherProofs.ContactClass
