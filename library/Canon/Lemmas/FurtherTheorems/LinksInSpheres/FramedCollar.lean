/-
Framings of surfaces near an end.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CylinderCollars
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.UnitSurfaces

/-!
# Framings near an end

A framing that is a product near an end of a 4-manifold is one in a whole shorter collar, and the
maps that glue a cylinder to the end respect it.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.framing_eq_union`: the framing of a surface made of two pieces.
* `FurtherTheorems.LinksInSpheres.mapsTo_framing_collarTwist`: the push along the collar.
* `FurtherTheorems.LinksInSpheres.mapsTo_framing_toCollar`: the map of the cylinder into the collar.
-/

open scoped Manifold ContDiff EuclideanSpace Topology
open Set Function Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

section Framing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W W₁ W₂ : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] [TopologicalSpace W₁] [ChartedSpace H W₁] [IsManifold I ∞ W₁]
  [T2Space W₁] [TopologicalSpace W₂] [ChartedSpace H W₂] [IsManifold I ∞ W₂] [T2Space W₂]
  {F : OrientedSurface I W} {N : Set (TangentBundle I W)}

/-- The vectors of a framing lie at points of the surface. -/
theorem IsFraming.proj_mem (h : IsFraming F N) {p : TangentBundle I W} (hp : p ∈ N) :
    p.proj ∈ F.carrier := by
  obtain ⟨S, hc, -, -, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, _, i, ν, -, -, -, -, hν, -, hc', -, -, hn⟩ := S.exists_parametrization'
  obtain ⟨s, rfl⟩ := hn.le hp
  exact hc.le (hc'.ge ⟨s, (hν s).symm⟩)

/-- A framing has a vector at each point of the surface. -/
theorem IsFraming.exists_mem (h : IsFraming F N) {x : W} (hx : x ∈ F.carrier) :
    ∃ p ∈ N, p.proj = x := by
  obtain ⟨S, hc, -, -, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, _, i, ν, -, -, -, -, hν, -, hc', -, -, hn⟩ := S.exists_parametrization'
  obtain ⟨s, rfl⟩ := hc'.le (hc.ge hx)
  exact ⟨ν s, hn.ge ⟨s, rfl⟩, hν s⟩

/-- A framing has only one vector at each point of the surface. -/
theorem IsFraming.eq_of_proj (h : IsFraming F N) {p q : TangentBundle I W} (hp : p ∈ N)
    (hq : q ∈ N) (e : p.proj = q.proj) : p = q := by
  obtain ⟨S, -, -, -, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, _, i, ν, -, hi, -, -, hν, -, -, -, -, hn⟩ := S.exists_parametrization'
  obtain ⟨s, rfl⟩ := hn.le hp
  obtain ⟨t, rfl⟩ := hn.le hq
  rw [hi ((hν s).symm.trans (e.trans (hν t)))]

/-- The framing of a surface that is the union of the images of two surfaces. -/
theorem framing_eq_union {g₁ : W₁ → W} {g₂ : W₂ → W} {F₁ : OrientedSurface I W₁}
    {F₂ : OrientedSurface I W₂} {N₁ : Set (TangentBundle I W₁)} {N₂ : Set (TangentBundle I W₂)}
    (hc : F.carrier = g₁ '' F₁.carrier ∪ g₂ '' F₂.carrier) (h : IsFraming F N)
    (h₁ : IsFraming F₁ N₁) (h₂ : IsFraming F₂ N₂) (m₁ : MapsTo (tangentMap I I g₁) N₁ N)
    (m₂ : MapsTo (tangentMap I I g₂) N₂ N) :
    N = tangentMap I I g₁ '' N₁ ∪ tangentMap I I g₂ '' N₂ := by
  refine Subset.antisymm (fun p hp => ?_) (union_subset m₁.image_subset m₂.image_subset)
  rcases hc.le (h.proj_mem hp) with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
  · obtain ⟨q, hq, rfl⟩ := h₁.exists_mem hx
    exact Or.inl ⟨q, hq, h.eq_of_proj (m₁ hq) hp e⟩
  · obtain ⟨q, hq, rfl⟩ := h₂.exists_mem hx
    exact Or.inr ⟨q, hq, h.eq_of_proj (m₂ hq) hp e⟩

end Framing

variable {S W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [IsManifold (𝓡∂ (3 + 1)) ∞ W] {K : OrientedFramedLink (𝓡 3) S}
  {c : EuclideanHalfSpace 1 × S → W} {s : ℝ} {F : OrientedSurface (𝓡∂ (3 + 1)) W}
  {N : Set (TangentBundle (𝓡∂ (3 + 1)) W)}

/-- The framing of a link has a vector at each point of the link. -/
theorem exists_mem_framing (K : OrientedFramedLink (𝓡 3) S) {x : S} (hx : x ∈ K.carrier) :
    ∃ v ∈ K.framing, v.proj = x := by
  obtain ⟨n, L, ν, -, -, hν, -, ht, hf⟩ := K.exists_parametrization'
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨i, t, a, -, rfl⟩ := ht.le hv
  exact ⟨ν i t, hf.ge ⟨i, t, rfl⟩, hν i t⟩

omit [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- A framing that is a product in a whole collar is one near the end. -/
theorem IsFramedInCollar.isFramedNearEnd (h : IsFramedInCollar K c N) : IsFramedNearEnd K c N :=
  ⟨1, one_pos, fun t _ => h t⟩

omit [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- A framing that is a product near an end is a product in each collar that is short enough. -/
theorem IsFramedNearEnd.exists_shrunkCollar (h : IsFramedNearEnd K c N)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ δ', 0 < δ' → δ' ≤ δ → IsFramedInCollar K (shrunkCollar c δ') N := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun δ' hδ' hle t v hv => mem_of_eq_of_mem ((tangentMap_halfLineMap hc
    (SmoothReparam.contDiff_shrink δ') (fun t ht => SmoothReparam.shrink_nonneg hδ' ht) t v.proj
    ((0 : EuclideanSpace ℝ (Fin 1)), v.2)).trans ?_)
    (h _ ((halfLineCoord_halfLineMap_shrink_lt hδ' t).trans_le hle) v hv)⟩
  simp [single_zero]

/-- The push along a collar respects a framing that is a product in the collar. -/
theorem mapsTo_framing_collarTwist [T2Space W] [CompactSpace S] (h : IsFraming F N)
    (hF : IsProductInCollar K c s F) (hN : IsFramedInCollar K c N)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ c) (hinj : Injective c) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t) :
    MapsTo (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (collarTwist c φ)) N N := by
  rintro ⟨w, u⟩ hp
  by_cases hr : w ∈ range c
  · obtain ⟨⟨t, x⟩, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := exists_mem_framing K ((hF.1 _).1 (h.proj_mem hp))
    rw [h.eq_of_proj hp (hN t v hv) rfl]
    refine mem_of_eq_of_mem ((tangentMap_collarTwist hc hinj hφ h0 hR t v.proj
      ((0 : EuclideanSpace ℝ (Fin 1)), v.2)).trans ?_) (hN (halfLineMap φ t) v hv)
    simp [single_zero]
  · rwa [tangentMap_collarTwist_of_notMem_range hc.contMDiff.continuous hinj hR hr]

section Cylinder

variable {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (3 + 1)) V]
  (e : V ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × S))

omit [IsManifold (𝓡∂ (3 + 1)) ∞ W] in
/-- The map of a thickened 3-sphere into a collar that moves the height and keeps the points of the
3-sphere respects the framings that are products. -/
theorem mapsTo_framing_toCollar (hN : IsFramedInCollar K c N)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t) :
    MapsTo (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1))
      fun w => c (halfLineMk (γ (height e w)), foot e w)) (productFraming e K) N := by
  rintro ⟨w, z⟩ ⟨hz, hv⟩
  rw [tangentMap_toCollar e hc hγ h0, hz, zero_mul, single_zero]
  exact hN _ _ hv

end Cylinder

end FurtherTheorems.LinksInSpheres

end
