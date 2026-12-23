/-
Monopole homology of reglued 3-manifolds in the top degree of a second surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SecondSurface
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.Regluing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.SummandSubset

/-!
# Regluing and a second surface

A closed 3-manifold is cut along a surface and glued again after a diffeomorphism that fixes the
curve in which a second surface crosses the first one.  The second surface of the mapping torus is a
torus, so by excision the monopole groups of the two manifolds in the top degrees of both surfaces
are isomorphic.

## Main results

* `MonopoleKnot.Laws.nonempty_equiv_of_isConnected`
-/

open scoped Manifold ContDiff Polynomial
open Set Topology MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (IsSmoothlyReglued IsDual SameClassOn)
open PropertyP (IsCircleMap)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **Regluing along a fibre of a second surface keeps the monopole groups in the top degree**, and
their degrees for the second surface. -/
theorem Laws.nonempty_equiv_of_isConnected (L : Laws) (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {u : S × ℝ → Y} {v : S × ℝ → Z} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {Ψ : Y ≃ Z}
    (h : IsSmoothlyReglued oY oZ u v f Ψ) (hu : (oS.prod Manifold3.realLine).Preserves oY u)
    (hf : oS.Preserves oS f) {η θ : Y → ℂ} {η' θ' : Z → ℂ} (hη : IsCircleMap η)
    (hηu : IsDual η u) (hη' : IsCircleMap η') (hηv : IsDual η' v) (hθ : IsCircleMap θ)
    (hθ' : IsCircleMap θ') {e : S → ℂ} (hef : ∀ p, e (f p) = e p) (heu : ∀ p t, θ (u (p, t)) = e p)
    (hc : IsConnected {p | e p = 1})
    (hs : ∀ p, e p = 1 → f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0)
    (hΨ : SameClassOn univ θ' (θ ∘ Ψ.symm)) {a : ℤ}
    (ha : ∀ a', a < a' → ∀ s ∈ structuresWith oY η θ (2 * g - 2) a', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology oY s A → Subsingleton A) {V W : ModuleCat.{0} ℤ}
    (hV : IsHomologySum oY (structuresWith oY η θ (2 * g - 2) a) V)
    (hW : IsHomologySum oZ (structuresWith oZ η' θ' (2 * g - 2) a) W) :
    Nonempty (V ≃ₗ[ℤ] W) := by
  have : CompactSpace S := hS.compactSpace
  have : T2Space S := hS.t2Space
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨M, q, hq⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    oS hf
  have : ConnectedSpace M.carrier :=
    hq.surjective.connectedSpace hq.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨b, Φ, hb, hb', hb0, -, hΦ, h1, h2, h3, h4⟩ := h.exists_isCrossGluing hu hq
  have hm := strictMono_of_deriv_pos hb'
  -- the surfaces of the mapping torus
  obtain ⟨ζ, hζ, hζq⟩ := InstantonKnot.exists_height hq
  have hζd := InstantonKnot.isDual_of_height hq hζ.continuous hζq
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e := (hθ.contMDiff.comp
    (h.isLocalDiffeomorph_source.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))).congr
      fun p => (heu p 0).symm
  have hn : ∀ p, ‖e p‖ = 1 := fun p => heu p 0 ▸ hθ.norm_eq_one _
  obtain ⟨τ, hτ, hτq⟩ := InstantonKnot.exists_isCircleMap_of_isMappingTorusMap hq he hn hef
  have hT := InstantonKnot.isOfType_torus_of_isConnected hq he hn hc hs hτq
  have hreg := InstantonKnot.mfderiv_ne_zero_of_isMappingTorusMap hq hτ.contMDiff hτq
    fun p hp => (hs p hp).2
  have hτ0 : ∀ {s k}, HasChernValue M.orientation s τ k → k ≠ 0 → ∀ {A : ModuleCat.{0} ℤ[X]},
      IsCheckHomology M.orientation s A → Subsingleton A := fun hk hk0 _ hA =>
    L.subsingleton_of_lt_abs M.orientation hT le_rfl hreg hk (by simpa using hk0) hA
  obtain ⟨U, hU, hU1⟩ :=
    L.exists_isHomologySum_mappingTorus hS hg hq ⟨hζ, hζd.norm_eq_one⟩ hζq
  have hU0 : IsHomologySum M.orientation (structuresWith M.orientation ζ τ (2 * g - 2) 0) U :=
    isHomologySum_of_subset inter_subset_left hU fun s hs hs' _ hA => by
      obtain ⟨k, hk⟩ := exists_hasChernValue M.orientation s hτ
      exact hτ0 hk (fun hk0 => hs' ⟨hs, hk0 ▸ hk⟩) hA
  -- the surface of the manifold glued again
  have hθ'' := h.isCircleMap_comp_symm hθ hef heu
  have hv := h.comp_symm_apply hef heu
  have hW' : IsHomologySum oZ
      (structuresWith oZ η' (θ ∘ Ψ.symm) (2 * g - 2) (a + 0)) W := by
    rw [add_zero]
    convert hW using 1
    exact ext fun s => and_congr_right fun _ => ⟨fun h =>
      hasChernValue_of_sameClassOn h hθ' hΨ.symm, fun h => hasChernValue_of_sameClassOn h hθ'' hΨ⟩
  refine ((L.excision hS hg hΦ (hηu.stretch hb.continuous hm hb0)
    (hζd.stretch hb.continuous hm hb0) (hηv.stretch hb.continuous hm hb0) hη ⟨hζ, hζd.norm_eq_one⟩
    hη' hθ hτ hθ'' (fun y _ => ?_) (fun y _ => ?_) ha
    (fun k hk s hs A hA => hτ0 hs.2 hk.ne' hA) hV hU0 hW').1 hU1).map LinearEquiv.symm
  · by_cases hy : y ∈ range u
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rcases le_or_gt t 0 with ht | ht
      · rw [h2 p t ht, hv, heu]
      · obtain ⟨s, hs⟩ := h3 p t ht
        rw [hs, hv, heu, hef]
    · rw [h1 y hy, Function.comp_apply, Equiv.symm_apply_apply]
  · obtain ⟨p, t, ht, rfl⟩ := InstantonKnot.exists_mem_Ioc_apply_eq hq y
    rw [h4 p t ht, hv, hτq]

end FurtherProofs.MonopoleKnot
