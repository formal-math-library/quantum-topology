/-
Isomorphisms carry annuli to annuli.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Exceptional
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceEmbeddings

/-!
# Annuli under isomorphisms

An isomorphism of families of surfaces that does not depend on the parameter carries annuli at ends
to such annuli.

## Main results

* `FurtherNotions.CircleCapping.IsCapped.of_isIso`
-/

open Set Filter Function Topology Manifold OpenClosedTFT StatementNotions.OpenModuli
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {ι : Type} {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) T} {e : ι → EuclideanHalfSpace 2 → S} {R : ℝ}

/-- Diffeomorphisms that preserve orientation carry ends to ends. -/
theorem IsEnds.map (h : IsEnds R o e) {f : S → T} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hf' : Bijective f) (ho : o.Preserves o' f) : IsEnds R o' fun i => f ∘ e i where
  isLocalDiffeomorphAt i z h1 h2 :=
    IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt i z h1 h2) (hf _)
  preservesAt i z h1 h2 := (ho _).comp (h.preservesAt i z h1 h2)
    ((hf _).mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt i z h1 h2).mdifferentiableAt (by simp))
  eq_of_eq i j z w h1 h2 h3 h4 h5 := h.eq_of_eq i j z w h1 h2 h3 h4 (hf'.1 h5)
  tendsto i := ((hf.isLocalHomeomorph.isOpenEmbedding_of_injective hf'.1).toHomeomorphOfSurjective
    hf'.2).isClosedEmbedding.tendsto_cocompact.comp (h.tendsto i)
  isCompact r h1 h2 := by
    have h3 := (h.isCompact r h1 h2).image hf.contMDiff.continuous
    rw [image_compl_eq hf', image_iUnion] at h3
    simpa only [image_comp] using h3

end StatementNotions.OpenModuli

namespace FurtherNotions.CircleCapping

open SurfaceFamily

/-- Annuli at ends do not lie on compact discs or annuli. -/
theorem IsAnnuli.not_isExceptional {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {ι κ : Type} {R R' ρ : ℝ}
    {o o' : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} {s : κ → ι}
    {g : κ → EuclideanHalfSpace 2 → S} (hg : IsAnnuli o R ρ e s g) (he : IsEnds R' o' e)
    (hR : 1 < R') (hρ : ρ < 11) (k : κ) {x : EuclideanHalfSpace 2} (hx : x ∈ annulus ρ) :
    ¬ IsExceptional (g k x) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  intro hx'
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hR (by norm_num : (1 : ℝ) < 8))
  have h1 : ‖(edgePoint t).1‖ = t := by rw [norm_edgePoint, abs_of_pos (by linarith)]
  have h2 := dilate_halfTurn_mem hρ (ht.trans_eq h1.symm)
    (h1.trans_le (ht'.le.trans (min_le_right _ _)))
  have h3 := ((isPreconnected_annulus hρ).image (g k) fun x hx =>
    (hg.isLocalDiffeomorphAt k x hx).contMDiffAt.continuousAt.continuousWithinAt
    ).subset_isClopen isClopen_isExceptional ⟨_, mem_image_of_mem _ hx, hx'⟩ (mem_image_of_mem _ h2)
  rw [hg.eq_end k _ (ht.trans_eq h1.symm) (h1.trans_le (ht'.le.trans (min_le_right _ _)))] at h3
  exact he.not_isExceptional (s k) (ht.trans_eq h1.symm)
    (h1.trans_lt (ht'.trans_le (min_le_left _ _))) h3

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X Y : SurfaceFamily α β n} {κ : Type}
  {s : κ → Fin α.numOpen ⊕ Fin β.numOpen}

/-- **Isomorphisms that do not depend on the parameter** carry annuli to annuli. -/
theorem IsCapped.of_isIso (hX : IsCapped X s) {f : X.carrier → Y.carrier}
    (h : IsIso X Y fun _ => f) : IsCapped Y s := by
  obtain ⟨R, ρ, o, e, g, hR, hρ, he, hXe, hg, hJ⟩ := hX
  obtain ⟨ψ, hψ, hψf, -⟩ := h.exists_symm
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f := h.isEmbeddingFamily.isLocalDiffeomorph_apply b
  have hψ' := hψ.isEmbeddingFamily.isLocalDiffeomorph_apply b
  obtain ⟨o', ho', -⟩ := o.existsUnique_preserves (hψ'.contMDiff.of_le (by simp)) fun x =>
    ((hψ' x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hfo : o.Preserves o' f := fun x => .of_comp_left (ho' (f x))
    ((o.preservesAt_id x).congr_of_eventuallyEq (.of_forall fun x => (hψf b x).symm))
    ((hψ' _).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  refine ⟨R, ρ, o', fun i => f ∘ e i, fun k => f ∘ g k, hR, hρ,
    he.map hf ⟨h.injective b, h.surjective b⟩ hfo, fun b i z h1 h2 => ?_,
    hg.map hf (h.injective b) hfo (fun _ _ _ _ => rfl) (le_max_left 8 R) le_rfl (le_max_right 8 R),
    fun b k x hx v => ?_⟩
  · show Y.ends b i z = f (e i z)
    rw [← hXe b i z h1 h2]
    rcases i with i | i
    exacts [(h.incoming i b _).symm, (h.outgoing i b _).symm]
  · have hx' : x ∈ annulus ρ := ⟨hρ.trans hx.1, hx.2⟩
    have h1 := mfderiv_comp x ((hf (g k x)).mdifferentiableAt (by simp))
      ((hg.isLocalDiffeomorphAt k x hx').mdifferentiableAt (by simp))
    have h2 := h.holomorphic b (g k x) (hg.not_isExceptional he (by linarith) (by linarith) k hx')
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v)
    rw [← hJ b k x hx v] at h2
    rw [h1]
    exact h2

end FurtherNotions.CircleCapping
