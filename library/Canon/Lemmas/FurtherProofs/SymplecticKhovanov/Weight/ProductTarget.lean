/-
Products of submanifolds with planes as targets of strips.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Target
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Regular
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Products with planes as targets of strips

The product of two closed submanifolds of vector spaces is one, also with joined charts.  So two
transverse submanifolds of a closed submanifold that do not move over a pair of planes satisfy the
hypotheses that the theory of strips makes on the target.

## Main results

* `SeidelSmith.contMDiff_prodMap_joined`, `SeidelSmith.injective_mfderiv_prodMap_joined`: products
  of immersions.
* `SymplecticKhovanov.exists_isStripTarget_planes`: the target over a pair of planes.
-/

open Function HeegaardFloer Set FloerAnalysis
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {W W' : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {e : M → W} {f : B → W'}

/-- Products of smooth maps are smooth for the joined charts. -/
theorem contMDiff_prodMap_joined (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, W') ∞ f) :
    ContMDiff 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, W × W') ∞ (Prod.map e f) :=
  (he.comp (contMDiff_fst.comp contMDiff_ofJoined)).prodMk_space
    (hf.comp (contMDiff_snd.comp contMDiff_ofJoined))

/-- Products of immersions are immersions for the joined charts. -/
theorem injective_mfderiv_prodMap_joined (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hf : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, W') ∞ f)
    (he' : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x))
    (hf' : ∀ b, Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, W') f b)) (p : M × B) :
    Injective (mfderiv 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, W × W') (Prod.map e f) p) := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have key (v : Fin d → ℂ) (t : Fin n → ℂ) : derivAt (Prod.map e f) p (joinEquiv d n (v, t)) =
      (derivAt e p.1 v, derivAt f p.2 t) :=
    (derivAt_prodMk ((he.comp (contMDiff_fst.comp contMDiff_ofJoined)).mdifferentiableAt hne)
      ((hf.comp (contMDiff_snd.comp contMDiff_ofJoined)).mdifferentiableAt hne) _).trans
      (congrArg₂ Prod.mk (derivAt_comp_fst v t (he.mdifferentiableAt hne))
        (derivAt_comp_snd v t (hf.mdifferentiableAt hne)))
  intro V V' h
  obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective V
  obtain ⟨⟨v', t'⟩, rfl⟩ := (joinEquiv d n).surjective V'
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((key v t).symm.trans (h.trans (key v' t')))
  rw [he' p.1 h1, hf' p.2 h2]

/-- The embedding of the plane is an immersion. -/
theorem injective_mfderiv_planeEmbedding (ζ : puncturedPlane) :
    Injective (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ × ℂ) planeEmbedding ζ) := fun v w h =>
  funext fun i => by
    rw [Subsingleton.elim i 0]
    exact (mfderiv_planeEmbedding_fst ζ v).symm.trans
      ((congrArg Prod.fst h).trans (mfderiv_planeEmbedding_fst ζ w))

end SeidelSmith

namespace SymplecticKhovanov

open SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {L V : Set M} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {e : M → W}

/-- Transverse submanifolds that do not move are transverse over a pair of planes. -/
theorem isStraightPair_planes (h : IsStraightPair (d := d) L V) :
    IsStraightPair (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V) := by
  rw [movingSet_id]
  exact h.prod (isStraightPair_plane.prod isStraightPair_plane)

/-- **The target over a pair of planes.** -/
theorem exists_isStripTarget_planes [FiniteDimensional ℝ W] (h : IsStraightPair (d := d) L V)
    (hL : IsClosed L) (hV : IsClosed V) (hfin : (L ∩ V).Finite)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hec : Topology.IsClosedEmbedding e)
    (he' : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) :
    ∃ (N : ℕ) (e' : M × PlanePair → EuclideanSpace ℝ (Fin N)),
      IsStripTarget (E := Fin (d + (1 + 1)) → ℂ) (movingSet (fun _ => id) V) (restingSet L) e' := by
  let f : PlanePair → (ℂ × ℂ) × (ℂ × ℂ) := Prod.map planeEmbedding planeEmbedding
  have hf := contMDiff_prodMap_joined contMDiff_planeEmbedding contMDiff_planeEmbedding
  have hf' := injective_mfderiv_prodMap_joined contMDiff_planeEmbedding contMDiff_planeEmbedding
    injective_mfderiv_planeEmbedding injective_mfderiv_planeEmbedding
  have h1 := contMDiff_prodMap_joined he hf
  have h2 := injective_mfderiv_prodMap_joined he hf he' hf'
  let T := toEuclidean (E := W × ((ℂ × ℂ) × (ℂ × ℂ)))
  refine ⟨_, T ∘ Prod.map e f, (isStraightPair_planes h).isStripTarget ?_ ?_ ?_
    (T.contDiff.contMDiff.comp h1) ?_ fun p => ?_⟩
  · exact isClosed_restingSet hL
  · rw [movingSet_id]
    exact hV.prod (isClosed_unitCircle.prod isClosed_unitCircle)
  · refine (hfin.prod (finite_range corners)).subset fun p hp => ?_
    obtain ⟨b, hb, hp⟩ := restingSet_inter_movingSet.subset hp
    rw [image_id] at hp
    exact ⟨hp, hb ▸ mem_range_self b⟩
  · exact T.toHomeomorph.isClosedEmbedding.comp
      (hec.prodMap (isClosedEmbedding_planeEmbedding.prodMap isClosedEmbedding_planeEmbedding))
  · rw [mfderiv_comp p (T.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (h1.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, T.fderiv]
    exact T.injective.comp (h2 p)

end SymplecticKhovanov
