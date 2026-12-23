/-
Framed diffeomorphisms of closed manifolds, as framed embeddings that are onto, and the closed
cells of framed bordisms.
-/
import Canon.Lemmas.FurtherTheory.FramedFieldTheory.DiffeomorphismClasses
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Manifold.FramedMappingClassGroup

/-!
# Framed diffeomorphisms and closed cells

A framed diffeomorphism between closed framed manifolds is a framed embedding of the one onto the
other. Two closed framed manifolds have isomorphic closed cells exactly when there is one.

## Main results

* `FurtherTheory.FramedMarking.exists_diffeomorph_eq_framedEmbedding`: a framed embedding onto a
  closed manifold is a diffeomorphism.
* `FurtherTheory.FramedMarking.exists_edge_objCell_of_framedEmbedding`,
  `FurtherTheory.FramedMarking.nonempty_iso_ofCell_iff_framedEmbedding`: the bordisms and the
  closed cells of framed diffeomorphic manifolds.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open BraidedDualizability.FFT Function Set
open scoped Manifold ContDiff

namespace FurtherTheory.FramedMarking

section Embedding

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x}
  {G : (x : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace J x}
  {hF : Manifold.IsTangentFraming F} {hG : Manifold.IsTangentFraming G}

/-- The differential of a framed embedding is injective at every point. -/
theorem injective_mfderiv_framedEmbedding (f : Manifold.FramedEmbedding hF hG) (x : M) :
    Function.Injective (mfderiv I J f.toFun x) := by
  have h : ∀ w, mfderiv I J f.toFun x w =
      G (f.toFun x) ((f.homotopy (0, x))⁻¹.val ((F x).symm w)) := fun w => by
    rw [← f.homotopy_zero x]
    congr 1
    change w = F x ((f.homotopy (0, x) * (f.homotopy (0, x))⁻¹).val ((F x).symm w))
    rw [mul_inv_cancel]
    exact ((F x).apply_symm_apply w).symm
  intro w w' hw
  rw [h, h] at hw
  exact (F x).symm.injective ((ContinuousLinearEquiv.ofUnit
    (f.homotopy (0, x))⁻¹).injective ((G (f.toFun x)).injective hw))

/-- A framed embedding of a compact manifold onto a compact manifold that is embedded in some
`ℝ^r × ℝ^d` is a diffeomorphism. -/
theorem exists_diffeomorph_eq_framedEmbedding [CompactSpace M] [CompactSpace N] {r d : ℕ}
    {j : N → (Fin r → ℝ) × (Fin d → ℝ)} (hj : ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) ∞ j)
    (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) j x))
    (f : Manifold.FramedEmbedding hF hG) (hf : Function.Surjective f.toFun) :
    ∃ e : M ≃ₘ^∞⟮I, J⟯ N, ⇑e = f.toFun := by
  have hs : ContMDiff I J ∞ f.toFun := f.isSmoothEmbedding.contMDiff
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0)
    (j := j ∘ f.toFun) (hj.comp hs) (hinj.comp f.isSmoothEmbedding.isEmbedding.injective)
    (fun x => by
      rw [mfderiv_comp x (hj.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
      exact (hd _).comp (injective_mfderiv_framedEmbedding f x)) hj hinj hd
    (hf.range_comp fun y => Total.toInf ((j y).1, (j y).2, ExtSimplex.vertex 0))
  refine ⟨e, funext fun x => hinj (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun t : Total r d 0 => t.1) (Total.toInf_injective (he x))
  · exact congrArg (fun t : Total r d 0 => t.2.1) (Total.toInf_injective (he x))

end Embedding

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ n) N]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {G : (x : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {p q : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌}
  {r r' : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : N → (Fin r' → ℝ) × (Fin n → ℝ)}
  (hF : Manifold.IsTangentFraming F) (hG : Manifold.IsTangentFraming G)
  (hp : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) p.down M F)
  (hj : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) p.down M F j)
  (hq : PBordFrGamma.IsClosedFramedManifold (K := bordLevel n (zeroIndex 1)) q.down N G)
  (hj' : PBordFrGamma.IsMarking (K := bordLevel n (zeroIndex 1)) q.down N G j')

include hp hj hq hj'

/-- Bordisms that are framed diffeomorphic closed manifolds are joined by an edge of the space of
bordisms. -/
theorem exists_edge_objCell_of_framedEmbedding (f : Manifold.FramedEmbedding hF hG)
    (hf : Function.Surjective f.toFun) :
    ∃ γ : Δ[1] ⟶ ((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n objIndex)),
      intervalVertex 0 ≫ γ = SSet.const (objCell n p) ∧
        intervalVertex 1 ≫ γ = SSet.const (objCell n q) := by
  obtain ⟨e, he⟩ := exists_diffeomorph_eq_framedEmbedding hj'.1 hj'.2.1 hj'.2.2.1 f hf
  refine exists_edge_objCell_of_diffeomorph hF hp hj hq hj' e f.homotopy f.homotopy_one ?_
  rw [he]
  exact f.homotopy_zero

/-- Closed framed manifolds have isomorphic closed cells exactly when a framed diffeomorphism
joins them. -/
theorem nonempty_iso_ofCell_iff_framedEmbedding
    (hu : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) p)
    (hu' : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) q) :
    Nonempty
        (hoCat.mk (@closedCells.ofCell 1 n (extendedFrGamma.{w} n) (zeroIndex 1) p hu) ≅
          hoCat.mk (@closedCells.ofCell 1 n (extendedFrGamma.{w} n) (zeroIndex 1) q hu')) ↔
      ∃ f : Manifold.FramedEmbedding hF hG, Function.Surjective f.toFun := by
  refine (nonempty_iso_ofCell_iff hF hp hj hq hj' hu hu').trans ⟨fun ⟨e, a, ha₁, ha₀⟩ => ?_, ?_⟩
  · exact ⟨⟨e, (Manifold.IsSmoothEmbedding.id (I := 𝓡∂ n) (n := ∞) (M := M)).diffeomorph_comp e, a,
      ha₀, ha₁⟩, e.surjective⟩
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := exists_diffeomorph_eq_framedEmbedding hj'.1 hj'.2.1 hj'.2.2.1 f hf
    refine ⟨e, f.homotopy, f.homotopy_one, ?_⟩
    rw [he]
    exact f.homotopy_zero

end FurtherTheory.FramedMarking
