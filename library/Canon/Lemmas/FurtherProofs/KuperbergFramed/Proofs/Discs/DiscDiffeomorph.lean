/-
A diffeomorphism which exchanges two systems of discs whose complements are balls.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.BallExtension
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap

/-!
# A diffeomorphism which exchanges two systems of discs

## Main results

* `exists_diffeomorph_discs`.
-/

open Set Metric Filter Function Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Exchanging two systems of discs** on one side of a surface, with the same rims and the same
germs along them, by a diffeomorphism of the manifold which is the identity near the other side, if
the discs cut the side into balls. -/
theorem exists_diffeomorph_discs [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {k : M → ℝ}
    {ι : Type*} [Finite ι] {e e' : ι → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart k (e j)) (he' : ∀ j, IsMeridianChart k (e' j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = e' j '' (sphere 0 1 ×ˢ {0}))
    (hflat : ∀ j, ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), ((e' j).symm (e j (w, 0))).2 = 0)
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hd' : Pairwise fun i j => Disjoint (meridianDisc (e' i)) (meridianDisc (e' j)))
    {A : Set M} (hA : IsClosed A) (hAd : ∀ j, Disjoint A (meridianDisc (e j)))
    (hAd' : ∀ j, Disjoint A (meridianDisc (e' j))) {θ θ' : EuclideanSpace ℝ (Fin 3) → M}
    (hθ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ θ) (hθi : Injective θ)
    (hθK : range θ = (({x | k x ≤ 0} ∪ A) ∪ ⋃ j, meridianDisc (e j))ᶜ)
    (hθ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ θ') (hθi' : Injective θ')
    (hθK' : range θ' = (({x | k x ≤ 0} ∪ A) ∪ ⋃ j, meridianDisc (e' j))ᶜ) :
    ∃ T : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ᶠ x in 𝓝ˢ ({x | k x ≤ 0} ∪ A), T x = x) ∧
      ∀ j, T '' meridianDisc (e j) = meridianDisc (e' j) := by
  obtain ⟨f, hf, hfi, hfid, hfd⟩ := exists_discMap he he' hrim hflat hd hd' hA hAd hAd'
  obtain ⟨T, hT⟩ := exists_diffeomorph_eqOn_nhdsSet hθ hθi hθK hθ' hθi' (by
    rw [hθK', image_union, image_iUnion, iUnion_congr hfd,
      image_congr fun x hx => hfid.self_of_nhdsSet x hx, image_id']) hf hfi
  refine ⟨T, ((hT.filter_mono (nhdsSet_mono subset_union_left)).and hfid).mono fun x hx =>
    hx.1.trans hx.2, fun j => ?_⟩
  rw [← hfd j]
  exact image_congr fun x hx => hT.self_of_nhdsSet x (.inr (mem_iUnion.2 ⟨j, hx⟩))

end FurtherProofs.KuperbergFramed
