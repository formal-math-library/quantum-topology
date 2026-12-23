/-
Sets moved to each other by diffeomorphisms with compact support.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.Relative.AmbientFix

/-!
# Sets moved to each other

Two subsets of an oriented manifold are moved to each other inside an open set `O` if an
orientation-preserving diffeomorphism, the identity off a compact part of `O`, carries one to the
other.  This is an equivalence relation, and an ambient isotopy that fixes the complement of a small
open set gives such a diffeomorphism.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsMoved o O T T'`.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsMoved.symm`, `FurtherTheorems.GraphLikeBasis.IsMoved.trans`.
* `FurtherTheorems.GraphLikeBasis.isMoved_of_isotopyCarriesFixing`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The set `T` is **moved to `T'` inside `O`**: an orientation-preserving diffeomorphism, the
identity off a compact part of `O`, carries `T` to `T'`. -/
def IsMoved (o : Manifold.Orientation I W) (O T T' : Set W) : Prop :=
  ∃ (K : Set W) (Θ : W ≃ₘ^∞⟮I, I⟯ W), IsCompact K ∧ K ⊆ O ∧ o.Preserves o Θ ∧
    (∀ x ∉ K, Θ x = x) ∧ Θ '' T = T'

variable {o : Manifold.Orientation I W} {O O' T T' T'' : Set W}

/-- Every set is moved to itself. -/
theorem IsMoved.refl (o : Manifold.Orientation I W) (O T : Set W) : IsMoved o O T T :=
  ⟨∅, Diffeomorph.refl _ _ _, isCompact_empty, empty_subset _, Manifold.Orientation.Preserves.id _,
    fun _ _ => rfl, image_id _⟩

/-- Sets moved inside a set are moved inside a larger one. -/
theorem IsMoved.mono (h : IsMoved o O T T') (hO : O ⊆ O') : IsMoved o O' T T' := by
  obtain ⟨K, Θ, hK, hKO, h⟩ := h
  exact ⟨K, Θ, hK, hKO.trans hO, h⟩

/-- Moves run backwards. -/
theorem IsMoved.symm (h : IsMoved o O T T') : IsMoved o O T' T := by
  obtain ⟨K, Θ, hK, hKO, ho, hΘ, rfl⟩ := h
  refine ⟨K, Θ.symm, hK, hKO, ho.of_inverse Θ.apply_symm_apply (Θ.mdifferentiable (by simp))
    (Θ.symm.mdifferentiable (by simp)), fun x hx => ?_, ?_⟩
  · rw [← hΘ x hx, Θ.symm_apply_apply, hΘ x hx]
  · rw [image_image]
    simp only [Θ.symm_apply_apply, image_id']

/-- Moves follow one another. -/
theorem IsMoved.trans (h : IsMoved o O T T') (h' : IsMoved o O T' T'') : IsMoved o O T T'' := by
  obtain ⟨K, Θ, hK, hKO, ho, hΘ, rfl⟩ := h
  obtain ⟨K', Θ', hK', hKO', ho', hΘ', rfl⟩ := h'
  refine ⟨K ∪ K', Θ.trans Θ', hK.union hK', union_subset hKO hKO', fun x => (ho' _).comp (ho x)
    (Θ'.mdifferentiable (by simp) _) (Θ.mdifferentiable (by simp) _), fun x hx => ?_, ?_⟩
  · rw [mem_union, not_or] at hx
    rw [Diffeomorph.coe_trans, Function.comp_apply, hΘ x hx.1, hΘ' x hx.2]
  · rw [Diffeomorph.coe_trans, image_comp]

/-- What lies off the region of a move stays. -/
theorem IsMoved.union {A : Set W} (h : IsMoved o O T T') (hO : O ⊆ O') (hA : Disjoint A O) :
    IsMoved o O' (A ∪ T) (A ∪ T') := by
  obtain ⟨K, Θ, hK, hKO, ho, hΘ, rfl⟩ := h
  refine ⟨K, Θ, hK, hKO.trans hO, ho, hΘ, ?_⟩
  rw [image_union]
  exact congrArg (· ∪ _) ((image_congr fun x hx =>
    hΘ x fun h => disjoint_left.1 hA hx (hKO h)).trans (image_id _))

/-- An ambient isotopy that fixes the complement of a compact part of `O` moves sets inside `O`. -/
theorem isMoved_of_isotopyCarriesFixing [FiniteDimensional ℝ E] (o : Manifold.Orientation I W)
    {α : Type*} {A : Set α} {f f' : α → W} {K : Set W} (hK : IsCompact K) (hKO : K ⊆ O)
    (h : Skein.IsotopyCarriesFixing I Kᶜ A f f') : IsMoved o O (f '' A) (f' '' A) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘK, hΘA⟩ := h.exists_diffeomorph_family
  refine ⟨K, Θ 1, hK, hKO, o.preserves_of_diffeomorph_family Θ hΘ (Diffeomorph.ext hΘ0) 1,
    hΘK 1, ?_⟩
  rw [image_image]
  exact image_congr hΘA

end FurtherTheorems.GraphLikeBasis
