import Canon.Lemmas.DiscEmbedding.Grope.FlatNegligible
import Canon.Lemmas.Manifold.SaddleFlow
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.TopManifold.SubtypeChart
import Canon.Manifold3.Incompressible
import Canon.Published3.FourManifold.LocallyFlat

/-!
# Flat points and negligible subsets

The proof of the disc embedding theorem has its own flat points of a subset of a 4-manifold, and
calls a subset negligible when its removal makes no loop essential.

## Main results

* `Published3.Links.FlatNegligible.isFlatAt_iff`: the flat points of a subset are its locally flat
  points of dimension two.
* `Published3.Links.FlatNegligible.isNegligible_iff`: a subset is negligible if and only if its
  complement is `π₁`-injective.
-/

open Set TopManifold

namespace Published3.Links.FlatNegligible

variable {M : Type*} [TopologicalSpace M]

/-- The plane `0 × ℂ` goes to the plane of the first two coordinates. -/
theorem coord_swap_mem_coordPlane (q : ℂ × ℂ) :
    Manifold.SaddleFlow.coord q.swap ∈ coordPlane 4 2 ↔ q.1 = 0 := by
  rw [mem_coordPlane_four_two_iff, Complex.ext_iff]
  rfl

/-- **Flat points.** At its points a subset is flat in the sense of the proofs if and only if it is
locally flat of dimension two. -/
theorem isFlatAt_iff {C : Set M} {y : M} (hy : y ∈ C) :
    DiscEmbedding.IsFlatAt C y ↔ IsLocallyFlatAt 4 2 C y := by
  let L : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    (Homeomorph.prodComm ℂ ℂ).trans Manifold.SaddleFlow.coord.toHomeomorph
  have hL : ∀ q, L q ∈ coordPlane 4 2 ↔ q.1 = 0 := coord_swap_mem_coordPlane
  constructor
  · rintro ⟨e, hye, he⟩
    refine ⟨by decide, hy, e.symm.transHomeomorph L, hye,
      (image_source_inter_eq_iff _ _ _).2 fun x hx => ?_⟩
    have := he _ (e.map_target hx)
    rw [e.right_inv hx] at this
    exact this.trans (hL _).symm
  · rintro ⟨-, -, Φ, hyΦ, hΦ⟩
    refine ⟨(Φ.transHomeomorph L.symm).symm, hyΦ, fun q hq => ?_⟩
    have hq' : L q ∈ Φ.target := hq
    have := (image_source_inter_eq_iff _ _ _).1 hΦ _ (Φ.map_target hq')
    rw [Φ.right_inv hq'] at this
    exact this.trans (hL q)

/-- **Negligible subsets.** A subset `C` is negligible in `Y` if and only if the part of `Y` outside
`C` is `π₁`-injective in `Y`. -/
theorem isNegligible_iff (Y C : Set M) :
    DiscEmbedding.IsNegligible Y C ↔ Manifold3.IsPi1Injective {y : Y | (y : M) ∉ C} := by
  let h : {y : Y | (y : M) ∉ C} ≃ₜ ↥(Y \ C) :=
    { toFun := fun y => ⟨y, y.1.2, y.2⟩
      invFun := fun y => ⟨⟨y, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have key : ∀ x : {y : Y | (y : M) ∉ C},
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C({y : Y | (y : M) ∉ C}, Y)) x) ↔
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion (sdiff_subset : Y \ C ⊆ Y)) (h x)) := fun x => by
    have hb := FundamentalGroup.map_homeomorph_bijective h x
    have hf : ⇑(FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C({y : Y | (y : M) ∉ C}, Y)) x) =
        FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : Y \ C ⊆ Y)) (h x) ∘
          FundamentalGroup.map (h : C({y : Y | (y : M) ∉ C}, ↥(Y \ C))) x :=
      funext fun g => FundamentalGroup.map_comp_apply
        (ContinuousMap.inclusion (sdiff_subset : Y \ C ⊆ Y))
        (h : C({y : Y | (y : M) ∉ C}, ↥(Y \ C))) x g
    rw [hf]
    exact Function.Injective.of_comp_iff' _ hb
  exact ⟨fun hn x => (key x).2 (hn.injective_map _),
    fun hi => .of_injective fun y => (key (h.symm y)).1 (hi _)⟩

end Published3.Links.FlatNegligible
