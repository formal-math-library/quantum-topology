/-
The boundary of the complement of a lens depends only on the surface and the height.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensCurves

/-!
# Doubles over lenses

The complement of a lens over the boundary of a side has the double of a part of this surface as its
boundary. In the coordinates of the collar it is given by the fold and the height alone. So lenses
in two manifolds have diffeomorphic doubles when a diffeomorphism of the surfaces keeps the height.

## Main result

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_diffeo`: doubles are diffeomorphic.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X X₁ : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {S₁ : SideFunctor X₁ C} {T : BendTheory C} {R : SideReading S T} {R₁ : SideReading S₁ T}
  {V : BasedSide X} {V₁ : BasedSide X₁}

namespace SideReading.Lens

variable (L : R.Lens V) (L₁ : R₁.Lens V₁)

/-- **Maps of doubles** from maps of the surfaces which keep the height. -/
private theorem exists_map (ha : L₁.fold = L.fold) {θ : R.surface V → R₁.surface V₁}
    (hθ : ContMDiff (𝓡 2) (𝓡 2) ∞ θ) (he : ∀ x, L₁.height (θ x) = L.height x) :
    ∃ b : R.surface L.side → R₁.surface L₁.side, ContMDiff (𝓡 2) (𝓡 2) ∞ b ∧
      ∀ y x, ∀ t ∈ Icc (-4 : ℝ) 4, R.incl L.side y = L.flow t (R.incl V x) →
        R₁.incl L₁.side (b y) = L₁.flow t (R₁.incl V₁ (θ x)) := by
  have hI : Icc (-4 : ℝ) 4 ⊆ Icc (-16) 16 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hi := (R.isSmoothEmbedding L.side).contMDiff
  have hc : ∀ y, ∃ x, ∃ t ∈ Icc (-4 : ℝ) 4, L.fold (t - L.height x) + L.height x = 0 ∧
      L.flow t (R.incl V x) = R.incl L.side y := fun y => L.range_incl_side.le (mem_range_self y)
  obtain ⟨q, hq, hqi⟩ := R.exists_contMDiff_lift V (L.contMDiff_back.comp hi) fun y => by
    obtain ⟨x, t, ht, -, h⟩ := hc y
    rw [comp_apply, ← h, L.time_flow (hI ht), L.isCollared.isFlowOf.neg_apply]
    exact (R.range_incl V).le (mem_range_self x)
  have hqx : ∀ y x, ∀ t ∈ Icc (-4 : ℝ) 4, R.incl L.side y = L.flow t (R.incl V x) →
      q y = x ∧ L.time (R.incl L.side y) = t := fun y x t ht h => by
    refine ⟨(R.isSmoothEmbedding V).isEmbedding.injective ?_, by rw [h, L.time_flow (hI ht)]⟩
    rw [hqi, comp_apply, h, L.time_flow (hI ht), L.isCollared.isFlowOf.neg_apply]
  obtain ⟨b, hb, hbi⟩ := R₁.exists_contMDiff_lift L₁.side
    (L₁.isCollared.isFlowOf.contMDiff.comp ((L.contMDiff_time.comp hi).prodMk
      ((R₁.isSmoothEmbedding V₁).contMDiff.comp (hθ.comp hq)))) fun y => by
    obtain ⟨x, t, ht, h0, h⟩ := hc y
    obtain ⟨h1, h2⟩ := hqx y x t ht h.symm
    refine (R₁.range_incl L₁.side).le (L₁.range_incl_side.ge ⟨θ x, t, ht, ?_, ?_⟩)
    · rwa [ha, he]
    · simp only [comp_apply, h1, h2]
  refine ⟨b, hb, fun y x t ht h => ?_⟩
  obtain ⟨h1, h2⟩ := hqx y x t ht h
  rw [hbi]
  simp only [comp_apply, h1, h2]

/-- Near the basepoint the surface lies in the boundary of the complement of the lens. -/
private theorem exists_germ : ∃ g : R.surface V → R.surface L.side,
    ∀ᶠ x in 𝓝 (R.surface V).point, R.incl L.side (g x) = R.incl V x := by
  have : Nonempty (R.surface L.side) := ⟨(R.surface L.side).point⟩
  refine ⟨fun x => invFun (R.incl L.side) (R.incl V x), ?_⟩
  have h : ContinuousAt L.height (R.surface V).point :=
    L.isLensHeight.isMorseFunction.1.continuous.continuousAt
  filter_upwards [h.eventually (lt_mem_nhds (a := -1 / 2)
    (by rw [L.isLensHeight.apply_point]; norm_num))] with x hx
  refine invFun_eq (L.range_incl_side.ge ⟨x, 0, by norm_num, ?_, L.isCollared.isFlowOf.map_zero _⟩)
  rw [L.isFold.apply_of_le _ (by linarith)]
  ring

/-- **The double depends only on the surface and the height.** -/
theorem exists_diffeo {θ : Diffeo (R.surface V) (R₁.surface V₁)} (ha : L₁.fold = L.fold)
    (he : ∀ x, L₁.height (θ x) = L.height x)
    (ho : ∀ g, (∀ᶠ x in 𝓝 (R.surface V).point, R.incl L.side (g x) = R.incl V x) →
      PreservesOrientationAt (R.surface V).surface.orientation
        (R.surface L.side).surface.orientation g (R.surface V).point)
    (ho₁ : ∀ g, (∀ᶠ x in 𝓝 (R₁.surface V₁).point, R₁.incl L₁.side (g x) = R₁.incl V₁ x) →
      PreservesOrientationAt (R₁.surface V₁).surface.orientation
        (R₁.surface L₁.side).surface.orientation g (R₁.surface V₁).point) :
    ∃ Θ : Diffeo (R.surface L.side) (R₁.surface L₁.side), ∀ y x, ∀ t ∈ Icc (-4 : ℝ) 4,
      R.incl L.side y = L.flow t (R.incl V x) →
        R₁.incl L₁.side (Θ y) = L₁.flow t (R₁.incl V₁ (θ x)) := by
  have hi := (R.isSmoothEmbedding L.side).isEmbedding.injective
  have hi₁ := (R₁.isSmoothEmbedding L₁.side).isEmbedding.injective
  obtain ⟨b, hb, hbi⟩ := L.exists_map L₁ ha θ.toDiffeomorph.contMDiff he
  obtain ⟨b', hb', hbi'⟩ := L₁.exists_map L ha.symm θ.symm.toDiffeomorph.contMDiff fun x => by
    rw [← he]
    exact congrArg _ (θ.toDiffeomorph.apply_symm_apply x)
  let Θ : R.surface L.side ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R₁.surface L₁.side :=
    { toFun := b
      invFun := b'
      left_inv := fun y => by
        obtain ⟨x, t, ht, -, h⟩ := L.range_incl_side.le (mem_range_self y)
        refine hi ((hbi' _ _ t ht (hbi y x t ht h.symm)).trans (Eq.trans ?_ h))
        exact congrArg (fun x => L.flow t (R.incl V x)) (θ.toDiffeomorph.symm_apply_apply x)
      right_inv := fun y => by
        obtain ⟨x, t, ht, -, h⟩ := L₁.range_incl_side.le (mem_range_self y)
        refine hi₁ ((hbi _ _ t ht (hbi' y x t ht h.symm)).trans (Eq.trans ?_ h))
        exact congrArg (fun x => L₁.flow t (R₁.incl V₁ x)) (θ.toDiffeomorph.apply_symm_apply x)
      contMDiff_toFun := hb
      contMDiff_invFun := hb' }
  have hface : ∀ x y, R.incl L.side y = R.incl V x → R₁.incl L₁.side (b y) = R₁.incl V₁ (θ x) :=
    fun x y h => (hbi y x 0 (by norm_num) (by rw [L.isCollared.isFlowOf.map_zero, h])).trans
      (L₁.isCollared.isFlowOf.map_zero _)
  have hpoint : b (R.surface L.side).point = (R₁.surface L₁.side).point := by
    refine hi₁ ((hface _ _ ((R.incl_point _).trans (R.incl_point _).symm)).trans ?_)
    rw [θ.map_point, R₁.incl_point, R₁.incl_point]
  refine ⟨⟨Θ, fun y => ?_, hpoint⟩, hbi⟩
  obtain ⟨g, hg⟩ := L.exists_germ
  obtain ⟨g₁, hg₁⟩ := L₁.exists_germ
  have h1 := ho g hg
  have h2 := ho₁ g₁ hg₁
  have hd : ∀ {F F' : BasedSurface} {g : F → F'}, PreservesOrientationAt F.surface.orientation
      F'.surface.orientation g F.point → MDifferentiableAt (𝓡 2) (𝓡 2) g F.point := fun h =>
    mdifferentiableAt_of_mfderiv_injective (PreservesOrientation.bijective h).injective
  have h3 : b ∘ g =ᶠ[𝓝 (R.surface V).point] g₁ ∘ θ := by
    filter_upwards [hg, θ.toDiffeomorph.continuous.continuousAt.eventually
      (θ.map_point.symm ▸ hg₁)] with x hx hx'
    exact hi₁ ((hface x _ hx).trans hx'.symm)
  have h4 : PreservesOrientationAt (R.surface L.side).surface.orientation
      (R₁.surface L₁.side).surface.orientation b (g (R.surface V).point) := by
    refine PreservesOrientationAt.of_comp_right h1 (PreservesOrientationAt.congr ?_ h3)
      (hb.mdifferentiable (by simp) _) (hd h1)
    exact PreservesOrientationAt.comp (θ.map_point.symm ▸ h2) (θ.isOrientationPreserving _)
      (θ.map_point.symm ▸ hd h2) (θ.toDiffeomorph.contMDiff.mdifferentiable (by simp) _)
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hb.of_le (by simp)).contMDiffAt)
    (fun y _ => bijective_differential (n := ∞) (Θ.isLocalDiffeomorph y) (by simp)) (mem_univ _) h4
    (mem_univ y)

end SideReading.Lens

end FurtherProofs.FloerNaturality

end
