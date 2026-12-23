/-
The intersection form of a 2-handlebody.
-/
import Canon.Lemmas.Kirby.OrientedTube
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.FurtherNotions.CheegerChernSimons.FundamentalCycle
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.SurgeryProducts
import Canon.Lemmas.RelativeCohomology.CupOrder
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.MixedLemmas.SmoothManifold.DualCocycle

/-!
# The intersection form of a 2-handlebody

The second homology of the 2-handlebody of a framed link with `n` components is `ℤⁿ`, and the
intersection numbers are the values of the linking matrix.

## Main results

* `Kirby.IsTwoHandlebody.exists_linearEquiv_isIntersectionNumber`
* `Kirby.IsTwoHandlebody.bijective_push`: points of the boundary may be left out.
-/

open AlgebraicTopology Metric Topology TopManifold FurtherNotions.QuadraticCorrection
open FarTopology.Rho MixedLemmas MixedLemmas.HalfSolvable
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Kirby

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {μ : TopManifold.Orientation (2 + 2) W}

/-- A 2-handlebody is compact and Hausdorff. -/
theorem IsTwoHandlebody.compactSpace_and_t2Space (h : IsTwoHandlebody L W o) :
    CompactSpace W ∧ T2Space W := by
  have := h.1
  obtain ⟨-, T, -, φ, g, η, hd⟩ := h
  have hmaps := FurtherNotions.SpinSurface.isHandleMaps hd
  exact ⟨hmaps.compactSpace, hmaps.t2Space⟩

/-- A 2-handlebody is a topological manifold. -/
theorem IsTwoHandlebody.isTopologicalManifold (h : IsTwoHandlebody L W o) :
    IsTopologicalManifold (2 + 2) W := by
  obtain ⟨_, _⟩ := h.compactSpace_and_t2Space
  exact isTopologicalManifold_of_compactSpace (n := 4) fun z : W =>
    ⟨chartAt _ z, mem_chart_source _ z⟩

/-- A 2-handlebody without some points of its boundary is a topological manifold with the same
interior and the same second homology. -/
theorem IsTwoHandlebody.bijective_push (h : IsTwoHandlebody L W o) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {g : C(X, W)}
    (hg : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g) (hgi : Function.Injective g)
    (hgr : (𝓡∂ 4).interior W ⊆ Set.range g) :
    IsTopologicalManifold (2 + 2) X ∧ IsOpenEmbedding (g.comp (interiorInclusion X)) ∧
      Function.Bijective (push₂ g) := by
  have hW := h.isTopologicalManifold
  have hge : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap g.continuous hgi
      (IsLocalDiffeomorph.isLocalHomeomorph hg).isOpenMap
  have := hW.1
  have := hW.2.1
  have := hge.isEmbedding.secondCountableTopology
  have := hge.isEmbedding.t2Space
  have hX : IsTopologicalManifold (2 + 2) X := isTopologicalManifold_of_forall_exists_chart (n := 4)
    fun z : X => ⟨chartAt _ z, mem_chart_source _ z⟩
  have hgo := hge.comp (isOpenEmbedding_interiorInclusion hX)
  refine ⟨hX, hgo, bijective_push_of_interior hX hW hgo fun q hq => ?_⟩
  obtain ⟨p, rfl⟩ := hgr ((Published3.manifoldInterior_eq_interior 4 W).subset hq)
  exact ⟨p, mem_manifoldInterior_iff.2 fun hp => mem_manifoldInterior_iff.1 hq
    ((mem_boundary_iff_of_isOpenEmbedding hge p).2 hp), rfl⟩

/-- **The intersection form of a 2-handlebody is the linking matrix.** -/
theorem IsTwoHandlebody.exists_linearEquiv_isIntersectionNumber (h : IsTwoHandlebody L W o)
    (hμ : Published3.IsTopologicalOrientation o μ) :
    ∃ e : H₂ W ≃ₗ[ℤ] (Fin n → ℤ), ∀ x y, IsIntersectionNumber μ x y
      (e x ⬝ᵥ L.toLink.linkingMatrix L.framing *ᵥ e y) := by
  have := h.1
  obtain ⟨f⟩ : Nonempty (H₂ W ≃ₗ[ℤ] (Fin n → ℤ)) := nonempty_homologyTwo_twoHandlebody h
  obtain ⟨T, hT, hlk, φ, g, η, hd⟩ := h.exists_preservesOrientation
  obtain ⟨_, _⟩ := h.compactSpace_and_t2Space
  have hW := h.isTopologicalManifold
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 3) o
  choose K α hα using exists_isDualCocycle hW μ
  have hαb := fun x => (hα x).mem_relativeCocycles_boundary
  have hcap := fun x => (hα x).isCapClass hμ hz
  let a (x : H₂ W) : Fin n → ℤ := crossValue φ (α x)
  have hval : ∀ (y : singularCocyclesB ℤ W ℤ 2) x,
      singularCocycleEval ℤ 2 y x = ∑ i, a x i * capValue φ y.1 i := fun y x => by
    rw [← (hcap x).eq_singularCocycleEval, linearCombination_cochainCup_comm hz.2.1 (hαb x)
      (mem_singularCocycles_iff.1 y.2)]
    exact linearCombination_cochainCup_eq_sum hT hd hz ⟨α x, hαb x⟩ (mem_singularCocycles_iff.1 y.2)
  -- the values are coordinates of the class
  choose y hy using fun i => exists_singularCocycleEval_eq (X := W) (k := 2)
    ((LinearMap.proj i).comp f.toLinearMap)
  let D : Matrix (Fin n) (Fin n) ℤ := fun i k => capValue φ (y k).1 i
  have hD : ∀ x, D.vecMulLinear (a x) = f x := fun x => funext fun k =>
    (hval (y k) x).symm.trans (LinearMap.congr_fun (hy k) x)
  have hs : Function.Surjective D.vecMulLinear := fun v => ⟨a (f.symm v), by rw [hD]; simp⟩
  let g' := LinearEquiv.ofBijective D.vecMulLinear
    ⟨OrzechProperty.injective_of_surjective_endomorphism _ hs, hs⟩
  have he : ∀ x, (f.trans g'.symm) x = a x := fun x => g'.symm_apply_eq.2 (hD x).symm
  refine ⟨f.trans g'.symm, fun x y => ?_⟩
  rw [he, he]
  convert (hα x).isIntersectionNumber hW y
  rw [← (hcap y).eq_singularCocycleEval]
  refine Eq.trans ?_ (linearCombination_cochainCup_eq_sum hT hd hz ⟨α x, hαb x⟩ (hα y).mem.2).symm
  have hcv : ∀ i, capValue φ (α y) i = ∑ j, L.toLink.linkingMatrix L.framing i j * a y j :=
    fun i => by
      rw [capValue_eq_sum hT hd ⟨α y, hαb y⟩, ← funext hlk]
      rfl
  simp only [hcv]
  rfl

end Kirby
