/-
Incompressible tori: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.TorusDecomposition.Proofs.DefiningFunction
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.SmoothTorus
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Incompressible tori in a 3-manifold

The proofs use tori with an open product neighbourhood in the interior that are injective on
fundamental groups, `NormalSurfaces.TorusUniqueness.IsInnerTorus`.  The official incompressible
tori, `Manifold3.IsIncompressibleTorus`, are the smoothly embedded tori injective on fundamental
groups; they may lie in the boundary.  For a smoothly embedded torus in the interior of an
orientable 3-manifold the two notions agree, and the inner tori are exactly the subsets that some
isotopy with compact support in the interior moves to an official incompressible torus in the
interior.

## Main results

* `Published2.Links.Manifold3.isInnerTorus_iff_isIncompressibleTorus`: smoothly embedded tori.
* `Published2.Links.Manifold3.isInnerTorus_iff_exists_isotopic`: all inner tori.
-/

open Set Topology NormalSurfaces TorusUniqueness
open scoped Manifold ContDiff

namespace Published2.Links.Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A smoothly embedded torus in the interior of an orientable 3-manifold is the middle of an open
product neighbourhood in the interior. -/
theorem exists_collar_of_isSmoothEmbedding (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    {f : Circle × Circle → M} (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞ f)
    (hint : range f ⊆ (𝓡∂ 3).interior M) :
    ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ range c ⊆ (𝓡∂ 3).interior M ∧
      ∀ p, c (p, 0) = f p := by
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨X, _, _, _, _, κ, -, hκ, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ 3) M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.refl ℝ _)
  choose g hg using fun p => hκr.superset (hint (mem_range_self p))
  have hge : IsEmbedding g := .of_comp (hκ.isInducing.continuous_iff.2 (by
    rw [show κ ∘ g = f from funext hg]
    exact hf.isEmbedding.continuous)) hκ.continuous
    (by rw [show κ ∘ g = f from funext hg]; exact hf.isEmbedding)
  have hgf : ∀ x, x ∈ range g ↔ κ x ∈ range f := fun x =>
    ⟨fun ⟨p, hp⟩ => ⟨p, by rw [← hg, hp]⟩, fun ⟨p, hp⟩ => ⟨p, hκ.injective ((hg p).trans hp)⟩⟩
  have : Nonempty X := ⟨g 1⟩
  have hXo : Canon.IsOrientableManifold 3 X :=
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM).of_isOpenEmbedding hκ
  have htorus : Canon.IsOrientableManifold 2 (Circle × Circle) :=
    Canon.isOrientableManifold_two_of_prod_real
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        (eq_univ_of_forall TopManifold.exists_chart_circle_prod_circle))
      Canon.isOrientableManifold_torusLine
  obtain ⟨c, hc, hc0⟩ := Canon.isTwoSided_of_isOrientableManifold hXo
    Canon.manifoldInterior_eq_univ_of_chartedSpace (isCompact_range hge.continuous)
    (fun x hx => by
      obtain ⟨p, hp⟩ := (hgf x).1 hx
      have hpi : (𝓡∂ 3).IsInteriorPoint (f p) := hint (mem_range_self p)
      obtain ⟨O, F, hO, hpO, hF, hFO, v, hv⟩ :=
        TorusFamily.exists_sliceFunction (by simp [Module.finrank_prod]) hf hpi
      obtain ⟨e, he, hpe, heO, heF⟩ := Canon.exists_levelChart hO hF hpO
        ⟨v, fun hb => absurd hb (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hpi), hv⟩
      refine ⟨((hκ.toOpenPartialHomeomorph κ).trans e).trans
        (EuclideanHalfSpace.expChart 3).symm, ⟨⟨mem_univ _, ?_⟩, ?_⟩, fun y hy => ?_⟩
      · exact (hp ▸ hpe : κ x ∈ e.source)
      · show 0 < (e (κ x)).1 0
        rw [← hp]
        exact lt_of_le_of_ne (e (f p)).2 fun h0 =>
          ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hpi
            ((Canon.mem_boundary_iff_chart_zero e hpe).2 h0.symm)
      · have hye : κ y ∈ e.source := hy.1.2
        rw [hgf, hFO _ (heO hye), ← heF _ hye]
        simp [EuclideanHalfSpace.expChart_symm_apply])
    (htorus.of_homeomorph hge.toHomeomorph)
  let T : (Circle × Circle) × ℝ ≃ₜ range g × Ioo (-1 : ℝ) 1 :=
    hge.toHomeomorph.prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph
  refine ⟨κ ∘ c ∘ T, hκ.comp (hc.comp T.isOpenEmbedding), ?_, fun p => ?_⟩
  · rw [← hκr]
    exact range_comp_subset_range _ _
  · have h0 : T (p, 0) = (hge.toHomeomorph p, ⟨0, by simp⟩) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      simp only [T, orderIsoIooNegOneOne]
      exact zero_div _
    show κ (c (T (p, 0))) = f p
    rw [h0, hc0]
    exact hg p

/-- **For smoothly embedded tori the two notions agree**: a smoothly embedded torus in the interior
of an orientable 3-manifold is an inner torus of the proofs exactly when it is an incompressible
torus in the official sense. -/
theorem isInnerTorus_iff_isIncompressibleTorus (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    {f : Circle × Circle → M} (hf : Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞ f)
    (hint : range f ⊆ (𝓡∂ 3).interior M) :
    IsInnerTorus (range f) ↔ _root_.Manifold3.IsIncompressibleTorus (𝓡∂ 3) (range f) := by
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  refine ⟨fun h => ⟨⟨f, hf, rfl⟩, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  obtain ⟨c, hc, hcr, hc0⟩ := exists_collar_of_isSmoothEmbedding hM hf hint
  refine ⟨c, hc, ?_, congrArg range (funext hc0)⟩
  rwa [TopManifold.other_manifoldInterior_eq_modelInterior]

/-- **The inner tori are the incompressible tori up to isotopy**: a subset `F` of an orientable
smooth 3-manifold is an inner torus of the proofs exactly when the end `G` of some isotopy of the
identity, with compact support `K` in the interior, carries it to an official incompressible torus
in the interior. -/
theorem isInnerTorus_iff_exists_isotopic (hM : Manifold.IsOrientableB (𝓡∂ 3) M) {F : Set M} :
    IsInnerTorus F ↔ ∃ (K : Set M) (G : M ≃ₜ M), IsCompact K ∧ K ⊆ (𝓡∂ 3).interior M ∧
      Canon.IsIsotopicToIdRel Kᶜ G ∧ _root_.Manifold3.IsIncompressibleTorus (𝓡∂ 3) (G '' F) ∧
        G '' F ⊆ (𝓡∂ 3).interior M := by
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  constructor
  · rintro ⟨⟨c, hc, hcr, rfl⟩, hinj⟩
    rw [TopManifold.other_manifoldInterior_eq_modelInterior] at hcr
    obtain ⟨X, _, _, _, _, κ, hκd, hκ, hκr⟩ := Canon.exists_interiorManifold_of_equiv
      (𝓡∂ 3) M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.refl ℝ _)
    choose d hd using fun p => hκr.superset (hcr (mem_range_self p))
    have hdo : IsOpenEmbedding d :=
      IsOpenEmbedding.of_comp d hκ (by rwa [show κ ∘ d = c from funext hd])
    obtain ⟨Ψ, e, K, hK, -, hΨ, -, he, hed, heK, he0⟩ := exists_isotopic_smooth_collar hdo
    obtain ⟨G, hG, hGκ, -⟩ := hΨ.exists_extend hκ hK subset_rfl
    have hmid : (range fun k => κ (e (k, 0))) = G '' range fun k => c (k, 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun k => by rw [Function.comp_apply, ← hd, hGκ, he0])
    refine ⟨κ '' K, G, hK.image hκ.continuous, hκr ▸ image_subset_range _ _,
      hG.mono subset_union_left, ⟨⟨fun k => κ (e (k, 0)), isSmoothEmbedding_level (hκ.comp he)
        fun p => (hed p).comp (K := 𝓡∂ 3) (P := M) (hκd _), hmid⟩, hinj.image G⟩, ?_⟩
    rw [← hmid, ← hκr]
    exact range_comp_subset_range _ _
  · rintro ⟨-, G, -, -, -, ⟨⟨f, hf, hfr⟩, hinj⟩, hint⟩
    rw [← hfr] at hint
    obtain ⟨c, hc, hcr, hc0⟩ := exists_collar_of_isSmoothEmbedding hM hf hint
    have hF : G.symm '' (G '' F) = F := G.toEquiv.symm_image_image F
    refine ⟨⟨G.symm ∘ c, G.symm.isOpenEmbedding.comp hc, ?_, ?_⟩,
      hF ▸ Canon.IsPi1Injective.image hinj G.symm⟩
    · rw [range_comp, ← Canon.image_manifoldInterior G.symm,
        TopManifold.other_manifoldInterior_eq_modelInterior]
      exact image_mono hcr
    · rw [← hF, ← hfr, ← range_comp]
      exact congrArg range (funext fun p => congrArg G.symm (hc0 p))

end Published2.Links.Manifold3
