/-
The first Chern class of a class of triangles on the handlebodies.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.TriangleFields
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TupleValue

/-!
# The first Chern class of a class of triangles on the handlebodies

A class `ψ` of triangles has a combinatorial value on every triply periodic domain.  It is the sum
of the jumps of the domain along the circles of the second and third families, times the differences
there of the primitives that the first Chern class of the `Spin^c` structure of `ψ` has on the
handlebodies.

## Main results

All names are in the namespace `FloerAnalysis.TriangleSpinClass`.

* `IsPlacement.exists_hasCirclePrimitives`: the differences of the primitives.
* `IsPlacement.hasChernValue`: the first Chern class has on a triply periodic domain the value of
  the class.
-/

open scoped Manifold ContDiff Real
open HeegaardFloer Manifold Set FloerAnalysis.IND FloerAnalysis.TransverseField
open FloerTheory.NegativeDefinite

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {M N X : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {G G' d : ℕ} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {oX : Manifold.Orientation (𝓡∂ 4) X} {U V : Set M}
  {U' V' : Set N} {ι : S → M} {ι' : S → N} {c : M × unitInterval → X} {j : N → X}
  {a b g : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ g)) x y v}
  {s : SpinCStructure oX}

/-- **The first Chern class of a class of triangles on the handlebodies.**  Its primitives there
differ along the circles of the second and third families by numbers `β k` and `γ k`, and the value
of the class on a triply periodic domain is the sum of the jumps times these numbers. -/
theorem IsPlacement.exists_hasCirclePrimitives (H : IsPlacement oM oN U U' ι ι' c j)
    (h : IsSurfaceComplexStructure oM G U V ι) (h' : IsSurfaceComplexStructure oN G' U' V' ι')
    (hT : IsPointedTriple a b g z)
    (hs : IsTriangleSpinClass oM oN s c j U V U' V' ι ι' a b g z ψ) :
    ∃ (β γ : Fin d → ℤ) (J : AlmostComplexPair oX)
      (φ : AlgebraicTopology.relativeCocycles ℤ X ℤ (∅ : Set X) 2), J.spinC = s ∧
      J.IsChernClass (Submodule.Quotient.mk φ) ∧
      HasCirclePrimitives (fun σ => (φ.1 σ : ℚ)) c j U V V' ι ι' b g β γ ∧
      ∀ P ja jb jc l, HasPeriodicBoundary a b g z P ja jb jc → HasTriangleChernPairing z ψ P l →
        l = ∑ k, jb k * β k + ∑ k, jc k * γ k := by
  have := hT.1.compactSpace
  obtain ⟨V, -, -, -, hV, hPa, hPb, hPc, -⟩ := FurtherNotions.TriangleChern.exists_field_section hT
  obtain ⟨Φ, hΦ⟩ := exists_push hV
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
    (a := a) (b := b) (c := g) hu
  obtain ⟨va, hva⟩ := exists_isBoundaryLift
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1) (hedge 0 (by omega))
  obtain ⟨Y, β, γ, J, φ, hY, hβ, hγ, hJ, hφ, hp⟩ :=
    H.exists_isTupleField h h' hT hs hV hPa hPb hPc hΦ hu rfl hva
  exact ⟨β + 1, γ + 1, J, φ, hJ, hφ, hp, fun P ja jb jc l hP hl =>
    hY.eq_sum_of_hasTriangleChernPairing hT hV hPa hPb hPc hΦ hu hva hβ hγ hP hl⟩

/-- **The value of the first Chern class on a triply periodic domain** is that of the class of
triangles.  The domain lies in the product of the first handlebody with the interval, and is closed
there and in the other two handlebodies. -/
theorem IsPlacement.hasChernValue (H : IsPlacement oM oN U U' ι ι' c j)
    (h : IsSurfaceComplexStructure oM G U V ι) (h' : IsSurfaceComplexStructure oN G' U' V' ι')
    (hT : IsPointedTriple a b g z)
    (hs : IsTriangleSpinClass oM oN s c j U V U' V' ι ι' a b g z ψ) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} {l : ℤ} (hP : HasPeriodicBoundary a b g z P ja jb jc)
    (hl : HasTriangleChernPairing z ψ P l) {F A B C : Set X} (hF : F ⊆ c '' (U ×ˢ univ))
    (hA : A ⊆ c '' (U ×ˢ univ)) (hB : B ⊆ (fun q => c (q, 0)) '' V) (hC : C ⊆ j '' V')
    {a' : Fin d → Circle → X} {ζ : AlgebraicTopology.singularChain X 2}
    (hζ : IsCobordismMap.IsClosedDomain F A B C a' (fun k s => c (ι (b k s), 0))
      (fun k s => c (ι (g k s), 1)) ja jb jc ζ) : IsCobordismMap.HasChernValue s ζ l := by
  obtain ⟨β, γ, J, φ, rfl, hφ, ⟨GA, GB, GC, ζA, ζB, ζC, hGA, hGB, hGC, hpA, hpB, hpC, hb, hg⟩,
    hval⟩ := H.exists_hasCirclePrimitives h h' hT hs
  rw [hval P ja jb jc l hP hl]
  refine hasChernValue_of_linearCombination_eq hφ hζ ?_
  have hUc : IsClosed U := h.isHeegaardSplitting.isClosed_fst
  have := isCompact_iff_compactSpace.1 hUc.isCompact
  have hιU (p) : ι p ∈ U := (h.range_eq.le ⟨p, rfl⟩).1
  have hιV (p) : ι p ∈ V := (h.range_eq.le ⟨p, rfl⟩).2
  have hιV' (p) : ι' p ∈ V' := (h'.range_eq.le ⟨p, rfl⟩).2
  let lo (t : unitInterval) (k : C(Circle, S)) : C(Circle, U × unitInterval) :=
    ⟨fun w => (⟨ι (k w), hιU _⟩, t), by have := h.contMDiff.continuous; fun_prop⟩
  let b₀ : Fin d → C(Circle, S) := fun k => ⟨b k, (hT.2.2.1.1 k).contMDiff.continuous⟩
  let g₀ : Fin d → C(Circle, S) := fun k => ⟨g k, (hT.2.2.2.1.1 k).contMDiff.continuous⟩
  let up (k : C(Circle, S)) : C(Circle, V) := ⟨fun w => ⟨ι (k w), hιV _⟩, by
    have := h.contMDiff.continuous; fun_prop⟩
  let up' (k : C(Circle, S)) : C(Circle, V') := ⟨fun w => ⟨ι' (k w), hιV' _⟩, by
    have := h'.contMDiff.continuous; fun_prop⟩
  have hjA : Function.Injective GA := fun x y hxy => by
    rw [hGA, hGA] at hxy
    have h1 := H.injOn (.inr x.1.2) (.inr y.1.2) hxy
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  have key := linearCombination_eq_of_isClosedDomain (j := GA) (j' := GB) (j'' := GC)
    (GA.continuous.isClosedEmbedding hjA).isEmbedding
    (by
      rw [show ⇑GB = _ from funext hGB]
      exact H.isBoundaryPiece_zero.2.1.isEmbedding.comp .subtypeVal)
    (by
      rw [show ⇑GC = _ from funext hGC]
      exact H.isBoundaryPiece.2.1.isEmbedding.comp .subtypeVal) hpA hpB hpC
    (hF.trans (image_subset_iff.2 fun x hx => ⟨(⟨x.1, hx.1⟩, x.2), hGA _⟩))
    (hA.trans (image_subset_iff.2 fun x hx => ⟨(⟨x.1, hx.1⟩, x.2), hGA _⟩))
    (hB.trans (image_subset_iff.2 fun x hx => ⟨⟨x, hx⟩, hGB _⟩))
    (hC.trans (image_subset_iff.2 fun x hx => ⟨⟨x, hx⟩, hGC _⟩)) hζ
    (b₀ := fun k => lo 0 (b₀ k)) (c₀ := fun k => lo 1 (g₀ k)) (b₁ := fun k => up (b₀ k))
    (c₁ := fun k => up' (g₀ k)) (fun k w => hGA _) (fun k w => hGA _) (fun k w => hGB _)
    (fun k w => (hGC _).trans (H.apply_surface h' _))
  rw [key]
  push_cast
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  · exact hb k _ _ fun _ => ⟨rfl, rfl, rfl⟩
  · exact hg k _ _ fun _ => ⟨rfl, rfl, rfl⟩

end FloerAnalysis.TriangleSpinClass

end
