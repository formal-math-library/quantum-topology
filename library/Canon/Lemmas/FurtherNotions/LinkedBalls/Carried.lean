/-
Cobordisms of linked balls with the surface carried by a diffeomorphism of the outer ball.
-/
import Canon.Lemmas.FoamCategories.Ball.CollarMap
import Canon.Lemmas.FoamCategories.Ball.Framing

/-!
# Carried surfaces

A diffeomorphism of the outer ball that fixes its sphere and carries the inner ball of one
cobordism to that of another carries the surface of the first, with its framing if there is one,
into the region of the second, where it is again the surface of a cobordism.  When the
diffeomorphism is the last stage of an isotopy that fixes both spheres pointwise and a neighbourhood
of one of them, the carried cobordism has the same composites on the side of the other sphere.

## Main definitions and results

* `FurtherNotions.LinkedBalls.carry`: the carried cobordism.
* `FurtherNotions.LinkedBalls.isComposite_of_carry_inner`: an isotopy fixed near the outer sphere
  changes no composite with an inner cobordism.
* `FurtherNotions.LinkedBalls.isComposite_of_carry_outer`: an isotopy fixed near the inner ball changes
  no composite with an outer cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold FoamCat

noncomputable section

namespace FurtherNotions.LinkedBalls

variable {W X Y Z : BallLink} {framed framed' : Bool}

/-- The differential of a diffeomorphism is injective. -/
theorem injective_mfderiv (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (y : Y.space) :
    Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) T y) :=
  (T.mfderivToContinuousLinearEquiv (by simp) y).injective

/-- The cobordism with the inner ball of `g` and the surface and framing of `f` carried by the
diffeomorphism `T` of the outer ball, which fixes the outer sphere and carries the inner ball of `f`
to that of `g`, point by point on the sphere. -/
def carry (f : BallCobordism X Y framed) (g : BallCobordism X Y framed')
    (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y)
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = g.embedding x)
    (hi : T '' (f.embedding '' (𝓡∂ 4).interior X.space) =
      g.embedding '' (𝓡∂ 4).interior X.space) : BallCobordism X Y framed where
  inner := f.inner
  outer := f.outer
  framing := tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' f.framing
  isFraming' := f.isFraming_image g.contMDiff_embedding' T ho hb
  embedding := g.embedding
  contMDiff_embedding' := g.contMDiff_embedding'
  injective_embedding' := g.injective_embedding'
  preserves_embedding' := g.preserves_embedding'
  range_subset_interior' := g.range_subset_interior'
  surface := f.surface.mapImmersion T T.contMDiff T.injective (injective_mfderiv T)
  surface_subset' := by
    rw [← hi, ← image_compl_eq (f := ⇑T) T.bijective]
    exact image_mono f.surface_subset'
  boundary_eq' := by
    show T '' f.surface.boundary = _
    rw [f.boundary_eq', image_union, image_image]
    congr 1
    · exact (image_congr fun y hy => ho y (Y.link_subset_boundary' hy)).trans (image_id' _)
    · exact image_congr fun x hx => hb x (X.link_subset_boundary' hx)
  collar_outer' := by
    have h := IsCollaredAlong.map f.collar_outer' (fun i => Y.link.contMDiff i) T
      (injective_mfderiv T)
    rw [image_compl_eq (f := ⇑T) T.bijective, hi, (image_congr ho).trans (image_id' _),
      show (fun i t => T (Y.link i t)) = fun i t => Y.link i t from funext fun i => funext
        fun t => ho _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))] at h
    exact h
  collar_inner' := by
    have h := IsCollaredAlong.map f.collar_inner'
      (fun i => f.contMDiff_embedding'.comp (X.link.contMDiff i)) T (injective_mfderiv T)
    rw [image_compl_eq (f := ⇑T) T.bijective, hi, image_image, image_congr hb,
      show (fun i t => T (f.embedding (X.link i t))) = fun i t => g.embedding (X.link i t) from
        funext fun i => funext fun t =>
          hb _ (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))] at h
    exact h

/-- The composite of two isotopies is an isotopy that fixes what both fix. -/
theorem isIsotopyFixing_comp {U V S : Set Y.space}
    {φ ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hφ : IsIsotopyFixing (U ∪ S) φ)
    (hψ : IsIsotopyFixing (V ∪ S) ψ) :
    IsIsotopyFixing (U ∩ V ∪ S) fun t => (ψ t).trans (φ t) := by
  refine ⟨hφ.1.comp (contMDiff_fst.prodMk hψ.1), fun x => ?_, fun t x hx => ?_⟩
  · show φ 0 (ψ 0 x) = x
    rw [hψ.2.1, hφ.2.1]
  · show φ t (ψ t x) = x
    rw [hψ.2.2 t x (hx.imp_left And.right), hφ.2.2 t x (hx.imp_left And.left)]

/-- The map on pairs of tangent vectors of a composite. -/
theorem image_frames_comp {A B C : BallLink} {g : B.space → C.space} {T : A.space → B.space}
    (hg : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g) (hT : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ T)
    (S : Set (TangentBundle (𝓡∂ 4) A.space × TangentBundle (𝓡∂ 4) A.space)) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) g) (tangentMap (𝓡∂ 4) (𝓡∂ 4) g) ''
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) '' S) =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (g ∘ T)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (g ∘ T)) '' S := by
  rw [← image_comp, Prod.map_comp_map,
    tangentMap_comp (hg.mdifferentiable (by simp)) (hT.mdifferentiable (by simp))]

/-- The map on tangent vectors of a composite. -/
theorem image_framing_comp {A B C : BallLink} {g : B.space → C.space} {T : A.space → B.space}
    (hg : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g) (hT : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ T)
    (S : Set (TangentBundle (𝓡∂ 4) A.space)) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) g '' (tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' S) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (g ∘ T) '' S := by
  rw [← image_comp, tangentMap_comp (hg.mdifferentiable (by simp)) (hT.mdifferentiable (by simp))]

section Isotopy

variable {f : BallCobordism X Y framed} {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}

/-- **Near the outer sphere nothing moves.**  If an isotopy of the outer ball fixes a
neighbourhood of its sphere, and the inner sphere pointwise, then a composite of `e` with the
carried cobordism is one with the cobordism itself. -/
theorem isComposite_of_carry_inner {V : Set Y.space} (hV : IsOpen V)
    (hbV : (𝓡∂ 4).boundary Y.space ⊆ V)
    (hψ : IsIsotopyFixing (V ∪ f.embedding '' (𝓡∂ 4).boundary X.space) ψ)
    (hi : ψ 1 '' (f.embedding '' (𝓡∂ 4).interior X.space) =
      f.embedding '' (𝓡∂ 4).interior X.space) {e : BallCobordism W X framed}
    {k : BallCobordism W Y framed}
    (h : BallCobordism.IsComposite k e (carry f f (ψ 1) (fun y hy => hψ.2.2 1 y (Or.inl (hbV hy)))
      (fun _ hx => hψ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx))) hi)) :
    BallCobordism.IsComposite k e f := by
  obtain ⟨U, V', φ, χ, hU, hUe, hφ, hV', hbV', hχ, he, hc, hfr, hn⟩ := h
  refine ⟨U, V' ∩ V, φ, fun t => (ψ t).trans (χ t), hU, hUe, hφ, hV'.inter hV,
    subset_inter hbV' hbV, isIsotopyFixing_comp hχ hψ, he, ?_, ?_, ?_⟩
  · rw [hc]
    exact congrArg (· ∪ _) (image_image _ _ _)
  · rw [hfr]
    exact congrArg (· ∪ _) (image_frames_comp (χ 1).contMDiff (ψ 1).contMDiff _)
  · rw [hn]
    exact congrArg (· ∪ _) (image_framing_comp (χ 1).contMDiff (ψ 1).contMDiff _)

/-- **Near the inner ball nothing moves.**  If an isotopy of the outer ball fixes a neighbourhood
of the inner ball, and the outer sphere pointwise, then a composite of the carried cobordism with
`g` is one of the cobordism itself. -/
theorem isComposite_of_carry_outer {U : Set Y.space} (hU : IsOpen U)
    (hfU : range f.embedding ⊆ U) (hψ : IsIsotopyFixing (U ∪ (𝓡∂ 4).boundary Y.space) ψ)
    {g : BallCobordism Y Z framed} {k : BallCobordism X Z framed}
    (h : BallCobordism.IsComposite k (carry f f (ψ 1) (fun y hy => hψ.2.2 1 y (Or.inr hy))
      (fun x _ => hψ.2.2 1 _ (Or.inl (hfU (mem_range_self x))))
      ((image_congr fun y hy => hψ.2.2 1 y (Or.inl (hfU (image_subset_range _ _ hy)))).trans
        (image_id' _))) g) :
    BallCobordism.IsComposite k f g := by
  obtain ⟨U', V, φ, χ, hU', hU'e, hφ, hV, hbV, hχ, he, hc, hfr, hn⟩ := h
  refine ⟨U' ∩ U, V, fun t => (ψ t).trans (φ t), χ, hU'.inter hU, subset_inter hU'e hfU,
    isIsotopyFixing_comp hφ hψ, hV, hbV, hχ, he, ?_, ?_, ?_⟩
  · rw [hc]
    exact congrArg (_ ∪ ·) (image_image _ _ _)
  · rw [hfr]
    exact congrArg (_ ∪ ·) (image_frames_comp
      (g.contMDiff_embedding'.comp (φ 1).contMDiff) (ψ 1).contMDiff _)
  · rw [hn]
    exact congrArg (_ ∪ ·) (image_framing_comp
      (g.contMDiff_embedding'.comp (φ 1).contMDiff) (ψ 1).contMDiff _)

end Isotopy

end FurtherNotions.LinkedBalls

end
