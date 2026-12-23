import Canon.Bordism.ExtendedTQFT
import Canon.Bridge.Proofs.BHMV.HandlebodyQuotient
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.StateSpace
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Bridge.Proofs.Skein.LinkRestrict
import Canon.Bridge.Proofs.Skein.ModuleHom
import Canon.Lemmas.Links2.Proofs.WRT.SplitEquiv
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The product of state spaces is the tensor isomorphism of the quantum field theory

The official quantum field theory derived from the Kauffman bracket has the spaces
`WRT.StateSpace p A S` and isomorphisms `V(S) ⊗ V(S') ≃ V(S ⊔ S')`, which are the field `tensor` of
`BordismB.ExtendedLinkTQFT`.  The proofs work with the skein spaces of standard handlebodies, and
with their product `Canon.BHMVPlanar.splitQuot`.  Where the handlebodies fill official surfaces the
skein spaces are the official ones, and the product is the tensor isomorphism.

## Main definitions

* `Published2.Links.StateProduct.IsModel`: the skein space of standard handlebodies as an official
  space.

## Main results

* `Published2.Links.StateProduct.exists_isModel`: for one handlebody of any genus.
* `Published2.Links.StateProduct.exists_tensor_eq_splitQuot`: the product.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB Set Function Skein.OtherBridge WRT
open Canon (bhmvStateSpace standardHandlebodyUnion standardHandlebodyOrientation)
open Canon.BHMVPlanar (splitQuot firstIncl restIncl)

noncomputable section

namespace Published2.Links.StateProduct

variable {p : ℕ} {A : ℂˣ} {genera : List ℕ} {S E : ExtendedSurface}

/-- The official orientation of the standard handlebodies is that of the proofs. -/
private theorem toOther_orientation (genera : List ℕ) :
    ((Manifold.Orientation.euclidean 3).restrictOpens (standardHandlebodyUnion genera)).toOther =
      standardHandlebodyOrientation genera := by
  rw [Manifold.Orientation.toOther_restrictOpens, Manifold.Orientation.toOther_euclidean]
  rfl

/-- The standard open handlebodies of the listed genera are, by the map `ι`, the interior of the
official 3-manifold `H` with boundary `S`, orientation included. -/
structure IsInside (H : ExtendedBordismB E S)
    (ι : standardHandlebodyUnion genera → H.toBordismB.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ ι
  injective : Injective ι
  preserves : ((Manifold.Orientation.euclidean 3).restrictOpens _).Preserves
    H.toBordismB.orientation ι
  range_eq : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ

/-- The standard open handlebodies of the listed genera are, by `ι`, the interior of the official
3-manifold `H` with boundary `S`, and `Θ` is an isomorphism of their skein space with the official
space `V_p(S)`.  It sends the vector of a framed link `L` of the handlebodies to the official vector
`[H, K]`, for the image `K` in `H` of every official framed link `V` that is `L` up to isotopy. -/
structure IsModel [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (ι : standardHandlebodyUnion genera → H.toBordismB.carrier)
    (Θ : bhmvStateSpace ℂ A genera ≃ₗ[ℂ] StateSpace p A S) : Prop extends IsInside H ι where
  map_vector : ∀ (L : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (V : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
    linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid _ _) V →
    (K : Set H.toBordismB.carrier) = ι '' (V : Set (standardHandlebodyUnion genera)) →
    Θ (bhmvStateSpace.vector ℂ A L) = StateSpace.mk p A H K

/-- **One handlebody.**  Let `p ≥ 3` and let `A` be a primitive `2p`-th root of unity.  If the
interior of an official handlebody `H` of genus `g` with boundary `S` is the standard open
handlebody, then the skein space of the standard handlebody is the official space `V_p(S)`. -/
theorem exists_isModel (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S} {g : ℕ}
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    {ι : standardHandlebodyUnion [g] → H.toBordismB.carrier} (hι : IsInside H ι) :
    ∃ Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] StateSpace p A S, IsModel H ι Θ := by
  choose θ hθ using fun W => ((Canon.exists_bhmv_tqft_proved p hp A hA).1 W).exists
  let X : Canon.WeightedBordism Canon.ExtendedSurface.empty S.toOther :=
    ⟨H.toBordismB.toOther.withEmptySource, H.weight⟩
  let d := H.toBordismB.toOtherDiffeomorph
  have hg : Canon.IsHandlebody g X.bordism.carrier := H.toBordismB.isHandlebody_toOther hH
  have : ConnectedSpace X.bordism.carrier := hg.connectedSpace
  have : ConnectedSpace S.toOther.surface.carrier :=
    X.bordism.connectedSpace_of_isHandlebody hg
  have : Nonempty S.surface.carrier := (inferInstance : Nonempty S.toOther.surface.carrier)
  let j : standardHandlebodyUnion [g] → X.bordism.carrier := fun u => d (ι u)
  have ho : Canon.IsOrientationPreserving (standardHandlebodyOrientation [g])
      H.toBordismB.orientation.toOther ι := by
    have h := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hι.preserves
    rwa [toOther_orientation] at h
  have hj : Canon.InteriorModel.IsModel X.bordism j := by
    refine ⟨fun u => (hι.isLocalDiffeomorph u).comp _ _ (d.isLocalDiffeomorph _),
      d.injective.comp hι.injective, ?_,
      H.toBordismB.isOrientationPreserving_toOtherDiffeomorph.comp ho
        (d.mdifferentiable (by simp))
        (hι.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp))⟩
    rw [show range j = d '' range ι from range_comp d ι, hι.range_eq,
      ModelWithCorners.compl_boundary]
    ext z
    refine ⟨?_, fun hz => ⟨d.symm z, ?_, d.apply_symm_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact ((d.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).1 hw
    · exact ((d.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).2
        (by rw [d.apply_symm_apply]; exact hz)
  have : Nonempty (standardHandlebodyUnion [g]) := by
    obtain ⟨y⟩ : Nonempty S.toOther.surface.carrier := inferInstance
    have hy : X.bordism.outCollar (y, Canon.Manifold.halfLineMk 1) ∈ range j := by
      rw [hj.range_eq]
      refine (Canon.InteriorModel.outCollar_mem_interior_iff X.bordism y _).2 ?_
      rw [Canon.Manifold.halfLineCoord_mk]
      norm_num
    exact ⟨hy.choose⟩
  obtain ⟨Θ, k, hΘ, -⟩ := Canon.InteriorModel.exists_linearEquiv_stateSpace hj hp hA hθ
  refine ⟨Θ.trans (stateSpaceEquiv hp hA hθ S).symm, hι, fun L V K hV hK => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, stateSpaceEquiv_mk, hΘ]
  refine Canon.bhmvSpace.vector_congr
    (fun h => Canon.LinkedBordism.thetaValue_congr hp hA hθ h) (X.isEquivalent_withLink ?_ _
      fun i t => H.toBordismB.isInterior_toOtherLink K _
        ((H.toBordismB.toOtherLink K).proj_band_mem_image i t))
  have hjc := hj.isLocalDiffeomorph.contMDiff
  have hjo : ((Manifold.Orientation.euclidean 3).restrictOpens
      (standardHandlebodyUnion [g])).Preserves
      (Manifold.Orientation.ofOther X.bordism.orientation) j := by
    rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofOther,
      toOther_orientation]
    exact hj.isOrientationPreserving
  refine H.toBordismB.isIsotopic_toOtherLink (K' := V.map j)
    ((Skein.FramedLink.coe_map hjc hj.injective hjo V).trans (by rw [hK, image_image]; rfl))
    (fun y hy => ?_) (linkClass_map hjc hj.injective hjo
      hj.isOrientationPreserving.injective_mfderiv (isInterior_of_boundarylessManifold L) hV)
  obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
  exact Canon.InteriorModel.modelLink_mem_interior hj L i t

variable {g : ℕ} {l : List ℕ} {S' E' : ExtendedSurface}

/-- The inclusion of the first handlebody is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_firstIncl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (firstIncl g l) :=
  fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall (Canon.BHMVPlanar.contMDiff_firstIncl g l))
    (Canon.BHMVPlanar.isOrientationPreserving_firstIncl g l x).bijective

/-- The inclusion of the other handlebodies is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_restIncl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (restIncl g l) :=
  fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall (Canon.BHMVPlanar.contMDiff_restIncl g l))
    (Canon.BHMVPlanar.isOrientationPreserving_restIncl g l x).bijective

/-- The interior of a disjoint union is the union of the handlebodies. -/
theorem IsInside.sum {H : ExtendedBordismB E S} {H' : ExtendedBordismB E' S'}
    {ι : standardHandlebodyUnion [g] → H.toBordismB.carrier}
    {ι' : standardHandlebodyUnion l → H'.toBordismB.carrier} (hι : IsInside H ι)
    (hι' : IsInside H' ι') {ι'' : standardHandlebodyUnion (g :: l) → (H.sum H').toBordismB.carrier}
    (h₁ : ∀ x, ι'' (firstIncl g l x) = Sum.inl (ι x))
    (h₂ : ∀ x, ι'' (restIncl g l x) = Sum.inr (ι' x)) : IsInside (H.sum H') ι'' := by
  have hcov := Canon.BHMVPlanar.range_firstIncl_union_range_restIncl g l
  have e₁ : ι'' ∘ firstIncl g l =
      (Sum.inl : _ → H.toBordismB.carrier ⊕ H'.toBordismB.carrier) ∘ ι := funext h₁
  have e₂ : ι'' ∘ restIncl g l =
      (Sum.inr : _ → H.toBordismB.carrier ⊕ H'.toBordismB.carrier) ∘ ι' := funext h₂
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ ι'' := fun x => by
    rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_firstIncl y) ?_
      rw [e₁]
      exact (hι.isLocalDiffeomorph y).comp _ _ (Canon.isLocalDiffeomorph_inl _)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_restIncl y) ?_
      rw [e₂]
      exact (hι'.isLocalDiffeomorph y).comp _ _ (Canon.isLocalDiffeomorph_inr _)
  refine ⟨hl, fun x y h => ?_, ?_, ?_⟩
  · rcases hcov.ge (mem_univ x) with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases hcov.ge (mem_univ y) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hι.injective (Sum.inl_injective ((h₁ x).symm.trans (h.trans (h₁ y))))]
    · exact absurd ((h₁ x).symm.trans (h.trans (h₂ y))) Sum.inl_ne_inr
    · exact absurd ((h₂ x).symm.trans (h.trans (h₁ y))) Sum.inr_ne_inl
    · rw [hι'.injective (Sum.inr_injective ((h₂ x).symm.trans (h.trans (h₂ y))))]
  · rw [← Manifold.Orientation.preserves_toOther_iff, toOther_orientation]
    have hd := hl.mdifferentiable (by simp)
    intro x
    rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine Canon.PreservesOrientationAt.of_comp_right
        (Canon.BHMVPlanar.isOrientationPreserving_firstIncl g l y) ?_ (hd _)
        ((isLocalDiffeomorph_firstIncl y).mdifferentiableAt (by simp))
      rw [e₁, ← toOther_orientation]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
        ((Manifold.Orientation.preserves_inl_comp_iff _ _ _ ι).2 hι.preserves) y
    · refine Canon.PreservesOrientationAt.of_comp_right
        (Canon.BHMVPlanar.isOrientationPreserving_restIncl g l y) ?_ (hd _)
        ((isLocalDiffeomorph_restIncl y).mdifferentiableAt (by simp))
      rw [e₂, ← toOther_orientation]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
        ((Manifold.Orientation.preserves_inr_comp_iff _ _ _ ι').2 hι'.preserves) y
  · have hb : (𝓡∂ (2 + 1)).boundary (H.toBordismB.carrier ⊕ H'.toBordismB.carrier) = _ :=
      ModelWithCorners.boundary_disjointUnion
    have hr : range ι'' = (Sum.inl '' range ι ∪ Sum.inr '' range ι' :
        Set (H.toBordismB.carrier ⊕ H'.toBordismB.carrier)) := by
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
        exacts [.inl ⟨_, ⟨y, rfl⟩, (h₁ y).symm⟩, .inr ⟨_, ⟨y, rfl⟩, (h₂ y).symm⟩]
      · rintro (⟨_, ⟨y, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
        exacts [⟨_, h₁ y⟩, ⟨_, h₂ y⟩]
    refine hr.trans (Eq.trans ?_ (congrArg compl hb).symm)
    rw [hι.range_eq, hι'.range_eq]
    exact Set.inl_compl_union_inr_compl

/-- **The product of the proofs is the tensor isomorphism of the official theory.**  Let `Z` be a
quantum field theory on the official spaces `V_p(S)` whose tensor isomorphisms send
`[M, L] ⊗ [M', L']` to `[M ⊔ M', L ⊔ L']`, as that of Blanchet, Habegger, Masbaum and Vogel.  Let
the standard handlebody of genus `g` be the interior of `H`, with boundary `S`, and those of the
genera `l` the interior of `H'`, with boundary `S'`, and let their skein spaces be `V_p(S)` and
`V_p(S')` by `Θ` and `Θ'`.  Then all the handlebodies together are the interior of `H ⊔ H'`, their
skein space is `V_p(S ⊔ S')`, and the bilinear map `splitQuot` of the proofs is the official
isomorphism `V_p(S) ⊗ V_p(S') ≃ V_p(S ⊔ S')`.

One handlebody is the case of `exists_isModel`, and any number of them is reached by adding one
handlebody after another. -/
theorem exists_tensor_eq_splitQuot (Z : ExtendedLinkTQFT (StateSpace p A))
    (hZ : ∀ (S S' E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
      [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S')
      (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
      (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
      (L'' : Set (M.sum M').toBordismB.carrier) = Sum.inl '' (L : Set M.toBordismB.carrier) ∪
        Sum.inr '' (L' : Set M'.toBordismB.carrier) →
      Z.tensor S S' (StateSpace.mk p A M L ⊗ₜ[ℂ] StateSpace.mk p A M' L') =
        StateSpace.mk p A (M.sum M') L'')
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {H : ExtendedBordismB E S}
    {H' : ExtendedBordismB E' S'} {ι : standardHandlebodyUnion [g] → H.toBordismB.carrier}
    {ι' : standardHandlebodyUnion l → H'.toBordismB.carrier}
    {Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] StateSpace p A S}
    {Θ' : bhmvStateSpace ℂ A l ≃ₗ[ℂ] StateSpace p A S'} (h : IsModel H ι Θ)
    (h' : IsModel H' ι' Θ') :
    ∃ (ι'' : standardHandlebodyUnion (g :: l) → (H.sum H').toBordismB.carrier)
      (Θ'' : bhmvStateSpace ℂ A (g :: l) ≃ₗ[ℂ] StateSpace p A (S.sum S')),
      IsModel (H.sum H') ι'' Θ'' ∧
      (∀ x, ι'' (firstIncl g l x) = Sum.inl (ι x)) ∧ (∀ x, ι'' (restIncl g l x) = Sum.inr (ι' x)) ∧
      ∀ x y, Θ'' (splitQuot g l ℂ A x y) = Z.tensor S S' (Θ x ⊗ₜ[ℂ] Θ' y) := by
  have hi₁ := Canon.BHMVPlanar.firstIncl_injective g l
  have hi₂ := Canon.BHMVPlanar.restIncl_injective g l
  have hdis := Canon.BHMVPlanar.disjoint_range_firstIncl_restIncl g l
  have hcov := Canon.BHMVPlanar.range_firstIncl_union_range_restIncl g l
  have hcompl : IsCompl (range (firstIncl g l)) (range (restIncl g l)) :=
    ⟨hdis, codisjoint_iff.2 hcov⟩
  have hcl₁ : IsClosed (range (firstIncl g l)) := hcompl.symm.compl_eq ▸
    (Canon.BHMVPlanar.isOpenEmbedding_restIncl g l).isOpen_range.isClosed_compl
  have hcl₂ : IsClosed (range (restIncl g l)) := hcompl.compl_eq ▸
    (Canon.BHMVPlanar.isOpenEmbedding_firstIncl g l).isOpen_range.isClosed_compl
  obtain ⟨ι'', h₁, h₂⟩ :
      ∃ ι'' : standardHandlebodyUnion (g :: l) → (H.sum H').toBordismB.carrier,
        (∀ x, ι'' (firstIncl g l x) = Sum.inl (ι x)) ∧
        ∀ x, ι'' (restIncl g l x) = Sum.inr (ι' x) := by
    have hex : ∀ z, ∃ w : (H.sum H').toBordismB.carrier,
        (∀ x, firstIncl g l x = z → w = Sum.inl (ι x)) ∧
        ∀ x, restIncl g l x = z → w = Sum.inr (ι' x) := fun z => by
      rcases hcov.ge (mem_univ z) with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl (ι y), fun x hx => by rw [hi₁ hx],
          fun x hx => (disjoint_left.1 hdis ⟨y, rfl⟩ ⟨x, hx⟩).elim⟩
      · exact ⟨Sum.inr (ι' y), fun x hx => (disjoint_left.1 hdis ⟨x, hx⟩ ⟨y, rfl⟩).elim,
          fun x hx => by rw [hi₂ hx]⟩
    choose ι'' hι'' using hex
    exact ⟨ι'', fun x => (hι'' _).1 x rfl, fun x => (hι'' _).2 x rfl⟩
  have hs : ∀ x y, (splitEquiv A g l).symm (splitQuot g l ℂ A x y) = x ⊗ₜ[ℂ] y := fun x y => by
    rw [← splitEquiv_tmul, LinearEquiv.symm_apply_apply]
  refine ⟨ι'', (splitEquiv A g l).symm.trans ((TensorProduct.congr Θ Θ').trans (Z.tensor S S')),
    ⟨h.toIsInside.sum h'.toIsInside h₁ h₂, fun L V K hV hK => ?_⟩, h₁, h₂, fun x y => by simp [hs]⟩
  obtain ⟨L₁, L₂, hL, hsupp⟩ := Canon.BHMVPlanar.exists_split g l ℂ A L
  obtain ⟨V₁, hV₁⟩ := exists_framedLink_preimage isLocalDiffeomorph_firstIncl hi₁ hcl₁ V
  obtain ⟨V₂, hV₂⟩ := exists_framedLink_preimage isLocalDiffeomorph_restIncl hi₂ hcl₂ V
  have hc₁ := linkClass_preimage isLocalDiffeomorph_firstIncl hi₁ hcl₁
    (isInterior_of_boundarylessManifold L) (L' := L₁) (by
      rw [hsupp]
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨.inl ⟨v, hv, rfl⟩, ⟨v.proj, rfl⟩⟩
      · rintro ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, hq⟩
        exacts [⟨v, hv, rfl⟩, (disjoint_left.1 hdis hq ⟨v.proj, rfl⟩).elim]) hV hV₁
  have hc₂ := linkClass_preimage isLocalDiffeomorph_restIncl hi₂ hcl₂
    (isInterior_of_boundarylessManifold L) (L' := L₂) (by
      rw [hsupp]
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨.inr ⟨v, hv, rfl⟩, ⟨v.proj, rfl⟩⟩
      · rintro ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, hq⟩
        exacts [(disjoint_left.1 hdis ⟨v.proj, rfl⟩ hq).elim, ⟨v, hv, rfl⟩]) hV hV₂
  have hm₁ := Skein.FramedLink.coe_map h.isLocalDiffeomorph.contMDiff h.injective h.preserves V₁
  have hm₂ := Skein.FramedLink.coe_map h'.isLocalDiffeomorph.contMDiff h'.injective h'.preserves V₂
  rw [hL]
  simp only [LinearEquiv.trans_apply, hs, TensorProduct.congr_tmul]
  rw [h.map_vector L₁ V₁ _ hc₁ hm₁, h'.map_vector L₂ V₂ _ hc₂ hm₂]
  refine hZ _ _ _ _ _ _ _ _ K ?_
  rw [hm₁, hm₂, hK, hV₁, hV₂]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hcov.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [.inl ⟨_, ⟨y, hx, rfl⟩, (h₁ y).symm⟩, .inr ⟨_, ⟨y, hx, rfl⟩, (h₂ y).symm⟩]
  · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    exacts [⟨_, hy, h₁ y⟩, ⟨_, hy, h₂ y⟩]

end Published2.Links.StateProduct
