/-
The projective completions of pull-backs of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.BundleMap
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Pullback
import Canon.Lemmas.FurtherNotions.ChernClass.HyperplaneClass
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# The projective completions of pull-backs

The projective completion of a bundle over a subspace is a subspace of the projective completion.
Maps of bundles that are joined by a path give the same map of relative classes.

## Main definitions

* `GromovWitten.Pullback.slice`: a bundle in its product with an interval, at a time.
* `GromovWitten.Pullback.along`: the pull-back along a composite.

## Main results

* `GromovWitten.Pullback.isEmbedding_completionMap`: the restriction to a subspace.
* `GromovWitten.Pullback.relativeMap_slice_eq`: homotopic maps of bundles.
-/

open Set Function Topology AlgebraicTopology ProjectiveCompletion

noncomputable section

namespace GromovWitten

/-- Inclusions of saturated parts of quotients are embeddings. -/
theorem isEmbedding_of_isOpenMap {C C' P P' : Type*} [TopologicalSpace C] [TopologicalSpace C']
    [TopologicalSpace P] [TopologicalSpace P'] {π : C → P} {π' : C' → P'} {G : C' → C} {g : P' → P}
    (hπ : IsOpenMap π) (hπ' : Continuous π') (hs : Surjective π') (hG : IsInducing G)
    (hg : Continuous g) (hi : Injective g) (h : ∀ c, g (π' c) = π (G c))
    (hr : ∀ c, π c ∈ range g → c ∈ range G) : IsEmbedding g := by
  refine ⟨⟨le_antisymm hg.le_induced fun O hO => ?_⟩, hi⟩
  obtain ⟨W, hW, hWO⟩ := hG.isOpen_iff.1 (hO.preimage hπ')
  refine ⟨π '' W, hπ W hW, Set.ext fun o => ⟨?_, fun ho => ?_⟩⟩
  · rintro ⟨w, hw, hwo⟩
    obtain ⟨c, rfl⟩ := hr w ⟨o, hwo.symm⟩
    have hc : c ∈ π' ⁻¹' O := hWO ▸ hw
    rwa [mem_preimage, hi ((h c).trans hwo)] at hc
  · obtain ⟨c, rfl⟩ := hs o
    have hc : c ∈ G ⁻¹' W := hWO.symm ▸ ho
    exact ⟨G c, hc, (h c).symm⟩

variable {V B : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V]

variable {B' : Type} [TopologicalSpace B'] {p : C(V, B)} (hp : ∀ (a : ℂ) x, p (a • x) = p x)
  (e : C(B', B))

namespace Pullback

theorem isBundleMap_map : IsBundleMap (proj hp e) p (map hp e) e where
  map_smul _ _ := rfl
  zero_smul_eq _ h := Subtype.ext (Prod.ext rfl h)
  proj_eq q := q.2.symm

variable {e}

/-- The restriction of a bundle is a subspace. -/
theorem isEmbedding_map (he : IsEmbedding e) : IsEmbedding (map hp e) := by
  have h1 : IsInducing (Prod.map e (id : V → V) ∘ fun q : Pullback hp e => q.1) :=
    (he.isInducing.prodMap .id).comp IsInducing.subtypeVal
  have h2 (q : Pullback hp e) : (p (map hp e q), map hp e q) = Prod.map e (id : V → V) q.1 :=
    Prod.ext q.2.symm rfl
  refine ⟨.of_comp (map hp e).continuous (g := fun x => (p x, x)) (by fun_prop)
    ((congrArg IsInducing (funext h2)).mpr h1), fun q q' h => Subtype.ext (Prod.ext ?_ h)⟩
  exact he.injective (q.2.trans ((congrArg p h).trans q'.2.symm))

/-- The projective completion of a restricted bundle consists of the lines over the subspace. -/
theorem mem_range_completionMap {x : V} {t : ℂ} {h : (0 : ℂ) • x ≠ x ∨ t ≠ 0} :
    .mk x t h ∈ range (isBundleMap_map hp e).completionMap ↔ p x ∈ range e := by
  constructor
  · obtain ⟨π, hπ⟩ := FurtherNotions.ChernClass.exists_completionProj hp
    rintro ⟨⟨⟨⟨⟨b, y⟩, hy⟩, s⟩, hs⟩, h'⟩
    exact ⟨b, hy.trans ((hπ _ _ _).symm.trans ((congrArg π h').trans (hπ _ _ _)))⟩
  · rintro ⟨b, hb⟩
    exact ⟨.mk (⟨(b, x), hb⟩ : Pullback hp e) t (h.imp_left fun h h' =>
      h (congrArg (map hp e) h')), rfl⟩

/-- **The projective completion of a restricted bundle** is a subspace. -/
theorem isEmbedding_completionMap [ContinuousSMul ℂ V] (he : IsEmbedding e) :
    IsEmbedding (isBundleMap_map hp e).completionMap := by
  have hi := (isEmbedding_map hp he).injective
  let G (c : CompletionCone (Pullback hp e)) : CompletionCone V :=
    ⟨(map hp e c.1.1, c.1.2), c.2.imp_left fun h h' => h (hi h')⟩
  refine isEmbedding_of_isOpenMap (Orbibundle.isOpenMap_toCompletion V)
    (CompletionCone.toCompletion (Pullback hp e)).continuous Quot.mk_surjective (G := G) ?_
    (isBundleMap_map hp e).completionMap.continuous ?_ (fun _ => rfl) fun c hc => ?_
  · exact .of_comp (by fun_prop) continuous_subtype_val
      (((isEmbedding_map hp he).isInducing.prodMap .id).comp IsInducing.subtypeVal)
  · rintro ⟨c⟩ ⟨c'⟩ h
    obtain ⟨t, ht⟩ := (CompletionCone.toCompletion_eq_iff (q := G c) (q' := G c')).1 h
    exact CompletionCone.toCompletion_eq_iff.2 ⟨t, Subtype.ext (Prod.ext
      (hi (congrArg (fun q => q.1.1) ht)) (congrArg (fun q => q.1.2) ht))⟩
  · obtain ⟨b, hb⟩ := (mem_range_completionMap hp).1 hc
    exact ⟨⟨(⟨(b, c.1.1), hb⟩, c.1.2), c.2.imp_left fun h h' => h (congrArg (map hp e) h')⟩, rfl⟩

/-- The vectors at a time, in the product of a bundle with an interval. -/
def slice (t : unitInterval) : C(V, Pullback hp (.snd : C(unitInterval × B, B))) :=
  ⟨fun x => ⟨((t, p x), x), rfl⟩, by fun_prop⟩

theorem isBundleMap_slice (t : unitInterval) :
    IsBundleMap p (proj hp _) (slice hp t) ⟨fun b => (t, b), by fun_prop⟩ where
  map_smul a x := Subtype.ext (Prod.ext (Prod.ext rfl (hp a x)) rfl)
  zero_smul_eq _ h := congrArg (map hp _) h
  proj_eq _ := rfl

/-- **Homotopic maps of bundles** give the same map of relative classes. -/
theorem relativeMap_slice_eq [ContinuousSMul ℂ V] :
    (isBundleMap_slice hp 0).relativeMap = (isBundleMap_slice hp 1).relativeMap := by
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (CompletionCone.toCompletion V)) :=
    .prodMap .id ⟨Quot.mk_surjective, (CompletionCone.toCompletion V).continuous,
      Orbibundle.isOpenMap_toCompletion V⟩
  refine relativeCohomology.map_eq_of_homotopy ℂ ℂ 2 _ _
    ⟨fun q => (isBundleMap_slice hp q.1).completionMap q.2, ?_⟩ (fun _ => rfl) (fun _ => rfl)
      fun t _ hx => (isBundleMap_slice hp t).mapsTo_finitePart hx
  have h1 : Continuous fun q : unitInterval × CompletionCone V => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h2 : Continuous fun q : unitInterval × CompletionCone V => slice hp q.1 q.2.1.1 :=
    .subtype_mk ((continuous_fst.prodMk (p.continuous.comp h1.fst)).prodMk h1.fst) _
  have h3 : Continuous fun q : unitInterval × CompletionCone V => (⟨(slice hp q.1 q.2.1.1, q.2.1.2),
      q.2.2.imp_left fun h h' => h (congrArg (map hp _) h')⟩ : CompletionCone (Pullback hp _)) :=
    .subtype_mk (h2.prodMk h1.snd) _
  exact hq.isQuotientMap.continuous_iff.2 ((CompletionCone.toCompletion _).continuous.comp h3)

section Along

variable {B' B'' : Type} [TopologicalSpace B'] [TopologicalSpace B''] {e' : C(B', B)}
  {e'' : C(B'', B)} {k : C(B', B'')} (hk : e''.comp k = e')

/-- The pull-back of a bundle along a composite maps to the pull-back along the second map. -/
def along : C(Pullback hp e', Pullback hp e'') :=
  ⟨fun q => ⟨(k q.1.1, q.1.2), (DFunLike.congr_fun hk q.1.1).trans q.2⟩,
    ((k.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩

theorem isBundleMap_along : IsBundleMap (proj hp e') (proj hp e'') (along hp hk) k where
  map_smul _ _ := rfl
  zero_smul_eq _ h := Subtype.ext (Prod.ext rfl (congrArg (map hp e'') h))
  proj_eq _ := rfl

end Along

end Pullback

end GromovWitten
