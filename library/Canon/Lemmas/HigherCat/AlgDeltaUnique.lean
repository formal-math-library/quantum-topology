import Canon.HigherCat.MoritaDelta

/-!
# The object of composite algebras is unique up to natural isomorphism

Two natural transformations into the same functor that are levelwise monomorphisms of
simplicial sets with the same images differ by a natural isomorphism of their sources.  So the
`Δᵐ`-object of composite algebras of an infinity-category with `n + m` compatible tensor
products is determined up to a natural isomorphism compatible with the embeddings.

## Main results

* `InfinityCat.exists_iso_comp_eq_of_range_eq`: two monomorphisms of simplicial sets with the
  same image differ by an isomorphism.
* `HigherCat.exists_natIso_of_range_eq`: the natural version, for functors to uple simplicial
  spaces.
* `HigherCat.IsAlgDelta.exists_natIso`: two `Δᵐ`-objects of composite algebras are naturally
  isomorphic.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- Two monomorphisms of simplicial sets with the same image differ by an isomorphism of
their sources. -/
theorem exists_iso_comp_eq_of_range_eq {X Y A : SSet.{u}} (f : X ⟶ A) (g : Y ⟶ A) [Mono f]
    [Mono g] (h : Subcomplex.range f = Subcomplex.range g) : ∃ e : X ≅ Y, e.hom ≫ g = f := by
  refine ⟨asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso h ≪≫
    (asIso (Subcomplex.toRange g)).symm, ?_⟩
  have h1 : inv (Subcomplex.toRange g) ≫ g = (Subcomplex.range g).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Subcomplex.eqToIso_hom,
    Category.assoc, h1, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]

/-- Isomorphisms between the values of two functors that are compatible with natural
transformations into a third functor, the second of them a monomorphism at every object, form
a natural isomorphism. -/
theorem exists_natIso_comp_eq {D : Type*} [Category D] {E : Type*} [Category E]
    {F G A : D ⥤ E} (ι : F ⟶ A) (ι₀ : G ⟶ A) (hm : ∀ d, Mono (ι₀.app d))
    (h : ∀ d, ∃ e : F.obj d ≅ G.obj d, e.hom ≫ ι₀.app d = ι.app d) :
    ∃ θ : F ≅ G, θ.hom ≫ ι₀ = ι := by
  choose e he using h
  refine ⟨NatIso.ofComponents e ?_, ?_⟩
  · intro d d' f
    have := hm d'
    rw [← cancel_mono (ι₀.app d'), Category.assoc, Category.assoc, he, ι₀.naturality,
      ← Category.assoc, he, ι.naturality]
  · ext d : 2
    exact he d

end InfinityCat

namespace HigherCat

open InfinityCat

/-- Two natural transformations into the same functor to uple simplicial spaces that are
levelwise monomorphisms with the same images differ by a natural isomorphism of their
sources. -/
theorem exists_natIso_of_range_eq {K : Type*} [Category K] {n : ℕ}
    {Y Y₀ A : K ⥤ NUpleSimplicialSpace.{u} n} (ι : Y ⟶ A) (ι₀ : Y₀ ⟶ A)
    (hm : ∀ J L, Mono ((ι.app J).app L)) (hm₀ : ∀ J L, Mono ((ι₀.app J).app L))
    (hr : ∀ J L, Subcomplex.range ((ι.app J).app L) = Subcomplex.range ((ι₀.app J).app L)) :
    ∃ θ : Y ≅ Y₀, θ.hom ≫ ι₀ = ι := by
  refine exists_natIso_comp_eq ι ι₀ (fun J => ?_) fun J => ?_
  · have := hm₀ J
    exact NatTrans.mono_of_mono_app _
  · refine exists_natIso_comp_eq (ι.app J) (ι₀.app J) (hm₀ J) fun L => ?_
    have := hm J L
    have := hm₀ J L
    exact exists_iso_comp_eq_of_range_eq _ _ (hr J L)

variable {n m : ℕ} {C' : SSet.{u}} {p' : C' ⟶ NDelta.{u} (n + m)}

/-- Two embeddings as the `Δᵐ`-object of composite algebras of `p'` differ by a natural
isomorphism. -/
theorem exists_natIso_comp_eq_of_isAlgDelta
    {Y Y₀ : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ deltaAmbient C' n m} {ι₀ : Y₀ ⟶ deltaAmbient C' n m}
    (hι : ∀ (J : Fin m → SimplexCategory) (K : Fin (n + 1) → SimplexCategory),
      Mono ((ι.app (op J)).app (op K)) ∧
        Subcomplex.range ((ι.app (op J)).app (op K)) =
          (algLevel (slicePower.proj n p' J) ((initFunctor n).obj K) (K (Fin.last n))).image
            (((algAmbient n).map (slicePower n p' J).ι).app (op K)))
    (hι₀ : ∀ (J : Fin m → SimplexCategory) (K : Fin (n + 1) → SimplexCategory),
      Mono ((ι₀.app (op J)).app (op K)) ∧
        Subcomplex.range ((ι₀.app (op J)).app (op K)) =
          (algLevel (slicePower.proj n p' J) ((initFunctor n).obj K) (K (Fin.last n))).image
            (((algAmbient n).map (slicePower n p' J).ι).app (op K))) :
    ∃ θ : Y ≅ Y₀, θ.hom ≫ ι₀ = ι :=
  exists_natIso_of_range_eq ι ι₀ (fun J L => (hι J.unop L.unop).1)
    (fun J L => (hι₀ J.unop L.unop).1)
    fun J L => (hι J.unop L.unop).2.trans (hι₀ J.unop L.unop).2.symm

/-- Two `Δᵐ`-objects of composite algebras of `p'` are naturally isomorphic: the predicate
determines the functor, with its maps, up to natural isomorphism. -/
theorem IsAlgDelta.exists_natIso
    {Y Y₀ : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsAlgDelta n m p' Y) (h₀ : IsAlgDelta n m p' Y₀) : Nonempty (Y ≅ Y₀) := by
  obtain ⟨ι, hι⟩ := h
  obtain ⟨ι₀, hι₀⟩ := h₀
  obtain ⟨θ, -⟩ := exists_natIso_comp_eq_of_isAlgDelta hι hι₀
  exact ⟨θ⟩

end HigherCat
