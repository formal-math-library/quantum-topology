import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.RestrictionWhisker

/-!
# Restriction of the pointwise homotopy category along a universal functor

The morphisms of the pointwise homotopy category between two functors are the 2-cells of the
homotopy 2-category.  So where whiskering with a functor is bijective on 2-cells, the monoidal
restriction functor along it is bijective on morphisms.

See more: Lurie, *Higher topos theory*, Proposition 1.2.7.3.

## Main results

* `InfinityCat.Operators.diagramHom_eq_iff_twoCell_eq`: homotopies give the same morphism exactly
  when they give the same 2-cell.
* `InfinityCat.Operators.bijective_preFunctor_map`: the bijection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

attribute [local instance] TwoCells.homCategoryQCat

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K L : SSet.QCat.{u}}

/-- Two homotopies give the same morphism of diagrams exactly when they give the same 2-cell. -/
theorem diagramHom_eq_iff_twoCell_eq {f g : K ⟶ C.underlyingQCat}
    (a b : K.obj ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (a₀ : ι₀ ≫ a = f.hom)
    (a₁ : ι₁ ≫ a = g.hom) (b₀ : ι₀ ≫ b = f.hom) (b₁ : ι₁ ≫ b = g.hom) :
    diagramHom a a₀ a₁ = diagramHom b b₀ b₁ ↔
      TwoCells.twoCell (f := f) (g := g) a a₀ a₁ =
        TwoCells.twoCell (f := f) (g := g) b b₀ b₁ := by
  have hid := TwoCells.twoCell_fst g (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- a prism in the fibre gives one in the underlying category
    let P := pointwise C K.obj
    let Fb : SSet.{u} := (fibre P.proj (NFin.pt 1) : SSet.{u})
    have : InnerFibration P.proj := P.isSymmetricMonoidal.isCoCartesianFibration.1
    let v : (K.obj ⟶ (underlying C.proj : SSet.{u})) → Fb _⦋0⦌ := fun p =>
      ⟨diagram p, (vertex_mem_fibre_iff _ _ _).2 (proj_diagram p)⟩
    let l : ∀ {n : ℕ}, (K.obj ⊗ Δ[n] ⟶ (underlying C.proj : SSet.{u})) → Fb _⦋n⦌ := fun c =>
      SSet.yonedaEquiv (Subcomplex.lift (diagramMap c)
        (range_le_fibre _ _ _ (diagramMap_proj c)))
    have hl : ∀ {n : ℕ} (c : K.obj ⊗ Δ[n] ⟶ (underlying C.proj : SSet.{u})),
        (l c).1 = SSet.yonedaEquiv (diagramMap c) := fun c => rfl
    let e : ∀ (p q : K.obj ⟶ (underlying C.proj : SSet.{u}))
        (c : K.obj ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = q),
        Edge (v p) (v q) := fun p q c c₀ c₁ =>
      Edge.mk (l c) (Subtype.ext ((diagramEdge c c₀ c₁).src_eq))
        (Subtype.ext ((diagramEdge c c₀ c₁).tgt_eq))
    have he : Truncated.HomotopyCategory.homMk (e f.hom g.hom a a₀ a₁).toTruncated =
        Truncated.HomotopyCategory.homMk (e f.hom g.hom b b₀ b₁).toTruncated :=
      (underlyingToColours P).map_injective
        (Subtype.ext (congrArg Subtype.val h :
          edgeClass P (diagramEdge a a₀ a₁) = edgeClass P (diagramEdge b b₀ b₁)))
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e f.hom g.hom a a₀ a₁)
      (Edge.id (v g.hom)) (e f.hom g.hom b b₀ b₁)).2
        ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
          ((Category.comp_id _).trans he))
    obtain ⟨σ, hσ⟩ := exists_diagramMap (C := C) (K := K.obj) (n := 1)
      (SSet.yonedaEquiv.symm s.simplex ≫ (fibre P.proj (NFin.pt 1)).ι)
      (by rw [Category.assoc, fibre_ι_comp, comp_const])
    have face : ∀ (i : Fin 3) (c : K.obj ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})),
        Fb.δ i s.simplex = l c → (K.obj ◁ stdSimplex.δ i) ≫ σ = c := by
      intro i c hc
      apply diagramMap_injective
      rw [← comp_diagramMap, hσ]
      apply SSet.yonedaEquiv.injective
      rw [← hl, ← hc, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have hidl : (Edge.id (v g.hom)).edge = l (fst K.obj Δ[1] ≫ g.hom) := by
      refine Subtype.ext (Eq.trans ?_ (hl _).symm)
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (const_diagram g.hom))
      exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        P.total.map φ.op (diagram g.hom)) (Subsingleton.elim _ _)
    have hab := (TwoCells.twoCell_comp_twoCell_iff a (fst K.obj Δ[1] ≫ g.hom) b a₀ a₁
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁).2
      ⟨σ, face 2 a s.d₂, face 0 _ (s.d₀.trans hidl), face 1 b s.d₁⟩
    rw [hid] at hab
    exact (Category.comp_id _).symm.trans hab
  · obtain ⟨σ, h₂, h₀, h₁⟩ := (TwoCells.twoCell_comp_twoCell_iff a (fst K.obj Δ[1] ≫ g.hom) b
      a₀ a₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁).1 (by rw [hid, Category.comp_id, h])
    have face : ∀ (i : Fin 3) (c : K.obj ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})),
        (K.obj ◁ stdSimplex.δ i) ≫ σ = c →
        (pointwise C K.obj).total.δ i (SSet.yonedaEquiv (diagramMap σ)) =
          SSet.yonedaEquiv (diagramMap c) := by
      rintro i c rfl
      rw [← comp_diagramMap, stdSimplex.yonedaEquiv_δ_comp]
    have hs := Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := diagramEdge a a₀ a₁)
        (e₁₂ := diagramEdge (fst K.obj Δ[1] ≫ g.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
        (e₀₂ := diagramEdge b b₀ b₁) (SSet.yonedaEquiv (diagramMap σ)) (face 2 a h₂)
        (face 0 _ h₀) (face 1 b h₁)).toTruncated
    refine ((Category.comp_id _).symm.trans ?_)
    rw [← diagramHom_fst g.hom]
    exact Subtype.ext hs

/-- Where whiskering with `β` is bijective on 2-cells, restriction along it is bijective on
morphisms of diagrams. -/
theorem bijective_preFunctor_map (β : K ⟶ L) {f g : L ⟶ C.underlyingQCat}
    (h : Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft β m) :
    Function.Bijective fun m : diagramColour f.hom ⟶ diagramColour g.hom =>
      (preFunctor β.hom).map m := by
  have r₀ : ∀ (c : L.obj ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (_ : ι₀ ≫ c = f.hom),
      ι₀ ≫ (β.hom ▷ Δ[1]) ≫ c = (β ≫ f).hom := fun c hc => by
    rw [ι₀_comp_assoc, hc]; rfl
  have r₁ : ∀ (c : L.obj ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (_ : ι₁ ≫ c = g.hom),
      ι₁ ≫ (β.hom ▷ Δ[1]) ≫ c = (β ≫ g).hom := fun c hc => by
    rw [ι₁_comp_assoc, hc]; rfl
  have conj : ∀ {D : Type u} [Category.{u} D] {x x' y y' : D} (p : x = x') (q : y' = y)
      {u v : x' ⟶ y'}, eqToHom p ≫ u ≫ eqToHom q = eqToHom p ≫ v ≫ eqToHom q → u = v := by
    rintro D _ x _ y _ rfl rfl u v h
    simpa using h
  have conj₂ : ∀ {D : Type u} [Category.{u} D] {x x' y y' : D} (p : x = x') (q : y' = y)
      (p' : x' = x) (q' : y = y') {u : x ⟶ y},
      eqToHom p ≫ (eqToHom p' ≫ u ≫ eqToHom q') ≫ eqToHom q = u := by
    rintro D _ x _ y _ rfl rfl p' q' u
    simp
  refine ⟨fun m m' e => ?_, fun m => ?_⟩
  · obtain ⟨a, a₀, a₁, rfl⟩ := exists_diagramHom m
    obtain ⟨b, b₀, b₁, rfl⟩ := exists_diagramHom m'
    have e' := (preFunctor_map_diagramHom β.hom a a₀ a₁ (r₀ a a₀) (r₁ a a₁)
      (colour_pre _ _) (colour_pre _ _)).symm.trans (e.trans
        (preFunctor_map_diagramHom β.hom b b₀ b₁ (r₀ b b₀) (r₁ b b₁) (colour_pre _ _)
          (colour_pre _ _)))
    refine (diagramHom_eq_iff_twoCell_eq a b a₀ a₁ b₀ b₁).2 (h.1 ?_)
    change Bicategory.whiskerLeft β _ = Bicategory.whiskerLeft β _
    refine (TwoCells.whiskerLeft_twoCell (f := f) (g := g) a a₀ a₁ β (r₀ a a₀) (r₁ a a₁)).trans
      (Eq.trans ?_ (TwoCells.whiskerLeft_twoCell (f := f) (g := g) b b₀ b₁ β (r₀ b b₀)
        (r₁ b b₁)).symm)
    exact (diagramHom_eq_iff_twoCell_eq _ _ _ _ _ _).1 (conj _ _ e')
  · obtain ⟨c, c₀, c₁, hc⟩ := exists_diagramHom (p := (β ≫ f).hom) (q := (β ≫ g).hom)
      (eqToHom (colour_pre β.hom f.hom).symm ≫ m ≫ eqToHom (colour_pre β.hom g.hom))
    obtain ⟨n, hn⟩ := h.2 (TwoCells.twoCell c c₀ c₁)
    obtain ⟨a, a₀, a₁, rfl⟩ := TwoCells.exists_twoCell_eq n
    have hn' := (diagramHom_eq_iff_twoCell_eq (f := β ≫ f) (g := β ≫ g) _ c (r₀ a a₀) (r₁ a a₁)
      c₀ c₁).2 ((TwoCells.whiskerLeft_twoCell (f := f) (g := g) a a₀ a₁ β (r₀ a a₀)
        (r₁ a a₁)).symm.trans hn)
    refine ⟨diagramHom a a₀ a₁, (preFunctor_map_diagramHom β.hom a a₀ a₁ (r₀ a a₀) (r₁ a a₁)
      (colour_pre _ _) (colour_pre _ _)).trans ?_⟩
    refine (congrArg (fun z => _ ≫ z ≫ _) (hn'.trans hc)).trans ?_
    exact conj₂ _ _ _ _

end Operators

end InfinityCat
