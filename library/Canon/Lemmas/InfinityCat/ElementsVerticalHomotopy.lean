import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Vertical homotopies into a left fibration equivalent to the elements of a functor

Maps into the nerve of the elements of a functor to sets are equal once they lie over the same map
to the category and agree on vertices.  So two maps into a left fibration equivalent over the
category to these elements, with values joined by edges over identities, are joined by a homotopy
over the base.

## Main results

* `InfinityCat.eq_of_edge_over_degenerate_elements`
* `InfinityCat.exists_verticalHomotopy_of_edges`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A : Type (u + 1)} [Category.{u} A] {Q : A ⥤ Type u}

/-- Elements joined by an edge over an identity are equal. -/
theorem eq_of_edge_over_degenerate_elements {x y : (nerve Q.Elements : SSet.{u + 1}) _⦋0⦌}
    (e : Edge x y)
    (he : (nerveMap (CategoryOfElements.π Q)).app _ e.edge =
      (nerve A).σ 0 ((nerveMap (CategoryOfElements.π Q)).app _ x)) :
    x = y := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨h₀, h₁, hf⟩ := (mk₁_eq_mk₁_iff (f := (CategoryOfElements.π Q).map f)
    (g := 𝟙 ((CategoryOfElements.π Q).obj a))).1
      ((nerveMap_app_mk₁ _ f).symm.trans (he.trans ((congrArg ((nerve A).σ 0)
        (ComposableArrows.ext₀ rfl :
        _ = ComposableArrows.mk₀ ((CategoryOfElements.π Q).obj a))).trans (nerve.σ₀_mk₀_eq _))))
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain rfl : b₁ = a₁ := h₁
  have e₂ : Q.map f.1 a₂ = b₂ := f.2
  have hf' : f.1 = 𝟙 b₁ := by
    rw [Category.id_comp, eqToHom_trans] at hf
    exact hf
  rw [hf', Q.map_id] at e₂
  exact congrArg (fun z => nerveEquiv.symm (Q.elementsMk b₁ z)) e₂

/-- **Maps with values joined over identities are vertically homotopic.** -/
theorem exists_verticalHomotopy_of_edges {X N : SSet.{u + 1}} {p : X ⟶ nerve A}
    (hp : leftFibrations p) {κ : nerve Q.Elements ⟶ X}
    (hκ : IsEquivalenceOver (nerveMap (CategoryOfElements.π Q)) p κ) {g g' : N ⟶ X}
    (hb : g ≫ p = g' ≫ p)
    (h : ∀ n : N _⦋0⦌, ∃ e : Edge (g.app _ n) (g'.app _ n),
      p.app _ e.edge = (nerve A).σ 0 (p.app _ (g.app _ n))) :
    ∃ W : N ⊗ Δ[1] ⟶ X, ι₀ ≫ W = g ∧ ι₁ ≫ W = g' ∧ W ≫ p = fst _ _ ≫ g ≫ p := by
  obtain ⟨-, θ, hθ, -, h₂⟩ := hκ
  have e : g ≫ θ = g' ≫ θ := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine chain_elements_ext ?_ fun i => ?_
    · change ((g ≫ θ) ≫ nerveMap (CategoryOfElements.π Q)).app d x =
        ((g' ≫ θ) ≫ nerveMap (CategoryOfElements.π Q)).app d x
      rw [Category.assoc, Category.assoc, hθ, hb]
    · have hv : ∀ n : N _⦋0⦌, θ.app _ (g.app _ n) = θ.app _ (g'.app _ n) := fun n => by
        obtain ⟨v, hv⟩ := h n
        refine eq_of_edge_over_degenerate_elements (v.map θ) ?_
        rw [Edge.map_edge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hθ]
        exact hv
      let n := N.map (SimplexCategory.const ⦋0⦌ d.unop i).op x
      have hn : ∀ f : N ⟶ X, ((show ComposableArrows Q.Elements d.unop.len from
          (f ≫ θ).app d x)).obj i = (show ComposableArrows Q.Elements 0 from
          θ.app _ (f.app _ n)).obj 0 := fun f => by
        rw [← NatTrans.comp_app_apply, NatTrans.naturality_apply]
        rfl
      rw [hn g, hn g', hv n]
  have hq := hp.isCoCartesianFibration
  have hg : ∀ f : N ⟶ X, AreNaturallyEquivalentOver p (f ≫ θ ≫ κ) f := fun f => by
    have := CatTransfer.areNaturallyEquivalentOver_comp_left f h₂
    rwa [Category.comp_id] at this
  have h' := CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq (hg g))
    (by simpa only [reassoc_of% e] using hg g')
  obtain ⟨-, W, hW₀, hW₁, hW, -⟩ := h'
  exact ⟨W, hW₀, hW₁, hW⟩

end InfinityCat
