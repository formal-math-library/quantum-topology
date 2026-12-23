import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Slice

/-!
# Relative tensor products over nerves of categories of elements

A monoidal infinity-category whose underlying infinity-category is a set of objects with no
maps but identities has good relative tensor products: a simplicial object in it is constant,
and every cocone under it is a colimit cocone.  This applies to every pullback of the nerve of
a category of elements of a functor to sets along a map to the nerve of its base.

## Main results

* `InfinityCat.isColimitCocone_of_forall_edge_loop`: in a simplicial set whose maps are
  determined on vertices and whose edges are loops, every cocone with a constant leg is a
  colimit cocone.
* `InfinityCat.hasGoodRelativeTensorProducts_of_forall_edge_loop`: a monoidal
  infinity-category whose fibre over the corolla is such a simplicial set has good relative
  tensor products.
* `InfinityCat.hasGoodRelativeTensorProducts_of_isPullback_elements`: the case of a pullback
  of the nerve of a category of elements.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Discrete

variable {K U : SSet.{u}}

/-- In a simplicial set whose maps are determined on vertices and whose edges are loops, a
map from a cylinder that is constant at `x` over one of the two ends is constant at `x`. -/
theorem eq_const_of_ι_comp_eq_const
    (hU : ∀ (X : SSet.{u}) (f g : X ⟶ U), (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : U _⦋1⦌, U.δ 1 e = U.δ 0 e) {X : SSet.{u}} (H : X ⊗ Δ[1] ⟶ U) (x : U _⦋0⦌)
    (hx : ι₀ ≫ H = const x ∨ ι₁ ≫ H = const x) : H = const x := by
  have hedge : ∀ y : X _⦋0⦌, (ι₀ ≫ H).app _ y = (ι₁ ≫ H).app _ y := fun y =>
    (homotopyEdge H y).src_eq.symm.trans ((hU' _).trans (homotopyEdge H y).tgt_eq)
  have h01 : (∀ y : X _⦋0⦌, (ι₀ ≫ H).app _ y = x) ∧ ∀ y : X _⦋0⦌, (ι₁ ≫ H).app _ y = x := by
    rcases hx with hx | hx
    · have h0 : ∀ y : X _⦋0⦌, (ι₀ ≫ H).app _ y = x := fun y => by
        rw [hx]
        exact const_app_vertex x y
      exact ⟨h0, fun y => (hedge y).symm.trans (h0 y)⟩
    · have h1 : ∀ y : X _⦋0⦌, (ι₁ ≫ H).app _ y = x := fun y => by
        rw [hx]
        exact const_app_vertex x y
      exact ⟨fun y => (hedge y).trans (h1 y), h1⟩
  refine hU _ _ _ fun w => ?_
  rw [const_app_vertex]
  obtain hw | hw := prod_stdSimplex_one_vertex w
  · rw [hw]
    exact h01.1 w.1
  · rw [hw]
    exact h01.2 w.1

/-- In a simplicial set whose maps are determined on vertices and whose edges are loops, every
cocone with vertex `x` on a diagram with a vertex is a colimit cocone: the diagram is constant
at `x`, and the cocone with vertex `x` is the only cocone under it. -/
theorem isColimitCocone_of_forall_edge_loop
    (hU : ∀ (X : SSet.{u}) (f g : X ⟶ U), (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : U _⦋1⦌, U.δ 1 e = U.δ 0 e) (k₀ : K _⦋0⦌) (h : K ⊗ Δ[1] ⟶ U) (x : U _⦋0⦌)
    (hx : ι₁ ≫ h = const x) : IsColimitCocone h x := by
  have hh : h = const x := eq_const_of_ι_comp_eq_const hU hU' h x (Or.inr hx)
  have key : ∀ (n : SimplexCategoryᵒᵖ) (s : (altSlice (ι₀ ≫ h)).obj n),
      s.1.1 = const x ∧ s.1.2 = const x := by
    rintro n ⟨⟨G, v⟩, h₀, h₁⟩
    dsimp only at h₀ h₁ ⊢
    have hG : G = const x := by
      refine eq_const_of_ι_comp_eq_const hU hU' G x (Or.inl ?_)
      rw [h₀, hh, comp_const, comp_const]
    refine ⟨hG, hU _ _ _ fun i => ?_⟩
    rw [const_app_vertex]
    have h2 : snd K (stdSimplex.obj n.unop) ≫ v = const x := by
      rw [← h₁, hG, comp_const]
    have h3 := congrArg (fun φ : K ⊗ stdSimplex.obj n.unop ⟶ U =>
      φ.app (op ⦋0⦌) ((k₀, i) : (K ⊗ stdSimplex.obj n.unop) _⦋0⦌)) h2
    exact h3.trans (const_app_vertex x _)
  refine ⟨hx, fun n σ _ => ⟨const (altSlice.coconeVertex h x hx), ?_⟩⟩
  ext m a
  exact altSlice.obj_ext (((key _ _).1).trans ((key _ _).1).symm)
    (((key _ _).2).trans ((key _ _).2).symm)

end Discrete

section Good

variable {D : SSet.{u}}

/-- A monoidal infinity-category whose underlying infinity-category has maps determined on
vertices and only loops as edges, a set of objects with no maps but identities, has good
relative tensor products: every simplicial object of such an infinity-category is constant, and
every cocone under it is a colimit cocone. -/
theorem hasGoodRelativeTensorProducts_of_forall_edge_loop (r : D ⟶ NDelta.{u} 1)
    (hr : IsDeltaMonoidal 1 r)
    (hU : ∀ (X : SSet.{u}) (f g : X ⟶ (deltaUnderlying 1 r : SSet.{u})),
      (∀ x : X _⦋0⦌, f.app _ x = g.app _ x) → f = g)
    (hU' : ∀ e : (deltaUnderlying 1 r : SSet.{u}) _⦋1⦌,
      (deltaUnderlying 1 r : SSet.{u}).δ 1 e = (deltaUnderlying 1 r : SSet.{u}).δ 0 e) :
    HasGoodRelativeTensorProducts r := by
  refine ⟨hr, fun A d G _ _ _ _ => ⟨?_, fun h x y T hd hcol _ => ?_⟩⟩
  · have hd : d = const (d.app _ (NDelta.corolla 1)) := by
      refine hU _ _ _ fun v => ?_
      rw [const_app_vertex]
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
      let φ : op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) ⟶ X :=
        Quiver.Hom.op (fun _ => SimplexCategory.const _ ⦋0⦌ 0)
      let ψ : op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) ⟶ op (DeltaN.corolla 1) :=
        Quiver.Hom.op (fun _ => SimplexCategory.const _ ⦋0⦌ 0)
      have e1 := (nerve.edgeMk φ).map d
      have e2 := (nerve.edgeMk ψ).map d
      exact (e1.tgt_eq.symm.trans ((hU' _).symm.trans e1.src_eq)).trans
        (e2.src_eq.symm.trans ((hU' _).trans e2.tgt_eq))
    refine ⟨fst _ _ ≫ d, d.app _ (NDelta.corolla 1), ι₀_fst_assoc _ _, ?_⟩
    refine isColimitCocone_of_forall_edge_loop hU hU' (NDelta.corolla.{u} 1) _ _ ?_
    rw [ι₁_fst_assoc]
    exact hd
  · obtain ⟨hx, -⟩ := hcol
    refine isColimitCocone_of_forall_edge_loop hU hU' (NDelta.corolla.{u} 1) _ _ ?_
    rw [← Category.assoc, hx, const_comp]

end Good

section Elements

variable {B : Type u} [Category.{0} B] (F : B ⥤ Type u)

/-- Two maps into a fibre of the nerve of a category of elements that agree on vertices are
equal. -/
theorem fibreElements_hom_ext_of_app_zero {b : B} {X : SSet.{u}}
    {f g : X ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{u})}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine fibreElements_hom_ext F fun Δ k => ?_
  have key : ∀ φ : X ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) :
      SSet.{u}), fibreElementsEquiv F b Δ (φ.app Δ k) = fibreElementsEquiv F b (op ⦋0⦌)
        (φ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op k)) := fun φ =>
    ((fibreElementsEquiv_map F b (SimplexCategory.const ⦋0⦌ Δ.unop 0).op (φ.app Δ k)).symm).trans
      (congrArg (fibreElementsEquiv F b (op ⦋0⦌))
        (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ Δ.unop 0).op k).symm)
  rw [key f, key g, h]

/-- A monoidal infinity-category that is a pullback of the nerve of a category of elements over
the nerve of its base has good relative tensor products: its underlying infinity-category is a
set of objects with no maps but identities, in which every simplicial object is constant and
every cocone is a colimit cocone. -/
theorem hasGoodRelativeTensorProducts_of_isPullback_elements {D : SSet.{u}}
    {r : D ⟶ NDelta.{u} 1} {t : D ⟶ nerve F.Elements} {g : NDelta.{u} 1 ⟶ nerve B}
    (sq : IsPullback t r (nerveMap (CategoryOfElements.π F)) g) (hr : IsDeltaMonoidal 1 r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (g.app _ (NDelta.corolla.{u} 1))
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq hb.symm
  refine hasGoodRelativeTensorProducts_of_forall_edge_loop r hr (fun X f g h => ?_) fun ed => ?_
  · rw [← cancel_mono e.hom]
    exact fibreElements_hom_ext_of_app_zero F fun x => congrArg (e.hom.app _) (h x)
  · have hinj : Function.Injective (e.hom.app (op ⦋0⦌)) := fun a b hab => by
      have := congrArg (e.inv.app (op ⦋0⦌)) hab
      simpa using this
    apply hinj
    rw [δ_naturality_apply, δ_naturality_apply]
    exact δ_one_eq_δ_zero_fibre_nerveMap_π F b _

end Elements

end InfinityCat
