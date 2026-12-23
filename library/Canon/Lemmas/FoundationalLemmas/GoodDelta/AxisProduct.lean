import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FoundationalLemmas.GoodDelta.EckmannHilton
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.SegalInverse
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The tensor product of an axis, read in the whole infinity-category

Let `q` be the pullback of a coCartesian fibration `p` along a map `g` from `N(Δᵒᵖ)` and let `q`
be monoidal. The tensor product of `q`, moved to the fibre of `p` over the image of `[1]`, has a
unit, and the functor of the active edge is the product of the functors of the two cells, for
any choice of functors of `p` associated to the images of these edges.

## Main results

* `FoundationalLemmas.GoodDelta.exists_axisProduct`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

namespace FoundationalLemmas.GoodDelta

variable {n : ℕ} {V W : SSet.{u}} {p : V ⟶ NDelta.{u} n} {q : W ⟶ NDelta.{u} 1}
  {g : NDelta.{u} 1 ⟶ NDelta.{u} n} {t : W ⟶ V}

/-- A unit is carried along an isomorphism. -/
theorem HasUnit.of_iso {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {T : A ⊗ A ⟶ A}
    {e : A _⦋0⦌} (h : HasUnit T e) (φ : A ≅ B) :
    HasUnit ((φ.inv ⊗ₘ φ.inv) ≫ T ≫ φ.hom) (φ.hom.app _ e) := by
  have he : SSet.const (X := B) (φ.hom.app _ e) ≫ φ.inv = SSet.const e := by
    rw [const_comp]
    exact congrArg SSet.const
      (congrArg (fun f => f.app _ e) φ.hom_inv_id)
  constructor
  · have k := (h.left_family φ.inv).comp_right φ.hom
    rwa [Category.assoc, Iso.inv_hom_id, ← he, ← Category.id_comp φ.inv,
      ← lift_map, Category.assoc, Category.id_comp] at k
  · have k := (h.right_family φ.inv).comp_right φ.hom
    rwa [Category.assoc, Iso.inv_hom_id, ← he, ← Category.id_comp φ.inv,
      ← lift_map, Category.assoc, Category.id_comp] at k

/-- A functor of two variables `T` is *the product of two edges along a third* if the functor of the
third edge is `T` of the functors of the two. -/
def IsProductOf (p : V ⟶ NDelta.{u} n) {s₂ s₁ : (NDelta.{u} n) _⦋0⦌} (c₀ c₁ d : Edge s₂ s₁)
    (T : (fibre p s₁ : SSet.{u}) ⊗ (fibre p s₁ : SSet.{u}) ⟶ (fibre p s₁ : SSet.{u})) : Prop :=
  ∀ F₀ F₁ D : (fibre p s₂ : SSet.{u}) ⟶ (fibre p s₁ : SSet.{u}),
    IsAssociatedFunctor p c₀ F₀ → IsAssociatedFunctor p c₁ F₁ → IsAssociatedFunctor p d D →
      AreNaturallyEquivalent D (lift F₀ F₁ ≫ T)

/-- The tensor product of a pullback along `g`, moved to the fibre of `p`: it is the product of
the images of the cells along the image of the active edge, and has a unit. -/
theorem exists_axisProduct (sq : IsPullback t q p g) (hp : IsCoCartesianFibration p)
    (hq : IsDeltaMonoidal 1 q) {s₂ s₁ : (NDelta.{u} n) _⦋0⦌}
    (hs₂ : g.app _ (NDelta.pt fun _ : Fin 1 => ⦋2⦌) = s₂) (hs₁ : g.app _ (NDelta.corolla 1) = s₁)
    (c₀ c₁ d : Edge s₂ s₁)
    (hc₀ : c₀.edge = g.app _ (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)).edge)
    (hc₁ : c₁.edge = g.app _ (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)).edge)
    (hd : d.edge = g.app _ (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge) :
    ∃ (φ : (fibre q (NDelta.corolla 1) : SSet.{u}) ≅ (fibre p s₁ : SSet.{u}))
      (T : (fibre p s₁ : SSet.{u}) ⊗ (fibre p s₁ : SSet.{u}) ⟶ (fibre p s₁ : SSet.{u}))
      (e : (fibre p s₁ : SSet.{u}) _⦋0⦌),
      IsMonoidalProduct q ((φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv) ∧
        HasUnit T e ∧ IsProductOf p c₀ c₁ d T := by
  subst hs₂ hs₁
  have hpi := hp.1
  have hqi := hq.isCoCartesianFibration.1
  let φ := fibreIsoOfIsPullback sq (NDelta.corolla 1)
  let ψ := fibreIsoOfIsPullback sq (NDelta.pt fun _ : Fin 1 => ⦋2⦌)
  obtain ⟨F₀', F₁', D', G, h₀, h₁, hD, hη, hε⟩ :=
    hq.exists_segal_inverse (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3)))
  have hT' : IsMonoidalProduct q (G ≫ D') :=
    ⟨hq, F₀', F₁', D', G, h₀, h₁, hD, hη, hε, areNaturallyEquivalent_refl _⟩
  obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq.isCoCartesianFibration
    (NDelta.edgeOf.{u} (SimplexCategory.σ (0 : Fin 1)))
  obtain ⟨F, -, -, -, K, -, -⟩ := hq.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  let y : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌ :=
    (Pi.lift (fun c => isEmptyElim c) ≫ K : (Δ[0] : SSet.{u}) ⟶ _).app _
      (stdSimplex.obj₀Equiv.symm 0)
  have hx : IsMonoidalUnit q (U.app _ y) :=
    ⟨hq, U, y, Edge.id _, hU, Edge.id _, Edge.id _, ⟨Edge.CompStruct.idComp _⟩,
      ⟨Edge.CompStruct.idComp _⟩⟩
  have hu : HasUnit (A := (fibre q (NDelta.corolla 1) : SSet.{u})) (G ≫ D') (U.app _ y) :=
    ⟨MonoidalTensor.areNaturallyEquivalent_unit_left hT' hx,
      MonoidalTensor.areNaturallyEquivalent_unit_right hT' hx⟩
  refine ⟨φ, (φ.inv ⊗ₘ φ.inv) ≫ (G ≫ D') ≫ φ.hom, φ.hom.app _ (U.app _ y), ?_, hu.of_iso φ, ?_⟩
  · convert hT' using 1
    simp only [φ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]
  · intro F₀ F₁ D g₀ g₁ gD
    have hc := hq.isCoCartesianFibration
    have e₀ : AreNaturallyEquivalent F₀' (ψ.hom ≫ F₀ ≫ φ.inv) :=
      h₀.areNaturallyEquivalent hc rfl (((show c₀ =
          (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)).map g from
        SSet.Edge.ext hc₀) ▸ g₀).of_isPullback sq _)
    have e₁ : AreNaturallyEquivalent F₁' (ψ.hom ≫ F₁ ≫ φ.inv) :=
      h₁.areNaturallyEquivalent hc rfl (((show c₁ =
          (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)).map g from
        SSet.Edge.ext hc₁) ▸ g₁).of_isPullback sq _)
    have eD : AreNaturallyEquivalent D' (ψ.hom ≫ D ≫ φ.inv) :=
      hD.areNaturallyEquivalent hc rfl (((show d =
          (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).map g from
        SSet.Edge.ext hd) ▸ gD).of_isPullback sq _)
    have k₁ : AreNaturallyEquivalent D' (lift F₀' F₁' ≫ (G ≫ D')) := by
      have k := hη.comp_right D'
      rwa [Category.id_comp, Category.assoc] at k
    have k₂ : AreNaturallyEquivalent (ψ.hom ≫ D ≫ φ.inv)
        (lift (ψ.hom ≫ F₀ ≫ φ.inv) (ψ.hom ≫ F₁ ≫ φ.inv) ≫ (G ≫ D')) :=
      eD.symm.trans (k₁.trans ((e₀.prod_lift e₁).comp_right (G ≫ D')))
    have k₃ := (k₂.comp_left ψ.inv).comp_right φ.hom
    simp only [Category.assoc, comp_lift_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] at k₃
    simpa only [lift_map_assoc, Category.assoc] using k₃

end FoundationalLemmas.GoodDelta
