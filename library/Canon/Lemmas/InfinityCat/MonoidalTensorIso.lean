import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.CompositeIso
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Tensor products and units along an isomorphism over the base

An isomorphism `e : C ≅ D` of simplicial sets that commutes with maps `p` and `q` to the nerve
`N(Δᵒᵖ)` identifies the fibres of `p` with the fibres of `q`. It carries the tensor products
and the unit objects of the monoidal infinity-category `p` to those of `q`.

## Main results

* `InfinityCat.IsMonoidalProduct.of_iso_over`: the transport of a tensor product of `p` is a
  tensor product of `q`.
* `InfinityCat.IsMonoidalUnit.of_iso_over`: the image of a unit object of `p` is a unit object
  of `q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Transport

variable {C D : SSet.{u}} {p : C ⟶ NDelta.{u} 1} {q : D ⟶ NDelta.{u} 1}

/-- The isomorphism from the fibre of `q` over a vertex `s` to the fibre of `p` over `s` given
by the inverse of an isomorphism `e : C ≅ D` over the base. -/
noncomputable def fibreIsoOfIsoOver (e : C ≅ D) (h : e.hom ≫ q = p) (s : (NDelta.{u} 1) _⦋0⦌) :
    (fibre q s : SSet.{u}) ≅ (fibre p s : SSet.{u}) :=
  fibreIsoOfIsPullback (isPullback_iso_inv_over e h) s

/-- A functor associated to an edge for `p` gives, through the isomorphisms of the fibres, a
functor associated to the same edge for `q`. -/
theorem IsAssociatedFunctor.of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    {s t : (NDelta.{u} 1) _⦋0⦌} (f : Edge s t)
    {F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})} (hF : IsAssociatedFunctor p f F) :
    IsAssociatedFunctor q f
      ((fibreIsoOfIsoOver e h s).hom ≫ F ≫ (fibreIsoOfIsoOver e h t).inv) := by
  have hf : f.map (𝟙 (NDelta.{u} 1)) = f := Edge.ext rfl
  exact IsAssociatedFunctor.of_isPullback (isPullback_iso_inv_over e h) f (hf ▸ hF)

/-- The transport of a tensor product of `p` along an isomorphism over the base is a tensor
product of `q`. -/
theorem IsMonoidalProduct.of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T) :
    IsMonoidalProduct q
      (((fibreIsoOfIsoOver e h (NDelta.corolla 1)).hom ⊗ₘ
          (fibreIsoOfIsoOver e h (NDelta.corolla 1)).hom) ≫ T ≫
        (fibreIsoOfIsoOver e h (NDelta.corolla 1)).inv) := by
  obtain ⟨hp, F₀, F₁, M, G, h₀, h₁, hM, hG₁, hG₂, hT'⟩ := hT
  let φ := fibreIsoOfIsoOver e h (NDelta.corolla 1)
  let ψ := fibreIsoOfIsoOver e h (NDelta.pt fun _ => ⦋2⦌)
  have hlift : lift (ψ.hom ≫ F₀ ≫ φ.inv) (ψ.hom ≫ F₁ ≫ φ.inv) =
      ψ.hom ≫ lift F₀ F₁ ≫ (φ.inv ⊗ₘ φ.inv) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hφ : (φ.inv ⊗ₘ φ.inv) ≫ (φ.hom ⊗ₘ φ.hom) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]
  have hφ' : (φ.hom ⊗ₘ φ.hom) ≫ (φ.inv ⊗ₘ φ.inv) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id]
  refine ⟨IsDeltaMonoidal.of_iso_over e h hp, ψ.hom ≫ F₀ ≫ φ.inv, ψ.hom ≫ F₁ ≫ φ.inv,
    ψ.hom ≫ M ≫ φ.inv, (φ.hom ⊗ₘ φ.hom) ≫ G ≫ ψ.inv, h₀.of_iso_over e h _,
    h₁.of_iso_over e h _, hM.of_iso_over e h _, ?_, ?_, ?_⟩
  · have key := (hG₁.comp_left ψ.hom).comp_right ψ.inv
    have e₁ : (ψ.hom ≫ 𝟙 _) ≫ ψ.inv = 𝟙 _ := by
      rw [Category.comp_id, Iso.hom_inv_id]
    have e₂ : (ψ.hom ≫ lift F₀ F₁ ≫ G) ≫ ψ.inv =
        lift (ψ.hom ≫ F₀ ≫ φ.inv) (ψ.hom ≫ F₁ ≫ φ.inv) ≫ (φ.hom ⊗ₘ φ.hom) ≫ G ≫ ψ.inv := by
      rw [hlift]
      simp only [Category.assoc]
      rw [reassoc_of% hφ]
    rwa [e₁, e₂] at key
  · have key := (hG₂.comp_left (φ.hom ⊗ₘ φ.hom)).comp_right (φ.inv ⊗ₘ φ.inv)
    have e₁ : ((φ.hom ⊗ₘ φ.hom) ≫ 𝟙 _) ≫ (φ.inv ⊗ₘ φ.inv) = 𝟙 _ := by
      rw [Category.comp_id, hφ']
    have e₂ : ((φ.hom ⊗ₘ φ.hom) ≫ G ≫ lift F₀ F₁) ≫ (φ.inv ⊗ₘ φ.inv) =
        ((φ.hom ⊗ₘ φ.hom) ≫ G ≫ ψ.inv) ≫ lift (ψ.hom ≫ F₀ ≫ φ.inv) (ψ.hom ≫ F₁ ≫ φ.inv) := by
      rw [hlift]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rwa [e₁, e₂] at key
  · have key := (hT'.comp_left (φ.hom ⊗ₘ φ.hom)).comp_right φ.inv
    have e₂ : ((φ.hom ⊗ₘ φ.hom) ≫ G ≫ M) ≫ φ.inv =
        ((φ.hom ⊗ₘ φ.hom) ≫ G ≫ ψ.inv) ≫ ψ.hom ≫ M ≫ φ.inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have e₃ : ((φ.hom ⊗ₘ φ.hom) ≫ T) ≫ φ.inv = (φ.hom ⊗ₘ φ.hom) ≫ T ≫ φ.inv :=
      Category.assoc _ _ _
    rwa [e₂, e₃] at key

/-- The image of a unit object of `p` under an isomorphism over the base is a unit object of
`q`. -/
theorem IsMonoidalUnit.of_iso_over (e : C ≅ D) (h : e.hom ≫ q = p)
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsMonoidalUnit p x) :
    IsMonoidalUnit q ((fibreIsoOfIsoOver e h (NDelta.corolla 1)).inv.app _ x) := by
  obtain ⟨hp, U, y, f, hU, hf⟩ := hx
  let φ := fibreIsoOfIsoOver e h (NDelta.corolla 1)
  let ψ := fibreIsoOfIsoOver e h (NDelta.pt fun _ => ⦋0⦌)
  have hy : (ψ.hom ≫ U ≫ φ.inv).app _ (ψ.inv.app _ y) = φ.inv.app _ (U.app _ y) := by
    have := congrArg (fun m => m.app (op ⦋0⦌) y) (ψ.inv_hom_id_assoc (U ≫ φ.inv))
    exact this
  exact ⟨IsDeltaMonoidal.of_iso_over e h hp, ψ.hom ≫ U ≫ φ.inv, ψ.inv.app _ y,
    Edge.mk (f.map φ.inv).edge ((f.map φ.inv).src_eq.trans hy.symm) (f.map φ.inv).tgt_eq,
    hU.of_iso_over e h _, isInvertibleEdge_of_edge_eq (f := f.map φ.inv) rfl (hf.map φ.inv)⟩

end Transport

end InfinityCat
