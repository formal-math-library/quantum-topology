/-
Left Kan extensions along the inclusion of a simplicial subset, with values in the nerve of a
category: the legs of the cocone are jointly epimorphic.
-/
import Canon.Lemmas.InfinityCat.LeftKanExtensionNerve

/-!
# The legs of a left Kan extension with values in the nerve of a category

Let `p : P ⟶ N(Fin_*)` and `q : V ⟶ N(Fin_*)` be maps to the nerve of pointed finite sets, `D`
a simplicial subset of `P`, and `F : P ⟶ V` a map over the nerve of pointed finite sets that
is, at an object `m`, a left Kan extension of its restriction to `D`.  When the underlying
∞-category of `q` is isomorphic to the nerve of a category, the morphisms that `F` assigns to
the edges from objects of `D` to `m` are jointly epimorphic: a colimit cocone has the
uniqueness half of the universal property, which a weak colimit lacks.

* `InfinityCat.IsLeftKanExtendedAt.hom_ext_of_nerve`: two morphisms out of the value at `m`
  that agree after every one of these morphisms are equal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {P V : SSet.{u + 1}} {p : P ⟶ NFin.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {D : P.Subcomplex}

/-- The uniqueness half of the universal property of a left Kan extension, for a target whose
underlying ∞-category is isomorphic to the nerve of a category `C`: if `F` is, at the object
`m`, a left Kan extension of its restriction to `D`, and `a` is the object of `C` that is the
value of `F` at `m`, then two morphisms `f₁`, `f₂` out of `a` are equal as soon as they agree
after the morphism `g` that `F` assigns to `ε`, for every edge `ε` of the underlying
∞-category of `p` that ends at `m` and starts at an object of `D`. -/
theorem IsLeftKanExtendedAt.hom_ext_of_nerve {C : Type (u + 1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u + 1})) {F : P ⟶ V} (hF : F ≫ q = p)
    {m : (underlying p : SSet.{u + 1}) _⦋0⦌} (h : IsLeftKanExtendedAt q p D F m) {a b : C}
    (ha : e.inv.app _ ((underlyingMap F hF).app _ m) = nerveEquiv.symm a) {f₁ f₂ : a ⟶ b}
    (H : ∀ ε : (underlying p : SSet.{u + 1}) _⦋1⦌,
      (underlying p : SSet.{u + 1}).δ 0 ε = m →
      ((underlying p : SSet.{u + 1}).δ 1 ε).1 ∈ D.obj (op ⦋0⦌) →
      ∀ (c : C) (g : c ⟶ a),
        e.inv.app _ ((underlyingMap F hF).app _ ε) = ComposableArrows.mk₁ g →
          g ≫ f₁ = g ≫ f₂) :
    f₁ = f₂ := by
  have hcol := (isColimitCocone_subcomplexOverCocone_underlyingMap_iff m F hF).2 h
  have hx : ι₁ ≫ subcomplexOverCocone p D m ≫ underlyingMap F hF =
      const ((underlyingMap F hF).app _ m) := by
    rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp]
  have hcol' := (isColimitCocone_comp_iso_iff e.inv _ _).2 hcol
  obtain ⟨a', α, ha', hα, hcomp⟩ := exists_legs_of_cocone.{u, u + 1}
    ((subcomplexOverCocone p D m ≫ underlyingMap F hF) ≫ e.inv) rfl
    (e.inv.app _ ((underlyingMap F hF).app _ m)) (ι₁_comp_comp_eq_const e.inv hx)
  obtain rfl : a = a' := nerveEquiv.symm.injective (ha.symm.trans ha')
  have hx' : ι₁ ≫ (subcomplexOverCocone p D m ≫ underlyingMap F hF) ≫ e.inv =
      const (nerveEquiv.symm a) := by
    rw [← ha']
    exact ι₁_comp_comp_eq_const e.inv hx
  rw [ha'] at hcol'
  obtain ⟨f, -, hf⟩ := (isColimitCocone_nerve_iff_of_legs.{u, u + 1}
    ((subcomplexOverCocone p D m ≫ underlyingMap F hF) ≫ e.inv) rfl hx' hα).1 hcol' b
    (fun k => α k ≫ f₁)
    (fun ε => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f₁) (hcomp ε)))
  refine (hf f₁ fun _ => rfl).trans (hf f₂ fun k => ?_).symm
  obtain ⟨s, hs⟩ := k
  obtain ⟨hε, hs'⟩ := altSliceOver.exists_eq_coneVertex m s
  have he : ((subcomplexOver p D m).ι ▷ Δ[1]).app _
      (((subcomplexOver p D m : SSet.{u + 1}).σ 0 ⟨s, hs⟩, yonedaEquiv (𝟙 Δ[1])) :
        ((subcomplexOver p D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌) =
      (((altSliceOver (yonedaEquiv.symm m)).σ 0 s, yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌) :=
    Prod.ext (σ_naturality_apply (subcomplexOver p D m).ι (n := 0) 0 ⟨s, hs⟩) rfl
  have hk : (subcomplexOverCocone p D m).app _
      (((subcomplexOver p D m : SSet.{u + 1}).σ 0 ⟨s, hs⟩, yonedaEquiv (𝟙 Δ[1])) :
        ((subcomplexOver p D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌) =
      (altSliceOver.cocone m).app _
        (((altSliceOver (yonedaEquiv.symm m)).σ 0 s, yonedaEquiv (𝟙 Δ[1])) :
          (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌) :=
    congrArg ((altSliceOver.cocone m).app _) he
  have hsrc : ((underlying p : SSet.{u + 1}).δ 1 ((altSliceOver.cocone m).app _
      (((altSliceOver (yonedaEquiv.symm m)).σ 0 s, yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌))).1 ∈ D.obj (op ⦋0⦌) := by
    have h3 : (underlying p).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _ s) ∈
        D.obj (op ⦋0⦌) := hs
    rw [hs', altSliceOver.forget_app_coneVertex] at h3
    exact h3
  exact (H _ hε hsrc _ (α ⟨s, hs⟩) ((congrArg (fun z =>
    e.inv.app _ ((underlyingMap F hF).app _ z)) hk).symm.trans (hα ⟨s, hs⟩))).symm

end InfinityCat
