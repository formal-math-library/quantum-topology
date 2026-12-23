import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveInitial
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Sections of a contravariant relative nerve from diagrams on the categories under the objects

Let `P` be a presheaf of simplicial sets on `I`.  Diagrams `nerve (Under i) ⟶ P i`, natural in
`i`, give a section of the contravariant relative nerve of `P`: a chain goes to the values at its
sub-chains, read as chains under their first objects.  If the values at the identities are
strongly initial, coCartesian sections descend along it.

## Main definitions and results

* `InfinityCat.relativeContravariantNerve.underSection`: the section.
* `InfinityCat.relativeContravariantNerve.underSection_desc`: its composite with a cone.
* `InfinityCat.relativeContravariantNerve.descends_underSection`: descent.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.relativeContravariantNerve

variable {I : Type u} [SmallCategory I] {P : Iᵒᵖ ⥤ SSet.{u}}

/-- A sub-chain, as a chain under its first object. -/
@[simps]
def underChain {n k : SimplexCategory} (c : ComposableArrows I n.len) (θ : k ⟶ n) :
    ComposableArrows (Under (c.obj (θ.toOrderHom 0))) k.len where
  obj j := Under.mk (c.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le j))))
  map {j l} h := Under.homMk (c.map (homOfLE (θ.toOrderHom.monotone (leOfHom h))))
    (by simp [← Functor.map_comp])
  map_id j := by ext; simp
  map_comp f g := by ext; simp [← Functor.map_comp]

/-- A sub-chain of a sub-chain, moved under the first object of the larger one, is the face. -/
theorem nerveMap_underChain {n k l : SimplexCategory} (c : ComposableArrows I n.len) (θ : k ⟶ n)
    (ψ : l ⟶ k) :
    (nerveMap (Under.map (c.map (homOfLE
      (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))))).app (op l)
        (show (nerve (Under (c.obj (θ.toOrderHom (ψ.toOrderHom 0))))).obj (op l) from
          underChain c (ψ ≫ θ)) =
      (nerve (Under (c.obj (θ.toOrderHom 0)))).map ψ.op
        (show (nerve (Under (c.obj (θ.toOrderHom 0)))).obj (op k) from underChain c θ) := by
  refine CategoryTheory.Functor.ext (fun j => ?_) fun a b h => ?_
  · change Under.mk _ = Under.mk _
    refine congrArg Under.mk ?_
    change c.map _ ≫ c.map _ = c.map _
    exact (c.map_comp _ _).symm
  · apply Under.UnderMorphism.ext
    simp
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The section given by natural diagrams on the categories under the objects. -/
def underSection (τ : ∀ i, nerve (Under i) ⟶ P.obj (op i))
    (hτ : ∀ {i j} (α : i ⟶ j), nerveMap (Under.map α) ≫ τ i = τ j ≫ P.map α.op) :
    nerve I ⟶ relativeContravariantNerve P where
  app n := ↾fun c ↦
    ({ chain := c
       family := fun k θ ↦ (τ _).app (op k) (underChain c θ)
       compat := fun k l ψ θ ↦ by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hτ _) (op l)) _).symm.trans ?_
        refine (congrArg ((τ _).app (op l)) (nerveMap_underChain c θ ψ)).trans ?_
        exact NatTrans.naturality_apply (τ _) ψ.op _ } : ContravariantNerveSimplex P n.unop)
  naturality _ _ _ := rfl

variable (τ : ∀ i, nerve (Under i) ⟶ P.obj (op i))
  (hτ : ∀ {i j} (α : i ⟶ j), nerveMap (Under.map α) ≫ τ i = τ j ≫ P.map α.op)

/-- The section is a section. -/
theorem underSection_proj : underSection τ hτ ≫ proj P = 𝟙 _ := rfl

/-- A cone whose components after the diagrams are one diagram on the index category restricts
along the section to that diagram. -/
theorem underSection_desc {K : SSet.{u}} (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) (d : nerve I ⟶ K)
    (h : ∀ i, τ i ≫ ε.app (op i) = nerveMap (Under.forget i) ≫ d) :
    underSection τ hτ ≫ desc ε = d := by
  ext n c
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (h _) n) _).trans ?_
  rfl

/-- **Sections descend along the section when its values at the identities are strongly
initial.** -/
theorem descends_underSection {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]
    (hq : IsCoCartesianFibration q) (v : relativeContravariantNerve P ⟶ S)
    (hx : ∀ i, IsStronglyInitial ((τ i).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 i))))) :
    MarkedPair.Descends q v (underSection τ hτ) := by
  have hφ := underSection_proj τ hτ
  have : Mono (underSection τ hτ) := mono_of_mono_fac hφ
  refine MarkedPair.descends_of_leftAnodyne hq
    (IsInitialOver.leftAnodyne_section hφ fun a => ?_) _
  refine isInitialOver_proj _ fun {j} h => ?_
  subst h
  have he : underChain (show ComposableArrows I 0 from a) (𝟙 ⦋0⦌) =
      nerveEquiv.symm (Under.mk (𝟙 ((show ComposableArrows I 0 from a).obj 0))) := by
    refine ComposableArrows.ext₀ ?_
    change Under.mk _ = Under.mk _
    refine congrArg Under.mk ?_
    exact (show ComposableArrows I 0 from a).map_id 0
  have := hx ((show ComposableArrows I 0 from a).obj 0)
  rw [← he] at this
  exact (eq_of_heq (firstValue_heq (show ContravariantNerveSimplex P ⦋0⦌ from
    (underSection τ hτ).app _ a) rfl)) ▸ this

end InfinityCat.relativeContravariantNerve
