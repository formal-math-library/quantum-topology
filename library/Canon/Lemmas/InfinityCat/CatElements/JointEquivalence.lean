import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Joint equivalences among the values of a diagram of infinity-categories

Let edges start at one vertex of the base of a diagram of infinity-categories.  If the functors that
the diagram gives them are jointly an equivalence to the product of their targets, so are functors
associated to the edges for the coCartesian fibration of the elements of the diagram.

## Main results

* `InfinityCat.isEquivalence_pi_lift_of_functor`
* `InfinityCat.isEquivalence_lift_of_functor`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

noncomputable section

namespace InfinityCat

variable {K : SSet.{u}} (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The values of a diagram are equivalent to the fibres of its elements, compatibly with the
functors of the edges. -/
theorem exists_fibre_equivalence :
    ∃ β : ∀ k, (CatInfty.obj (D.app _ ⟨k⟩)).obj ⟶ (fibre (catElements.proj D) k : SSet.{u}),
      (∀ k, IsEquivalence (β k)) ∧ ∀ {s t : K _⦋0⦌} (a : Edge s t) F,
        IsAssociatedFunctor (catElements.proj D) a F → AreNaturallyEquivalent (β s ≫ F)
          ((CatInfty.functor ((Ulift.edgeUp a).map D)).hom ≫ β t) :=
  ⟨fun k => elements.fibreInclusion CatObj.forget D k, isEquivalence_fibreInclusion D,
    fun a F hF => areNaturallyEquivalent_fibreInclusion_comp_associated D a F hF⟩

/-- If the functors that a diagram gives edges out of one vertex are jointly an equivalence, so are
the functors associated to these edges. -/
theorem isEquivalence_pi_lift_of_functor {ι : Type} [Fintype ι] {s : K _⦋0⦌} {t : ι → K _⦋0⦌}
    (a : ∀ i, Edge s (t i))
    (h : IsEquivalence (Pi.lift fun i => (CatInfty.functor ((Ulift.edgeUp (a i)).map D)).hom))
    {F : ∀ i, (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) (t i)}
    (hF : ∀ i, IsAssociatedFunctor (catElements.proj D) (a i) (F i)) :
    IsEquivalence (Pi.lift F) := by
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  have : ∀ i, Quasicategory (fibre (catElements.proj D) (t i) : SSet.{u}) := fun i => (hβ _).2.1
  refine (hβ s).of_comp_left ?_
  have e₁ : β s ≫ Pi.lift F = Pi.lift fun i => β s ≫ F i := Pi.hom_ext _ _ fun i => by simp
  have e₂ := h.comp (isEquivalence_pi_map (fun i => β (t i)) fun i => hβ _)
  rw [show (Pi.lift fun i => (CatInfty.functor ((Ulift.edgeUp (a i)).map D)).hom) ≫
      (Pi.lift fun i => Pi.π _ i ≫ β (t i)) =
        Pi.lift fun i => (CatInfty.functor ((Ulift.edgeUp (a i)).map D)).hom ≫ β (t i) from
    Pi.hom_ext _ _ fun i => by simp] at e₂
  rw [e₁]
  exact e₂.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
    AreNaturallyEquivalent.symm (hc (a i) (F i) (hF i)))

/-- The same for two edges. -/
theorem isEquivalence_lift_of_functor {s t t' : K _⦋0⦌} (a : Edge s t) (a' : Edge s t')
    (h : IsEquivalence (lift (CatInfty.functor ((Ulift.edgeUp a).map D)).hom
      (CatInfty.functor ((Ulift.edgeUp a').map D)).hom))
    {F : (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) t}
    {F' : (fibre (catElements.proj D) s : SSet.{u}) ⟶ fibre (catElements.proj D) t'}
    (hF : IsAssociatedFunctor (catElements.proj D) a F)
    (hF' : IsAssociatedFunctor (catElements.proj D) a' F') : IsEquivalence (lift F F') := by
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  have : Quasicategory (fibre (catElements.proj D) t : SSet.{u}) := (hβ _).2.1
  have : Quasicategory (fibre (catElements.proj D) t' : SSet.{u}) := (hβ _).2.1
  refine (hβ s).of_comp_left ?_
  have e := h.comp (LanglandsTheory.isEquivalence_tensorHom (hβ t) (hβ t'))
  rw [lift_map] at e
  rw [comp_lift]
  exact e.of_areNaturallyEquivalent ((AreNaturallyEquivalent.symm (hc a F hF)).prod_lift
    (AreNaturallyEquivalent.symm (hc a' F' hF')))

/-- The functors of edges with the same simplices are jointly an equivalence together. -/
theorem isEquivalence_pi_functor_congr {ι : Type} [Fintype ι] {x x' : CatInfty.{u} _⦋0⦌}
    {y y' : ι → CatInfty.{u} _⦋0⦌} {e : ∀ i, Edge x (y i)} {e' : ∀ i, Edge x' (y' i)} (hx : x = x')
    (h : ∀ i, (e i).edge = (e' i).edge)
    (hE : IsEquivalence (Pi.lift fun i => (CatInfty.functor (e i)).hom)) :
    IsEquivalence (Pi.lift fun i => (CatInfty.functor (e' i)).hom) := by
  obtain rfl := hx
  obtain rfl : y = y' := funext fun i =>
    (e i).tgt_eq.symm.trans ((congrArg _ (h i)).trans (e' i).tgt_eq)
  obtain rfl : e = e' := funext fun i => Edge.ext (h i)
  exact hE

/-- The same for two edges. -/
theorem isEquivalence_lift_functor_congr {x x' y y' z z' : CatInfty.{u} _⦋0⦌}
    {e : Edge x y} {e' : Edge x' y'} {f : Edge x z} {f' : Edge x' z'}
    (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (hE : IsEquivalence (lift (CatInfty.functor e).hom (CatInfty.functor f).hom)) :
    IsEquivalence (lift (CatInfty.functor e').hom (CatInfty.functor f').hom) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ he).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  obtain rfl : z = z' := f.tgt_eq.symm.trans ((congrArg _ hf).trans f'.tgt_eq)
  obtain rfl : e = e' := Edge.ext he
  obtain rfl : f = f' := Edge.ext hf
  exact hE

end InfinityCat
