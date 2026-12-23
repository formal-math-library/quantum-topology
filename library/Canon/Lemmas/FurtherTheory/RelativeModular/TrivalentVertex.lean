/-
Trivalent-ambidextrous pairs: the cuts at the edges of one vertex.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.Lemmas.ModifiedTrace.Pairwise.Key
import Canon.Lemmas.Pivotal.VertexCalculus
import Canon.RelativeModular.Spherical.TrivalentAmbidextrous

/-!
# Moving a cut to another edge of a vertex

A graph with the vertices `f : V ⊗ W ⟶ S` and `g : S ⟶ V ⊗ W` is `g ≫ f` when it is cut at `S`.
Cut at `V` it is a composite as well, in which the edge `W` is bent at both vertices, and cut at `W`
it is one in which `V` is bent. For a trivalent-ambidextrous pair the three cuts give the same
number.

## Main results

* `FurtherTheory.IsTrivalentAmbidextrous.mul_endScalar_bendRight`: from `S` to `V`.
* `FurtherTheory.IsTrivalentAmbidextrous.mul_endScalar_bendLeft`: from `S` to `W`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat ModifiedTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}
  (h : IsTrivalentAmbidextrous k A d)

attribute [local instance] leftDualPairing

include h

/-- The number `d V * ⟨f⟩` of an endomorphism `f` of an object `V` of the class, as a linear map. -/
noncomputable def IsTrivalentAmbidextrous.value {V : C} (hV : A V) : (V ⟶ V) →ₗ[k] k where
  toFun f := d V * endScalar k f
  map_add' f g := by rw [endScalar_add (h.isSimple V hV).bijective_algebraMap, mul_add]
  map_smul' a f := by
    rw [endScalar_smul (h.isSimple V hV).bijective_algebraMap, mul_left_comm, smul_eq_mul,
      RingHom.id_apply]

/-- The object of an end with its colour in the class. -/
theorem IsTrivalentAmbidextrous.signedEnd {e : C × Bool} (he : A e.1) :
    A (PivotalCategoryB.signedEnd id e) ∧ d (PivotalCategoryB.signedEnd id e) = d e.1 := by
  obtain ⟨x, _ | _⟩ := e
  · exact ⟨h.rightDual_mem x he, h.apply_rightDual x he⟩
  · exact ⟨he, rfl⟩

variable {V W S : C} (hV : A V) (hW : A W) (hS : A S) (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W)

include hV hW hS

/-- The graph with the vertices `f` and `g` gives the same number at its three edges. -/
theorem IsTrivalentAmbidextrous.mul_endScalar_cut :
    d V * endScalar k (ptrRight W (f ≫ g)) = d S * endScalar k (g ≫ f) ∧
      d W * endScalar k (ptrLeft V (f ≫ g)) = d S * endScalar k (g ≫ f) :=
  h.cut_eq_cut V W S hV hW hS f g _ _ _
    ((partialTracePlus_eq_ptrRight _).trans ((h.isSimple V hV).endScalar_smul_id_eq _).symm)
    ((partialTraceMinus_eq_ptrLeft _).trans ((h.isSimple W hW).endScalar_smul_id_eq _).symm)
    ((h.isSimple S hS).endScalar_smul_id_eq _).symm

/-- The cut moves from `S` to `V` when the edge `W` is bent at both vertices. -/
theorem IsTrivalentAmbidextrous.mul_endScalar_bendRight (W' : C) [ExactPairing W W']
    [ExactPairing W' W] (hW' : Pivotal.MatesAgree W W' W (Wᘁ : C) (𝟙 W)) :
    d S * endScalar k (g ≫ f) = d V * endScalar k
      (tensorRightHomEquiv V W W' S f ≫ (tensorRightHomEquiv S W' W V).symm g) := by
  rw [← Pivotal.rightPartialTrace_comp_eq, Pivotal.rightPartialTrace_eq_of_matesAgree W W' _ hW']
  exact (h.mul_endScalar_cut hV hW hS f g).1.symm

/-- The cut moves from `S` to `W` when the edge `V` is bent at both vertices. -/
theorem IsTrivalentAmbidextrous.mul_endScalar_bendLeft (V' : C) [ExactPairing V V']
    [ExactPairing V' V] (hV' : Pivotal.MatesAgree V V' V (Vᘁ : C) (𝟙 V)) :
    d S * endScalar k (g ≫ f) = d W * endScalar k
      (tensorLeftHomEquiv W V' V S f ≫ (tensorLeftHomEquiv S V V' W).symm g) := by
  rw [← Pivotal.leftPartialTrace_comp_eq, Pivotal.leftPartialTrace_eq_of_matesAgree V V' _ hV']
  exact (h.mul_endScalar_cut hV hW hS f g).2.symm

end FurtherTheory
