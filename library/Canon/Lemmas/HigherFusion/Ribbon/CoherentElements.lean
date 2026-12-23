import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.CategoryTheory.Elements

/-!
# Coherent transformations out of a diagram of sets

A string of arrows with an element of a diagram of sets `P` at its first vertex is a string in the
category of elements of `P`.  So coherent transformations out of `P`, read as discrete spaces, are
those out of the point on the category of elements.

## Main definitions

* `HigherFusion.elementsRestrict`: restriction to the category of elements, at the elements.
* `HigherFusion.liftString`: the string of elements of an element over a string.

## Main results

* `HigherFusion.isIso_elementsRestrict`, `HigherFusion.elementsRestrict_evalAt`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {D : Type} [SmallCategory D] (P : D ⥤ Type)

/-- The element of every object of the category of elements, as a map out of the point. -/
def elementSection :
    𝟙_ (P.Elements ⥤ SSet.{0}) ⟶ CategoryOfElements.π P ⋙ P ⋙ discrete where
  app e := { app := fun _ => ↾fun _ => e.2, naturality := fun _ _ _ => rfl }
  naturality _ _ f := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => f.2.symm

/-- Restriction to the category of elements, at the elements. -/
def elementsRestrict (G : D ⥤ SSet.{0}) :
    coherentNat (P ⋙ discrete) G ⟶
      coherentNat (𝟙_ (P.Elements ⥤ SSet.{0})) (CategoryOfElements.π P ⋙ G) :=
  coherentNat.reindex (CategoryOfElements.π P) (P ⋙ discrete) G ≫
    coherentNat.precomp (elementSection P) (CategoryOfElements.π P ⋙ G)

/-- Evaluation after restriction to the elements is evaluation at the element. -/
theorem elementsRestrict_evalAt (G : D ⥤ SSet.{0}) (d : D) (x : P.obj d) :
    elementsRestrict P G ≫ coherentNat.evalAt (F := 𝟙_ (P.Elements ⥤ SSet.{0}))
      (G := CategoryOfElements.π P ⋙ G) (⟨d, x⟩ : P.Elements) PUnit.unit =
      coherentNat.evalAt (F := P ⋙ discrete) (G := G) d x := by
  refine (Category.assoc _ _ _).trans ((congrArg (coherentNat.reindex (CategoryOfElements.π P)
    (P ⋙ discrete) G ≫ ·) (coherentNat.precomp_evalAt (elementSection P) _ _)).trans ?_)
  exact coherentNat.reindex_evalAt (CategoryOfElements.π P) (P ⋙ discrete) G
    (⟨d, x⟩ : P.Elements) x

variable {P}

/-- The string of elements of an element over the first vertex of a string. -/
def liftString {n : ℕ} (σ : ComposableArrows D n) (x : P.obj σ.left) :
    ComposableArrows P.Elements n where
  obj i := ⟨σ.obj i, P.map (σ.map (homOfLE (Fin.zero_le i))) x⟩
  map {i j} f := ⟨σ.map f, by
    refine (Functor.map_comp_apply P _ _ x).symm.trans ?_
    exact congrArg (fun g => P.map g x) (σ.map_comp _ _).symm⟩
  map_id i := CategoryOfElements.ext _ _ _ (σ.map_id i)
  map_comp f g := CategoryOfElements.ext _ _ _ (σ.map_comp f g)

/-- A string of elements is the lift of its first element. -/
theorem liftString_left {n : ℕ} (τ : ComposableArrows P.Elements n) :
    liftString (τ ⋙ CategoryOfElements.π P) τ.left.2 = τ := by
  have hobj : ∀ i, (liftString (τ ⋙ CategoryOfElements.π P) τ.left.2).obj i = τ.obj i := fun i => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (τ.map (homOfLE (Fin.zero_le i))).2
  refine CategoryTheory.Functor.ext hobj fun i j f => ?_
  refine CategoryOfElements.ext _ _ _ ?_
  have key : ∀ {a b a' b' : P.Elements} (ha : a = a') (hb : b = b') (g : a' ⟶ b'),
      ((eqToHom ha ≫ g ≫ eqToHom hb.symm : a ⟶ b).1) =
        eqToHom (congrArg Sigma.fst ha) ≫ g.1 ≫ eqToHom (congrArg Sigma.fst hb.symm) := by
    intro a b a' b' ha hb g
    subst ha hb
    simp
  refine Eq.trans ?_ (key (hobj i) (hobj j) (τ.map f)).symm
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Restricting the lift of an element is lifting its image. -/
theorem nerveMap_liftString {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n)
    (x : P.obj σ.left) :
    (nerve P.Elements).map θ.op (liftString σ x) =
      liftString ((nerve D).map θ.op σ)
        (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x) := by
  have h := (liftString_left ((nerve P.Elements).map θ.op (liftString σ x))).symm
  exact h

/-- Values of a family at equal strings of elements are equal. -/
theorem heq_app_of_eq {G : P.Elements ⥤ SSet.{0}} {K : SSet.{0}}
    (ψ : CoherentFamily (𝟙_ (P.Elements ⥤ SSet.{0})) G K) {n : ℕ}
    {τ τ' : ComposableArrows P.Elements n} (h : τ = τ') : HEq (ψ n τ) (ψ n τ') := by
  subst h
  rfl

variable (P) {G : D ⥤ SSet.{0}} {K : SSet.{0}}

/-- The family out of a diagram of sets of a family out of the point on its elements. -/
def ofElementsFamily
    (ψ : CoherentFamily (𝟙_ (P.Elements ⥤ SSet.{0})) (CategoryOfElements.π P ⋙ G) K) :
    CoherentFamily (P ⋙ discrete) G K :=
  fun n σ => discreteDesc fun x => (λ_ _).inv ≫ ψ n (liftString σ x)

/-- A coherent family on the elements gives a coherent family. -/
theorem ofElementsFamily_isCoherent
    {ψ : CoherentFamily (𝟙_ (P.Elements ⥤ SSet.{0})) (CategoryOfElements.π P ⋙ G) K}
    (h : ψ.IsCoherent) : (ofElementsFamily P ψ).IsCoherent := fun k n θ σ => by
  refine discrete_tensor_hom_ext fun x => ?_
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
  have hψ := ConcreteCategory.congr_hom (NatTrans.congr_app (h k n θ (liftString σ x)) l)
    ((PUnit.unit, z) : _ × _)
  refine Eq.trans ?_ hψ
  refine congrArg ((G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app l) ?_
  exact congrArg (fun g => g.app l ((PUnit.unit, z) : _ × _))
    (eq_of_heq (heq_app_of_eq ψ (nerveMap_liftString θ σ x)).symm)

/-- **Coherent transformations out of a diagram of sets are those out of the point on its
elements.** -/
theorem isIso_elementsRestrict : IsIso (elementsRestrict P G) := by
  have : ∀ l, IsIso ((elementsRestrict P G).app l) := fun l => by
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun ψ => ⟨ofElementsFamily P ψ.1, ofElementsFamily_isCoherent P ψ.2⟩,
        fun φ => Subtype.ext (funext fun n => funext fun σ => ?_),
        fun ψ => Subtype.ext (funext fun n => funext fun τ => ?_)⟩)
    · refine discrete_tensor_hom_ext fun x => ?_
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
      change (φ.1 n σ).app m ((P.map (σ.map (homOfLE (Fin.zero_le 0))) x, z) : _ × _) =
        (φ.1 n σ).app m ((x, z) : _ × _)
      exact congrArg (fun y => (φ.1 n σ).app m ((y, z) : _ × _))
        ((congrArg (fun g => P.map g x) (σ.map_id 0)).trans (P.map_id_apply _ x))
    · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨_, z⟩
      have e : ψ.1 n (liftString (τ ⋙ CategoryOfElements.π P) τ.left.2) = ψ.1 n τ :=
        eq_of_heq (heq_app_of_eq ψ.1
          (τ := liftString (τ ⋙ CategoryOfElements.π P) τ.left.2) (τ' := τ) (liftString_left τ))
      exact congrArg (fun g => g.app m ((PUnit.unit, z) : _ × _)) e
  exact NatIso.isIso_of_isIso_app _

end HigherFusion

end
