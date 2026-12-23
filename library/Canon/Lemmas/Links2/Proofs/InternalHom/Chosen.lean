/-
Chosen internal Homs and the official internal Hom of a module category.
-/
import Canon.Lemmas.TensorCat.Dual.HomPairing
import Canon.Published2.InternalHom.Balancing
import Canon.Published2.InternalHom.Dual

/-!
# Chosen internal Homs

The proof takes, for all objects `m₁` and `m` of a module category, any internal Hom from `m₁` to
`m`.  The library has the internal Hom as a functor of two variables, given by right adjoints.  An
internal Hom is unique up to one isomorphism that respects the evaluations, and these isomorphisms
respect the structures of both versions.

## Main results

* `Published2.Links.InternalHom.comparison`: the isomorphism with the official internal Hom.
* `Published2.Links.InternalHom.functorIso`: the functors of two variables are isomorphic.
* `Published2.Links.InternalHom.comparison_tensorRight`,
  `Published2.Links.InternalHom.comparison_transposeRight`: internal Homs out of `X' ⊙ₗ m₁` and out
  of `m₁ ⊙ᵣ b'`, for objects `X'` and `b'` with duals.
* `Published2.Links.InternalHom.ihomRightLineator_comparison`,
  `Published2.Links.InternalHom.ihomBalancing_comparison`: the same for the morphisms between the
  chosen internal Homs.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

open scoped MonoidalRightAction

noncomputable section

namespace Published2.Links.InternalHom

section Left

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M]

/-- A choice of internal Homs makes acting on each object a left adjoint, as the official version
asks. -/
theorem hasInternalHom (ih : ∀ m₁ m : M, TensorCat.InternalHom A m₁ m) : HasInternalHom A M :=
  ⟨fun m => (Adjunction.adjunctionOfEquivRight (F := actionRight A m)
    (fun Z n => (ih m n).homEquiv Z)
    fun _ _ _ f g => (ih m _).homEquiv_naturality f g).isLeftAdjoint⟩

/-- Two internal Homs between the same objects are isomorphic, by the isomorphism that respects the
evaluations. -/
def uniq {m₁ m : M} (h h' : TensorCat.InternalHom A m₁ m) : h.obj ≅ h'.obj where
  hom := h'.homEquiv _ h.ev
  inv := h.homEquiv _ h'.ev
  hom_inv_id := h.hom_ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev,
      TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev, id_actionHomLeft, Category.id_comp])
  inv_hom_id := h'.hom_ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev,
      TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev, id_actionHomLeft, Category.id_comp])

variable [HasInternalHom A M]

/-- The official internal Hom is an internal Hom in the sense of the proof. -/
@[reducible]
def official (m₁ m : M) : TensorCat.InternalHom A m₁ m where
  obj := (internalHomFunctor A m₁).obj m
  homEquiv Z := (internalHomAdjunction A m₁).homEquiv Z m
  homEquiv_naturality f g := (internalHomAdjunction A m₁).homEquiv_naturality_left f g

/-- The evaluations of the official internal Hom agree. -/
theorem official_ev (m₁ m : M) : (official m₁ m).ev = internalHomEv A m₁ m :=
  (internalHomAdjunction A m₁).homEquiv_symm_id m

/-- **Every internal Hom is the official one**: the isomorphism that respects the evaluations. -/
def comparison {m₁ m : M} (h : TensorCat.InternalHom A m₁ m) :
    h.obj ≅ (internalHomFunctor A m₁).obj m :=
  uniq h (official m₁ m)

/-- The isomorphism with the official internal Hom respects the evaluations. -/
@[reassoc]
theorem comparison_ev {m₁ m : M} (h : TensorCat.InternalHom A m₁ m) :
    (comparison h).hom ⊵ₗ m₁ ≫ internalHomEv A m₁ m = h.ev := by
  rw [← official_ev]
  exact (official m₁ m).homEquiv_actionHomLeft_comp_ev _

/-- Two morphisms into the official internal Hom agree as soon as they agree after evaluation. -/
theorem ext_ev {m₁ m : M} {Z : A} {f g : Z ⟶ (internalHomFunctor A m₁).obj m}
    (h : f ⊵ₗ m₁ ≫ internalHomEv A m₁ m = g ⊵ₗ m₁ ≫ internalHomEv A m₁ m) : f = g := by
  rw [← official_ev] at h
  exact (official m₁ m).hom_ext_ev h

/-- The evaluation of the morphism which the official internal Hom assigns to a morphism of the
second variable. -/
@[reassoc]
theorem map_ev (m₁ : M) {m m' : M} (f : m ⟶ m') :
    (internalHomFunctor A m₁).map f ⊵ₗ m₁ ≫ internalHomEv A m₁ m' = internalHomEv A m₁ m ≫ f :=
  (internalHomAdjunction A m₁).counit.naturality f

/-- The evaluation of the morphism which the official internal Hom assigns to a morphism of the
first variable. -/
@[reassoc]
theorem bifunctor_map_ev {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) :
    ((internalHomBifunctor A M).map h.op).app m ⊵ₗ m₁' ≫ internalHomEv A m₁' m =
      (internalHomFunctor A m₁).obj m ⊴ₗ h ≫ internalHomEv A m₁ m :=
  conjugateEquiv_counit (internalHomAdjunction A m₁) (internalHomAdjunction A m₁')
    ((curriedAction A M).flip.map h) m

variable (ih : ∀ m₁ m : M, TensorCat.InternalHom A m₁ m)

/-- The morphisms induced on the second variable agree with those of the official internal Hom. -/
theorem ihomMap_comparison (m₁ : M) {m m' : M} (f : m ⟶ m') :
    TensorCat.Ostrik.ihomMap (ih m₁) f ≫ (comparison (ih m₁ m')).hom =
      (comparison (ih m₁ m)).hom ≫ (internalHomFunctor A m₁).map f :=
  ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, comparison_ev, TensorCat.Ostrik.ihomMap_ev,
      comp_actionHomLeft, Category.assoc, map_ev, comparison_ev_assoc])

/-- The morphisms induced on the first variable (`TensorCat.Ostrik.ihomPre`) agree with those of the
official internal Hom. -/
theorem ihomPre_comparison {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) :
    TensorCat.Ostrik.ihomPre ih h m ≫ (comparison (ih m₁' m)).hom =
      (comparison (ih m₁ m)).hom ≫ ((internalHomBifunctor A M).map h.op).app m := by
  have key (g : (internalHomFunctor A m₁).obj m ⟶ (internalHomFunctor A m₁').obj m)
      (hg : g ⊵ₗ m₁' ≫ internalHomEv A m₁' m =
        (internalHomFunctor A m₁).obj m ⊴ₗ h ≫ internalHomEv A m₁ m) :
      TensorCat.Ostrik.ihomPre ih h m ≫ (comparison (ih m₁' m)).hom =
        (comparison (ih m₁ m)).hom ≫ g := ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, comparison_ev, TensorCat.Ostrik.ihomPre_ev,
      comp_actionHomLeft, Category.assoc, hg, ← action_exchange_assoc, comparison_ev])
  exact key _ (bifunctor_map_ev h m)

/-- **The internal Hom as a functor of two variables**: for every choice of internal Homs, the
functor of the proof (`TensorCat.Ostrik.ihomFunctor`) is the official one. -/
def functorIso : TensorCat.Ostrik.ihomFunctor ih ≅ (internalHomBifunctor A M).flip :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun m₁ => comparison (ih m₁.unop m))
    fun h => ihomPre_comparison ih h.unop m) fun f => by
      ext m₁
      exact ihomMap_comparison ih m₁.unop f

/-- The evaluation of the official isomorphism `Hom(m₁, m) ⊗ a ≅ Hom(a' ⊙ₗ m₁, m)`. -/
theorem actDualIso_inv_ev (a a' : A) [ExactPairing a' a] (m₁ m : M)
    (g : (internalHomFunctor A m₁).obj m ⊗ a ⟶ (internalHomFunctor A (a' ⊙ₗ m₁)).obj m)
    (hg : g = ((Published2.InternalHom.actDualIso M a' a).inv.app (op m₁)).app m) :
    g ⊵ₗ (a' ⊙ₗ m₁) ≫ internalHomEv A (a' ⊙ₗ m₁) m =
      (αₗ ((internalHomFunctor A m₁).obj m) a (a' ⊙ₗ m₁)).hom ≫
        (internalHomFunctor A m₁).obj m ⊴ₗ TensorCat.actionLeftCounit a a' m₁ ≫
          internalHomEv A m₁ m := by
  subst hg
  refine (conjugateEquiv_counit ((tensorRightAdjunction a' a).comp (internalHomAdjunction A m₁))
    (internalHomAdjunction A (a' ⊙ₗ m₁)) _ m).trans ?_
  refine Eq.trans ?_ (((official m₁ m).tensorRight_ev a a').trans (by rw [official_ev]))
  refine congrArg ((αₗ ((internalHomFunctor A m₁).obj m ⊗ a) a' m₁).inv ≫ ·) ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ ((internalHomAdjunction A m₁).homEquiv_counit _ _ _).symm
  exact Adjunction.comp_counit_app _ _ m

/-- A morphism from `Hom(m₁, m) ⊗ a` to an internal Hom from `a' ⊙ₗ m₁` to `m` is the isomorphism of
the library as soon as it has its evaluation. -/
theorem comp_comparison_of_ev {m₁ m : M} {a a' : A} [ExactPairing a' a]
    (h : TensorCat.InternalHom A m₁ m) (h' : TensorCat.InternalHom A (a' ⊙ₗ m₁) m)
    (f : h.obj ⊗ a ⟶ h'.obj) (hf : f ⊵ₗ (a' ⊙ₗ m₁) ≫ h'.ev =
      (αₗ h.obj a (a' ⊙ₗ m₁)).hom ≫ h.obj ⊴ₗ TensorCat.actionLeftCounit a a' m₁ ≫ h.ev) :
    f ≫ (comparison h').hom = (comparison h).hom ▷ a ≫
      ((Published2.InternalHom.actDualIso M a' a).inv.app (op m₁)).app m := by
  have key (g : (internalHomFunctor A m₁).obj m ⊗ a ⟶ (internalHomFunctor A (a' ⊙ₗ m₁)).obj m)
      (hg : g ⊵ₗ (a' ⊙ₗ m₁) ≫ internalHomEv A (a' ⊙ₗ m₁) m =
        (αₗ ((internalHomFunctor A m₁).obj m) a (a' ⊙ₗ m₁)).hom ≫
          (internalHomFunctor A m₁).obj m ⊴ₗ TensorCat.actionLeftCounit a a' m₁ ≫
            internalHomEv A m₁ m) :
      f ≫ (comparison h').hom = (comparison h).hom ▷ a ≫ g := ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, comparison_ev, hf, comp_actionHomLeft, Category.assoc,
      hg, whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← action_exchange_assoc, comparison_ev])
  exact key _ (actDualIso_inv_ev a a' m₁ m _ rfl)

/-- **Internal Homs out of `X' ⊙ₗ m₁`**: that the internal Hom `Hom(m₁, m) ⊗ X` is one out of
`X' ⊙ₗ m₁`, for a left dual `X'` of `X`, is in the proof (`TensorCat.InternalHom.tensorRight`) the
same as in the library (`Published2.InternalHom.actDualIso`). -/
theorem comparison_tensorRight {m₁ m : M} (h : TensorCat.InternalHom A m₁ m) (X X' : A)
    [ExactPairing X' X] :
    (comparison (h.tensorRight X X')).hom = (comparison h).hom ▷ X ≫
      ((Published2.InternalHom.actDualIso M X' X).inv.app (op m₁)).app m :=
  (Category.id_comp _).symm.trans (comp_comparison_of_ev h (h.tensorRight X X') (𝟙 _)
    ((congrArg (· ≫ _) (id_actionHomLeft _ _)).trans
      ((Category.id_comp _).trans (h.tensorRight_ev X X'))))

/-- The morphism `Hom(m₁, m) ⊗ a ⟶ Hom(a' ⊙ₗ m₁, m)` of the proof
(`TensorCat.Ostrik.ihomRightLineator`), for a left dual `a'` of `a`, is the isomorphism of the
library (`Published2.InternalHom.actDualIso`). -/
theorem ihomRightLineator_comparison (a a' : A) [ExactPairing a' a] (m₁ m : M) :
    TensorCat.Ostrik.ihomRightLineator ih a a' m₁ m ≫ (comparison (ih (a' ⊙ₗ m₁) m)).hom =
      (comparison (ih m₁ m)).hom ▷ a ≫
        ((Published2.InternalHom.actDualIso M a' a).inv.app (op m₁)).app m :=
  comp_comparison_of_ev _ _ _ (TensorCat.Ostrik.ihomRightLineator_ev ih a a' m₁ m)

end Left

section Right

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [TensorCat.BimoduleCategory A B M] [HasInternalHom A M]

open TensorCat.BimoduleCategory (middleAssocIso)

/-- The evaluation of the official isomorphism `Hom(m₁, m ⊙ᵣ b) ≅ Hom(m₁ ⊙ᵣ b', m)`. -/
theorem balancing_hom_ev (b b' : B) [ExactPairing b' b] (m₁ m : M)
    (g : (internalHomFunctor A m₁).obj (m ⊙ᵣ b) ⟶ (internalHomFunctor A (m₁ ⊙ᵣ b')).obj m)
    (hg : g = ((Published2.InternalHom.balancing A M b' b).hom.app (op m₁)).app m) :
    g ⊵ₗ (m₁ ⊙ᵣ b') ≫ internalHomEv A (m₁ ⊙ᵣ b') m =
      (middleAssocIso ((internalHomFunctor A m₁).obj (m ⊙ᵣ b)) m₁ b').inv ≫
        internalHomEv A m₁ (m ⊙ᵣ b) ⊵ᵣ b' ≫ TensorCat.actionRightCounit b b' m := by
  subst hg
  refine (conjugateEquiv_counit ((internalHomAdjunction A m₁).comp
    (TensorCat.actionRightAdjunction M b' b)) (internalHomAdjunction A (m₁ ⊙ᵣ b')) _ m).trans ?_
  exact congrArg (_ ≫ ·) (Adjunction.comp_counit_app _ _ m)

/-- A morphism from an internal Hom from `m₁` to `m ⊙ᵣ b` to one from `m₁ ⊙ᵣ b'` to `m` is the
isomorphism of the library as soon as it has its evaluation. -/
theorem comp_comparison_of_ev_right {m₁ m : M} {b b' : B} [ExactPairing b' b]
    (h : TensorCat.InternalHom A m₁ (m ⊙ᵣ b)) (h' : TensorCat.InternalHom A (m₁ ⊙ᵣ b') m)
    (f : h.obj ⟶ h'.obj) (hf : f ⊵ₗ (m₁ ⊙ᵣ b') ≫ h'.ev =
      (middleAssocIso h.obj m₁ b').inv ≫ h.ev ⊵ᵣ b' ≫ TensorCat.actionRightCounit b b' m) :
    f ≫ (comparison h').hom = (comparison h).hom ≫
      ((Published2.InternalHom.balancing A M b' b).hom.app (op m₁)).app m := by
  have key (g : (internalHomFunctor A m₁).obj (m ⊙ᵣ b) ⟶ (internalHomFunctor A (m₁ ⊙ᵣ b')).obj m)
      (hg : g ⊵ₗ (m₁ ⊙ᵣ b') ≫ internalHomEv A (m₁ ⊙ᵣ b') m =
        (middleAssocIso ((internalHomFunctor A m₁).obj (m ⊙ᵣ b)) m₁ b').inv ≫
          internalHomEv A m₁ (m ⊙ᵣ b) ⊵ᵣ b' ≫ TensorCat.actionRightCounit b b' m) :
      f ≫ (comparison h').hom = (comparison h).hom ≫ g := ext_ev (by
    rw [comp_actionHomLeft, Category.assoc, comparison_ev, hf, comp_actionHomLeft, Category.assoc,
      hg, TensorCat.BimoduleCategory.actionHomLeft_middleAssocIso_inv_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, comparison_ev])
  exact key _ (balancing_hom_ev b b' m₁ m _ rfl)

/-- **Internal Homs out of `m₁ ⊙ᵣ b'`**: that an internal Hom from `m₁` to `m ⊙ᵣ b` is one from
`m₁ ⊙ᵣ b'` to `m`, for a left dual `b'` of `b`, is in the proof
(`TensorCat.InternalHom.transposeRight`) the same as in the library
(`Published2.InternalHom.balancing`). -/
theorem comparison_transposeRight {m₁ m : M} (b b' : B) [ExactPairing b' b]
    (h : TensorCat.InternalHom A m₁ (m ⊙ᵣ b)) :
    (comparison (h.transposeRight b b')).hom = (comparison h).hom ≫
      ((Published2.InternalHom.balancing A M b' b).hom.app (op m₁)).app m :=
  (Category.id_comp _).symm.trans (comp_comparison_of_ev_right h (h.transposeRight b b') (𝟙 _)
    ((congrArg (· ≫ _) (id_actionHomLeft _ _)).trans
      ((Category.id_comp _).trans (h.transposeRight_ev b b'))))

/-- The morphism `Hom(m₁, m ⊙ᵣ b) ⟶ Hom(m₁ ⊙ᵣ b', m)` of the proof
(`TensorCat.Ostrik.ihomBalancing`), for a left dual `b'` of `b`, is the isomorphism of the library
(`Published2.InternalHom.balancing`). -/
theorem ihomBalancing_comparison (ih : ∀ m₁ m : M, TensorCat.InternalHom A m₁ m) (b b' : B)
    [ExactPairing b' b] (m₁ m : M) :
    TensorCat.Ostrik.ihomBalancing ih b b' m₁ m ≫ (comparison (ih (m₁ ⊙ᵣ b') m)).hom =
      (comparison (ih m₁ (m ⊙ᵣ b))).hom ≫
        ((Published2.InternalHom.balancing A M b' b).hom.app (op m₁)).app m :=
  comp_comparison_of_ev_right _ _ _ (TensorCat.Ostrik.ihomBalancing_ev ih b b' m₁ m)

end Right

end Published2.Links.InternalHom
