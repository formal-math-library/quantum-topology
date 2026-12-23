import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RestrictedStalks

/-!
# The stalks of Weil systems after a functor of lisse-étale sites

Let `u` be a functor between lisse-étale sites that commutes with the Frobenius map. If the
neighbourhoods of a point `P` are cofinal among those of a point `Q`, then the composition of a Weil
system with `u` has the same stalks at `P` as the system has at `Q`, with the same Frobenius
automorphisms.

## Main results

* `WebsterWilliamson.exists_systemStalk_mapSystem_iso`
-/

open CategoryTheory Limits Functor Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack GrothendieckTopology.Point Weil

section

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {u : LisseEtale S F ⥤ LisseEtale T F}
  {P : GeometricPoint S F} {Q : GeometricPoint T F}

/-- A cofinal functor between the neighbourhoods of two geometric points gives a map of their
fibres. -/
theorem exists_toPoint_fiber_map (t : Over P ⥤ Over Q) [t.Initial]
    (e : ∀ W, (t.obj W).left.scheme ≅ u.obj W.left.scheme)
    (he : ∀ {V W} (f : V ⟶ W), (t.map f).left.1 ≫ (e W).hom = (e V).hom ≫ u.map f.left.1) :
    ∃ ε : P.toPoint.fiber ⟶ u ⋙ Q.toPoint.fiber, (mapElements ε).Initial := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨ε, hε, -⟩ := exists_fiber_hom_of_initial (F := u)
    (p := Over.forget P ⋙ GeometricPoint.forget) (q := Over.forget Q ⋙ GeometricPoint.forget)
    (t := t) (NatIso.ofComponents e he)
  exact ⟨ε, hε⟩

end

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

variable (S F) in
/-- The functor of the lisse-étale site that belongs to the Frobenius map. -/
abbrev frobeniusConj : LisseEtale S F ⥤ LisseEtale S F :=
  LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm

variable {u : LisseEtale S F ⥤ LisseEtale T F}
  [u.IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology T F)]
  {P : (lisseEtaleTopology S F).Point} {Q : (lisseEtaleTopology T F).Point}
  {ε : P.fiber ⟶ u ⋙ Q.fiber} {R : Type} [CommRing R]
  {α : u.sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
      (lisseEtaleTopology T F) ⋙ (frobeniusConj S F).sheafPushforwardContinuous _
        (lisseEtaleTopology S F) (lisseEtaleTopology S F) ≅
    (frobeniusConj T F).sheafPushforwardContinuous _ (lisseEtaleTopology T F)
      (lisseEtaleTopology T F) ⋙ u.sheafPushforwardContinuous _ _ _}

variable (ε α) in
/-- The map from the stalks of the composition of a Weil system with a functor. -/
def systemStalkMap (V : WeilSystem T F R) :
    ((mapSystem _ α).obj V).obj.a ⋙ P.sheafFiber ⟶ V.obj.a ⋙ Q.sheafFiber where
  app m := fiberMap ε (V.obj.a.obj m).obj
  naturality _ _ f := fiberMap_naturality ε (V.obj.a.map f).hom

variable (hε : (mapElements ε).Initial) {n : ℕ} (i : u ⋙ frobeniusConj T F ≅ frobeniusConj S F ⋙ u)
  (hα : ∀ K X, (α.hom.app K).hom.app (op X) = K.obj.map (i.hom.app X).op)

include hε hα

/-- The stalks at the images under the Frobenius map. -/
theorem exists_frobeniusPoint_fiber_map :
    ∃ ε' : (frobeniusPoint P).fiber ⟶ u ⋙ (frobeniusPoint Q).fiber,
      (mapElements ε').Initial ∧ ∀ V : WeilSystem T F R,
        systemStalkMap ε' α V ≫ stalkFrobenius V Q =
          stalkFrobenius ((mapSystem _ α).obj V) P ≫ systemStalkMap ε α V := by
  obtain ⟨ε', h', h⟩ := exists_map_fiber_hom (ModuleCat.{0} R) hε i
  refine ⟨ε', h', fun V ↦ NatTrans.ext (funext fun m ↦ ?_)⟩
  let W := (mapSystem _ α).obj V
  have h₁ := h (P := (V.obj.a.obj m).obj) (V.obj.str.app m).hom (W.obj.str.app m).hom fun X ↦
    congrArg (· ≫ _) (hα _ X)
  rw [← sheafFiberMapIso_hom_app] at h₁
  exact h₁.trans ((congrArg (· ≫ _) (sheafFiberMapIso_hom_app (Φ := P) _ _
    (W.obj.a.obj m)).symm).trans (Category.assoc ..).symm)

/-- The stalks at the images under a power of the Frobenius map. -/
theorem exists_iterate_frobeniusPoint_fiber_map (n : ℕ) :
    ∃ ε' : (frobeniusPoint^[n] P).fiber ⟶ u ⋙ (frobeniusPoint^[n] Q).fiber,
      (mapElements ε').Initial ∧ ∀ V : WeilSystem T F R,
        systemStalkMap ε' α V ≫ stalkFrobeniusPow V n Q =
          stalkFrobeniusPow ((mapSystem _ α).obj V) n P ≫ systemStalkMap ε α V := by
  induction n generalizing P Q with
  | zero => exact ⟨ε, hε, fun V ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n h =>
    obtain ⟨ε₁, h₁, h₂⟩ := exists_frobeniusPoint_fiber_map hε i hα
    obtain ⟨ε', h', h₃⟩ := h h₁
    exact ⟨ε', h', fun V ↦ (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (h₃ V)).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h₂ V)).trans (Category.assoc ..).symm)))⟩

omit i hα in
/-- Every Frobenius automorphism of the stalks after a functor acts on the stalks of Weil
systems. -/
theorem exists_systemStalk_mapSystem_iso
    (β : ∀ X, (frobeniusConj T F).obj (u.obj X) ⟶ u.obj ((frobeniusConj S F).obj X))
    [∀ X, IsIso (β X)] (hβ : ∀ {X Y} (f : X ⟶ Y),
      (frobeniusConj T F).map (u.map f) ≫ β Y = β X ≫ u.map ((frobeniusConj S F).map f))
    (hα : ∀ K X, (α.hom.app K).hom.app (op X) = K.obj.map (β X).op) (f : frobeniusPoint^[n] P ≅ P) :
    ∃ g : frobeniusPoint^[n] Q ≅ Q, ∀ V : WeilSystem T F R,
      Nonempty ((systemStalk f).obj ((mapSystem _ α).obj V) ≅ (systemStalk g).obj V) := by
  obtain ⟨ε', hε', h⟩ := exists_iterate_frobeniusPoint_fiber_map hε
    (NatIso.ofComponents (fun X ↦ asIso (β X)) hβ) hα n
  obtain ⟨e, he⟩ := exists_iso_of_initial hε (ε' := f.hom.hom ≫ ε')
    (initial_equivalence_comp (CategoryOfElements.map f.hom.hom) (mapElements ε'))
  refine ⟨isoOfFiberIso e, fun V ↦ ?_⟩
  have (m : ℕᵒᵖ) : IsIso ((systemStalkMap ε α V).app m) := isIso_fiberMap hε _
  have : IsIso (systemStalkMap ε α V) := NatIso.isIso_of_isIso_app _
  let j : ((mapSystem _ α).obj V).obj.a ⋙ P.sheafFiber ≅ V.obj.a ⋙ Q.sheafFiber :=
    asIso (systemStalkMap ε α V)
  have h' : systemStalkMap ε α V ≫ whiskerLeft V.obj.a (isoOfFiberIso e).hom.sheafFiber =
      whiskerLeft ((mapSystem _ α).obj V).obj.a f.hom.sheafFiber ≫ systemStalkMap ε' α V :=
    NatTrans.ext (funext fun m ↦ fiberMap_comp_presheafFiber he.symm (V.obj.a.obj m).obj)
  exact ⟨Endofunctor.Algebra.isoMk j ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) h').trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h V)).trans (Category.assoc ..).symm))))⟩

end WebsterWilliamson
