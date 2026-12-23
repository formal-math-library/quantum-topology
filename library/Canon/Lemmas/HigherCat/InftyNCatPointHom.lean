import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.SSet.ContractibleKan

/-!
# Morphisms from the point in the homotopy category of (∞,n)-categories

A strict map from the point to a complete n-fold Segal space is given by one object.  In the
localisation at the levelwise weak homotopy equivalences every morphism from the point is the
class of such a map, and two objects give the same class exactly when they are joined by a path
in the space of objects: the morphisms from the point are the isomorphism classes of objects.

## Main results

* `HigherCat.InftyNCat.exists_Q_map_eq_of_point`: every morphism from the point is strict.
* `HigherCat.InftyNCat.Q_map_eq_iff_π₀_of_point`: two strict maps from the point agree exactly
  when their objects lie in one path component.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The map of the interval with itself to the interval that sends a pair to its minimum. -/
def minOfPair : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun p => SSet.stdSimplex.objMk
    { toFun := fun t => min (SSet.stdSimplex.asOrderHom p.1 t) (SSet.stdSimplex.asOrderHom p.2 t)
      monotone' := fun _ _ h => min_le_min ((SSet.stdSimplex.asOrderHom p.1).monotone h)
        ((SSet.stdSimplex.asOrderHom p.2).monotone h) }
  naturality _ _ _ := rfl

/-- Every map of the interval to a Kan complex extends to the nerve of the codiscrete category on
two elements, along the edge between the two objects. -/
theorem exists_extension_nerve_codiscrete {K : SSet.{u}} [SSet.KanComplex K]
    (f : (Δ[1] : SSet.{u}) ⟶ K) :
    ∃ g : nerve (Codiscrete (ULift.{u} Bool)) ⟶ K,
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁
        (show (Codiscrete.mk (ULift.up false) : Codiscrete (ULift.{u} Bool)) ⟶
          Codiscrete.mk (ULift.up true) from ⟨⟩)) ≫ g = f := by
  let i : (Δ[1] : SSet.{u}) ⟶ nerve (Codiscrete (ULift.{u} Bool)) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (show (Codiscrete.mk (ULift.up false) : Codiscrete (ULift.{u} Bool)) ⟶
        Codiscrete.mk (ULift.up true) from ⟨⟩))
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro s t hst
    apply SSet.stdSimplex.ext
    intro j
    have h := congrArg (fun F : ComposableArrows (Codiscrete (ULift.{u} Bool)) k.unop.len =>
      (F.obj j).as) hst
    revert h
    let F : ComposableArrows (Codiscrete (ULift.{u} Bool)) 1 := ComposableArrows.mk₁
      (show (Codiscrete.mk (ULift.up false) : Codiscrete (ULift.{u} Bool)) ⟶
        Codiscrete.mk (ULift.up true) from ⟨⟩)
    change (F.obj (SSet.stdSimplex.asOrderHom s j)).as =
      (F.obj (SSet.stdSimplex.asOrderHom t j)).as →
        SSet.stdSimplex.asOrderHom s j = SSet.stdSimplex.asOrderHom t j
    generalize SSet.stdSimplex.asOrderHom s j = a
    generalize SSet.stdSimplex.asOrderHom t j = b
    fin_cases a <;> fin_cases b <;> intro h
    · rfl
    · exact absurd (congrArg ULift.down h : false = true) Bool.false_ne_true
    · exact absurd (congrArg ULift.down h : true = false).symm Bool.false_ne_true
    · rfl
  let H : SSet.Homotopy (SSet.const (X := Δ[1]) z ≫ f) f :=
    { h := minOfPair ≫ f
      h₀ := by
        rw [← Category.assoc]
        refine congrArg (· ≫ f) ?_
        refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun t => ?_)
        fin_cases t <;> rfl
      h₁ := by
        rw [← Category.assoc]
        refine (congrArg (· ≫ f) ?_).trans (Category.id_comp f)
        refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun t => ?_)
        fin_cases t <;> rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  exact SSet.exists_extension_of_homotopy i H
    ⟨SSet.const (f.app _ z), by rw [SSet.comp_const, SSet.const_comp]⟩

/-- Every edge of a Kan complex is the image of a map out of the nerve of the codiscrete
category on two elements, so its ends are values of such a map. -/
theorem exists_hom_nerve_codiscrete_of_edge {K : SSet.{u}} [SSet.KanComplex K] {x y : K _⦋0⦌}
    (e : SSet.Edge x y) :
    ∃ (g : nerve (Codiscrete (ULift.{u} Bool)) ⟶ K)
      (a b : (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌),
      g.app _ a = x ∧ g.app _ b = y := by
  obtain ⟨g, hg⟩ := exists_extension_nerve_codiscrete (SSet.yonedaEquiv.symm e.edge)
  let i : (Δ[1] : SSet.{u}) ⟶ nerve (Codiscrete (ULift.{u} Bool)) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁
      (show (Codiscrete.mk (ULift.up false) : Codiscrete (ULift.{u} Bool)) ⟶
        Codiscrete.mk (ULift.up true) from ⟨⟩))
  refine ⟨g, i.app _ (SSet.stdSimplex.obj₀Equiv.symm 0),
    i.app _ (SSet.stdSimplex.obj₀Equiv.symm 1), ?_, ?_⟩
  · rw [← CategoryTheory.NatTrans.comp_app_apply, hg]
    exact SSet.Edge.yonedaEquiv_symm_app_zero e
  · rw [← CategoryTheory.NatTrans.comp_app_apply, hg]
    exact SSet.Edge.yonedaEquiv_symm_app_one e

namespace InftyNCat

variable {n : ℕ}

/-- The object of a strict map from the point. -/
def pointValue {A : InftyNCat.{u} n} (p : point n ⟶ A) : A.obj.Obj :=
  SSet.yonedaEquiv (p.hom.app (op (zeroIndex n)))

/-- The object of a composite is the image of the object. -/
theorem pointValue_comp {A B : InftyNCat.{u} n} (p : point n ⟶ A) (f : A ⟶ B) :
    pointValue (p ≫ f) = (f.hom.app (op (zeroIndex n))).app (op ⦋0⦌) (pointValue p) :=
  SSet.yonedaEquiv_comp _ _

/-- A strict map from the constant n-uple simplicial space on a Kan complex, given by a map to
the space of objects. -/
def ofConst {A : InftyNCat.{u} n} {K : SSet.{u}} (hK : IsCompleteNFoldSegal
    (NUpleSimplicialSpace.const n K)) (g : K ⟶ A.obj.obj (op (zeroIndex n))) :
    (⟨NUpleSimplicialSpace.const n K, hK⟩ : InftyNCat.{u} n) ⟶ A :=
  ObjectProperty.homMk
    { app := fun k => g ≫ A.obj.map (toZero k.unop).op
      naturality := fun k l f => by
        change 𝟙 K ≫ g ≫ _ = (g ≫ _) ≫ A.obj.map f
        rw [Category.id_comp, Category.assoc, ← A.obj.map_comp]
        congr 2 }

/-- The value at the zero index of a strict map from a constant space is the given map. -/
theorem ofConst_app_zero {A : InftyNCat.{u} n} {K : SSet.{u}} (hK : IsCompleteNFoldSegal
    (NUpleSimplicialSpace.const n K)) (g : K ⟶ A.obj.obj (op (zeroIndex n))) :
    (ofConst hK g).hom.app (op (zeroIndex n)) = g := by
  have h₀ : toZero (zeroIndex n) = 𝟙 (zeroIndex n) := funext fun i => Subsingleton.elim _ _
  change g ≫ A.obj.map (toZero (zeroIndex n)).op = g
  rw [h₀, op_id, A.obj.map_id, Category.comp_id]

/-- A strict map from the point is determined by its object. -/
theorem pointValue_bijective (A : InftyNCat.{u} n) :
    Function.Bijective (pointValue : (point n ⟶ A) → A.obj.Obj) := by
  refine ⟨fun p q h => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => ?_)), fun x =>
    ⟨ofConst (isCompleteNFoldSegal_const_point n) (SSet.yonedaEquiv.symm x), ?_⟩⟩
  · have hp := p.hom.naturality (toZero k.unop).op
    have hq := q.hom.naturality (toZero k.unop).op
    have h' : p.hom.app (op (zeroIndex n)) = q.hom.app (op (zeroIndex n)) :=
      SSet.yonedaEquiv.injective h
    exact (Category.id_comp _).symm.trans (hp.trans
      ((congrArg (· ≫ A.obj.map (toZero k.unop).op) h').trans
        (hq.symm.trans (Category.id_comp _))))
  · exact (congrArg SSet.yonedaEquiv (ofConst_app_zero _ _)).trans
      (SSet.yonedaEquiv.apply_symm_apply x)

/-- Two objects joined by an edge of the space of objects give one morphism from the point in
the homotopy category: both factor through a contractible space. -/
theorem Q_map_eq_of_edge {A : InftyNCat.{u} n} (p q : point n ⟶ A)
    (e : SSet.Edge (X := A.obj.obj (op (zeroIndex n))) (pointValue p) (pointValue q)) :
    (levelwiseWeakEquivalences.{u} n).Q.map p = (levelwiseWeakEquivalences.{u} n).Q.map q := by
  have : SSet.KanComplex (A.obj.obj (op (zeroIndex n))) := A.property.2.1 (zeroIndex n)
  have := kanComplex_nerve_codiscrete (ULift.{u} Bool)
  obtain ⟨g, a, b, ha, hb⟩ := exists_hom_nerve_codiscrete_of_edge e
  have hN := isCompleteNFoldSegal_const_of_kanComplex n (nerve (Codiscrete (ULift.{u} Bool)))
  let N : InftyNCat.{u} n := ⟨NUpleSimplicialSpace.const n _, hN⟩
  have hw : levelwiseWeakEquivalences.{u} n (toPoint N) := fun k => by
    have e : (toPoint N).hom.app (op k) = toUnit (nerve (Codiscrete (ULift.{u} Bool))) ≫
        (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have := (isTerminalTensorUnit.uniqueUpToIso
      (SSet.stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))).isIso_hom
    rw [e]
    exact (isWeakEquivalence_toUnit_nerve_codiscrete (ULift.{u} Bool)).comp
      (@isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _))
  have hiso : IsIso ((levelwiseWeakEquivalences.{u} n).Q.map (toPoint N)) :=
    Localization.inverts _ (levelwiseWeakEquivalences.{u} n) _ hw
  obtain ⟨pa, hpa⟩ := (pointValue_bijective N).2 a
  obtain ⟨pb, hpb⟩ := (pointValue_bijective N).2 b
  have h : (levelwiseWeakEquivalences.{u} n).Q.map pa =
      (levelwiseWeakEquivalences.{u} n).Q.map pb :=
    (cancel_mono ((levelwiseWeakEquivalences.{u} n).Q.map (toPoint N))).1 (eq_of_hom_point _ _)
  have key : ∀ (r : point n ⟶ A) (s : point n ⟶ N) c, pointValue s = c →
      g.app _ c = pointValue r → r = s ≫ ofConst hN g := fun r s c hs hc =>
    (pointValue_bijective A).1 (by
      rw [pointValue_comp, hs, ofConst_app_zero]
      exact hc.symm)
  rw [key p pa a hpa ha, key q pb b hpb hb, Functor.map_comp, Functor.map_comp, h]

/-- Two objects in one path component of the space of objects give one morphism from the point
in the homotopy category. -/
theorem Q_map_eq_of_π₀_eq {A : InftyNCat.{u} n} (p q : point n ⟶ A)
    (h : SSet.π₀.mk (X := A.obj.obj (op (zeroIndex n))) (pointValue p) =
      SSet.π₀.mk (pointValue q)) :
    (levelwiseWeakEquivalences.{u} n).Q.map p = (levelwiseWeakEquivalences.{u} n).Q.map q := by
  have : SSet.KanComplex (A.obj.obj (op (zeroIndex n))) := A.property.2.1 (zeroIndex n)
  have key : ∀ x y : A.obj.Obj, Relation.EqvGen (fun a b : A.obj.Obj =>
      Nonempty (SSet.Edge (X := A.obj.obj (op (zeroIndex n))) a b)) x y →
      ∀ r s : point n ⟶ A, pointValue r = x → pointValue s = y →
        (levelwiseWeakEquivalences.{u} n).Q.map r = (levelwiseWeakEquivalences.{u} n).Q.map s := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      intro r s hr hs
      subst hr hs
      exact hab.elim fun e => Q_map_eq_of_edge r s e
    | refl a => exact fun r s hr hs => congrArg _ ((pointValue_bijective A).1 (hr.trans hs.symm))
    | symm _ _ _ ih => exact fun r s hr hs => (ih s r hs hr).symm
    | trans _ b _ _ _ ih₁ ih₂ =>
      intro r s hr hs
      obtain ⟨t, ht⟩ := (pointValue_bijective A).2 b
      exact (ih₁ r t hr ht).trans (ih₂ t s ht hs)
  exact key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h) p q rfl rfl

/-- Every morphism from the point in the homotopy category is the class of a strict map: a
levelwise weak equivalence is bijective on path components of objects. -/
theorem exists_Q_map_eq_of_point {A : InftyNCat.{u} n}
    (φ : (levelwiseWeakEquivalences.{u} n).Q.obj (point n) ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj A) :
    ∃ p : point n ⟶ A, (levelwiseWeakEquivalences.{u} n).Q.map p = φ := by
  have key : ∀ g : StructuredArrow ((levelwiseWeakEquivalences.{u} n).Q.obj (point n))
      (levelwiseWeakEquivalences.{u} n).Q,
      ∃ p : point n ⟶ g.right, (levelwiseWeakEquivalences.{u} n).Q.map p = g.hom := by
    intro g
    induction g using Localization.induction_structuredArrow
      (levelwiseWeakEquivalences.{u} n).Q (levelwiseWeakEquivalences.{u} n) with
    | hP₀ => exact ⟨𝟙 _, CategoryTheory.Functor.map_id _ _⟩
    | hP₁ f φ hφ =>
      obtain ⟨p, hp⟩ := hφ
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at p hp ⊢
      exact ⟨p ≫ f, by rw [CategoryTheory.Functor.map_comp, hp]⟩
    | hP₂ w hw φ hφ =>
      obtain ⟨p, hp⟩ := hφ
      dsimp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right] at p hp ⊢
      obtain ⟨c, hc⟩ := (hw (zeroIndex n)).bijective_mapπ₀.2
        (SSet.π₀.mk (pointValue p))
      induction c with | _ x
      obtain ⟨r, rfl⟩ := (pointValue_bijective _).2 x
      refine ⟨r, ?_⟩
      rw [← hp, Iso.eq_comp_inv, Localization.isoOfHom_hom, ← CategoryTheory.Functor.map_comp]
      exact Q_map_eq_of_π₀_eq _ _
        ((congrArg SSet.π₀.mk (pointValue_comp r w)).trans hc)
  exact key (StructuredArrow.mk φ)

/-- In the homotopy category two strict maps from the point agree exactly when their objects lie
in one path component. -/
theorem Q_map_eq_iff_π₀_of_point {A : InftyNCat.{u} n} (p q : point n ⟶ A) :
    (levelwiseWeakEquivalences.{u} n).Q.map p = (levelwiseWeakEquivalences.{u} n).Q.map q ↔
      SSet.π₀.mk (X := A.obj.obj (op (zeroIndex n))) (pointValue p) =
        SSet.π₀.mk (pointValue q) := by
  refine ⟨fun h => ?_, Q_map_eq_of_π₀_eq p q⟩
  have h' := congrArg hoComponentsMap h
  rw [hoComponentsMap_Q, hoComponentsMap_Q] at h'
  let z : ((point n).obj.obj (op (zeroIndex n))) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have key : ∀ r : point n ⟶ A, SSet.π₀.mk (pointValue r) =
      SSet.mapπ₀ (r.hom.app (op (zeroIndex n))) (SSet.π₀.mk z) := fun r => by
    refine congrArg SSet.π₀.mk ?_
    refine congrArg ((r.hom.app (op (zeroIndex n))).app (op ⦋0⦌)) ?_
    exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [key p, key q]
  have happ := congrArg (fun t => ((t.app (op (zeroIndex n))).app (op ⦋0⦌)) (SSet.π₀.mk z)) h'
  exact happ

end InftyNCat

end HigherCat
