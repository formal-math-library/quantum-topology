import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Objects on which an involution acts by minus one are closed under desuspension

A natural endomorphism acts on suspension squares, and both corners give equivalences of their
homotopy category with the whole.  These carry minus the identity to minus the identity, so the
endomorphism is minus one at the source of a suspension square as soon as it is at the target.

## Main results

* `InfinityCat.map_eq_neg_of_map_eq_neg`: minus one along two equivalences;
* `InfinityCat.MonoidAction.edgeHoClass_actEdge_eq_neg_of_suspension`: closure under
  desuspension.
-/

universe u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SSet InfinityFoundations

noncomputable section

namespace InfinityCat

/-- Two equivalences out of a category to preadditive categories with biproducts take the same
endomorphisms to minus one. -/
theorem map_eq_neg_of_map_eq_neg {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [HasBinaryBiproducts B] {D : Type u₃} [Category.{v₃} D] [Preadditive D]
    (S : A ⥤ D) [S.IsEquivalence] (T : A ⥤ B) [T.IsEquivalence] {x : A} (t : x ⟶ x)
    (hT : T.map t = -𝟙 (T.obj x)) : S.map t = -𝟙 (S.obj x) := by
  let e := T.asEquivalence
  let Φ : B ⥤ D := e.inverse ⋙ S
  have : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBinaryCoproducts Φ
  have : Φ.Additive := Functor.additive_of_preservesBinaryBiproducts Φ
  have hΦ : Φ.map (T.map t) = -𝟙 _ := by
    rw [hT, Φ.map_neg, Φ.map_id]
  have hn : S.map t ≫ S.map (e.unit.app x) = S.map (e.unit.app x) ≫ Φ.map (T.map t) := by
    change _ = S.map (e.unit.app x) ≫ S.map (e.inverse.map (T.map t))
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg S.map (e.unit.naturality t)
  have hn' : S.map t ≫ S.map (e.unit.app x) = -S.map (e.unit.app x) :=
    hn.trans ((congrArg (S.map (e.unit.app x) ≫ ·) hΦ).trans
      ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg (Category.comp_id _))))
  rw [← cancel_mono (S.map (e.unit.app x)), hn', Preadditive.neg_comp]
  exact congrArg Neg.neg (Category.id_comp _).symm

/-- An endomorphism that is minus one between equal objects is minus one. -/
theorem eq_neg_id_of_eqToHom_conj {B : Type u₁} [Category.{v₁} B] [Preadditive B] {a b : B}
    (p : b = a) (q : a = b) (g : a ⟶ a) (h : eqToHom p ≫ g ≫ eqToHom q = -𝟙 b) : g = -𝟙 a := by
  subst p
  simpa using h

namespace MonoidAction

variable {C : SSet.{u}} {M : Type u} [Monoid M] (W : C ⊗ nerve (SingleObj M) ⟶ C)
  (hW : CartesianMonoidalCategory.lift (𝟙 C) (SSet.const (basePoint M)) ≫ W = 𝟙 C)

include hW in
/-- **Desuspensions of objects on which an element acts by minus one.** -/
theorem edgeHoClass_actEdge_eq_neg_of_suspension [Preadditive (hoFunctor.obj C)]
    (hC : IsStableCategory C) (m : M) {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (h₁₁ : edgeHoClass (actEdge W hW m (s.app _ (unitSquareVertex 1 1))) =
      -𝟙 (SSet.hoObj (s.app _ (unitSquareVertex 1 1)) : hoFunctor.obj C)) :
    edgeHoClass (actEdge W hW m (s.app _ (unitSquareVertex 0 0))) =
      -𝟙 (SSet.hoObj (s.app _ (unitSquareVertex 0 0)) : hoFunctor.obj C) := by
  have := hC.quasicategory
  have := isEquivalence_hoFunctor_suspensionSource hC
  have := isEquivalence_hoFunctor_suspensionTarget hC
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hC
  let A := actEdge (diagramAction W _) (lift_basePoint_diagramAction W hW _) m (diagramVertex s)
  have hmem : A.edge ∈ (suspensionDiagrams C).obj (op ⦋1⦌) := by
    intro f
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j = f :=
      ⟨f.toOrderHom 0, (SimplexCategory.eq_const_of_zero f).symm⟩
    have key : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op A.edge = diagramVertex s := by
      fin_cases j
      · refine Eq.trans (congrArg (fun g => ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).map g A.edge)
          (Quiver.Hom.unop_inj ?_)) A.src_eq
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          obtain rfl := Subsingleton.elim (α := Fin 1) i 0
          rfl))
      · refine Eq.trans (congrArg (fun g => ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).map g A.edge)
          (Quiver.Hom.unop_inj ?_)) A.tgt_eq
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          obtain rfl := Subsingleton.elim (α := Fin 1) i 0
          rfl))
    rw [key]
    have h := hs (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  let v : (suspensionDiagrams C : SSet.{u}) _⦋0⦌ := ⟨diagramVertex s, hs⟩
  let E : Edge v v := Edge.mk ⟨A.edge, hmem⟩ (Subtype.ext A.src_eq) (Subtype.ext A.tgt_eq)
  let t : (SSet.hoObj v : hoFunctor.obj (suspensionDiagrams C : SSet.{u})) ⟶ SSet.hoObj v :=
    edgeHoClass E
  have hval : ∀ i j,
      (evalAt C (unitSquareVertex i j)).app _ A.edge =
        (actEdge W hW m (s.app _ (unitSquareVertex i j))).edge := fun i j =>
    (evalAt_actEdge W hW m _ _).trans (by rw [evalAt_app_diagramVertex])
  have hT : (hoFunctor.map (suspensionTarget C)).toFunctor.map t = -𝟙 _ := by
    refine (hoFunctor_map_edgeHoClass (suspensionTarget C) E
      (actEdge W hW m (s.app _ (unitSquareVertex 1 1))) (hval 1 1)).trans ?_
    rw [h₁₁, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, eqToHom_trans]
    rfl
  have hS := map_eq_neg_of_map_eq_neg (hoFunctor.map (suspensionSource C)).toFunctor
    (hoFunctor.map (suspensionTarget C)).toFunctor t hT
  exact eq_neg_id_of_eqToHom_conj _ _ _ ((hoFunctor_map_edgeHoClass (suspensionSource C) E
    (actEdge W hW m (s.app _ (unitSquareVertex 0 0))) (hval 0 0)).symm.trans hS)

end MonoidAction

end InfinityCat

end
