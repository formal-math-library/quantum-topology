/-
Coherent data restricted along a functor and the restriction of algebras.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.ComapFunctor
import Canon.Published2.InfinityCat.RestrictAlgebras

/-!
# Restricted coherent data are restricted algebras

The proofs give algebras with values in presentable linear categories by coherent data on finite
families of objects, and restrict such data along a functor that is continuous on morphisms.  The
algebra of the restricted data is the official restriction of the algebra along the map of
∞-operads that the functor induces.

## Main results

* `Published2.Links.FactorizationHomology.restrictAlgebras_toMap`. -/

universe w

open CategoryTheory Simplicial Opposite SSet InfinityCat FactorizationHomology.Bridge PrTensor

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop} (V : FamPseudoOn k Q P)
  (G : C' ⥤ C) (hcont : ∀ X Y : C', Continuous fun f : X ⟶ Y => G.map f)
  (hQ : ∀ {X Y : OperadicNerve.Fam (G ⋙ U) hC'} (f : X ⟶ Y),
    Q.mem ((OperadicNerve.famFunctor (hC' := hC) G).map f))
  {P' : C' → Prop} (hP : ∀ M, P' M → P (G.obj M))
  {L : SSet.{w + 2}} {i : L ⟶ OperadicNerve U hC}
  (hi : ∀ (v : L _⦋0⦌) (l : Fin (OperadicNerve.family (i.app _ v)).1),
    P ((OperadicNerve.family (i.app _ v)).2 l))
  (hiE : ∀ e : L _⦋1⦌, Q.mem ((CoherentNerve.underlying (i.app _ e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))
  {K : SSet.{w + 2}} {j : K ⟶ OperadicNerve (G ⋙ U) hC'}
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P' ((OperadicNerve.family (j.app _ v)).2 l))
  {F : K ⟶ L}

/-- **Restriction of coherent data.**  Let `F` be the map of ∞-operads that the functor `G` induces
from families of objects of its source to families of objects of its target.  If the map of the
coherent data `V` is an algebra over the second ∞-operad, then its official restriction along `F` is
the map of the data that are restricted along `G`. -/
theorem restrictAlgebras_toMap (hFi : F ≫ i = j ≫ OperadicNerve.nerveMap (hC' := hC) G hcont)
    (hF : IsOperadMap (j ≫ OperadicNerve.proj (G ⋙ U) hC') (i ≫ OperadicNerve.proj U hC) F)
    (A : (operadAlgebras (i ≫ OperadicNerve.proj U hC) (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌)
    (hA : A.1 = homVertexEquiv _ _ (V.toMap i hi hiE)) :
    ((restrictAlgebras hF (PrOp.proj.{w} k)).app _ A).1 =
      homVertexEquiv _ _ ((V.comapFunctor G hcont hQ hP).toMap j hj) := by
  have key : ∀ j', F ≫ i = j' → ∀ h₁ h₂, V.toMap j' h₁ h₂ = F ≫ V.toMap i hi hiE := by
    rintro _ rfl _ _
    rfl
  have h := V.comapFunctor_toMap G hcont hQ hP j hj fun e => by
    rw [← hFi]
    exact hiE (F.app _ e)
  exact (congrArg (((MonoidalClosed.pre F).app _).app _) hA).trans
    (congrArg (homVertexEquiv _ _) (h.trans (key _ hFi _ _)).symm)

end Published2.Links.FactorizationHomology
