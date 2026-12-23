import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily

/-!
# Loops that change the sign of a root

Such a loop is constant on the base as soon as it is constant on the dg algebras, and over a
tuple of colours it is constant on the parts.  So asking for either constancy changes nothing.

## Main results

* `LanglandsTheory.hom_constant_of_chains`: constancy on the base from that on the algebras.
* `LanglandsTheory.part_constant_of_isNegationLoop`: constancy on the parts.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- An edge of dg points over an endomorphism of a chain that fixes the chain and is constant on
the algebras is constant on the base. -/
theorem hom_constant_of_chains
    (e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌)
    (hR : (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1
        ((pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e)))
    {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (hf : f.chain = ChainPoint.Hom.id A.chain)
    (hc : (automorphicPoints.toChains k H X).app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e) =
        ComposableArrows.mk₁ f) :
    let S := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
    let z := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e
    (automorphicPoints k H X).hom.app _ z =
      S.σ 0 (S.δ 1 ((automorphicPoints k H X).hom.app _ z)) := by
  intro S z
  refine Prod.ext ?_ ?_
  · have h := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 1 =>
        c ⋙ CategoryTheory.Prod.fst _ _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌)) z)
    change ((automorphicPoints k H X).hom.app _ z).1 =
      (nerve FactorisationOperation.{u + 1}).σ 0
        ((nerve FactorisationOperation.{u + 1}).δ 1 ((automorphicPoints k H X).hom.app _ z).1)
    have h' : ((automorphicPoints k H X).hom.app _ z).1 =
        ComposableArrows.mk₁ (𝟙 A.chain.operation) := by
      refine Eq.trans ?_ (Eq.trans h (Eq.trans (congrArg (fun c : ComposableArrows
        (RootedChainPoint.{u, u + 1} k H X) 1 => (c ⋙ RootedChainPoint.toBase k H X) ⋙
          CategoryTheory.Prod.fst _ _) hc) ?_))
      · rfl
      · refine ComposableArrows.ext₁ rfl rfl ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact congrArg (fun g : ChainPoint.Hom _ _ => g.operation) hf
    rw [h']
    exact ((congrArg ((nerve FactorisationOperation.{u + 1}).σ 0)
      (ComposableArrows.ext₀ rfl : (nerve FactorisationOperation.{u + 1}).δ 1
        (ComposableArrows.mk₁ (𝟙 A.chain.operation)) =
          ComposableArrows.mk₀ A.chain.operation)).trans (nerve.σ₀_mk₀_eq _)).symm
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋1⦌)) e
    change ((automorphicPoints k H X).hom.app _ z).2 =
      (animatedAlgebras k).σ 0 ((animatedAlgebras k).δ 1 ((automorphicPoints k H X).hom.app _ z).2)
    rw [show ((automorphicPoints k H X).hom.app _ z).2 = _ from h]
    refine ((congrArg ((toAnimated k).app _) hR).trans
      (SSet.σ_naturality_apply (toAnimated k) 0 _)).trans ?_
    refine congrArg ((animatedAlgebras k).σ 0) ?_
    exact SSet.δ_naturality_apply (toAnimated k) 1 _

variable [CharZero k]

/-- Over a tuple of colours a loop changing the sign lies over one part. -/
theorem part_constant_of_isNegationLoop (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (e : (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) σ) _⦋1⦌)
    (he : IsNegationLoop ((pullback.snd (nerveMap (SubOperation.toOperation σ)) _).app _ e)) :
    let q := (pullback.fst (nerveMap (SubOperation.toOperation σ)) _).app _ e
    q = (nerve (SubOperation FactorisationOperad.toFinPtd σ)).σ 0
      ((nerve (SubOperation FactorisationOperad.toFinPtd σ)).δ 1 q) := by
  intro q
  let c : ComposableArrows (SubOperation FactorisationOperad.toFinPtd σ) 1 := q
  have hop := (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (SubOperation.toOperation σ))
    (g := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)) (op ⦋1⦌)) e).trans (congrArg Prod.fst he.1)
  have h := congrArg (fun d : ComposableArrows FactorisationOperation.{u + 1} 1 =>
    (d.obj 0).root.val) hop
  have h' := congrArg (fun d : ComposableArrows FactorisationOperation.{u + 1} 1 =>
    (d.obj 1).root.val) hop
  have hval : (c.obj 0).root.val = (c.obj 1).root.val := h.trans h'.symm
  have hobj : c.obj 1 = c.obj 0 := by
    generalize c.obj 0 = x, c.obj 1 = y at hval ⊢
    obtain ⟨i, j, l, _, _, a⟩ := x
    obtain ⟨i', j', l', _, _, a'⟩ := y
    obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : l = l' := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : a = a' := Fin.ext hval
    rfl
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  fin_cases i
  · rfl
  · exact hobj

end LanglandsTheory
