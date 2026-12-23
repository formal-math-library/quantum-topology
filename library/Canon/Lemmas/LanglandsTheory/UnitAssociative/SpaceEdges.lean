import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve

/-!
# Edges of the local Hecke spaces over one algebra

A simplex of dg points of the local Hecke spaces is its chains of modifications with roots and its
dg algebras.  So over one dg algebra an edge is a morphism of chains that keeps the reduced
algebra, and when chains form a left fibration two edges out of one point over one map of
operations end in points joined by an edge over the identity.

## Main results

* `LanglandsTheory.eq_of_chains_algebra`: simplices are their chains and algebras.
* `LanglandsTheory.exists_spacePoint`, `LanglandsTheory.exists_chain_of_spacePoint`: the points.
* `LanglandsTheory.exists_spaceEdge`, `LanglandsTheory.exists_hom_of_spaceEdge`: the edges.
* `LanglandsTheory.exists_spaceEdge_id_of_leftFibrations`: two edges out of one point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet

noncomputable section

namespace LanglandsTheory

/-- A simplex of a pullback from compatible simplices. -/
theorem exists_pullbackSimplex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) {d : ℕ} (a : A _⦋d⦌)
    (b : B _⦋d⦌) (h : f.app _ a = g.app _ b) :
    ∃ z : (pullback f g) _⦋d⦌,
      (pullback.fst f g).app _ z = a ∧ (pullback.snd f g).app _ z = b := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) ?_), ?_, ?_⟩
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Simplices of a pullback with the same two projections are equal. -/
theorem eq_of_pullback_projections {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {d : ℕ}
    {v w : (pullback f g) _⦋d⦌} (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
  exacts [congrArg _ h₁, congrArg _ h₂]

/-- In a pullback of a pullback over a product the chains lie over the two components. -/
theorem pullback_pullback_condition {N A M C D : SSet.{u}} (r : N ⊗ A ⟶ M) (q : C ⟶ M)
    (t : D ⟶ A) {d : ℕ} (z : (pullback (pullback.fst r q ≫ snd N A) t) _⦋d⦌) :
    q.app _ ((pullback.snd r q).app _ ((pullback.fst _ t).app _ z)) =
      r.app _ (((pullback.fst _ t ≫ pullback.fst r q ≫ fst N A).app _ z,
        t.app _ ((pullback.snd _ t).app _ z)) : (N ⊗ A) _⦋d⦌) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := r) (g := q))
    (op ⦋d⦌)) _).symm.trans (congrArg (r.app _) ?_)
  have hz : (pullback.fst _ t ≫ pullback.fst r q ≫ snd N A) = pullback.snd _ t ≫ t :=
    pullback.condition
  exact Prod.ext rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋d⦌)) z :)

/-- A simplex of a pullback of a pullback over a product is determined by its two outer
projections, when its first component is. -/
theorem eq_of_pullback_pullback {N A M C D : SSet.{u}} (r : N ⊗ A ⟶ M) (q : C ⟶ M) (t : D ⟶ A)
    {d : ℕ} {z z' : (pullback (pullback.fst r q ≫ snd N A) t) _⦋d⦌}
    (hN : (pullback.fst _ t ≫ pullback.fst r q ≫ fst N A).app _ z =
      (pullback.fst _ t ≫ pullback.fst r q ≫ fst N A).app _ z')
    (hc : (pullback.snd r q).app _ ((pullback.fst _ t).app _ z) =
      (pullback.snd r q).app _ ((pullback.fst _ t).app _ z'))
    (hR : (pullback.snd _ t).app _ z = (pullback.snd _ t).app _ z') : z = z' := by
  refine eq_of_pullback_projections (eq_of_pullback_projections (Prod.ext hN ?_) hc) hR
  have key : ∀ y : (pullback (pullback.fst r q ≫ snd N A) t) _⦋d⦌,
      ((pullback.fst r q).app _ ((pullback.fst _ t).app _ y)).2 =
        t.app _ ((pullback.snd _ t).app _ y) := fun y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := pullback.fst r q ≫ snd N A) (g := t)) (op ⦋d⦌)) y :)
  exact (key z).trans ((congrArg (t.app _) hR).trans (key z').symm)

/-- Compatible simplices give one of a pullback of a pullback over a product. -/
theorem exists_pullback_pullback {N A M C D : SSet.{u}} (r : N ⊗ A ⟶ M) (q : C ⟶ M) (t : D ⟶ A)
    {d : ℕ} (x : N _⦋d⦌) (c : C _⦋d⦌) (R : D _⦋d⦌)
    (h : q.app _ c = r.app _ ((x, t.app _ R) : (N ⊗ A) _⦋d⦌)) :
    ∃ z : (pullback (pullback.fst r q ≫ snd N A) t) _⦋d⦌,
      (pullback.snd r q).app _ ((pullback.fst _ t).app _ z) = c ∧
        (pullback.snd _ t).app _ z = R ∧
          (pullback.fst _ t ≫ pullback.fst r q ≫ fst N A).app _ z = x := by
  obtain ⟨y, hy₁, hy₂⟩ := exists_pullbackSimplex r q ((x, t.app _ R) : (N ⊗ A) _⦋d⦌) c h.symm
  obtain ⟨z, hz₁, hz₂⟩ := exists_pullbackSimplex (pullback.fst r q ≫ snd N A) t y R
    (congrArg Prod.snd hy₁)
  exact ⟨z, (congrArg ((pullback.snd r q).app _) hz₁).trans hy₂, hz₂,
    (congrArg ((pullback.fst r q ≫ fst N A).app _) hz₁).trans (congrArg Prod.fst hy₁)⟩

/-- A map that keeps the second component, as an edge of pairs. -/
theorem mk₁_comp_eq_prod' {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D × E) {A B : C} (f : A ⟶ B) {R : E} (hA : (F.obj A).2 = R) (hB : (F.obj B).2 = R)
    (hf : (F.map f).2 = eqToHom (hA.trans hB.symm)) :
    ComposableArrows.mk₁ f ⋙ F =
      (ComposableArrows.mk₁ (F.map f).1).prod' (ComposableArrows.mk₁ (𝟙 R)) := by
  refine ComposableArrows.ext₁ (Prod.ext rfl hA) (Prod.ext rfl hB) (Prod.ext ?_ ?_)
  · simp only [prod_comp_fst, eqToHom_fst]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · simp only [prod_comp_snd, eqToHom_snd]
    refine hf.trans ?_
    erw [Category.id_comp, eqToHom_trans]
    rfl

/-- A chain of pairs made of two chains has them as components. -/
theorem prod'_comp_fst {C D E : Type*} [Category* C] [Category* D] [Category* E] (F : C ⥤ D)
    (G : C ⥤ E) : F.prod' G ⋙ CategoryTheory.Prod.fst D E = F :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℕ}

/-- The reduced algebras of a simplex of dg algebras. -/
abbrev reducedChainOf (R : (DGAlgebra k) _⦋d⦌) : ComposableArrows (CommAlgCat.{u} k) d :=
  (animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R)

/-- The chains of modifications with roots of a simplex of dg points. -/
abbrev chainsOf (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌) :
    ComposableArrows (RootedChainPoint.{u, u + 1} k H X) d :=
  (automorphicPoints.toChains k H X).app _
    ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ z)

/-- The dg algebras of a simplex of dg points. -/
abbrev algebrasOf (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌) :
    (DGAlgebra k) _⦋d⦌ :=
  (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ z

/-- The operations of a simplex of dg points. -/
abbrev operationsOf (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌) :
    ComposableArrows FactorisationOperation.{u + 1} d :=
  (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X).app _ z

/-- The reduced chains of operations and animated algebras are the pairs. -/
theorem reducedChains_app (x : ComposableArrows FactorisationOperation.{u + 1} d)
    (a : (animatedAlgebras k) _⦋d⦌) :
    (reducedChains (k := k)).app _
        ((x, a) : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋d⦌) =
      x.prod' ((animatedAlgebras.reducedPiZero k).app _ a) :=
  rfl

/-- The chains of a simplex lie over its operations and reduced algebras. -/
theorem chainsOf_base (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌) :
    chainsOf z ⋙ RootedChainPoint.toBase k H X =
      (operationsOf z).prod' (reducedChainOf (algebrasOf z)) := by
  exact (pullback_pullback_condition (reducedChains (k := k))
    (nerveMap (RootedChainPoint.toBase k H X)) (toAnimated k) z).trans (reducedChains_app _ _)

/-- The operations of a simplex are those of its chains. -/
theorem operationsOf_eq (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌) :
    operationsOf z = (chainsOf z ⋙ RootedChainPoint.toBase k H X) ⋙
      CategoryTheory.Prod.fst _ _ := by
  rw [chainsOf_base, prod'_comp_fst]

/-- **A simplex of dg points is its chains and its dg algebras.** -/
theorem eq_of_chains_algebra {z z' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌}
    (hc : chainsOf z = chainsOf z') (hR : algebrasOf z = algebrasOf z') : z = z' := by
  have hN : operationsOf z = operationsOf z' := by rw [operationsOf_eq, operationsOf_eq, hc]
  exact eq_of_pullback_pullback (reducedChains (k := k))
    (nerveMap (RootedChainPoint.toBase k H X)) (toAnimated k) hN hc hR

/-- Chains over the reduced algebras of dg algebras give a simplex. -/
theorem exists_spaceSimplex (R : (DGAlgebra k) _⦋d⦌)
    (c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) d)
    (x : ComposableArrows FactorisationOperation.{u + 1} d)
    (h : c ⋙ RootedChainPoint.toBase k H X = x.prod' (reducedChainOf R)) :
    ∃ z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d⦌,
      chainsOf z = c ∧ algebrasOf z = R ∧ operationsOf z = x := by
  exact exists_pullback_pullback (reducedChains (k := k))
    (nerveMap (RootedChainPoint.toBase k H X)) (toAnimated k) x c R
    (h.trans (reducedChains_app _ _).symm)

/-- The reduced algebra of a dg algebra. -/
abbrev reducedAlgebraOf (R : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  (reducedChainOf R).obj 0

/-- The reduced algebras of a constant edge of dg algebras are constant. -/
theorem reducedChainOf_σ (R : (DGAlgebra k) _⦋0⦌) :
    reducedChainOf ((DGAlgebra k).σ 0 R) = ComposableArrows.mk₁ (𝟙 (reducedAlgebraOf R)) :=
  (congrArg ((animatedAlgebras.reducedPiZero k).app _)
    (SSet.σ_naturality_apply (toAnimated k) 0 R)).trans
    ((SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 _).trans
      ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
        (ComposableArrows.ext₀ rfl : reducedChainOf R =
          ComposableArrows.mk₀ (reducedAlgebraOf R))).trans (nerve.σ₀_mk₀_eq _)))

/-- **A chain over the reduced algebra of a dg algebra is a point over it.** -/
theorem exists_spacePoint (R : (DGAlgebra k) _⦋0⦌) (A : RootedChainPoint.{u, u + 1} k H X)
    (hA : A.chain.algebra = reducedAlgebraOf R) :
    ∃ v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌,
      chainsOf v = ComposableArrows.mk₀ A ∧ algebrasOf v = R ∧
        operationsOf v = ComposableArrows.mk₀ A.chain.operation :=
  exists_spaceSimplex R _ _ (ComposableArrows.ext₀ (Prod.ext rfl hA))

/-- **Every point over a dg algebra comes from a chain** over its reduced algebra. -/
theorem exists_chain_of_spacePoint
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) :
    ∃ A : RootedChainPoint.{u, u + 1} k H X, chainsOf v = ComposableArrows.mk₀ A ∧
      A.chain.algebra = reducedAlgebraOf (algebrasOf v) ∧
        operationsOf v = ComposableArrows.mk₀ A.chain.operation := by
  have h := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 0 => c.obj 0)
    (chainsOf_base v)
  exact ⟨(chainsOf v).obj 0, ComposableArrows.ext₀ rfl, congrArg Prod.snd h,
    ComposableArrows.ext₀ (congrArg Prod.fst h).symm⟩

/-- **A morphism of chains that keeps the algebra is an edge** over a constant dg algebra between
the points of its ends. -/
theorem exists_spaceEdge (R : (DGAlgebra k) _⦋0⦌) {A B : RootedChainPoint.{u, u + 1} k H X}
    (hA : A.chain.algebra = reducedAlgebraOf R) (hB : B.chain.algebra = reducedAlgebraOf R)
    (f : A ⟶ B) (hf : (RootedChainPoint.Hom.chain f).map = eqToHom (hA.trans hB.symm))
    {v w : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    (hv : chainsOf v = ComposableArrows.mk₀ A) (hvR : algebrasOf v = R)
    (hw : chainsOf w = ComposableArrows.mk₀ B) (hwR : algebrasOf w = R) :
    ∃ e : SSet.Edge v w, chainsOf e.edge = ComposableArrows.mk₁ f ∧
      algebrasOf e.edge = (DGAlgebra k).σ 0 R ∧
        operationsOf e.edge = ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f).operation := by
  obtain ⟨z, hc, hR, hx⟩ := exists_spaceSimplex ((DGAlgebra k).σ 0 R) (ComposableArrows.mk₁ f)
    (ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f).operation) (by
      rw [reducedChainOf_σ]
      exact mk₁_comp_eq_prod' (RootedChainPoint.toBase k H X) f hA hB hf)
  let W := dgPointsOver (automorphicPoints.toAlgebras k H X)
  have face : ∀ i : Fin 2, chainsOf (W.δ i z) = (nerve _).δ i (chainsOf z) ∧
      algebrasOf (W.δ i z) = (DGAlgebra k).δ i (algebrasOf z) := fun i =>
    ⟨(congrArg ((automorphicPoints.toChains k H X).app _)
        (SSet.δ_naturality_apply _ i z)).trans (SSet.δ_naturality_apply _ i _),
      SSet.δ_naturality_apply _ i z⟩
  have h₁ : W.δ 1 z = v := eq_of_chains_algebra
    ((face 1).1.trans ((congrArg _ hc).trans ((ComposableArrows.ext₀ rfl :
      (nerve _).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ A).trans hv.symm)))
    ((face 1).2.trans ((congrArg _ hR).trans ((SSet.δ_comp_σ_succ_apply 0 R).trans hvR.symm)))
  have h₀ : W.δ 0 z = w := eq_of_chains_algebra
    ((face 0).1.trans ((congrArg _ hc).trans ((ComposableArrows.ext₀ rfl :
      (nerve _).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ B).trans hw.symm)))
    ((face 0).2.trans ((congrArg _ hR).trans ((SSet.δ_comp_σ_self_apply 0 R).trans hwR.symm)))
  exact ⟨SSet.Edge.mk z h₁ h₀, hc, hR, hx⟩

/-- **An edge over a constant dg algebra is a morphism of chains** that keeps the algebra and
goes over the map of operations of the edge. -/
theorem exists_hom_of_spaceEdge {R : (DGAlgebra k) _⦋0⦌}
    {v w : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {A B : RootedChainPoint.{u, u + 1} k H X} (hv : chainsOf v = ComposableArrows.mk₀ A)
    (hw : chainsOf w = ComposableArrows.mk₀ B) (e : SSet.Edge v w)
    (he : algebrasOf e.edge = (DGAlgebra k).σ 0 R) :
    ∃ (f : A ⟶ B) (h : A.chain.algebra = B.chain.algebra),
      chainsOf e.edge = ComposableArrows.mk₁ f ∧
        (RootedChainPoint.Hom.chain f).map = eqToHom h ∧
          operationsOf e.edge =
            ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f).operation := by
  have hsrc : (nerve _).δ 1 (chainsOf e.edge) = chainsOf v := by
    refine Eq.trans ?_ (congrArg chainsOf e.src_eq)
    exact ((congrArg ((automorphicPoints.toChains k H X).app _)
      (SSet.δ_naturality_apply _ 1 e.edge)).trans (SSet.δ_naturality_apply _ 1 _)).symm
  have htgt : (nerve _).δ 0 (chainsOf e.edge) = chainsOf w := by
    refine Eq.trans ?_ (congrArg chainsOf e.tgt_eq)
    exact ((congrArg ((automorphicPoints.toChains k H X).app _)
      (SSet.δ_naturality_apply _ 0 e.edge)).trans (SSet.δ_naturality_apply _ 0 _)).symm
  have hb := chainsOf_base e.edge
  rw [he, reducedChainOf_σ] at hb
  have hop := operationsOf_eq e.edge
  generalize chainsOf e.edge = c at hsrc htgt hb hop ⊢
  obtain ⟨A', B', f, rfl⟩ := ComposableArrows.mk₁_surjective c
  obtain rfl : A' = A := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hsrc.trans hv)
  obtain rfl : B' = B := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (htgt.trans hw)
  have h₀ := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 1 => (c.obj 0).2) hb
  have h₁ := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 1 => (c.obj 1).2) hb
  refine ⟨f, h₀.trans h₁.symm, rfl, ?_, hop.trans ?_⟩
  · have h := congrArg Prod.snd (Functor.congr_hom hb (homOfLE (Fin.zero_le (1 : Fin 2))))
    refine h.trans ?_
    simp only [prod_comp_snd, eqToHom_snd]
    erw [Category.id_comp, eqToHom_trans]
    rfl
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Two edges out of one point over one map of operations** and a constant dg algebra end in
points joined by an edge over the identity, when chains form a left fibration. -/
theorem exists_spaceEdge_id_of_leftFibrations
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    {R : (DGAlgebra k) _⦋0⦌}
    {v w w' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {A B B' : RootedChainPoint.{u, u + 1} k H X} (hv : chainsOf v = ComposableArrows.mk₀ A)
    (hw : chainsOf w = ComposableArrows.mk₀ B) (hwR : algebrasOf w = R)
    (hw' : chainsOf w' = ComposableArrows.mk₀ B') (hw'R : algebrasOf w' = R)
    (hA : A.chain.algebra = reducedAlgebraOf R) (e : SSet.Edge v w) (e' : SSet.Edge v w')
    (he : algebrasOf e.edge = (DGAlgebra k).σ 0 R) (he' : algebrasOf e'.edge = (DGAlgebra k).σ 0 R)
    (hop : operationsOf e.edge = operationsOf e'.edge) :
    ∃ (g : B ⟶ B') (h : B.chain.operation = B'.chain.operation) (j : SSet.Edge w w'),
      (RootedChainPoint.Hom.chain g).operation = eqToHom h ∧
        chainsOf j.edge = ComposableArrows.mk₁ g ∧ algebrasOf j.edge = (DGAlgebra k).σ 0 R ∧
          operationsOf j.edge = ComposableArrows.mk₁ (eqToHom h) := by
  obtain ⟨f, h, -, hf, hx⟩ := exists_hom_of_spaceEdge hv hw e he
  obtain ⟨f', h', -, hf', hx'⟩ := exists_hom_of_spaceEdge hv hw' e' he'
  rw [hx, hx'] at hop
  obtain ⟨h₀, h₁, hh⟩ :
      ∃ (h₀ : A.chain.operation = A.chain.operation)
        (h₁ : B.chain.operation = B'.chain.operation),
        (RootedChainPoint.Hom.chain f).operation =
          eqToHom h₀ ≫ (RootedChainPoint.Hom.chain f').operation ≫ eqToHom h₁.symm :=
    ⟨rfl, congrArg (fun c : ComposableArrows _ 1 => c.obj 1) hop, by
      have := Functor.congr_hom hop (homOfLE (Fin.zero_le (1 : Fin 2)))
      refine Eq.trans this ?_
      erw [eqToHom_refl, Category.id_comp]⟩
  obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_factor_of_leftFibrations hL f f'
    (Prod.mkHom (eqToHom h₁) (eqToHom (h.symm.trans h')))
    (Prod.ext (by
      change (RootedChainPoint.Hom.chain f).operation ≫ eqToHom h₁ = _
      rw [hh]
      simp
      rfl) (by
      change (RootedChainPoint.Hom.chain f).map ≫ eqToHom (h.symm.trans h') = _
      rw [hf, eqToHom_trans]
      exact hf'.symm))
  obtain ⟨j, hj, hjR, hjx⟩ := exists_spaceEdge R (h.symm.trans hA) (h'.symm.trans hA) g
    (congrArg Prod.snd hg) hw hwR hw' hw'R
  exact ⟨g, h₁, j, congrArg Prod.fst hg, hj, hjR, hjx.trans
    (congrArg ComposableArrows.mk₁ (congrArg Prod.fst hg))⟩

end LanglandsTheory

end
