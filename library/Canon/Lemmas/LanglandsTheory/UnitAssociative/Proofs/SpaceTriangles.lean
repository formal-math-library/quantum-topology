import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartTriangles
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges

/-!
# Triangles of dg points of the space of chains

Two composable morphisms of chains with roots that keep the algebra give a triangle of dg points
over a constant dg algebra, over their maps of operations.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.exists_spaceTriangle`: the triangle.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsTheory

/-- Pairs of two maps that keep the second component, as a triangle of pairs. -/
theorem mk₂_comp_eq_prod' {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D × E) {A B B' : C} (f : A ⟶ B) (g : B ⟶ B') {R : E} (hA : (F.obj A).2 = R)
    (hB : (F.obj B).2 = R) (hB' : (F.obj B').2 = R)
    (hf : (F.map f).2 = eqToHom (hA.trans hB.symm))
    (hg : (F.map g).2 = eqToHom (hB.trans hB'.symm)) :
    ComposableArrows.mk₂ f g ⋙ F =
      (ComposableArrows.mk₂ (F.map f).1 (F.map g).1).prod'
        (ComposableArrows.mk₂ (𝟙 R) (𝟙 R)) := by
  refine ComposableArrows.ext₂ (Prod.ext rfl hA) (Prod.ext rfl hB) (Prod.ext rfl hB')
    (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp only [prod_comp_fst, eqToHom_fst]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · simp only [prod_comp_snd, eqToHom_snd]
    refine hf.trans ?_
    erw [Category.id_comp, eqToHom_trans]
    rfl
  · simp only [prod_comp_fst, eqToHom_fst]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · simp only [prod_comp_snd, eqToHom_snd]
    refine hg.trans ?_
    erw [Category.id_comp, eqToHom_trans]
    rfl

/-- Chains of two arrows agree when their arrows agree as chains of one arrow. -/
theorem mk₂_eq_mk₂ {C : Type*} [Category* C] {a b c a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f')
    (h' : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') :
    ComposableArrows.mk₂ f g = ComposableArrows.mk₂ f' g' := by
  obtain rfl : a = a' := congrArg (fun x : ComposableArrows C 1 => x.obj 0) h
  obtain rfl : b = b' := congrArg (fun x : ComposableArrows C 1 => x.obj 1) h
  obtain rfl : c = c' := congrArg (fun x : ComposableArrows C 1 => x.obj 1) h'
  obtain rfl : f = f' := by
    have := Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))
    exact this.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : g = g' := by
    have := Functor.congr_hom h' (homOfLE (Fin.zero_le (1 : Fin 2)))
    exact this.trans ((Category.id_comp _).trans (Category.comp_id _))
  rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The operations of a map of chains over a map of operations are that map. -/
theorem mk₁_operation_of_isMapOver {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    {A B : RootedChainPoint.{u, u + 1} k H X} {m : A ⟶ B}
    (hm : Hecke.IsMapOver (RootedChainPoint.toBase k H X) o m) :
    ComposableArrows.mk₁ (RootedChainPoint.Hom.chain m).operation = ComposableArrows.mk₁ o := by
  obtain ⟨ha, hb, _, e⟩ := hm
  exact (congrArg ComposableArrows.mk₁ (congrArg Prod.fst e)).trans ((mk₁_eqToHom_comp ha _).trans (mk₁_comp_eqToHom o hb.symm))

/-- A map over a map of operations keeps the algebra. -/
theorem map_eqToHom_of_isMapOver {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    {A B : RootedChainPoint.{u, u + 1} k H X} {m : A ⟶ B}
    (hm : Hecke.IsMapOver (RootedChainPoint.toBase k H X) o m) :
    ∃ h : A.chain.algebra = B.chain.algebra, (RootedChainPoint.Hom.chain m).map = eqToHom h :=
  let ⟨_, _, h, e⟩ := hm
  ⟨h, congrArg Prod.snd e⟩

/-- The reduced algebras of a constant triangle of dg algebras are constant. -/
theorem reducedChainOf_σσ (R : (DGAlgebra k) _⦋0⦌) :
    reducedChainOf ((DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R)) =
      ComposableArrows.mk₂ (𝟙 (reducedAlgebraOf R)) (𝟙 (reducedAlgebraOf R)) := by
  refine ((congrArg ((animatedAlgebras.reducedPiZero k).app _)
    (SSet.σ_naturality_apply (toAnimated k) 1 _)).trans
    (SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) 1 _)).trans ?_
  refine (congrArg ((nerve (CommAlgCat.{u} k)).σ 1) (reducedChainOf_σ R)).trans ?_
  exact ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Two morphisms of chains over maps of operations that keep the algebra are a triangle** over
a constant dg algebra. -/
theorem exists_spaceTriangle (R : (DGAlgebra k) _⦋0⦌)
    {A B C : RootedChainPoint.{u, u + 1} k H X} (hA : A.chain.algebra = reducedAlgebraOf R)
    {ρ₀ ρ₁ ρ₂ : FactorisationOperation.{u + 1}} {o : ρ₀ ⟶ ρ₁} {o' : ρ₁ ⟶ ρ₂} (f : A ⟶ B)
    (g : B ⟶ C) (hf : Hecke.IsMapOver (RootedChainPoint.toBase k H X) o f)
    (hg : Hecke.IsMapOver (RootedChainPoint.toBase k H X) o' g) :
    ∃ t : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌,
      chainsOf t = ComposableArrows.mk₂ f g ∧
        algebrasOf t = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R) ∧
          operationsOf t = ComposableArrows.mk₂ o o' := by
  obtain ⟨h, hfm⟩ := map_eqToHom_of_isMapOver hf
  obtain ⟨h', hgm⟩ := map_eqToHom_of_isMapOver hg
  obtain ⟨t, hc, hR, hx⟩ := exists_spaceSimplex ((DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R))
    (ComposableArrows.mk₂ f g)
    (ComposableArrows.mk₂ (RootedChainPoint.Hom.chain f).operation
      (RootedChainPoint.Hom.chain g).operation) (by
      rw [reducedChainOf_σσ]
      exact mk₂_comp_eq_prod' (RootedChainPoint.toBase k H X) f g hA (h.symm.trans hA)
        (h'.symm.trans (h.symm.trans hA)) hfm hgm)
  exact ⟨t, hc, hR, hx.trans
    (mk₂_eq_mk₂ (mk₁_operation_of_isMapOver hf) (mk₁_operation_of_isMapOver hg))⟩

end LanglandsTheory

end
