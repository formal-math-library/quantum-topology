import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SmallSteps
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.ThreeStepVanishing

/-!
# The last moves at a point of three steps

Restrictions of a point of three steps to the second operators and to the output are morphisms of
chains with roots out of its chain, which commute.  So the last moves of the two bracketings are
jointly injective once the products of two steps are so at the ends of such morphisms.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.exists_homs_of_spaceTriangle`: morphisms of chains from a triangle;
* `LanglandsTheory.UnitAssociative.smallMovesJointlyInjective_of_chains`: the last moves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement

namespace LanglandsTheory

/-- The faces of a composable pair are its arrows and their composite. -/
theorem comp_eq_of_faces {C : Type*} [Category* C] (c : ComposableArrows C 2) {A B Z : C}
    {f : A ⟶ B} {g : B ⟶ Z} {h : A ⟶ Z} (h₂ : (nerve C).δ 2 c = ComposableArrows.mk₁ f)
    (h₀ : (nerve C).δ 0 c = ComposableArrows.mk₁ g)
    (h₁ : (nerve C).δ 1 c = ComposableArrows.mk₁ h) : f ≫ g = h := by
  obtain ⟨A', B', Z', f', g', rfl⟩ := ComposableArrows.mk₂_surjective c
  replace h₂ := (nerve.δ₂_mk₂_eq f' g').symm.trans h₂
  replace h₀ := (nerve.δ₀_mk₂_eq f' g').symm.trans h₀
  replace h₁ := (nerve.δ₁_mk₂_eq f' g').symm.trans h₁
  obtain rfl : A' = A := congrArg (fun c : ComposableArrows C 1 => c.obj 0) h₂
  obtain rfl : B' = B := congrArg (fun c : ComposableArrows C 1 => c.obj 1) h₂
  obtain rfl : Z' = Z := congrArg (fun c : ComposableArrows C 1 => c.obj 1) h₁
  have key : ∀ {P Q : C} (a b : P ⟶ Q), ComposableArrows.mk₁ a = ComposableArrows.mk₁ b → a = b :=
    fun a b e => (Functor.congr_hom e (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [← key _ _ h₂, ← key _ _ h₀, ← key _ _ h₁]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℕ}

/-- The chains of a face are the face of the chains. -/
theorem chainsOf_δ (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋d + 1⦌)
    (i : Fin (d + 2)) :
    chainsOf ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ i z) =
      (nerve _).δ i (chainsOf z) :=
  (congrArg ((automorphicPoints.toChains k H X).app _) (SSet.δ_naturality_apply _ i z)).trans
    (SSet.δ_naturality_apply _ i _)

/-- **A triangle over a constant algebra is a commuting triangle of chains.** -/
theorem exists_homs_of_spaceTriangle {R : (DGAlgebra k) _⦋0⦌}
    {a b z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {Y B Z : RootedChainPoint.{u, u + 1} k H X} (ha : chainsOf a = ComposableArrows.mk₀ Y)
    (hb : chainsOf b = ComposableArrows.mk₀ B) (hz : chainsOf z = ComposableArrows.mk₀ Z)
    (ρ : SSet.Edge a b) (ρz : SSet.Edge a z)
    (t : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌)
    (ht₂ : (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 2 t = ρ.edge)
    (ht₁ : (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 t = ρz.edge)
    (htR : algebrasOf t = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R)) :
    ∃ (f : Y ⟶ B) (g : B ⟶ Z) (h : Y ⟶ Z) (eB : Y.chain.algebra = B.chain.algebra)
      (eZ : B.chain.algebra = Z.chain.algebra),
      f ≫ g = h ∧ chainsOf ρ.edge = ComposableArrows.mk₁ f ∧
        chainsOf ρz.edge = ComposableArrows.mk₁ h ∧
        chainsOf ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) =
          ComposableArrows.mk₁ g ∧
        (RootedChainPoint.Hom.chain f).map = eqToHom eB ∧
        (RootedChainPoint.Hom.chain g).map = eqToHom eZ ∧
        algebrasOf ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) =
          (DGAlgebra k).σ 0 R ∧
        algebrasOf ρ.edge = (DGAlgebra k).σ 0 R ∧
        operationsOf ρ.edge = ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f).operation ∧
        operationsOf ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) =
          ComposableArrows.mk₁ (RootedChainPoint.Hom.chain g).operation := by
  let W := dgPointsOver (automorphicPoints.toAlgebras k H X)
  have hR : ∀ i, algebrasOf (W.δ i t) = (DGAlgebra k).δ i (algebrasOf t) := fun i =>
    SSet.δ_naturality_apply _ i t
  have hρ : algebrasOf ρ.edge = (DGAlgebra k).σ 0 R := by
    rw [← ht₂, hR, htR]
    exact SSet.δ_comp_σ_succ_apply 1 _
  have hρz : algebrasOf ρz.edge = (DGAlgebra k).σ 0 R := by
    rw [← ht₁, hR, htR]
    exact SSet.δ_comp_σ_self_apply 1 _
  have hw : algebrasOf (W.δ 0 t) = (DGAlgebra k).σ 0 R := by
    rw [hR, htR]
    refine (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    exact congrArg ((DGAlgebra k).σ 0) (SSet.δ_comp_σ_self_apply 0 R)
  have hsrc : W.δ 1 (W.δ 0 t) = b := by
    rw [← ρ.tgt_eq, ← ht₂]
    exact (W.δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).symm
  have htgt : W.δ 0 (W.δ 0 t) = z := by
    rw [← ρz.tgt_eq, ← ht₁]
    exact (W.δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl t).symm
  let w : SSet.Edge b z := SSet.Edge.mk (W.δ 0 t) hsrc htgt
  obtain ⟨f, eB, hf, hfm, hfo⟩ := exists_hom_of_spaceEdge ha hb ρ hρ
  obtain ⟨g, eZ, hg, hgm, hgo⟩ := exists_hom_of_spaceEdge hb hz w hw
  obtain ⟨h, -, hh, -, -⟩ := exists_hom_of_spaceEdge ha hz ρz hρz
  refine ⟨f, g, h, eB, eZ, ?_, hf, hh, hg, hfm, hgm, hw, hρ, hfo, hgo⟩
  refine comp_eq_of_faces (chainsOf t) ?_ ?_ ?_
  · rw [← chainsOf_δ, ht₂]
    exact hf
  · rw [← chainsOf_δ]
    exact hg
  · rw [← chainsOf_δ, ht₁]
    exact hh

namespace UnitAssociative

variable (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

/-- **The last moves of the two bracketings at a point are jointly injective** once the products
of two steps are so at the ends of every pair of commuting morphisms of chains out of its chain
over the restrictions of its parts and a constant algebra. -/
theorem smallMovesJointlyInjective_of_chains
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (Y : RootedChainPoint.{u, u + 1} k H X) (hY : chainsOf a = ComposableArrows.mk₀ Y) (q : ℤ)
    (hpair : ∀ (B B' Z : RootedChainPoint.{u, u + 1} k H X) (f : Y ⟶ B) (g : B ⟶ Z)
      (f' : Y ⟶ B') (g' : B' ⟶ Z) (eB : Y.chain.algebra = B.chain.algebra)
      (eZ : B.chain.algebra = Z.chain.algebra) (eB' : Y.chain.algebra = B'.chain.algebra)
      (eZ' : B'.chain.algebra = Z.chain.algebra),
      f ≫ g = f' ≫ g' →
      (RootedChainPoint.Hom.chain f).map = eqToHom eB →
      (RootedChainPoint.Hom.chain g).map = eqToHom eZ →
      (RootedChainPoint.Hom.chain f').map = eqToHom eB' →
      (RootedChainPoint.Hom.chain g').map = eqToHom eZ' →
      ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f).operation =
        ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps.{u + 1}).map
          (dropFirst (σ := leftSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))) →
      ComposableArrows.mk₁ (RootedChainPoint.Hom.chain g).operation =
        ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps.{u + 1}).map
          (toLast (σ := leftSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) →
      ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f').operation =
        ComposableArrows.mk₁ ((SubOperation.toOperation rightSteps.{u + 1}).map
          (dropFirst (σ := rightSteps) (0 : Fin 1) (le_refl (1 : Fin 3)))) →
      ComposableArrows.mk₁ (RootedChainPoint.Hom.chain g').operation =
        ComposableArrows.mk₁ ((SubOperation.toOperation rightSteps.{u + 1}).map
          (toLast (σ := rightSteps) (0 : Fin 1) (Fin.le_last (1 : Fin 3)))) →
      ∀ (b b' z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
        (w : SSet.Edge b z) (w' : SSet.Edge b' z),
        chainsOf b = ComposableArrows.mk₀ B → chainsOf b' = ComposableArrows.mk₀ B' →
        chainsOf z = ComposableArrows.mk₀ Z →
        algebrasOf b = algebrasOf a → algebrasOf b' = algebrasOf a →
        algebrasOf z = algebrasOf a →
        chainsOf w.edge = ComposableArrows.mk₁ g → chainsOf w'.edge = ComposableArrows.mk₁ g' →
        algebrasOf w.edge = (DGAlgebra k).σ 0 (algebrasOf a) →
        algebrasOf w'.edge = (DGAlgebra k).σ 0 (algebrasOf a) →
        RestrictedMovesJointlyInjective F hF pairSteps (0 : Fin 1) b b' z w.edge w'.edge (3 * q))
    (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (ρz : SSet.Edge a z)
    (b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b')
    (t t' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌) (ha₀ hz ha₀' hz')
    (hT : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
      leftSteps (0 : Fin 1) a b z ρ ρz t)
    (hT' : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
      rightSteps (0 : Fin 1) a b' z ρ' ρz t') :
    SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1) (0 : Fin 1)
      a z ha₀ hz ha₀' hz' b hT.operation_b ρ
      ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) b' hT'.operation_b ρ'
      ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t') q := by
  obtain ⟨B, hB, -, -⟩ := exists_chain_of_spacePoint b
  obtain ⟨B', hB', -, -⟩ := exists_chain_of_spacePoint b'
  obtain ⟨Z, hZ, -, -⟩ := exists_chain_of_spacePoint z
  obtain ⟨f, g, h, eB, eZ, hc, -, hh, hg, hfm, hgm, hw, hρ, hfo, hgo⟩ :=
    exists_homs_of_spaceTriangle hY hB hZ ρ ρz t hT.first_side hT.long_side hT.algebra_t
  obtain ⟨f', g', h', eB', eZ', hc', -, hh', hg', hfm', hgm', hw', hρ', hfo', hgo'⟩ :=
    exists_homs_of_spaceTriangle hY hB' hZ ρ' ρz t' hT'.first_side hT'.long_side hT'.algebra_t
  have hhh : h = h' := (Functor.congr_hom (hh.symm.trans hh')
    (homOfLE (Fin.zero_le (1 : Fin 2)))).trans ((Category.id_comp _).trans (Category.comp_id _))
  let W := dgPointsOver (automorphicPoints.toAlgebras k H X)
  have vertices : ∀ {v v' : W _⦋0⦌} (e : SSet.Edge v v'),
      algebrasOf e.edge = (DGAlgebra k).σ 0 (algebrasOf a) → algebrasOf v' = algebrasOf a :=
    fun {v v'} e he => by
      rw [← e.tgt_eq]
      exact (SSet.δ_naturality_apply _ 0 e.edge).trans
        ((congrArg ((DGAlgebra k).δ 0) he).trans (SSet.δ_comp_σ_self_apply 0 _))
  have first : ∀ {v : W _⦋0⦌} (ρv : SSet.Edge a v) (tv : W _⦋2⦌), W.δ 2 tv = ρv.edge →
      W.δ 1 (W.δ 0 tv) = v := fun ρv tv hv => by
    rw [← ρv.tgt_eq, ← hv]
    exact (W.δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) tv).symm
  have last : ∀ tv : W _⦋2⦌, W.δ 1 tv = ρz.edge → W.δ 0 (W.δ 0 tv) = z := fun tv hv => by
    rw [← ρz.tgt_eq, ← hv]
    exact (W.δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl tv).symm
  refine smallMovesJointlyInjective_of_pairSteps F hF a z b b' ha₀ hz ha₀' hz' hT.operation_b
    hT'.operation_b ρ ρ' _ _ q ?_
  refine hpair B B' Z f g f' g' eB eZ eB' eZ' ((hc.trans hhh).trans hc'.symm) hfm hgm hfm' hgm'
    (hfo.symm.trans hT.operation_ρ) ?_ (hfo'.symm.trans hT'.operation_ρ) ?_ b b' z
    (SSet.Edge.mk _ (first ρ t hT.first_side) (last t hT.long_side))
    (SSet.Edge.mk _ (first ρ' t' hT'.first_side) (last t' hT'.long_side))
    hB hB' hZ (vertices ρ hρ) (vertices ρ' hρ')
    (vertices (SSet.Edge.mk _ (first ρ t hT.first_side) (last t hT.long_side)) hw) hg hg' hw hw'
  · exact hgo.symm.trans ((SSet.δ_naturality_apply _ 0 t).trans
      ((congrArg ((nerve _).δ 0) hT.operation_t).trans (nerve.δ₀_mk₂_eq _ _)))
  · exact hgo'.symm.trans ((SSet.δ_naturality_apply _ 0 t').trans
      ((congrArg ((nerve _).δ 0) hT'.operation_t).trans (nerve.δ₀_mk₂_eq _ _)))

end UnitAssociative

end LanglandsTheory

end
