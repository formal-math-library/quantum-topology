import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitPoint
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.BracketingOperations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.InjectiveTriples
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OffUnitValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleLastMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitLineValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitTripleChains
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SpaceTriangles

/-!
# Points of three steps at the points of the unit locus

Over an algebraically closed field the points with trivial modification at one label are isomorphic
with their roots, and a translation by zero has trivial modification.  So three translations by
zero at the label of such a point give a point of three steps, each that point, whose restrictions
to the second operators of the two bracketings are one point, with the triangles over the output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.exists_unitTriple`: the points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperation CommDGAlgCat
  LanglandsSpectral
open LanglandsStatement.FactorisationOperad (toFinPtd)
open LanglandsTheory.Hecke (IsMapOver)
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation isHecke_outputPart
  translationChain translationsAt)

namespace LanglandsTheory.UnitAssociative

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A step followed by an isomorphism over the identity is a step. -/
theorem IsStep.comp_mapOver {p : ℕ} {i : Fin (p + 1)} {Y Q G : RootedChainPoint.{u, u + 1} k H X}
    (h : IsStep i Y Q) {φ : Q ⟶ G} (hφ : IsMapOver (RootedChainPoint.toBase k H X)
      (𝟙 (identity (FactorisationColour.whole.{u + 1} 0 true))) φ) : IsStep i Y G := by
  obtain ⟨Q', S, l, m, g, hl, hm, hg⟩ := h
  exact ⟨Q', S, l, m, g ≫ φ, hl, hm, IsMapOver.congr (Category.comp_id _) (hg.comp hφ)⟩

/-- A morphism of points of the Grassmannian over an equality of algebras lies over the
identity. -/
theorem isMapOver_of_hom {A B : RootedGrassmannianPoint k H X 0} (φ : A ⟶ B)
    (h : A.point.chain.algebra = B.point.chain.algebra) (hφ : φ.hom.chain.map = eqToHom h) :
    IsMapOver (RootedChainPoint.toBase k H X)
      (𝟙 (identity (FactorisationColour.whole.{u + 1} 0 true))) φ.hom :=
  ⟨A.operation_eq, B.operation_eq, h, Prod.ext
    (φ.operation_eq.trans
      ((congrArg (eqToHom A.operation_eq ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
    hφ⟩

/-- A chain with other roots on the chain of a point with trivial modification is one. -/
theorem exists_trivialPoint_of_chain_eq {A : RootedGrassmannianPoint k H X 0}
    (hA : UnitLocus.IsTrivialModification A) {Q : RootedChainPoint.{u, u + 1} k H X}
    (hQ : Q.chain = A.point.chain) :
    ∃ B : RootedGrassmannianPoint k H X 0, B.point = Q ∧ UnitLocus.IsTrivialModification B := by
  obtain ⟨⟨C, root, hi, sq, hb, mul, m₁, m₂, m₃, m₄⟩, ho, f, hf⟩ := A
  obtain ⟨C', root', hi', sq', hb', mul', m₁', m₂', m₃', m₄'⟩ := Q
  dsimp only at hQ
  subst hQ
  exact ⟨⟨⟨C', root', hi', sq', hb', mul', m₁', m₂', m₃', m₄'⟩, ho, f, hf⟩, rfl, hA⟩

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Points of three steps at a point of the unit locus** over an algebraically closed field:
each step is that point, and the restrictions to the second operators of both bracketings are
points of two steps, each that point, joined over the identity with triangles over the output. -/
theorem exists_unitTriple (P : HopfAlgebra.BorelTorus k H Λ) (hH : HopfAlgebra.IsReductive k H)
    (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌) (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex S)
    (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
    (e : CommAlgCat.of k L ≅
      (grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y))
    (hu : ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0) :
    ∃ (a z b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ρz : SSet.Edge a z) (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b') (j : SSet.Edge b' b)
      (t t' s : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌)
      (_ : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 0) (l := 0)
          (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
      (_ : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation rightSteps).obj (partAtLevel toFinPtd rightSteps (i := 0)
          (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
      (_ : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
        ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 1) (l := 1)
          (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
      (Y Z : RootedChainPoint.{u, u + 1} k H X),
      chainsOf a = ComposableArrows.mk₀ Y ∧
      algebrasOf a = algebraVertex S ∧
      (∀ i : Fin 3, IsStep i Y (deRhamPointObject _ y).obj.point) ∧
      algebrasOf ρz.edge = (DGAlgebra k).σ 0 (algebrasOf a) ∧
      IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
        leftSteps (0 : Fin 1) a b z ρ ρz t ∧
      IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
        rightSteps (0 : Fin 1) a b' z ρ' ρz t' ∧
      ((spaceOperations k H X).app _ s = ComposableArrows.mk₂
          (𝟙 (Translations.stepsOperation.{u} 1))
          (Hecke.toOutputPart (Translations.stepsOperation.{u} 1)) ∧
        algebrasOf s = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (algebrasOf a)) ∧
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 2 s = j.edge ∧
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 s =
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t' ∧
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 s =
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) ∧
      chainsOf b = ComposableArrows.mk₀ Z ∧ chainsOf b' = ComposableArrows.mk₀ Z ∧
      algebrasOf b = algebraVertex S ∧ algebrasOf b' = algebraVertex S ∧
      ∀ i : Fin 2, IsStep i Z (deRhamPointObject _ y).obj.point := by
  let c := ClassicalPrestack.classicalPointAt y
  let A := c.obj.point.chain.algebra
  let x : testScheme A ⟶ X := c.obj.point.chain.points 0
  have := subsingleton_label c.obj
  let ε : L ≃ₐ[k] A := CommAlgCat.algEquivOfIso e
  have hfield : IsField A := ε.symm.toMulEquiv.isField (Field.toIsField L)
  have : IsLocalRing A := ε.toRingEquiv.isLocalRing
  have hsqr : ∀ r : A, IsUnit r → IsSquare r := fun r _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (ε.symm r)
    exact ⟨ε z, by rw [← map_mul, ← hz, ε.apply_symm_apply]⟩
  have : IsDomain A := hfield.isDomain
  -- a coordinate at the label
  obtain ⟨g, hg, hcoord⟩ :=
    Translations.exists_coordinateUnit (isHecke_outputPart.{u} 2) x (⊥ : Ideal A)
  obtain ⟨ϖ, v, hϖ, hv⟩ := hcoord A (𝟙 A) x Translations.eq_testHom_id (by
    let := hfield.toField
    exact isUnit_iff_ne_zero.2 fun h => hg ((Submodule.mem_bot A).2 h))
  have hinv := invertible_runDet_chainPoint (X := X) hH
  have hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a := fun {_ _} f {_ _} h =>
    exists_runPushMap hH f h
  obtain ⟨Y, Z, W, m₁, m₂, n, hY, hZ, hm₁, hm₂, hn, hmn⟩ := exists_trivialTriple (R := A) P v
    hinv hpush (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
    (fun P {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH P h₁₂ h h₂₃ h') hsqr
  have steps : ∀ {p : ℕ} {Q : RootedChainPoint.{u, u + 1} k H X},
      Q.chain = translationsAt P (isHecke_stepsOperation p) v (fun _ => 0) → ∀ i : Fin (p + 1),
      ∃ G : RootedChainPoint.{u, u + 1} k H X, IsStep i Q G ∧
        G.chain = translationsAt (ρ := identity (FactorisationColour.whole 0 true)) P rfl v
          fun _ => (0 : Λ →+ ℤ) := fun hQ i =>
    exists_isStep_translations hinv hpush (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') _ hQ i
  -- the first step has trivial modification at the label
  obtain ⟨G₀, hG₀, hG₀c⟩ := steps hY 0
  obtain ⟨A₀, hA₀, hshape, hR, hpts⟩ :=
    exists_grassmannianPoint_of_isStep hϖ hv (fun _ => 0) (hY.trans rfl) hG₀
  have key : ∀ {p : ℕ} {Q : RootedChainPoint.{u, u + 1} k H X},
      Q.chain = translationsAt P (isHecke_stepsOperation p) v (fun _ => 0) →
        ∀ i : Fin (p + 1), IsStep i Q c.obj.point := fun hQ i => by
    obtain ⟨G, hG, hGc⟩ := steps hQ i
    have hGA : G.chain = A₀.point.chain :=
      hGc.trans (hG₀c.symm.trans (congrArg RootedChainPoint.chain hA₀.symm))
    obtain ⟨B, hB, hBtriv⟩ := exists_trivialPoint_of_chain_eq
      (isTrivialModification_of_hasPositionShape_zero hshape) hGA
    subst hB
    have hpB : ∃ h : A = B.point.chain.algebra, ∀ j, B.point.chain.points j =
        LanglandsStatement.testHom (eqToHom h) ≫ x := by
      rw [hGc, ← hG₀c]
      exact ⟨hR, hpts⟩
    obtain ⟨hB', hpts'⟩ := hpB
    have : IsLocalRing B.point.chain.algebra :=
      (CommAlgCat.algEquivOfIso (eqToIso hB')).toRingEquiv.isLocalRing
    obtain ⟨φ, hφ⟩ := Grassmannian.exists_hom_of_isTrivialModification hH hBtriv hu hsqr
      (eqToHom hB'.symm) fun q => by
        rw [hpts', ← Category.assoc, ← PuncturedDiscData.testHom_comp, eqToHom_trans, eqToHom_refl,
          PuncturedDiscData.testHom_id, Category.id_comp]
        exact congrArg c.obj.point.chain.points (Subsingleton.elim q 0)
    exact hG.comp_mapOver (isMapOver_of_hom φ hB'.symm hφ)
  -- the points, edges and triangles over the constant algebra
  let R := algebraVertex S
  have hA : A = reducedAlgebraOf R := algebra_classicalPointAt_eq hy
  have hYa : Y.chain.algebra = reducedAlgebraOf R := (congrArg (fun C => C.algebra) hY).trans hA
  have hZa : Z.chain.algebra = reducedAlgebraOf R := (congrArg (fun C => C.algebra) hZ).trans hA
  obtain ⟨hZW, hnmap⟩ := map_eqToHom_of_isMapOver hn
  have hWa : W.chain.algebra = reducedAlgebraOf R := hZW.symm.trans hZa
  have hYop : Y.chain.operation = stepsOperation.{u} 2 := congrArg (fun C => C.operation) hY
  have hZop : Z.chain.operation = stepsOperation.{u} 1 := congrArg (fun C => C.operation) hZ
  obtain ⟨a, ha, haR, hax⟩ := exists_spacePoint R Y hYa
  obtain ⟨b, hb, hbR, hbx⟩ := exists_spacePoint R Z hZa
  obtain ⟨z, hz, hzR, -⟩ := exists_spacePoint R W hWa
  obtain ⟨_, hm₁map⟩ := map_eqToHom_of_isMapOver hm₁
  obtain ⟨_, hm₂map⟩ := map_eqToHom_of_isMapOver hm₂
  obtain ⟨_, hmnmap⟩ := map_eqToHom_of_isMapOver (hm₁.comp hn)
  obtain ⟨ρ, hρ, hρR, hρx⟩ := exists_spaceEdge R hYa hZa m₁ hm₁map ha haR hb hbR
  obtain ⟨ρ', hρ', hρ'R, hρ'x⟩ := exists_spaceEdge R hYa hZa m₂ hm₂map ha haR hb hbR
  obtain ⟨ρz, hρz, hρzR, -⟩ := exists_spaceEdge R hYa hWa (m₁ ≫ n) hmnmap ha haR hz hzR
  obtain ⟨t, htc, htR, htx⟩ := exists_spaceTriangle R hYa m₁ n hm₁ hn
  obtain ⟨t', htc', htR', htx'⟩ := exists_spaceTriangle R hYa m₂ n hm₂ hn
  let V := dgPointsOver (automorphicPoints.toAlgebras k H X)
  have side : ∀ (i : Fin 3) {T : V _⦋2⦌}
      {c₂ : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 2}
      (_ : chainsOf T = c₂)
      (_ : algebrasOf T = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R)),
      chainsOf (V.δ i T) = (nerve _).δ i c₂ ∧ algebrasOf (V.δ i T) = (DGAlgebra k).σ 0 R := by
    intro i T c₂ hT hTR
    refine ⟨(chainsOf_δ T i).trans (congrArg _ hT),
      (SSet.δ_naturality_apply _ i T).trans ((congrArg _ hTR).trans ?_)⟩
    fin_cases i
    · exact (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        (congrArg _ (SSet.δ_comp_σ_self_apply 0 R))
    · exact SSet.δ_comp_σ_self_apply 1 _
    · exact SSet.δ_comp_σ_succ_apply 1 _
  have eqSide : ∀ {u w : V _⦋1⦌} {f : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1},
      chainsOf u = f ∧ algebrasOf u = (DGAlgebra k).σ 0 R → chainsOf w = f →
        algebrasOf w = (DGAlgebra k).σ 0 R → u = w := fun h hw hwR =>
    eq_of_chains_algebra (h.1.trans hw.symm) (h.2.trans hwR.symm)
  have h2 : V.δ 2 t = ρ.edge :=
    eqSide (side 2 htc htR) (hρ.trans (nerve.δ₂_mk₂_eq m₁ n).symm) hρR
  have h2' : V.δ 2 t' = ρ'.edge :=
    eqSide (side 2 htc' htR') (hρ'.trans (nerve.δ₂_mk₂_eq m₂ n).symm) hρ'R
  have h1 : V.δ 1 t = ρz.edge :=
    eqSide (side 1 htc htR) (hρz.trans (nerve.δ₁_mk₂_eq m₁ n).symm) hρzR
  have h1' : V.δ 1 t' = ρz.edge :=
    eqSide (side 1 htc' htR') (hρz.trans
      ((congrArg ComposableArrows.mk₁ hmn).trans (nerve.δ₁_mk₂_eq m₂ n).symm)) hρzR
  have h0 : V.δ 0 t' = V.δ 0 t :=
    eqSide (side 0 htc' htR') ((side 0 htc htR).1.trans
      ((nerve.δ₀_mk₂_eq m₁ n).trans (nerve.δ₀_mk₂_eq m₂ n).symm)) (side 0 htc htR).2
  have hb₁ : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
      (Translations.stepsOperation.{u} 1) := hbx.trans (congrArg ComposableArrows.mk₀ hZop)
  have hsrc : V.δ 1 (V.δ 0 t) = b := by
    rw [← ρ.tgt_eq, ← h2]
    exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).symm
  refine ⟨a, z, b, b, ρz, ρ, ρ', SSet.Edge.id b, t, t', V.σ 0 (V.δ 0 t),
    hax.trans (congrArg _ (hYop.trans toOperation_leftSteps.symm)),
    hax.trans (congrArg _ (hYop.trans toOperation_rightSteps.symm)), hb₁, Y, Z, ha, haR,
    fun i => key hY i, hρzR.trans (congrArg _ haR.symm), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hb, hb,
    hbR, hbR, fun i => key hZ i⟩
  · exact
      { operation_b := hb₁
        operation_ρ := hρx.trans
          ((mk₁_operation_of_isMapOver hm₁).trans mk₁_dropFirst_leftSteps.symm)
        algebra_ρ := hρR.trans (congrArg _ haR.symm)
        operation_t := htx.trans
          (mk₂_eq_mk₂ mk₁_dropFirst_leftSteps.symm mk₁_toLast_leftSteps.symm)
        first_side := h2
        long_side := h1
        algebra_t := htR.trans (congrArg (fun R => (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R))
          haR.symm) }
  · exact
      { operation_b := hb₁
        operation_ρ := hρ'x.trans
          ((mk₁_operation_of_isMapOver hm₂).trans mk₁_dropFirst_rightSteps.symm)
        algebra_ρ := hρ'R.trans (congrArg _ haR.symm)
        operation_t := htx'.trans
          (mk₂_eq_mk₂ mk₁_dropFirst_rightSteps.symm mk₁_toLast_rightSteps.symm)
        first_side := h2'
        long_side := h1'
        algebra_t := htR'.trans (congrArg (fun R => (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 R))
          haR.symm) }
  · rw [SSet.σ_naturality_apply, SSet.δ_naturality_apply,
      show (spaceOperations k H X).app _ t = _ from htx, nerve.δ₀_mk₂_eq]
    exact σ₀_mk₁ rfl _
  · rw [show algebrasOf (V.σ 0 (V.δ 0 t)) = (DGAlgebra k).σ 0 (algebrasOf (V.δ 0 t)) from
      SSet.σ_naturality_apply _ _ _, (side 0 htc htR).2, haR]
    exact SSet.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl R
  · refine (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans ?_
    exact congrArg (V.σ 0) hsrc
  · exact (SSet.δ_comp_σ_succ_apply (0 : Fin 2) _).trans h0.symm
  · exact SSet.δ_comp_σ_self_apply (0 : Fin 2) _

end LanglandsTheory.UnitAssociative

end
