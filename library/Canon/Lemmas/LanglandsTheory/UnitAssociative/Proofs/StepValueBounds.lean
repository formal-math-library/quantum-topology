import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitBounds

/-!
# The bound at a step

For a section of the crystals on the local spaces that is perverse on the Grassmannian and the
delta crystal at the unit, the leaf at a step of a field point over the convolution of steps has
no homology above `-⟨2ρ, l⟩` when, after an isomorphism of chains, the step is of shape `l`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.IsStep.algebra_eq`: a step has the algebra of its chain;
* `LanglandsTheory.UnitAssociative.homologyVanishes_leaf_of_twoRho_lt`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet DerivedGeometry
  DerivedGeometry.Koszul InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.Hecke (IsMapOver)

namespace LanglandsTheory.UnitAssociative

section Algebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {p : ℕ}

/-- A step has the algebra of the chain of steps. -/
theorem IsStep.algebra_eq {i : Fin (p + 1)} {Y P : RootedChainPoint.{u, u + 1} k H X}
    (h : IsStep i Y P) : P.chain.algebra = Y.chain.algebra := by
  obtain ⟨Q, S, l, m, g, ⟨-, -, hl, -⟩, ⟨-, -, hm, -⟩, ⟨-, -, hg, -⟩⟩ := h
  exact hg.symm.trans (hm.trans hl.symm)

end Algebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {p : ℕ} (i : Fin (p + 1))
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : HopfAlgebra.IsReductive k H) {T : HopfAlgebra.BorelTorus k H Λ}
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
  (hinert : ∀ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
  (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit T M hM x)

include hR hR' hH hFM hinert hperverse hdelta in
/-- **The leaf at a step of shape `l` of a field point has no homology above `-⟨2ρ, l⟩`**: the step
may be read on any chain isomorphic over the operation to that of the point. -/
theorem homologyVanishes_leaf_of_twoRho_lt
    (P : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := p)) stepsWhole)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    (hP : algebrasOf P.val = algebraVertex R)
    {Y Y' : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf P.val = ComposableArrows.mk₀ Y)
    (y : Y' ⟶ Y) (hy : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (stepsOperation.{u} p)) (RootedChainPoint.Hom.chain y).map) y)
    (hiso : IsIso (RootedChainPoint.Hom.chain y).map)
    {G : (grassmannianGerbe k H X 0).obj} (hstep : IsStep i Y' G.obj.point)
    {l : Λ →+ ℤ} (hl : T.IsDominant l) (hshape : HasPositionShape G.obj T l)
    (c : Fin (stepsWhole.{u} (p := p)).leaves.card)
    (hc : (stepsWhole.{u} (p := p)).leaves.orderEmbOfFin rfl c = i)
    {n : ℤ} (hn : -(l T.twoRho) < n) :
    ((vertexTuple ((sectionAt F hF (stepsChain.{u} (p := p))).app _ P.point)).obj
      (leafPosition (isCorrespondenceSection_sectionAt F hF _) P c)).HomologyVanishes n := by
  let V := grassmannianGerbe k H X 0
  have hG : G.obj.point.chain.algebra = Y'.chain.algebra := hstep.algebra_eq
  let φ := (RootedChainPoint.Hom.chain y).map
  -- the step over the algebra of the point
  obtain ⟨G', ψ, hψ⟩ := V.exists_lift G (eqToHom hG ≫ φ : V.p.obj G ⟶ Y.chain.algebra)
  have hG' : G'.obj.point.chain.algebra = Y.chain.algebra :=
    @IsHomLift.codomain_eq _ _ _ _ V.p _ _ _ _ _ ψ hψ
  have hψm : ψ.hom.hom.chain.map = (eqToHom hG ≫ φ) ≫ eqToHom hG'.symm :=
    (@IsHomLift.fac' _ _ _ _ V.p _ _ _ _ _ ψ hψ).trans (Category.id_comp _)
  have hf : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (identity (FactorisationColour.whole 0 true))) φ) ψ.hom.hom := by
    refine IsHomLift.of_fac' _ _ _ (Prod.ext G.obj.operation_eq hG)
      (Prod.ext G'.obj.operation_eq hG') (Prod.ext ?_ ?_)
    · refine ψ.hom.operation_eq.trans ?_
      simp
      rfl
    · refine hψm.trans ?_
      simp
      rfl
  have hstep' : IsStep i Y G'.obj.point := hstep.baseChange hR hR' φ hy hf
  -- a point of the Grassmannian over the algebra of the point of the steps
  obtain ⟨A, hA, hA', -⟩ := exists_chain_of_spacePoint P.val
  obtain rfl : A = Y := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hA.symm.trans hY)
  obtain ⟨z, hz, hzd, hzc⟩ := exists_grassmannianPoint X (algebrasOf P.val) G' (hG'.trans hA')
  have hzR := hz.trans hP
  obtain ⟨θ, -, -⟩ := V.existsUnique_factor ψ (𝟙 G)
    (eqToHom hG' ≫ inv φ ≫ eqToHom hG.symm) <| by
      rw [show V.p.map ψ = (eqToHom hG ≫ φ) ≫ eqToHom hG'.symm from hψm, V.p.map_id]
      have key : ∀ {A B C D : CommAlgCat.{u} k} (e : A = B) (f : B ⟶ C) [IsIso f] (e' : D = C),
          ((eqToHom e ≫ f) ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ inv f ≫ eqToHom e.symm = 𝟙 A := by
        intro A B C D e f _ e'
        subst e e'
        simp
      exact key hG φ hG'
  have hfield : IsField (V.p.obj G') := hzc ▸ isField_classicalPointAt hRf hzR
  have hfield' : IsField (V.p.obj G) :=
    ((CommAlgCat.algEquivOfIso (eqToIso hG ≪≫ asIso φ ≪≫ eqToIso hG'.symm)).toMulEquiv).isField
      hfield
  have hval := forall_homologyVanishes_of_twoRho_lt hH hperverse hdelta hRf hzR
    (eqToHom hzc ≫ θ) hfield' hl hshape hn
  have hcard : 0 < (vertexTuple
      (Prestack.sectionValue _ (grassmannianRestriction M hM) z)).index.card := by
    change 0 < (tupleOf _).index.card
    rw [tupleOf_sectionValue]
    exact (Prestack.exists_valueTuple_eq (grassmannianRestriction M hM) hzR).choose_spec ▸
      Nat.one_pos
  refine (homologyVanishes_leaf_iff_of_isStep i F hF hFM hinert P hY hz
    (by rw [hzd]; exact hstep') c hc ⟨0, hcard⟩ n).2 ?_
  refine LanglandsTheory.homologyVanishes_level_iff.2 ?_
  have := hval
  rw [← tupleOf_sectionValue] at this
  exact this _

end LanglandsTheory.UnitAssociative

end
