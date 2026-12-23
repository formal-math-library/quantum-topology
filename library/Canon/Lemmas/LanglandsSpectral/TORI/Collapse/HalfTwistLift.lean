import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.LanglandsStatement.ZeroSatakeFixtures
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.GluedSection
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.KeptVertices

/-!
# Sheaves that are zero off the colours are half-twisted on the curve

A loop that changes the signs of the roots of a chain lies over parts whose outputs are the module,
so it acts by negation on sheaves that are zero there.

## Main results

* `LanglandsSpectral.not_isKeptPart_of_isGlobalNegationLoop`
* `LanglandsSpectral.mem_globalAutomorphicFamily_of_eq_zero`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsSpectral

/-- A degenerate edge of zero modules is negation. -/
theorem isNegationEdge_zeroTuples {k : Type u} [Field k] [CharZero k]
    (b : (DGAlgebra k ⊗ NFin.{u + 1}) _⦋1⦌)
    (hb : b = (DGAlgebra k ⊗ NFin.{u + 1}).σ 0 ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 b)) :
    Prestack.IsNegationEdge ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 b).1
      ((zeroTuples k).app _ ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 b))
      ((zeroTuples k).app _ b) := by
  let v := (zeroTuples k).app _ ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 b)
  have hm : (zeroTuples k).app _ b = (moduleFamily k).σ 0 v :=
    (congrArg ((zeroTuples k).app _) hb).trans
      (NatTrans.naturality_apply (zeroTuples k) (SimplexCategory.σ 0).op _)
  refine ⟨(moduleFamily k).σ 0 ((moduleFamily k).σ 0 v), ?_, ?_, ?_, ?_⟩
  · refine (DerivedGeometry.Mod _).map _ ((DerivedGeometry.Mod _).map _ ?_)
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    exact congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app (zeroTuples_proj k) _)
      ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 b))
  · refine (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans ?_
    exact (congrArg _ (SSet.δ_comp_σ_succ_apply 0 _)).trans hm.symm
  · exact (SSet.δ_comp_σ_succ_apply 0 _).trans
      (ZeroSatakeFixtures.negEdge_zeroTuples _).symm
  · exact SSet.δ_comp_σ_self_apply 0 _

/-- A section that is zero at an edge of degenerate base is negated there. -/
theorem isNegationEdge_of_eq_zero {k : Type u} [Field k] [CharZero k] {P : SSet.{u + 1}}
    (m : P ⟶ moduleFamily k) (b : P ⟶ DGAlgebra k ⊗ NFin.{u + 1}) (f : P ⟶ DGAlgebra k)
    (hf : b ≫ fst _ _ = f) (e : P _⦋1⦌) (hm : m.app _ e = (b ≫ zeroTuples k).app _ e)
    (hb : b.app _ e = (DGAlgebra k ⊗ NFin.{u + 1}).σ 0
      ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 (b.app _ e))) :
    Prestack.IsNegationEdge (f.app _ (P.δ 1 e)) (m.app _ (P.δ 1 e)) (m.app _ e) := by
  have h := isNegationEdge_zeroTuples (b.app _ e) hb
  have hR : ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 (b.app _ e)).1 = f.app _ (P.δ 1 e) := by
    subst hf
    exact (congrArg Prod.fst (NatTrans.naturality_apply b (SimplexCategory.δ 1).op e)).symm
  have hδ : (zeroTuples k).app _ ((DGAlgebra k ⊗ NFin.{u + 1}).δ 1 (b.app _ e)) =
      m.app _ (P.δ 1 e) :=
    (NatTrans.naturality_apply (zeroTuples k) (SimplexCategory.δ 1).op _).trans
      ((congrArg _ hm.symm).trans (NatTrans.naturality_apply m (SimplexCategory.δ 1).op e).symm)
  rw [hm]
  exact (congrArg₂ (fun R w => Prestack.IsNegationEdge R w ((zeroTuples k).app _ (b.app _ e)))
    hR hδ).mp h

/-- A restricted part has kept output when the part has. -/
theorem isKeptPart_partAt_restrict {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O']
    {π : O ⥤ FinPtd.{u + 1}} {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'}
    {ι : PositionEmbedding Φ π π'} {W : SSet.{u + 1}} {ω : W ⟶ nerve (InfinityCat.Operation π)}
    {m n : ℕ} {σ : ComposableArrows O n} (τ : Fin (m + 1) →o Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (partPoints ω (σ.whiskerLeft τ.monotone.functor)).obj d) {j : Fin (d.unop.len + 1)}
    (h : IsKeptPart ι (partAt ω σ ((partPoints.restrict ω σ τ).app d x) j)) :
    IsKeptPart ι (partAt ω _ x j) :=
  (congrArg (IsKeptPart ι) (partAt_restrict ω σ τ x j)).mp h

/-- The base of an edge of constant part and algebra is degenerate. -/
theorem base_eq_σ {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W B : SSet.{u + 1}}
    (ω : W ⟶ nerve (InfinityCat.Operation π)) (β : W ⟶ B) {n : ℕ} (σ : ComposableArrows O n)
    (e : (partPoints ω σ) _⦋1⦌)
    (h₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e =
      (nerve (SubOperation π σ)).σ 0 ((nerve (SubOperation π σ)).δ 1
        ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e)))
    (h₂ : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫ β).app _ e =
      B.σ 0 (B.δ 1 ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫ β).app _ e))) :
    (partPoints.base ω β σ).app _ e = (B ⊗ NFin.{u + 1}).σ 0 ((B ⊗ NFin.{u + 1}).δ 1
      ((partPoints.base ω β σ).app _ e)) := by
  refine Prod.ext h₂ ?_
  refine (congrArg ((nerveMap (SubOperation.toFinPtd σ)).app _) h₁).trans ?_
  exact (NatTrans.naturality_apply (nerveMap (SubOperation.toFinPtd σ))
    (SimplexCategory.σ 0).op _).trans (congrArg ((NFin.{u + 1}).σ 0)
      (NatTrans.naturality_apply (nerveMap (SubOperation.toFinPtd σ))
        (SimplexCategory.δ 1).op _))

/-- A section that is zero at an edge of constant part and algebra is negated there. -/
theorem isNegationEdge_section {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)}
    [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
    (ω : W ⟶ nerve (InfinityCat.Operation π)) (β : W ⟶ DGAlgebra k) {n : ℕ}
    (σ : ComposableArrows O n) (s : partPoints ω σ ⟶ moduleFamily k) (e : (partPoints ω σ) _⦋1⦌)
    (h₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e =
      (nerve (SubOperation π σ)).σ 0 ((nerve (SubOperation π σ)).δ 1
        ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e)))
    (h₂ : β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e) =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1
        (β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e))))
    (hs : s.app _ e = (partPoints.base ω β σ ≫ zeroTuples k).app _ e) :
    Prestack.IsNegationEdge
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫ β).app _
        ((partPoints ω σ).δ 1 e))
      (s.app _ ((partPoints ω σ).δ 1 e)) (s.app _ e) :=
  isNegationEdge_of_eq_zero s (partPoints.base ω β σ) _ (lift_fst _ _) e hs
    (base_eq_σ ω β σ e h₁ h₂)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The output of a chain on the curve is no colour. -/
theorem root_notMem_range_of_left (A : RootedGlobalChain.{u, u + 1} L) :
    ((HeckeChain.toBase χ hχ).obj (Collage.left A)).1.root ∉
      Set.range (algebraEmbedding.toFun
        ((HeckeChain.toBase χ hχ).obj (Collage.left A)).1.tgt) := by
  rintro ⟨b, hb⟩
  have h' := congrArg Fin.val hb
  have hb' : (b : ℕ) < A.chain.operation.tgt.points.index.card := b.isLt
  change (b : ℕ) = A.chain.operation.tgt.points.index.card + A.chain.operation.tgt.scalars.card
    at h'
  omega

variable [CharZero k]

omit [CharZero k] in
/-- The parts of a loop that changes the signs of roots have no colour as output. -/
theorem not_isKeptPart_of_isGlobalNegationLoop {n : ℕ}
    (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    (e : (partPoints (globalOperations χ hχ) σ) _⦋1⦌)
    (he : IsGlobalNegationLoop χ hχ
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _ e))
    (j : Fin 2) : ¬ IsKeptPart algebraEmbedding (partAt (globalOperations χ hχ) σ e j) := by
  obtain ⟨-, -, A, f, -, hc⟩ := he
  let g := (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
    ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _ e)
  have hbase := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) (op ⦋1⦌)) g
  have hop : (globalAutomorphicPoints.toOperation χ hχ).app _ g =
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _ e) ⋙
        SubOperation.toOperation σ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := globalOperations χ hχ)) (op ⦋1⦌))
        e).symm
  have hz : ((globalAutomorphicPoints.toChains χ hχ).app _ g) ⋙ HeckeChain.toBase χ hχ ⋙
      CategoryTheory.Prod.fst _ _ = ((pullback.fst (nerveMap (SubOperation.toOperation σ))
        (globalOperations χ hχ)).app _ e) ⋙ SubOperation.toOperation σ :=
    (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.fst _ _) hbase).symm.trans hop
  have hj : ((HeckeChain.toBase χ hχ).obj (Collage.left A : HeckeChain χ hχ)).1 =
      (SubOperation.toOperation σ).obj (partAt (globalOperations χ hχ) σ e j) := by
    refine Eq.trans ?_ (congrArg (fun z => z.obj j) hz)
    refine congrArg (fun c : HeckeChain χ hχ => ((HeckeChain.toBase χ hχ).obj c).1) ?_
    refine Eq.trans ?_ (congrArg (fun z => z.obj j) hc).symm
    fin_cases j <;> rfl
  intro hk
  exact root_notMem_range_of_left χ hχ A ((congrArg (fun o : HeckeOperation.{u} =>
    o.root ∈ Set.range (algebraEmbedding.toFun o.tgt)) hj).mpr hk)

/-- **Sheaves that are zero off the colours are half-twisted** when their colours are. -/
theorem mem_globalAutomorphicFamily_of_eq_zero {d : SimplexCategoryᵒᵖ}
    (y : (globalHeckeSheaves χ hχ).obj d)
    (hy : ∀ d' (x : (partPoints (globalOperations χ hχ) y.1).obj d'),
      (∀ j, ¬ IsKeptPart algebraEmbedding (partAt (globalOperations χ hχ) y.1 x j)) →
        y.2.1.app d' x = (partPoints.base (globalOperations χ hχ)
          (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) y.1 ≫
            zeroTuples k).app d' x)
    (hc : (globalHeckeSheaves.keepColours χ hχ).app d y ∈ (automorphicFamily k H X).obj d) :
    y ∈ (globalAutomorphicFamily χ hχ).obj d := by
  intro v
  refine ⟨fun e he hloop => ?_, ?_⟩
  · let ω := globalOperations χ hχ
    let β := pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)
    let σ' := ((globalHeckeSheaves χ hχ).map v.op y).1
    have hres : partPoints.restrict ω y.1 v.toOrderHom ≫ partPoints.base ω β y.1 =
        partPoints.base ω β σ' := partPoints.restrict_base ω β y.1 _
    have hval : ((globalHeckeSheaves χ hχ).map v.op y).2.1.app _ e =
        (partPoints.base ω β σ' ≫ zeroTuples k).app _ e :=
      (hy _ ((partPoints.restrict ω y.1 v.toOrderHom).app _ e) fun j hk =>
          not_isKeptPart_of_isGlobalNegationLoop χ hχ σ' e hloop j
            (isKeptPart_partAt_restrict _ e hk)).trans
        (congrArg ((zeroTuples k).app _) (ConcreteCategory.congr_hom
          (NatTrans.congr_app hres (op ⦋1⦌)) e))
    exact isNegationEdge_section ω β σ' ((globalHeckeSheaves χ hχ).map v.op y).2.1 e he hloop.2.1
      hval
  · have key : ∀ (f : globalHeckeSheaves χ hχ ⟶ localHeckeSheaves k H X)
        (_ : IsHalfTwisted ((localHeckeSheaves k H X).map v.op (f.app d y))),
        IsHalfTwisted (f.app (op ⦋0⦌) ((globalHeckeSheaves χ hχ).map v.op y)) :=
      fun f h => (NatTrans.naturality_apply f v.op y).symm ▸ h
    exact key (globalHeckeSheaves.keepColours χ hχ) (hc v)

end LanglandsSpectral

end
