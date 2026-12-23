import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.FrameCover
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepSection
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepValueBounds
import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.UnitLocusSupport

/-!
# Steps off the unit locus

If the first of two steps of a chain over a field is not trivial, it becomes, after an extension
of the field, a point of the Grassmannian, and that point avoids the unit locus.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.mem_offUnit_of_isStep`: such a step avoids the unit locus;
* `LanglandsTheory.UnitAssociative.exists_fieldExtension_isStep`: extensions with a step.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsSpectral DerivedGeometry
open LanglandsTheory.Translations (stepsOperation)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The map of operations of a morphism over an identity. -/
theorem operation_of_isHomLift {A B : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ B}
    {ρ : FactorisationOperation.{u + 1}} {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (h : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom (𝟙 ρ) φ) f) :
    ∃ (e : A.chain.operation = ρ) (e' : B.chain.operation = ρ) (a : A.chain.algebra = R)
      (b : B.chain.algebra = S),
      (RootedChainPoint.Hom.chain f).operation = eqToHom (e.trans e'.symm) ∧
        (RootedChainPoint.Hom.chain f).map = eqToHom a ≫ φ ≫ eqToHom b.symm := by
  have h₀ := @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ h
  have h₁ := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ h
  have hm := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ h
  refine ⟨congrArg Prod.fst h₀, congrArg Prod.fst h₁, congrArg Prod.snd h₀, congrArg Prod.snd h₁,
    (congrArg Prod.fst hm).trans ?_, (congrArg Prod.snd hm).trans ?_⟩
  · rw [prod_comp, prod_comp, eqToHom_fst, eqToHom_fst]
    simp
    rfl
  · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
    rfl

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hR hR' in
/-- **A first step avoids the unit locus where the first step is not trivial.** -/
theorem mem_offUnit_of_isStep
    {Y : RootedChainPoint.{u, u + 1} k H X} (e : stepsOperation.{u} 1 = Y.chain.operation)
    (hY : IsField Y.chain.algebra) (h : ¬ FirstStepExtends Y.chain e)
    {G : (grassmannianGerbe k H X 0).obj} (hstep : IsStep (0 : Fin 2) Y G.obj.point) :
    G ∈ UnitSupport.offUnit := by
  intro b m hb hmem
  have hG : G.obj.point.chain.algebra = Y.chain.algebra := hstep.algebra_eq
  let φ : Y.chain.algebra ⟶ b.obj.point.chain.algebra :=
    eqToHom hG.symm ≫ (RootedChainPoint.Hom.chain m.hom.hom).map
  obtain ⟨Y', y, hy⟩ := exists_baseChange hR (ρ := stepsOperation.{u} 1) (a := Y)
    (Prod.ext e.symm rfl) φ
  have hf : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (identity (FactorisationColour.whole 0 true))) φ) m.hom.hom := by
    refine IsHomLift.of_fac' _ _ _ (Prod.ext G.obj.operation_eq hG)
      (Prod.ext b.obj.operation_eq rfl) (Prod.ext ?_ ?_)
    · refine m.hom.operation_eq.trans ?_
      simp
      rfl
    · simp [φ]
      rfl
  obtain ⟨_, e', _, hb', hop, hmap⟩ := operation_of_isHomLift hy
  refine h (FirstStepExtends.of_injective (RootedChainPoint.Hom.chain y)
    (e' := e'.symm) hop ?_ (firstStepExtends_of_isStep hmem (hstep.baseChange hR hR' φ hy hf) _))
  rw [hmap]
  have : Nontrivial b.obj.point.chain.algebra := hb
  let _ : Field Y.chain.algebra := hY.toField
  have key : ∀ {A A' B B' : CommAlgCat.{u} k} (i : A = A') (f : A' ⟶ B) (j : B = B'),
      Function.Injective f.hom → Function.Injective (eqToHom i ≫ f ≫ eqToHom j).hom := by
    rintro A A' B B' rfl f rfl hf
    simpa using hf
  exact key _ φ _ φ.hom.toRingHom.injective

include hR hR' in
/-- **Over an extension of a field a step is a point of the Grassmannian.** -/
theorem exists_fieldExtension_isStep (hH : HopfAlgebra.IsReductive k H)
    {Y : RootedChainPoint.{u, u + 1} k H X} (e : Y.chain.operation = stepsOperation.{u} 1)
    (hY : IsField Y.chain.algebra) (i : Fin 2) :
    ∃ (K : CommAlgCat.{u} k) (φ : Y.chain.algebra ⟶ K), IsField K ∧
      ∀ {K' : CommAlgCat.{u} k} (κ : K ⟶ K') (Y' : RootedChainPoint.{u, u + 1} k H X) (y : Y ⟶ Y'),
        (RootedChainPoint.toBase k H X).IsHomLift
          (Prod.mkHom (𝟙 (stepsOperation.{u} 1)) (φ ≫ κ)) y →
          ∃ G : (grassmannianGerbe k H X 0).obj, IsStep i Y' G.obj.point := by
  obtain ⟨P, hP, hop, hal⟩ := exists_isStep hR (invertible_runDet_chainPoint (X := X) hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') i e
  obtain ⟨W, ι, -, hsurj, G, m, hm, hW, hmap⟩ :=
    exists_grassmannianPoint_after_smooth_cover hH P hop
  have : Nontrivial W := by
    have hP' : IsField P.chain.algebra := hal ▸ hY
    let _ : Field P.chain.algebra := hP'.toField
    obtain ⟨p, -⟩ := hsurj ⟨⊥, Ideal.isPrime_bot⟩
    exact ⟨⟨0, 1, fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ p.1.zero_mem))⟩⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal W
  let K : CommAlgCat.{u} k := CommAlgCat.of k (W ⧸ I)
  let π : W ⟶ K := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let φ : Y.chain.algebra ⟶ K := eqToHom hal.symm ≫ ι ≫ π
  refine ⟨K, φ, (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).1 hI,
    fun {K'} κ Y' y hy => ?_⟩
  obtain ⟨G', ψ, hψ⟩ := (grassmannianGerbe k H X 0).exists_lift G
    (eqToHom hW ≫ π ≫ κ : (grassmannianGerbe k H X 0).p.obj G ⟶ K')
  have hG' : G'.obj.point.chain.algebra = K' :=
    @IsHomLift.codomain_eq _ _ _ _ (grassmannianGerbe k H X 0).p _ _ _ _ _ ψ hψ
  have hψm : ψ.hom.hom.chain.map = (eqToHom hW ≫ π ≫ κ) ≫ eqToHom hG'.symm :=
    (@IsHomLift.fac' _ _ _ _ (grassmannianGerbe k H X 0).p _ _ _ _ _ ψ hψ).trans
      (Category.id_comp _)
  refine ⟨G', hP.baseChange hR hR' (φ ≫ κ) hy (f := m ≫ ψ.hom.hom) ?_⟩
  refine IsHomLift.of_fac' _ _ _ (Prod.ext hop hal) (Prod.ext G'.obj.operation_eq hG') ?_
  rw [Functor.map_comp]
  refine Prod.ext ?_ ?_
  · change (RootedChainPoint.Hom.chain m).operation ≫ ψ.hom.hom.chain.operation = _
    rw [hm, ψ.hom.operation_eq]
    simp
    rfl
  · change (RootedChainPoint.Hom.chain m).map ≫ ψ.hom.hom.chain.map = _
    rw [hψm]
    simp [φ]
    have key : ∀ {A B : CommAlgCat.{u} k} (e : A = A) (f : A ⟶ B), f = eqToHom e ≫ f := by
      intro A B e f
      simp
    rw [reassoc_of% hmap]
    exact key rfl _

end LanglandsTheory.UnitAssociative

end
