import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionValues
import Canon.Lemmas.LanglandsTheory.Translations.Coordinates
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.LocalChainFibration
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Classes at translation points

A point of the Grassmannian of one point of the shape of `l` has, over an algebraically closed
field, the chain with roots of the translation point by `l` at its label.  So homology of the values
of a sheaf at a field point of that shape is seen at such a translation point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_translationGrassmannianPoint`: translation points as
  points of the Grassmannian;
* `LanglandsTheory.UnitAssociative.exists_translationClass`: the reduction.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral AlgebraicGeometry
  CartesianMonoidalCategory
open FactorisationOperation LanglandsTheory.Translations

open scoped MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **A chain with one step over a field has roots.** -/
theorem exists_rootedChainPoint_of_isField (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    [Subsingleton (Fin C.operation.src.index.card)] (hC : IsField C.algebra) :
    ∃ B : RootedChainPoint.{u, u + 1} k H X, B.chain = C := by
  let _ : Field C.algebra := hC.toField
  have hno : ∀ {D₁ D₂ D₃ : RootSet C.operation}, RootSet.IsSplit D₁ D₂ D₃ → False :=
    fun {D₁ D₂ _} h => by
      obtain ⟨a, ha⟩ := D₁.nonempty
      obtain ⟨b, hb⟩ := D₂.nonempty
      exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim b a ▸ hb)
  have hinv := invertible_runDet_chainPoint hH C
  have he : ∀ D, Nonempty (C.RunDet D ≃ₗ[C.algebra] C.algebra) := fun D =>
    Module.Invertible.free_iff_linearEquiv.1 (by have := hinv D; infer_instance)
  let e := fun D => (he D).some
  let sq : ∀ D, C.SquareMap D (ModuleCat.of C.algebra C.algebra) := fun D =>
    (e D).symm.toLinearMap.comp (TensorProduct.lid C.algebra C.algebra).toLinearMap
  exact ⟨{ chain := C
           root := fun _ => ModuleCat.of C.algebra C.algebra
           invertible := fun _ => inferInstanceAs (Module.Invertible C.algebra C.algebra)
           square := sq
           square_bijective := fun D => (e D).symm.bijective.comp
             (TensorProduct.lid C.algebra C.algebra).bijective
           mul := fun h => (hno h).elim
           mul_bijective := fun h => (hno h).elim
           square_mul := fun h => (hno h).elim
           mul_mul := fun h _ _ _ => (hno h).elim
           mul_swap := fun h _ => (hno h).elim }, rfl⟩

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

include hH in
/-- **The translation point by `l` at a coordinate is a point of the Grassmannian** of the shape
of `l`. -/
theorem exists_translationGrassmannianPoint (hR : IsField R)
    {ϖ : discRing ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ => x) : Type u)ˣ}
    (hϖ : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ => x).tuple i =
        Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ => x).puncturedLabels).hom ϖ) :
    ∃ A : RootedGrassmannianPoint k H X 0,
      A.point.chain = (translationPoint (p := 0) P v l).1 ∧ HasPositionShape A P l ∧
        ∃ h : R = A.point.chain.algebra,
          ∀ i, A.point.chain.points i = testHom (eqToHom h) ≫ x := by
  have : Subsingleton (Fin (translationPoint (p := 0) P v l).1.operation.src.index.card) :=
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨⟨C, root, inv, sq, hsq, mul, hmul, hsm, hmm, hms⟩, hB⟩ :=
    exists_rootedChainPoint_of_isField hH (translationPoint (p := 0) P v l).1 hR
  change C = _ at hB
  subst hB
  let B : RootedChainPoint.{u, u + 1} k H X :=
    ⟨(translationPoint (p := 0) P v l).1, root, inv, sq, hsq, mul, hmul, hsm, hmm, hms⟩
  have hop : B.chain.operation = identity (FactorisationColour.whole 0 true) := rfl
  have hh : (FactorisationOperation.colour B.chain.operation).isHecke = true := rfl
  let n₀ : ChainNode B.chain.operation := (ChainPoint.startNode hh).around Set.univ
  let n₁ : ChainNode B.chain.operation := (ChainPoint.endNode hh).around Set.univ
  let N : ChainNode B.chain.operation := (ChainPoint.endNode hh).offPoints Set.univ
  let fr : testScheme (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn Set.univ)) ⟶
      (B.chain.torsor n₀).tot :=
    Translations.unitSectionAt (G := hopfGroup k H) (x := x) n₀
  have hfr : fr ≫ (B.chain.torsor n₀).proj = 𝟙 _ := lift_fst _ _
  let s : testScheme (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn Set.univ)) ⟶
      (B.chain.torsor n₁).tot :=
    Translations.unitSectionAt (G := hopfGroup k H) (x := x) n₁
  have hs : s ≫ (B.chain.torsor n₁).proj = 𝟙 _ := lift_fst _ _
  let A : RootedGrassmannianPoint k H X 0 := ⟨B, hop, fr, hfr⟩
  refine ⟨A, rfl, ⟨s, hs, 1, ϖ, v, hϖ, hv, ?_⟩, rfl, fun _ => eq_testHom_id_comp⟩
  have h₀ : n₀ ≤ N := A.startNode_le_offNode
  have h₁ : n₁ ≤ N := (ChainPoint.endNode hh).around_le_offPoints _
  have hmove := isMove_cocharacterLoops P (hρ := isHecke_outputPart.{u} 0) (x := x)
    (l := fun _ => l) (v := v) (n := n₀) (m := n₁) (N := N) h₀ h₁ subset_rfl (lift_fst _ _)
    (lift_fst _ _)
  have hend : n₁.inputs = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  have hv' : Units.map (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom (disjoint_point x)
      (Translations.offNode_le (isHecke_outputPart.{u} 0)
        (subset_rfl : A.offNode.support ⊆ _)))).hom.toRingHom.toMonoidHom v = v := by
    refine Units.ext ?_
    have e : ChainNode.discHom (disjoint_point x)
        (Translations.offNode_le (isHecke_outputPart.{u} 0)
          (subset_rfl : A.offNode.support ⊆ _)) =
          𝟙 _ :=
      PuncturedDiscData.Hom.ext rfl
    exact (congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e).trans
      (by rw [CategoryTheory.Functor.map_id]; rfl)
  have hsum : stepsSum (fun _ => l) n₁.inputs - stepsSum (fun _ => l) n₀.inputs = l := by
    rw [hend, stepsSum_univ, show n₀.inputs = ∅ from rfl, stepsSum_empty, sub_zero]
    exact Fin.sum_univ_one _
  rw [MonObj.comp_one, one_mul]
  exact Eq.mp (congrArg (ChainMoves.IsMove _ _ _ _)
    ((congrArg (GrassmannianPoint.cocharacterPoint P _) hv').trans
      (congrArg (fun d => GrassmannianPoint.cocharacterPoint P d v) hsum))) hmove

variable (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))

include hH in
/-- **A class at a field point of the shape of `l` gives one at a translation point by `l`**, over
an algebraically closed field. -/
theorem exists_translationClass {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c)) (hs : HasPositionShape c.obj P l) {q : ℤ}
    (hne : ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes q) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌)
      (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L)
      (_ : CommAlgCat.of k L ≅ reducedComponents S),
      IsFieldAlgebra S ∧ (Prestack.dgPoints.algebra _).app _ y' = algebraVertex S ∧
      (¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y').obj i
        ).toDGModule.HomologyVanishes q) ∧
      ∃ (ϖ : discRing ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ =>
          (ClassicalPrestack.classicalPointAt y').obj.point.chain.points 0).tuple)
        (v : (PuncturedDiscData.functionsFunctor.obj
          ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ =>
            (ClassicalPrestack.classicalPointAt y').obj.point.chain.points 0) : Type u)ˣ),
        (∀ i, pointDiscIdeal ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ =>
          (ClassicalPrestack.classicalPointAt y').obj.point.chain.points 0).tuple i =
            Ideal.span {ϖ}) ∧
        v.val = (toPuncturedAt ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ =>
          (ClassicalPrestack.classicalPointAt y').obj.point.chain.points 0).tuple
          ((Translations.offNode (isHecke_outputPart.{u} 0)).disc fun _ =>
            (ClassicalPrestack.classicalPointAt y').obj.point.chain.points 0).puncturedLabels).hom
              ϖ ∧
        ∃ (A : RootedGrassmannianPoint k H X 0)
          (_ : A.point.chain = (translationPoint (p := 0) P v l).1)
          (φ : (ClassicalPrestack.classicalPointAt y').obj.point ≅ A.point)
          (e : (RootedChainPoint.toBase k H X).obj
              (ClassicalPrestack.classicalPointAt y').obj.point =
            (RootedChainPoint.toBase k H X).obj A.point),
          HasPositionShape A P l ∧ (RootedChainPoint.toBase k H X).map φ.hom = eqToHom e := by
  let G := grassmannianGerbe k H X 0
  let _ : Field (G.p.obj c) := hc.toField
  let Ω := AlgebraicClosure (G.p.obj c : Type u)
  let f : G.p.obj c →ₐ[k] Ω := IsScalarTower.toAlgHom k (G.p.obj c : Type u) Ω
  obtain ⟨S, ε, z, -, d, -, ψ, -, e, -, hS, hz, -, -, -⟩ :=
    exists_common_fieldExtension hy hy m m Ω f f
  refine ⟨S, z, Ω, inferInstance, inferInstance, inferInstance, ε, hS, hz, fun h =>
    hne ((forall_homologyVanishes_iff_of_fieldEdge (grassmannianRestriction M hM) d hy hz hR hS
      q).2 h), ?_⟩
  let b := ClassicalPrestack.classicalPointAt z
  let x := b.obj.point.chain.points 0
  have hsb : HasPositionShape b.obj P l := hasPositionShape_of_hom ψ.hom hs
  let i : CommAlgCat.of k Ω ≅ b.obj.point.chain.algebra := ε ≪≫ eqToIso e
  let w : Ω ≃ₐ[k] b.obj.point.chain.algebra := CommAlgCat.algEquivOfIso i
  have hb : IsField b.obj.point.chain.algebra := w.symm.toMulEquiv.isField (Field.toIsField Ω)
  let _ : Field b.obj.point.chain.algebra := hb.toField
  obtain ⟨g, hg, hcoord⟩ := exists_coordinateUnit (isHecke_outputPart.{u} 0) x ⊥
  obtain ⟨ϖ, v, hϖ, hv⟩ := hcoord _ (𝟙 _) x eq_testHom_id_comp
    (isUnit_iff_ne_zero.2 fun h => hg (Ideal.mem_bot.2 h))
  obtain ⟨A, hA, hsA, halg, hpA⟩ :=
    exists_translationGrassmannianPoint (P := P) (l := l) hH hb hϖ hv
  refine ⟨ϖ, v, hϖ, hv, A, hA, ?_⟩
  have : IsLocalRing b.obj.point.chain.algebra := inferInstance
  have : IsLocalRing A.point.chain.algebra := halg ▸ this
  have hsq : ∀ t : A.point.chain.algebra, IsUnit t → IsSquare t := by
    rw [← halg]
    intro t _
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (w.symm t)
    exact ⟨w r, w.symm.injective (by rw [map_mul, w.symm_apply_apply, hr])⟩
  have hp : ∀ j, A.point.chain.points j = testHom (eqToHom halg) ≫ b.obj.point.chain.points
      (labelMap (eqToHom (b.obj.operation_eq.trans A.operation_eq.symm)) j) := fun j => by
    have := subsingleton_label b.obj
    rw [Subsingleton.elim (labelMap _ j) 0]
    exact hpA j
  obtain ⟨φ, ho, hm⟩ := exists_rootedHom_of_hasPositionShape hH hsq (eqToHom halg) hp hsb hsA
  have he : (RootedChainPoint.toBase k H X).obj b.obj.point =
      (RootedChainPoint.toBase k H X).obj A.point :=
    Prod.ext (b.obj.operation_eq.trans A.operation_eq.symm) halg
  have hφ : (RootedChainPoint.toBase k H X).map φ = eqToHom he :=
    Prod.ext (by rw [eqToHom_fst]; exact ho) (by rw [eqToHom_snd]; exact hm)
  have hfac := fun {a b c : RootedChainPoint.{u, u + 1} k H X} (m : a ⟶ b) (n : a ⟶ c)
      (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c) h =>
    rootedChainPoint_existsUnique_factor_toBase (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
      m n w h
  obtain ⟨χ, ⟨hχ, hφχ⟩, -⟩ := hfac φ (𝟙 _) (eqToHom he.symm) (by simp [hφ])
  refine ⟨⟨φ, χ, hφχ, ?_⟩, he, hsA, hφ⟩
  exact (hfac φ φ (𝟙 _) (Category.comp_id _)).unique
    ⟨by simp [hχ, hφ], by rw [← Category.assoc, hφχ, Category.id_comp]⟩
    ⟨CategoryTheory.Functor.map_id _ _, Category.comp_id _⟩

end LanglandsTheory.UnitAssociative

end
