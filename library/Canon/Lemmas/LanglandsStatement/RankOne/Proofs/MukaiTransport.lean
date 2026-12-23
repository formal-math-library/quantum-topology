import Canon.Lemmas.ClassicalLanglands.Mukai.Equivalence
import Canon.Lemmas.DerivedGeometry.Proofs.SchemeStackFunctors
import Canon.Lemmas.InfinityCat.AdjunctionTransport

/-!
# Mukai's equivalence on the stacks of abelian varieties

Let `(B, P)` be dual to an abelian variety `A`.  The integral functor with kernel `P` from `D(B)`
to `D(A)` is an equivalence, as the opposite one followed by it is inversion and a shift.  Read
on the stacks of `A` and `B`, it says that the kernel functor of the Poincaré bundle from
`QCoh (F B)` to `QCoh (F A)` is an equivalence, for every choice of tensor product and of right
adjoint of pullback.

Original citation: Mukai, Duality between D(X) and D(X̂) with its application to Picard sheaves.
See more: Laumon, Transformation de Fourier généralisée, arXiv:alg-geom/9603004, Théorème (1.2.4)
(after Mukai, 1981); Bhatt, Abelian varieties (lecture notes, 2017); Stacks Project, Tag 0G0J.

## Main results

* `LanglandsStatement.exists_isEquivalence_integralFunctor_back`: the functor on schemes.
* `LanglandsStatement.exists_isEquivalence_mukai_stacks`: the functor on stacks.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry MonObj GrpObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsStatement

attribute [local instance] Scheme.quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]
  {E : SSet.{u + 1}}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))}

/-- The integral functor of the Poincaré bundle from the dual is an equivalence. -/
theorem exists_isEquivalence_integralFunctor_back
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    {P : RigidifiedLineBundle η[A.obj] B.obj} (hP : IsDualAbelianVariety A.obj B.obj P)
    (hT : P.IsTensorLaw) {g : ℕ} (hg : topologicalKrullDim A.obj.left = g) :
    ∃ (c : (Scheme.familyValue q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌)
      (Ψ : (Scheme.familyValue q B : SSet.{u + 1}) ⟶ Scheme.familyValue q A),
      Scheme.IsPlacedSheaf q L (X := A ⊗ B) P.bundle.1 0 c ∧
        Scheme.IsFamilyIntegral q (snd A B) (fst A B) c Ψ ∧ InfinityCat.IsEquivalence Ψ := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : ∀ V : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
      SSet.Quasicategory (Scheme.familyValue q V : SSet.{u + 1}) := h.quasicategory_derivedQCoh
  obtain ⟨Φ, Ψ, ⟨c₀, hc₀, -, hΨ⟩, hΦ, ⟨N, S, hN, ⟨c, hc, Tq, hTq, hS⟩, hinv⟩, -⟩ :=
    exists_integralFunctors_poincare h hP hT hg
  refine ⟨c₀, Ψ, hc₀, hΨ, hΦ.of_comp_left (InfinityCat.IsEquivalence.of_areNaturallyEquivalent ?_
    hinv.areNaturallyEquivalent.symm)⟩
  obtain ⟨K, hpp, htt⟩ := Scheme.IsDerivedQCohFamily.exists_kernelFunctors h
  refine InfinityCat.IsEquivalence.comp ?_ ?_
  · exact (K.isEquivalence_pull_inv A).of_areNaturallyEquivalent
      ((hpp ι[A]).1.areNaturallyEquivalent hq rfl hN)
  · have := (quasicompactSeparated_left A).1
    have := (quasicompactSeparated_left A).2
    obtain ⟨d, hd⟩ : ∃ d, Scheme.IsPlacedSheaf q L
        (SheafOfModules.unit A.obj.left.ringCatSheaf) (-(g : ℤ)) d :=
      ⟨_, h.isSheafInDegree_single (Scheme.Modules.isInvertible_unit _) _⟩
    have hcd : ∀ {c d : (Scheme.familyValue q A : SSet.{u + 1}) _⦋0⦌} {m n : ℤ}, m + n = 0 →
        Scheme.IsPlacedSheaf q L (SheafOfModules.unit A.obj.left.ringCatSheaf) m c →
        Scheme.IsPlacedSheaf q L (SheafOfModules.unit A.obj.left.ringCatSheaf) n d →
        AreNaturallyEquivalent
          ((lift (𝟙 _) (SSet.const c) ≫ K.tensor A) ≫ lift (𝟙 _) (SSet.const d) ≫ K.tensor A)
          (𝟙 (Scheme.familyValue q A : SSet.{u + 1})) := by
      intro c d m n hmn hc hd
      obtain ⟨a, ha⟩ := (htt A).1.exists_edge_unit h hmn hc hd (htt A).2
      exact K.areNaturallyEquivalent_tensor_const_comp
        (areNaturallyEquivalent_const_of_edge a ha)
    refine InfinityCat.IsEquivalence.of_areNaturallyEquivalent
      (F := lift (𝟙 _) (SSet.const c) ≫ K.tensor A) ?_ ?_
    · exact ⟨inferInstance, inferInstance, _, (hcd (by omega) hc hd).symm, hcd (by omega) hd hc⟩
    · exact ((IsTransportTensor.areNaturallyEquivalent.{u, u + 1} hq
        (h.isEquivalence_lift_rho A) (htt A).1 hTq).comp_left _).trans hS.symm

/-- **Mukai's equivalence on stacks.**  The kernel functor of the Poincaré bundle from the sheaves
on the stack of the dual to those on the stack of the abelian variety is an equivalence. -/
theorem exists_isEquivalence_mukai_stacks [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    (Φ : ∀ X, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1}))
    (hΦ : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
      IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj)) (Φ X) ∧
      InfinityCat.IsEquivalence (Φ X))
    (hn : ∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
      ∀ G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ Prestack.pullback (F.map f.hom)))
    {P : RigidifiedLineBundle η[A.obj] B.obj} (hP : IsDualAbelianVariety A.obj B.obj P)
    (hT : P.IsTensorLaw) {g : ℕ} (hg : topologicalKrullDim A.obj.left = g) :
    ∃ (c : (Scheme.familyValue q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌)
      (v : (Scheme.schemeFibre q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌)
      (K : (Prestack.QCoh (F.obj (A ⊗ B).obj) : SSet.{u + 1}) _⦋0⦌),
      Scheme.IsPlacedSheaf q L P.bundle.1 0 c ∧ v.1 = c.1 ∧ K.1 = (Φ (A ⊗ B)).app _ v ∧
      ∀ (T : (Prestack.QCoh (F.obj (A ⊗ B).obj) : SSet.{u + 1}) ⊗
          (Prestack.QCoh (F.obj (A ⊗ B).obj) : SSet.{u + 1}) ⟶
            (Prestack.QCoh (F.obj (A ⊗ B).obj) : SSet.{u + 1}))
        (R : (Prestack.qcohMonoidal hM (F.obj (A ⊗ B).obj)).underlyingQCat ⟶
          (Prestack.qcohMonoidal hM (F.obj A.obj)).underlyingQCat),
        (Prestack.qcohMonoidal hM (F.obj (A ⊗ B).obj)).IsTensorProduct T →
        Nonempty (InfinityCat.Adjunction
          (ObjectProperty.homMk (Prestack.underlyingPullback (F.map (fst A B).hom))) R) →
        InfinityCat.IsEquivalence (Prestack.underlyingPullback (F.map (snd A B).hom) ≫
          (lift (𝟙 _) (SSet.const K) ≫ T) ≫ R.hom) := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : ∀ V : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory,
      SSet.Quasicategory (Scheme.familyValue q V : SSet.{u + 1}) := h.quasicategory_derivedQCoh
  have : ∀ X, Quasicategory (Prestack.QCoh (k := k) X : SSet.{u + 1}) := fun X =>
    @quasicategory_fibre _ _ (Prestack.qcohProj X)
      (Prestack.isSymmetricMonoidal_qcohProj hM X).isCoCartesianFibration.1 _
  obtain ⟨u, hu, huv, hup, hut⟩ := exists_schemeStackEquivalences hM F h Φ hΦ hn
  obtain ⟨c, Ψ, hc, ⟨F₂, T₀, R₀, hF₂, ⟨Tq, hTq, hT₀⟩, ⟨F₁, hX, hY, hF₁, ⟨adj₀⟩⟩, hΨ⟩, heq⟩ :=
    exists_isEquivalence_integralFunctor_back h hP hT hg
  obtain ⟨v, hv, hK⟩ := huv (A ⊗ B) c
  refine ⟨c, v, (u (A ⊗ B)).app _ c, hc, hv, hK, fun T R hT' hR => ?_⟩
  obtain ⟨adj⟩ := hR
  -- pushforward corresponds to the right adjoint
  have hr : AreNaturallyEquivalent (R₀ ≫ u A) (u (A ⊗ B) ≫ R.hom) := by
    obtain ⟨G, ⟨aG⟩, hG⟩ := exists_rightAdjoint_square
      (C := ⟨(Scheme.familyValue q A : SSet.{u + 1}), hX⟩)
      (D := ⟨(Scheme.familyValue q (A ⊗ B) : SSet.{u + 1}), hY⟩)
      (ObjectProperty.homMk F₁) adj
      (ΦC := ObjectProperty.homMk (u A)) (ΦD := ObjectProperty.homMk (u (A ⊗ B)))
      (hu A) (hu (A ⊗ B)) (hup (fst A B) F₁ hF₁)
    exact ((adj₀.areNaturallyEquivalent_right aG (areNaturallyEquivalent_refl _)).comp_right
      (u A)).trans hG
  have ht : AreNaturallyEquivalent (T₀ ≫ u (A ⊗ B))
      (u (A ⊗ B) ≫ lift (𝟙 _) (SSet.const ((u (A ⊗ B)).app _ c)) ≫ T) :=
    (hT₀.comp_right _).trans (hut (A ⊗ B) Tq T c hTq hT')
  refine (hu B).of_comp_left ((heq.comp (hu A)).of_areNaturallyEquivalent ?_)
  have h₁ := hr.comp_left (F₂ ≫ T₀)
  have h₂ := (ht.comp_left F₂).comp_right R.hom
  have h₃ := (hup (snd A B) F₂ hF₂).comp_right
    ((lift (𝟙 _) (SSet.const ((u (A ⊗ B)).app _ c)) ≫ T) ≫ R.hom)
  have h₀ := hΨ.comp_right (u A)
  simp only [Category.assoc] at h₀ h₁ h₂ h₃ ⊢
  exact ((h₀.trans h₁).trans h₂).trans h₃

end LanglandsStatement

end
