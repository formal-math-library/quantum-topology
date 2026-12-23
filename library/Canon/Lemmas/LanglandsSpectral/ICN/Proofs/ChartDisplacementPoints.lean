import Canon.Lemmas.ClassicalLanglands.Curve.AffineLine
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.LanglandsSpectral.ICN.ChartSpan
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSpanSections
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# Local systems on an affine chart over ordinary algebras and the diagram of a field

On an affine chart with an étale coordinate and its field, the bundles with connection over an
algebra are the sections of torsors along the diagram of the field, so local systems on the chart
are maps out of the diagram over every ordinary algebra.

## Main results

* `LanglandsSpectral.isEquivalence_curried_span`: bundles with connection are the sections.
* `LanglandsSpectral.isWeakEquivalence_fibre_span_of_discrete`: the fibres over ordinary algebras.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement ClassicalLanglands TrivSqZeroExt
open LanglandsSpectral.LocallyTrivialTorsor (isIso_of_isIso_base)
open scoped TensorProduct

namespace LanglandsSpectral

open PoleChart (chartPointHom)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {A : Type u} [CommRing A] [Algebra k A]

omit [CharZero k] in
/-- The spectrum of an algebra with an étale coordinate is a smooth curve. -/
theorem smoothOfRelativeDimension_one_of_etale (φ : Polynomial k →ₐ[k] A)
    (hφ : φ.toRingHom.Etale) :
    SmoothOfRelativeDimension 1 ((Spec (.of A)).asOver (Spec (.of k))).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let _ : Algebra (Polynomial k) A := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) A := hφ
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial k) A :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 inferInstance
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) :=
    have := (AffineLine.presentation k).isStandardSmoothOfRelativeDimension
      (n := 1) (by simp [Algebra.Presentation.dimension])
    .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k Unit)
  exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k (Polynomial k) A

variable [Algebra.FiniteType k A]

omit [CharZero k] [Algebra.FiniteType k A] in
/-- A map of schemes sends the point of a chart to that of the composite chart. -/
theorem map_obj_chartPoint {Y : Over (Spec (CommRingCat.of k))}
    {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Y} {f : Y ⟶ X}
    {ι' : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (h : ι ≫ f = ι') {E : Type u} [CommRing E]
    [Algebra k E] [Algebra.FiniteType k E] (σ : A →ₐ[k] E) :
    (ReductionPoint.map f).obj (PoleChart.chartPoint ι E σ) = PoleChart.chartPoint ι' E σ := by
  subst h
  exact congrArg (Sigma.mk _)
    (Category.assoc (algHomEquivSpec ((Ideal.Quotient.mkₐ k (nilradical E)).comp σ)) ι f)

omit [CharZero k] [Algebra.FiniteType k A] in
/-- On maps of chart points with the same map of algebras the composite chart is kept. -/
theorem map_map_chartPoint {Y : Over (Spec (CommRingCat.of k))}
    {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Y} {f : Y ⟶ X}
    {ι' : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {E E' : Type u} [CommRing E] [Algebra k E]
    [Algebra.FiniteType k E] [CommRing E'] [Algebra k E'] [Algebra.FiniteType k E']
    {σ : A →ₐ[k] E} {σ' : A →ₐ[k] E'}
    (φ : PoleChart.chartPoint ι E σ ⟶ PoleChart.chartPoint ι E' σ')
    (ψ : PoleChart.chartPoint ι' E σ ⟶ PoleChart.chartPoint ι' E' σ')
    (hs : (ReductionPoint.map f).obj (PoleChart.chartPoint ι E σ) = PoleChart.chartPoint ι' E σ)
    (ht : PoleChart.chartPoint ι' E' σ' = (ReductionPoint.map f).obj (PoleChart.chartPoint ι E' σ'))
    (h : φ.1 = ψ.1) : (ReductionPoint.map f).map φ = eqToHom hs ≫ ψ ≫ eqToHom ht := by
  have key : ∀ {s t s' t' : ReductionPoint X} (hs : s = s') (ht : t' = t) (g : s' ⟶ t'),
      (eqToHom hs ≫ g ≫ eqToHom ht).1 =
        eqToHom (congrArg Sigma.fst hs) ≫ g.1 ≫ eqToHom (congrArg Sigma.fst ht) := by
    intro s t s' t' hs ht g
    subst hs ht
    simp
  refine CategoryOfElements.ext _ _ _ (Eq.trans ?_ (key hs ht ψ).symm)
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A property of the arrows between the vertices of the diagram of a field. -/
theorem spanArrow_induction
    {motive : ∀ v w : IsSpanVertex.{u}.FullSubcategory, (v ⟶ w) → Prop}
    (h₁ : motive ⟨.chart₁, Or.inl rfl⟩ ⟨.chart₁, Or.inl rfl⟩ ⟨.id_chart₁⟩)
    (h₁' : motive ⟨.chart₁', Or.inr (Or.inl rfl)⟩ ⟨.chart₁', Or.inr (Or.inl rfl)⟩ ⟨.id_chart₁'⟩)
    (hd : motive ⟨.dual₁, Or.inr (Or.inr rfl)⟩ ⟨.dual₁, Or.inr (Or.inr rfl)⟩ ⟨.id_dual₁⟩)
    (h₂ : motive ⟨.chart₁, Or.inl rfl⟩ ⟨.dual₁, Or.inr (Or.inr rfl)⟩ ⟨.chart₁_dual₁⟩)
    (h₂' : motive ⟨.chart₁', Or.inr (Or.inl rfl)⟩ ⟨.dual₁, Or.inr (Or.inr rfl)⟩ ⟨.chart₁'_dual₁⟩)
    (v w : IsSpanVertex.{u}.FullSubcategory) (e : v ⟶ w) : motive v w e := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  obtain ⟨e⟩ := e
  change PoleArrow v w at e
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> cases e <;> assumption

omit [CharZero k] in
/-- The diagram of a field in an open is that of the chart, pushed. -/
theorem spanDiagram_comp_map (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
    (D : Derivation k A A) :
    spanDiagram (𝟙 ((Spec (.of A)).asOver (Spec (.of k)))) D ⋙ ReductionPoint.map j =
      spanDiagram j D := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨v, rfl | rfl | rfl⟩ <;> exact map_obj_chartPoint (Category.id_comp j) _
  · refine spanArrow_induction ?_ ?_ ?_ ?_ ?_ <;> exact map_map_chartPoint _ _ _ _ rfl

variable [IsAlgClosed k] [Algebra.Smooth k H]
  [SmoothOfRelativeDimension 1 ((Spec (.of A)).asOver (Spec (.of k))).hom]
  [IsSeparated ((Spec (.of A)).asOver (Spec (.of k))).hom]
  (φ : Polynomial k →ₐ[k] A) (hφ : φ.toRingHom.Etale) (D : Derivation k A A)
  (hD : D (φ Polynomial.X) = 1)

include hφ hD in
/-- **Bundles with connection on a chart are the sections of torsors along the diagram of the
field.** -/
theorem isEquivalence_curried_span {q : IsSpanVertex.{u}.FullSubcategory ⥤ CommAlgCat.{u} k}
    (hq : spanDiagram (𝟙 ((Spec (.of A)).asOver (Spec (.of k)))) D ⋙
      ReductionPoint.forget _ = q) (R : CommAlgCat.{u} k)
    (P : ObjectProperty (LocalSystemPoint ((Spec (.of A)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k))))) (hP : ∀ B, B.toBunPoint.algebra = R → P B)
    (hΦ : ((𝟭 P.FullSubcategory).prod
          (spanDiagram (𝟙 ((Spec (.of A)).asOver (Spec (.of k)))) D) ⋙ propertyTorsors P) ⋙
        LocallyTrivialTorsor.forget k H =
      (propertyAlgebras P).prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k)) :
    (TorsorValues.curried (torsorsAt_forget (propertyAlgebras P) q hΦ R
      (Functor.Fiber.fiberInclusion (p := propertyAlgebras P) (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  subst hq
  let U : Over (Spec (CommRingCat.of k)) := (Spec (.of A)).asOver (Spec (.of k))
  let G := spanDiagram (𝟙 U) D
  let vC : IsSpanVertex.{u}.FullSubcategory := ⟨.chart₁, Or.inl rfl⟩
  let vC' : IsSpanVertex.{u}.FullSubcategory := ⟨.chart₁', Or.inr (Or.inl rfl)⟩
  let vD : IsSpanVertex.{u}.FullSubcategory := ⟨.dual₁, Or.inr (Or.inr rfl)⟩
  let eC : vC ⟶ vD := ObjectProperty.homMk PoleArrow.chart₁_dual₁
  let eC' : vC' ⟶ vD := ObjectProperty.homMk PoleArrow.chart₁'_dual₁
  let x₀ : ReductionPoint U := PoleChart.chartPoint (𝟙 U) A (AlgHom.id k A)
  let z : ReductionPoint U := PoleChart.chartPoint (𝟙 U) (DualNumber A) (inlAlgHom k A A)
  let f : x₀ ⟶ z := G.map eC
  let f' : x₀ ⟶ z := G.map eC'
  let π : z ⟶ x₀ := chartPointHom (fstHom k A A) (AlgHom.id k A) (fun _ => rfl)
    (by simp [algHomEquivSpec_id])
  have hf : f ≫ π = 𝟙 x₀ := CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _
    (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)))
  have hf' : f' ≫ π = 𝟙 x₀ := CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _
    (CommAlgCat.hom_ext (AlgHom.ext fun a => add_zero (M := A) a)))
  let _ : Algebra (Polynomial k) A := φ.toRingHom.toAlgebra
  let _ : Algebra (Polynomial k) x₀.1.obj := inferInstanceAs (Algebra (Polynomial k) A)
  have htower : IsScalarTower k (Polynomial k) A :=
    .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : IsScalarTower k (Polynomial k) x₀.1.obj := htower
  have het : Algebra.Etale (Polynomial k) A := hφ
  have : Algebra.FormallyEtale (Polynomial k) x₀.1.obj :=
    inferInstanceAs (Algebra.FormallyEtale (Polynomial k) A)
  have hred : IsReduced A :=
    have : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth k A := Algebra.Smooth.comp k (Polynomial k) A
    Algebra.Smooth.isReduced_of_field k
  have hlift : pointLift x₀ = 𝟙 U :=
    have : IsReduced (CommAlgCat.of k A) := hred
    have := epi_reductionInclusion (CommAlgCat.of k A)
    (cancel_epi (ReductionPoint.reductionInclusion (CommAlgCat.of k A))).1
      (reductionInclusion_pointLift x₀)
  have : IsIso (pointLift x₀) := hlift ▸ inferInstanceAs (IsIso (𝟙 U))
  let s : z.1.obj ≃ₐ[k] DualNumber x₀.1.obj := AlgEquiv.refl
  have hs : ∀ a, s (f.1.hom.hom a) = inl a := fun _ => rfl
  have hs' : ∀ a, s (f'.1.hom.hom a) = inl a + inr (D a) := fun _ => rfl
  let T := connectionTorsors k H U
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h => ?_) (fun {c c'} θ hθ => ?_)
    fun S hS => ?_
  · have hmap : g.1.hom.toBunHom.map = g'.1.hom.toBunHom.map := by
      have e := fun m : c ⟶ c' =>
        have := m.2
        IsHomLift.fac' (propertyAlgebras P) (𝟙 R) m.1
      exact (e g).trans (e g').symm
    refine Functor.Fiber.hom_ext (ObjectProperty.hom_ext _
      (localSystemHom_ext (x₀ := x₀) hmap ?_))
    exact congrArg (fun m => m.map.toAlgHom) (h vC)
  · let B := c.1.obj
    let B' := c'.1.obj
    have eA : B.toBunPoint.algebra = B'.toBunPoint.algebra := c.2.trans c'.2.symm
    have hb : ∀ v, (θ.app v).base = CommAlgCat.ofHom
        (Algebra.TensorProduct.map (eqToHom eA).hom (AlgHom.id k (G.obj v).1.obj)) :=
      fun v => (hθ v).trans (eqToHom_tensor_right eA (G.obj v).1.obj _)
    obtain ⟨m, hm, hmC, heq, hmD⟩ := exists_localSystemHom_of_span (A := B) (A' := B') hD hf hf'
      hs hs' (eqToHom eA) (θ.app vC) (θ.app vC') (θ.app vD) (hb vC) (hb vD)
      (θ.naturality eC) (θ.naturality eC')
    have hlift' : Functor.IsHomLift (propertyAlgebras P) (𝟙 R)
        (ObjectProperty.homMk (P := P) m : c.1 ⟶ c'.1) := by
      refine IsHomLift.of_fac _ _ _ c.2 c'.2 ?_
      change 𝟙 R = eqToHom c.2.symm ≫ m.toBunHom.map ≫ eqToHom c'.2
      exact ((congrArg (fun e => eqToHom c.2.symm ≫ e ≫ eqToHom c'.2) hm).trans
        ((congrArg (eqToHom c.2.symm ≫ ·) (eqToHom_trans eA c'.2)).trans
          ((eqToHom_trans c.2.symm (eA.trans c'.2)).trans (eqToHom_refl R _)))).symm
    refine ⟨⟨ObjectProperty.homMk (P := P) m, hlift'⟩, NatTrans.ext (funext ?_)⟩
    rintro ⟨v, rfl | rfl | rfl⟩
    · exact hmC
    · exact hmC.trans heq.symm
    · exact hmD
  · have key : ∀ {C₁ C₂ C₁' C₂' : CommAlgCat.{u} k} (h : C₁ = C₁') (h' : C₁' = C₁)
        (g : C₂ = C₂') (g' : C₂' = C₂) (ψ : C₁ ⟶ C₂),
        eqToHom h ≫ (eqToHom h' ≫ ψ ≫ eqToHom g) ≫ eqToHom g' = ψ := fun h _ g _ ψ => by
      subst h g
      simp
    have hinv : ∀ {C₁ C₂ : CommAlgCat.{u} k} (i : C₁ ≅ C₂) (h : C₁ = C₂), i.hom = eqToHom h →
        i.inv = eqToHom h.symm := by
      rintro C₁ _ i rfl hi
      simpa [hi] using i.hom_inv_id
    choose T₀ hT₀ e he using fun v => exists_iso_of_base_eq (S.obj v)
      (C := pointValues (G.obj v) R) (Functor.congr_obj hS v).symm
    have hleg : ∀ {v w} (a : v ⟶ w), ((e v).hom ≫ S.map a ≫ (e w).inv).base =
        CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) (G.map a).1.hom.hom) := by
      intro v w a
      change (LocallyTrivialTorsor.forget k H).map ((e v).hom ≫ S.map a ≫ (e w).inv) = _
      rw [Functor.map_comp, Functor.map_comp, he v,
        show (LocallyTrivialTorsor.forget k H).map (e w).inv = _ from
          hinv ((LocallyTrivialTorsor.forget k H).mapIso (e w)) _ (he w),
        show (LocallyTrivialTorsor.forget k H).map (S.map a) = _ from Functor.congr_hom hS a]
      exact key _ _ _ _ _
    obtain ⟨Q, C, a, a', d, ha, ha', hd, hl, hl'⟩ := exists_localSystem_of_span (x₀ := x₀)
      (z := z) hD hs hs' R ((e vC).hom ≫ S.map eC ≫ (e vD).inv)
      ((e vC').hom ≫ S.map eC' ≫ (e vD).inv) (hleg eC) (hleg eC')
    let B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, Q⟩, C⟩
    have iso : ∀ {v : IsSpanVertex.{u}.FullSubcategory}
        (b : T.obj (B, G.obj v) ⟶ ⟨pointValues (G.obj v) R, T₀ v, hT₀ v⟩), b.base = 𝟙 _ →
        ∃ i : T.obj (B, G.obj v) ≅ S.obj v, i.hom = b ≫ (e v).hom ∧
          (LocallyTrivialTorsor.forget k H).map i.hom =
            eqToHom (Functor.congr_obj hS v).symm := by
      intro v b hb
      have : IsIso b.base := hb ▸ inferInstanceAs (IsIso (𝟙 _))
      have := isIso_of_isIso_base b
      exact ⟨asIso b ≪≫ e v, rfl, (Functor.map_comp _ _ _).trans
        ((congrArg₂ (· ≫ ·) hb (he v)).trans (Category.id_comp _))⟩
    obtain ⟨iC, hiC, hiC₀⟩ := iso (v := vC) a ha
    obtain ⟨iC', hiC', hiC₀'⟩ := iso (v := vC') a' ha'
    obtain ⟨iD, hiD, hiD₀⟩ := iso (v := vD) d hd
    have hsq : ∀ {v} (b : T.obj (B, G.obj v) ⟶ ⟨pointValues (G.obj v) R, T₀ v, hT₀ v⟩)
        (w : v ⟶ vD), T.map ((𝟙 B, G.map w) : (B, G.obj v) ⟶ (B, G.obj vD)) ≫ d =
          b ≫ (e v).hom ≫ S.map w ≫ (e vD).inv →
        T.map ((𝟙 B, G.map w) : (B, G.obj v) ⟶ (B, G.obj vD)) ≫ iD.hom =
          (b ≫ (e v).hom) ≫ S.map w := by
      intro v b w hw
      refine (congrArg (_ ≫ ·) hiD).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (e vD).hom) hw).trans ?_))
      simp
    have hC := hsq (v := vC) a eC hl
    have hC' := hsq (v := vC') a' eC' hl'
    rw [← hiC] at hC
    rw [← hiC'] at hC'
    let Φ₀ := (TorsorValues.slices (torsorsAt (Functor.Fiber.fiberInclusion
      (p := propertyAlgebras P) (S := R)) ((𝟭 P.FullSubcategory).prod G ⋙ propertyTorsors P))).obj
        (Functor.Fiber.mk (p := propertyAlgebras P) (S := R) (a := ⟨B, hP B rfl⟩) rfl)
    let η : ∀ v, Φ₀.obj v ≅ S.obj v := by
      rintro ⟨v, hv⟩
      cases v
      case chart₁ => exact iC
      case chart₁' => exact iC'
      case dual₁ => exact iD
      all_goals exact absurd hv (by simp [IsSpanVertex])
    refine ⟨Functor.Fiber.mk (p := propertyAlgebras P) (S := R) (a := ⟨B, hP B rfl⟩) rfl,
      NatIso.ofComponents η ?_, ?_⟩
    · intro v w g
      induction v, w, g using spanArrow_induction <;>
        first
          | exact hC
          | exact hC'
          | exact (congrArg (· ≫ _) (Φ₀.map_id _)).trans ((Category.id_comp _).trans
              ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (S.map_id _).symm)))
    · rintro ⟨v, rfl | rfl | rfl⟩
      · exact hiC₀
      · exact hiC₀'
      · exact hiD₀

omit [SmoothOfRelativeDimension 1 ((Spec (.of A)).asOver (Spec (.of k))).hom]
  [IsSeparated ((Spec (.of A)).asOver (Spec (.of k))).hom] in
include hφ hD in
/-- **Over ordinary algebras local systems on an affine chart are maps out of the diagram of its
field.** -/
theorem isWeakEquivalence_fibre_span_of_discrete
    (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) [IsOpenImmersion j.left] {BG : Prestack k}
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {θ : diagramSupport (spanDiagram j D) ⟶
      (schemeDeRham ((Spec (.of A)).asOver (Spec (.of k)))).obj}
    (hθ : θ ≫ chartDeRhamMap j = diagramToDeRham (spanDiagram j D))
    (B : CommDGAlgCat.{u} k) (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence
      (SSet.overFibreMap (mappingFibration.precomp θ BG.obj) (resolvedPoint B)) := by
  let U : Over (Spec (CommRingCat.of k)) := (Spec (.of A)).asOver (Spec (.of k))
  have : IsSeparated U.hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  have : SmoothOfRelativeDimension 1 U.hom := smoothOfRelativeDimension_one_of_etale φ hφ
  let G := spanDiagram (𝟙 U) D
  let F := spanDiagram j D
  have hGF : G ⋙ ReductionPoint.map j = F := spanDiagram_comp_map j D
  have hq : G ⋙ ReductionPoint.forget U = F ⋙ ReductionPoint.forget X :=
    congrArg (· ⋙ ReductionPoint.forget X) hGF
  refine isWeakEquivalence_fibre_resolvedPoint_of_discrete
    (localSystems U BG).property (diagramStack F BG).property _ (fun R => ?_) hB
  let P : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) :=
    fun _ => True
  obtain ⟨ρ, hρ, hρc⟩ := mappingFibration.exists_transport (schemeDeRham U).property
  obtain ⟨g, hg, hgR⟩ := exists_classifyingFamily_connectionTorsors P ψ hψ ρ hρ hρc
  have hi : diagramUnit F ≫ θ = Over.homMk (nerveMap G)
      (TorsorValues.nerveMap_index_comp G hq) ≫ classicalPointsMap U := by
    refine eq_of_comp_chartDeRhamMap j ?_
    rw [Category.assoc, Category.assoc, hθ, classicalPointsMap_natural, diagramUnit_toDeRham,
      ← Category.assoc]
    refine congrArg (· ≫ classicalPointsMap X) (Over.OverMorphism.ext ?_)
    exact (congrArg nerveMap hGF.symm).trans rfl
  have hf : IsDiagramFamily F (propertyAlgebras P) ψ ((𝟭 _).prod G ⋙ propertyTorsors P)
      (g ≫ mappingFibration.precomp θ BG.obj) :=
    isClassifyingFamily_precomp (propertyTorsors_forget P) (leftFibrations_diagramSupport F) hρc
      (constTriple_diagramTransport F) G hq θ hi hg
  have hΦ : ((𝟭 P.FullSubcategory).prod G ⋙ propertyTorsors P) ⋙
      LocallyTrivialTorsor.forget k H = (propertyAlgebras P).prod (F ⋙ ReductionPoint.forget X) ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k) :=
    (congrArg ((𝟭 P.FullSubcategory).prod G ⋙ ·) (propertyTorsors_forget P)).trans
      (congrArg (fun q => (propertyAlgebras P).prod q ⋙
        MonoidalCategory.tensor (CommAlgCat.{u} k)) hq)
  have h₂ := hf.isWeakEquivalence_familyAt hΦ hψ R
    (Functor.Fiber.fiberInclusion (p := propertyAlgebras P) (S := R))
    Functor.Fiber.fiberInclusion_comp_eq_const
    (isEquivalence_curried_span φ hφ D hD hq R P (fun _ _ => trivial) hΦ)
  exact HigherCat.IsWeakEquivalence.of_comp_left (hgR R fun _ _ => trivial)
    ((congrArg HigherCat.IsWeakEquivalence (DeRhamLine.LinePoint.fibreFamily_comp
      R _ _ g _ (mappingFibration.precomp θ BG.obj))).mpr h₂)

end LanglandsSpectral

end
