import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AccessiblePresentable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AnimatedAlgebrasPresentable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingAccessible
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadLocalPart
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TuplesColimits
import Canon.LanglandsStatement.RestrictionFamily

/-!
# Sheaves on the spread classifying stack form presentable infinity-categories

Tuples of points of a separated curve and their incidences are discrete, small and keep filtered
colimits.  The classifying stack of a reductive group has a small set of points reaching all
others, so its points have small fibres up to equivalence and it keeps sufficiently filtered
colimits.  So the spread stack has a small local part and its sheaves form a presentable
infinity-category (Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for
GL₂*, 4.2.3).

## Main results

* `LanglandsSpectral.exists_isPresentable_qcoh_spreadPrestack`
* `LanglandsSpectral.isPresentable_spreadSheaves`
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Animated algebras have few simplices on prescribed vertices. -/
theorem hasSmallSimplices_animatedAlgebras (k : Type u) [CommRing k] :
    HasSmallSimplices.{u} (animatedAlgebras k : SSet.{u + 1}) := by
  have := CoherentNerve.Subdiagram.small_opIndex.{u} (PolynomialAlgebraCat k)
  exact ((hasSmallSimplices_simplicialNerve _).ihom _).of_injective (animatedAlgebras.ι k)
    fun _ => Subtype.val_injective

/-- The elements of a functor with small values have small sets of points over each vertex. -/
theorem small_fibre_nerveElements {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}}
    (r : S ⟶ nerve B) (F : B ⥤ Type (u + 1)) [∀ R, Small.{u} (F.obj R)] (a : S _⦋0⦌) :
    Small.{u} {t : (nerveElements r F).left _⦋0⦌ // (nerveElements r F).hom.app _ t = a} := by
  let R : B := nerveEquiv (r.app _ a)
  have : Small.{u} {e : F.Elements // e.1 = R} :=
    small_of_injective (β := F.obj R) (f := fun e => e.2 ▸ e.1.2) (by
      rintro ⟨⟨b, x⟩, hb⟩ ⟨⟨b', x'⟩, hb'⟩ h
      obtain rfl : b = R := hb
      obtain rfl : b' = R := hb'
      exact congrArg (fun y => (⟨⟨R, y⟩, rfl⟩ : {e : F.Elements // e.1 = R})) h)
  let π := nerveMap (CategoryOfElements.π F)
  let w := fun t : (nerveElements r F).left _⦋0⦌ => (nerveEquiv ((pullback.snd r π).app _ t) :
    F.Elements)
  have hw : ∀ t : {t // (nerveElements r F).hom.app _ t = a}, (w t.1).1 = R := fun t => by
    have h := congrArg (fun g => g.app (op ⦋0⦌) t.1) (pullback.condition (f := r) (g := π))
    exact congrArg nerveEquiv ((h.symm :).trans (congrArg (r.app _) t.2))
  refine small_of_injective (β := {e : F.Elements // e.1 = R}) (f := fun t => ⟨w t.1, hw t⟩)
    fun t t' h => Subtype.ext (SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_))
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (t.2.trans t'.2.symm)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (nerveEquiv.injective (congrArg Subtype.val h))

/-- **A left fibration with a small set of points reaching all others has small fibres up to
equivalence**: the points over a vertex are transports along a small set of classes. -/
theorem exists_small_classes_of_edges {A : SSet.{v}} [Quasicategory A]
    (hA : HasSmallFillers.{w} A) {W : Over A} (hW : leftFibrations W.hom) {J : Type w}
    (u : J → W.left _⦋0⦌) (hu : ∀ z, ∃ j, Nonempty (Edge (u j) z)) (a : A _⦋0⦌) :
    ∃ S : Set (W.left _⦋0⦌), Small.{w} S ∧
      ∀ z, W.hom.app _ z = a → ∃ s ∈ S, ∃ e : Edge s z, IsInvertibleEdge e := by
  let p := fun j => W.hom.app _ (u j)
  choose x hx using fun j => exists_fibre_point (W := W) (u := p j) (u j) rfl
  choose y hy using fun (j : J) (c : hoObj (p j) ⟶ hoObj a) => Transports.exists_right hW c (x j)
  have : ∀ j, Small.{w} (hoObj (p j) ⟶ hoObj a) := fun j => hA.small_hom _ _
  let f := fun i : Σ j, (hoObj (p j) ⟶ hoObj a) =>
    (pullback.fst W.hom (SSet.const (X := Δ[0]) a)).app _ (y i.1 i.2)
  refine ⟨Set.range f, small_range _, fun z hz => ?_⟩
  obtain ⟨j, ⟨ε⟩⟩ := hu z
  obtain ⟨t, ht⟩ := exists_fibre_point (W := W) (u := a) z hz
  let e : Edge (p j) a := (ε.map W.hom).ofEq rfl hz
  have htr : Transports (W := W) (edgeClass e) (x j) t :=
    Transports.of_edge e (ε.ofEq (hx j).symm ht.symm) rfl
  have : KanComplex (pullback W.hom (SSet.const (X := Δ[0]) a)) :=
    InfinityCat.kanComplex_fibre_of_leftFibration hW a
  obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    (Transports.π₀_mk_eq hW (hy j (edgeClass e)) htr)
  refine ⟨_, ⟨⟨j, edgeClass e⟩, rfl⟩, (d.map (pullback.fst _ _)).ofEq rfl ht, ?_⟩
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := d.map (pullback.fst _ _)) rfl
    ((isInvertibleEdge_of_kanComplex d).map _)

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on a spread prestack form a presentable infinity-category**, for a target with small
mapping spaces and small fibres which keeps sufficiently filtered colimits. -/
theorem exists_isPresentable_qcoh_spreadPrestack (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFinitePresentation X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] (W : Prestack k)
    (hWs : InfinityCat.HasSmallFillers.{u} (W.points : SSet.{u + 1}))
    (hWcl : ∀ a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      ∃ S : Set (W.points _⦋0⦌), Small.{u} S ∧
        ∀ z, W.proj.app _ z = a → ∃ s ∈ S, ∃ e : Edge s z, IsInvertibleEdge e)
    {κ₀ : Cardinal.{u}} (hκ₀ : κ₀.IsRegular) (hWg : KeepsFilteredColimits κ₀ W.proj) (ι : Type u)
    [Finite ι] :
    ∃ h : Quasicategory (Prestack.QCoh (spreadPrestack X W ι) : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh (spreadPrestack X W ι) : SSet.{u + 1}) h := by
  have := animatedAlgebras.quasicategory k
  let r := animatedAlgebras.reducedPiZero k
  have e : (incidenceDeRham X ι).hom ≫ (tuplesDeRham X ι).proj =
      (nerveElements r (incidenceFunctor X ι)).hom :=
    Over.w (elementsOverMap r (incidenceTuple X ι))
  have hN : leftFibrations (incidenceDeRham X ι).hom :=
    InfinityCat.IsDiscreteLeftFibration.leftFibrations_of_comp
      (isDiscreteLeftFibration_nerveElements r (tupleFunctor X ι)) e
      (leftFibrations_elementsOver r (incidenceFunctor X ι))
  have : ∀ R, Small.{u} ((tupleFunctor X ι).obj R) := fun R => small_ulift _
  have : ∀ R, Small.{u} ((incidenceFunctor X ι).obj R) := fun R => small_ulift _
  obtain ⟨C, _, hC, i, hi⟩ := exists_small_localPart_mappingFibration
    (isPresentable_animatedAlgebras k) (hasSmallSimplices_animatedAlgebras k)
    (hasSmallFillers_animatedAlgebras k)
    (fun K hK => animatedAlgebras.hasColimitsOfShape k hK) (τ := (tuplesDeRham X ι).proj)
    (tuplesDeRham X ι).property (isDiscreteLeftFibration_nerveElements r (tupleFunctor X ι))
    (fun a => small_fibre_nerveElements r (tupleFunctor X ι) a)
    (fun hK _ _ hh => isWeakEquivalence_start_tuplesDeRham X le_rfl hK hh)
    (N := incidenceDeRham X ι) hN
    (e ▸ isDiscreteLeftFibration_nerveElements r (incidenceFunctor X ι))
    (fun a => e ▸ small_fibre_nerveElements r (incidenceFunctor X ι) a)
    (fun hK _ _ hh => isWeakEquivalence_start_incidenceDeRham X le_rfl hK hh)
    (Z := W.obj) W.property hWs hWcl hκ₀ hWg
  exact exists_isPresentable_qcoh_of_localPart (spreadPrestack X W ι) hC i
    fun c V hV => hi c V hV

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The sheaves on `(pt/G)_{X^I}` form presentable infinity-categories.** -/
theorem isPresentable_spreadSheaves (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFinitePresentation X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (hG : HopfAlgebra.IsReductive k H) (I : SurjectionIndex.{u})
    [Quasicategory ((spreadSheaves X BG).obj I)] :
    InfinityCat.IsPresentable.{u} ((spreadSheaves X BG).obj I) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  have := animatedAlgebras.quasicategory k
  obtain ⟨J, u, hu⟩ := exists_generators_classifyingStack hη
  obtain ⟨κ₀, hκ₀, hgood⟩ := exists_isWeakEquivalence_start_classifyingStack hη
  obtain ⟨_, h⟩ := exists_isPresentable_qcoh_spreadPrestack X BG
    (hasSmallFillers_points_classifyingStack hη)
    (exists_small_classes_of_edges (W := BG.obj) (hasSmallFillers_animatedAlgebras k) BG.property
      u hu)
    hκ₀ (fun hK h x hh => hgood h x hK hh) (ULift.down I).carrier
  exact h

end LanglandsSpectral

end
