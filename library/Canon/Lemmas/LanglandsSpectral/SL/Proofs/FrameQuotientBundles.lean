import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BundlesPresentation
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.FieldPoints
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Functor
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Universal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientModelChart
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientPairs
import Canon.Lemmas.AlgebraicGroup.GeneralLinearSmooth

/-!
# Framed families up to the change of frame are the bundles they meet

A dictionary between the families on two charts and the bundles takes the quotient of a scheme of
framed families to bundles met by the family over the union of its parts.  When this family is a
smooth point of the stack of these bundles to which every point has an edge after an étale
covering, the map of the stack under the quotient to this stack is an equivalence.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemma 4.1.11 (after Faltings,
1993); Arinkin–Gaitsgory, Singular support of coherent sheaves and geometric Langlands conjecture,
Section 10.

## Main results

* `LanglandsSpectral.FrameScheme.app_pointFamily_mem_coveredLocus`: the families met.
* `LanglandsSpectral.FrameScheme.exists_isEquivalence_quotient_openBundles`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack
open ClassicalLanglands.BunG
open Module.GeneralLinearBasis (CoordRing)

namespace LanglandsSpectral.FrameScheme

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {BG : DerivedGeometry.Prestack k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (Q : FrameScheme P.C c m a)
  (f : (chartFamilies H P.C).animatedPoints ⟶ (diagramStack P.bundleDiagram BG).obj)
  (hw : ∀ S : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (chartFamilies H P.C).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm S))
      (diagramStack P.bundleDiagram BG).obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S)))
      f.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w f).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

/-- The bundle of the family over the union of the parts. -/
abbrev unionBundle : PUnit.{u + 2} → (P.bundleStack BG).points _⦋0⦌ := fun _ =>
  f.left.app (op ⦋0⦌) (nerveEquiv.symm (⟨Q.unionAlgebra, Q.family Q.unionPoint⟩ :
    ChartFamily H P.C))

include hw in
omit [CharZero k] in
/-- **The family of every point of the quotient is met by that over the union of the parts.** -/
theorem app_pointFamily_mem_coveredLocus (b : ActedFunctor.QuotientPoint Q.action) :
    f.left.app (op ⦋0⦌) (nerveEquiv.symm (Q.pointFamily b)) ∈
      coveredLocus (animatedAlgebras.piZero k) (P.bundleStack BG).proj (Q.unionBundle f) := by
  refine (LanglandsSpectral.familyPoint_mem_coveredLocus_iff (f := f)
    (c₀ := (⟨Q.unionAlgebra, Q.family Q.unionPoint⟩ : ChartFamily H P.C))
    (P.bundleStack BG).property
    (fun R _ => isWeakEquivalence_fibreFamily_of_fibre
      (P := chartFamilies H P.C) (W := P.bundleStack BG) f R _ (hw R))
    (fun c' _ φ => c'.exists_map_lift φ)
    (fun g hg => have : IsIso g.base := hg; ChartFamily.isIso_of_isIso_base g)).2 fun q => ?_
  obtain ⟨c', m', j, -, hff⟩ := exists_etale_hom_unitLocusChart (A₀ := CommAlgCat.of k Q.A) Q.f
    (A := Q.action) (fun _ => Equiv.refl _) (fun _ _ => rfl) b
  exact ⟨Q.pointFamily c', Q.familyMap m', Q.familyMap j,
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hff).2 q⟩

variable (hc : FDComod.IsComatrix (k := k) c)

include hw hc in
omit [CharZero k] in
/-- The quotient maps fully faithfully to the bundles. -/
theorem isFullyFaithful_quotientBundles :
    InfinityCat.IsFullyFaithful
      (ClassicalPrestack.animatedPointsMap Q.quotientToFamilies ≫ f).left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (P.bundleStack BG).obj.left :=
    quasicategory_of_leftFibrations (P.bundleStack BG).property
  have : Quasicategory (ClassicalPrestack.quotient Q.action).animatedPoints.left :=
    inferInstanceAs (Quasicategory (nerve (ClassicalPrestack.quotient Q.action).obj))
  have : Quasicategory (chartFamilies H P.C).animatedPoints.left :=
    inferInstanceAs (Quasicategory (nerve (chartFamilies H P.C).obj))
  have := Q.full_pointFamilies hc
  have := Q.faithful_pointFamilies
  exact InfinityCat.isFullyFaithful_comp_of_quasicategory
    (isFullyFaithful_nerveMap_of_bijective Q.pointFamilies fun _ _ =>
      ⟨Q.pointFamilies.map_injective, Q.pointFamilies.map_surjective⟩)
    (isFullyFaithful_of_isWeakEquivalence_fibres (P.bundleStack BG).property f hw)

include hw hc in
omit [CharZero k] in
/-- The quotient maps fully faithfully into the bundles met, the point of the union of the parts
to their chart. -/
theorem exists_isFullyFaithful_quotientToOpenBundles :
    ∃ Ψ : (ClassicalPrestack.quotient Q.action).animatedPoints ⟶
        (P.openBundles BG (Q.unionBundle f)).obj,
      InfinityCat.IsFullyFaithful Ψ.left ∧
        (coveredPartι (D := P.bundleStack BG) (𝟙 _) (Q.unionBundle f)).left.app _
          (imagePoint (P := ClassicalPrestack.quotient Q.action) Ψ
            (⟨Q.unionAlgebra, Q.unionPoint⟩ : Q.action.QuotientPoint)) =
          Q.unionBundle f PUnit.unit := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (ClassicalPrestack.quotient Q.action).animatedPoints.left :=
    inferInstanceAs (Quasicategory (nerve (ClassicalPrestack.quotient Q.action).obj))
  have : Quasicategory (P.bundleStack BG).obj.left :=
    quasicategory_of_leftFibrations (P.bundleStack BG).property
  have : Quasicategory (P.openBundles BG (Q.unionBundle f)).obj.left :=
    quasicategory_of_leftFibrations (P.openBundles BG (Q.unionBundle f)).property
  have : Quasicategory (fullPart (diagramStack P.bundleDiagram BG).obj
      (coveredPoints (D := P.bundleStack BG) (𝟙 _) (Q.unionBundle f))).left := this
  let Ψ := ClassicalPrestack.animatedPointsMap Q.quotientToFamilies ≫ f
  have hv : ∀ b : (ClassicalPrestack.quotient Q.action).obj,
      Ψ.left.app (op ⦋0⦌) (nerveEquiv.symm b) =
        f.left.app (op ⦋0⦌) (nerveEquiv.symm (Q.pointFamily b)) := fun b =>
    congrArg (f.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hΨ : ∀ t, Ψ.left.app _ t ∈
      coveredPoints (D := P.bundleStack BG) (𝟙 _) (Q.unionBundle f) := fun t => by
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective t
    exact (congrArg (· ∈ coveredLocus (animatedAlgebras.piZero k) (P.bundleStack BG).proj
      (Q.unionBundle f)) (hv b)).mpr (Q.app_pointFamily_mem_coveredLocus f hw b)
  refine ⟨fullPartLift Ψ hΨ, ?_, hv (⟨Q.unionAlgebra, Q.unionPoint⟩ : Q.action.QuotientPoint)⟩
  refine InfinityCat.isFullyFaithful_of_comp_right (f := (fullPartLift Ψ hΨ).left)
    (g := (fullPartι (P.bundleStack BG).obj _).left)
    (InfinityCat.isFullyFaithful_fullSubcomplex_ι _) ?_
  have e : (fullPartLift Ψ hΨ).left ≫ (fullPartι (P.bundleStack BG).obj _).left = Ψ.left :=
    SSet.Subcomplex.lift_ι Ψ.left (range_le_fullSubcomplex Ψ.left hΨ)
  rw [e]
  exact Q.isFullyFaithful_quotientBundles f hw hc

variable [Algebra.Smooth k H] {μ : H →ₗ[k] k}

include hw hc in
/-- **The stack under the quotient by the change of frame is that of the bundles met.** -/
theorem exists_isEquivalence_quotient_openBundles (hμ : RightComodule.IsNormalizedIntegral μ)
    (hd : IsDerivedStack BG.obj)
    (x₀ : DiscretePoint (P.openBundles BG (Q.unionBundle f)).proj)
    (hx₀ : (coveredPartι (D := P.bundleStack BG) (𝟙 _) (Q.unionBundle f)).left.app _ x₀.pt =
      Q.unionBundle f PUnit.unit)
    (hs : IsSmoothPoint (P.openBundles BG (Q.unionBundle f)) x₀.pt)
    (hcov : ∀ y : (P.openBundles BG (Q.unionBundle f)).points _⦋0⦌,
      ∃ (y' : (P.openBundles BG (Q.unionBundle f)).points _⦋0⦌) (e : SSet.Edge y y'),
        (P.openBundles BG (Q.unionBundle f)).proj.app _ e.edge ∈ etaleCoverings k ∧
          Nonempty (SSet.Edge x₀.pt y'))
    {W : DerivedGeometry.Prestack k}
    {η' : (ClassicalPrestack.quotient Q.action).animatedPoints ⟶ W.obj}
    (hη' : IsUniversalMapTo IsDerivedStack η') :
    ∃ g : W ⟶ P.openBundles BG (Q.unionBundle f),
      InfinityCat.IsEquivalence (Prestack.Hom.points g) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Algebra.Smooth k (CoordRing k a) :=
    have := (Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension k a).isStandardSmooth
    inferInstance
  let Qs := ClassicalPrestack.quotient Q.action
  have : Quasicategory Qs.animatedPoints.left :=
    inferInstanceAs (Quasicategory (nerve Qs.obj))
  let A₀ : CommAlgCat.{u} k := CommAlgCat.of k Q.A
  let e : ∀ R : CommAlgCat.{u} k,
      Q.action.space.obj R ≃ {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (Q.f i)) = ⊤} :=
    fun _ => Equiv.refl _
  have he : ∀ {R S : CommAlgCat.{u} k} (h : R ⟶ S) (x : Q.action.space.obj R),
      (e S (Q.action.space.map h x)).1 = (e R x).1 ≫ h := fun _ _ => rfl
  have hfs : ∀ i, Algebra.Smooth k (Localization.Away (Q.f i)) := Q.smooth_away hc hμ
  obtain ⟨B, η₀, hη₀⟩ :=
    exists_isUniversalMapTo_isDerivedStack (classifyingPoints k (CoordRing k a))
  obtain ⟨W₁, φ, e₁, η₁, hφ, he₁, hη₁, hfac, -⟩ := exists_quotientModel η₀ η' hη₀.2.1 hη'
  let BG₀ : DerivedGeometry.Prestack k := ⟨B, hη₀.1⟩
  let W' : DerivedGeometry.Prestack k := ⟨W₁, hη₁.1⟩
  have : Quasicategory W₁.left := quasicategory_of_leftFibrations hη₁.1
  have : Quasicategory W'.obj.left := quasicategory_of_leftFibrations hη₁.1
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  let V := P.openBundles BG (Q.unionBundle f)
  have : Quasicategory V.obj.left := quasicategory_of_leftFibrations V.property
  have : Quasicategory (P.bundleStack BG).obj.left :=
    quasicategory_of_leftFibrations (P.bundleStack BG).property
  have hV : IsDerivedStack V.obj := (P.isDerivedStack_openParts _ hd).1
  obtain ⟨Ψ', hlift, hpt⟩ := Q.exists_isFullyFaithful_quotientToOpenBundles f hw hc
  obtain ⟨g, hg⟩ :=
    (hη₁.2.2 V.obj V.property hV).exists_comp_areNaturallyEquivalentOver V.property Ψ'
  -- bijective on classes of maps
  have hff : InfinityCat.IsFullyFaithful (η₁ ≫ g).left :=
    hlift.of_areNaturallyEquivalent hg.areNaturallyEquivalent.symm
  -- the chart
  let pa : Q.action.QuotientPoint := ⟨Q.unionAlgebra, Q.unionPoint⟩
  obtain ⟨c', u₀, u₁, hu⟩ := exists_universalPair (A := Q.action) (A₀ := A₀) (fun _ x => x.1)
    (fun _ => Subtype.val_injective) (fun _ _ => rfl) pa
  have hxa : x₀.pt = imagePoint (P := Qs) Ψ' pa := Subtype.ext (hx₀.trans hpt.symm)
  let y := imagePoint (P := Qs) (η₁ ≫ g) pa
  obtain ⟨i⟩ := InfinityCat.nonempty_hoObj_iso_of_areNaturallyEquivalent
    hg.areNaturallyEquivalent.symm (nerveEquiv.symm pa)
  obtain ⟨j₀, hj₀⟩ := TwoCells.exists_homMk_eq i.hom
  let j : SSet.Edge x₀.pt y := j₀.ofEq hxa.symm rfl
  have hj : IsInvertibleEdge j := (isInvertibleEdge_iff_edge j).2 <|
    (isInvertibleEdge_iff_edge j₀).1 <| (isInvertibleEdge_iff_isIso_class j₀).2 <| by
      exact (congrArg IsIso (show homotopyHom j₀ = i.hom from hj₀)).mpr i.isIso_hom
  have hsy : IsSmoothPoint V y := hs.of_isInvertibleEdge j hj
  obtain ⟨X', hsep, -, hqa, eX, heX, -⟩ := exists_scheme_unitLocus A₀ Q.f hfs
  let α := unitLocusPointsIso (F := Q.action.space) (A₀ := A₀) Q.f e he eX heX
  have : IsSeparated X'.hom := hsep
  have : CompactSpace X'.left := hqa.1
  have hsS : IsSmoothPoint W' (imagePoint (P := Qs) η₁ pa) :=
    isSmoothPoint_unitLocusChart (A := Q.action) (A₀ := A₀) Q.f hfs e he (BG := BG₀) hη₀ hη₁ φ hφ
      hfac
  have hover : IsEquivalenceOver W₁.hom V.obj.hom g.left := by
    refine isEquivalenceOver_of_chartPoints (P := Qs) (η := η₁) hT hη₁.2.1 hV g u₀ u₁ hu
      (fun b b' d => exists_homotopyHom_imageEdge_eq_quotient (BG := BG₀) (W := W') η₀ φ hfac hφ
        hη₀ hη₁ α d)
      (fun b b' => imageEdge_injective_quotient (BG := BG₀) (W := W') η₀ φ hfac hη₀)
      (fun b b' d => exists_homotopyHom_imageEdge_eq (P := Qs) hff d)
      (fun b b' => imageEdge_injective (P := Qs) hff)
      (exists_discretePoint_relation (W := W')
        ⟨imagePoint (P := Qs) η₁ pa, pa.base, hom_app_imagePoint (P := Qs) η₁ pa⟩ hsS)
      (exists_discretePoint_relation (W := V)
        ⟨y, pa.base, hom_app_imagePoint (P := Qs) (η₁ ≫ g) pa⟩ hsy)
      (exists_covering_edge_unitLocusChart (A := Q.action) (A₀ := A₀) Q.f e he hT hη₁) fun w => ?_
    obtain ⟨y', d, hd', ⟨l⟩⟩ := hcov w
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hj
    exact ⟨y', d, hd', ⟨(InfinityCat.exists_compStruct I.inv l).choose⟩⟩
  exact ⟨ObjectProperty.homMk (e₁ ≫ g), he₁.isEquivalence.comp hover.isEquivalence⟩

end LanglandsSpectral.FrameScheme

end
