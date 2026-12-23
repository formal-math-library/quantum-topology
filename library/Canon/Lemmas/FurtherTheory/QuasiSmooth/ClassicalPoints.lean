import Canon.DerivedGeometry.AffineOpenCover
import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.OpenRanges
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ChartGlue
import Canon.Lemmas.FurtherTheory.QuasiSmooth.SchemePointsSheaf
import Canon.DerivedGeometry.QuasiSmooth.Sing
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The classical scheme is the underlying scheme

When a scheme underlies a prestack with a cover by affine opens, and dg algebras model animated
algebras, the classical scheme glued from the charts has the points of that scheme: each chart
gives an open immersion, the charts cover, and two charts through a point agree on basic opens
through it.

## Main results

* `FurtherTheory.QuasiSmooth.exists_classicalSchemePointsIso`: the comparison, compatible with
  the open immersions of the charts.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat InfinityCat AlgebraicGeometry

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

variable (s : ∀ x, (algSpec (CommRingCat.of k)).obj
    (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ X₀)

/-- The point of a scheme given by a point of the classical scheme in a chart. -/
def chartValue {S : CommAlgCat.{u} k} (y : AffineChart Z) (a : y.classicalAlgebra ⟶ S) :
    (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀ :=
  (algSpec (CommRingCat.of k)).map ((chartRingIso y).hom ≫ a).op ≫ s y.1.1.1

/-- The point of a scheme is natural in the algebra of values. -/
theorem chartValue_comp {S T : CommAlgCat.{u} k} (y : AffineChart Z) (a : y.classicalAlgebra ⟶ S)
    (g : S ⟶ T) :
    chartValue s y (a ≫ g) = (algSpec (CommRingCat.of k)).map g.op ≫ chartValue s y a := by
  simp only [chartValue, op_comp, Functor.map_comp, Category.assoc]

section Natural

variable (hs : ∀ x y (c : SSet.Edge x y),
    (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y)
include hs

/-- Points related along a map of charts give one point of the scheme. -/
theorem chartValue_isChartMap {y y' : AffineChart Z} {f : y.algebra.1 ⟶ y'.algebra.1}
    (hf : IsChartMap y y' f) {S : CommAlgCat.{u} k} (b : y'.classicalAlgebra ⟶ S) :
    chartValue s y ((CommAlgCat.ofHom (zeroHomologyMap f) :
      y.classicalAlgebra ⟶ y'.classicalAlgebra) ≫ b) = chartValue s y' b := by
  obtain ⟨E, hE⟩ := hf
  let ε : SSet.Edge y.1.1.1 y'.1.1.1 := SSet.Edge.mk E.edge.1.1
    (congrArg (fun w : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.src_eq)
    (congrArg (fun w : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌ => w.1.1) E.tgt_eq)
  have hsq : pointMap (animatedAlgebras.piZero k) Z.proj ε ≫ (chartRingIso y').hom =
      (chartRingIso y).hom ≫ (CommAlgCat.ofHom (zeroHomologyMap f) :
        y.classicalAlgebra ⟶ y'.classicalAlgebra) := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨c, rfl⟩ := y.piZeroEquiv.surjective x
    change y'.piZeroEquiv.symm
        ((pointMap (animatedAlgebras.piZero k) Z.proj ε).hom (y.piZeroEquiv c)) =
      zeroHomologyMap f (y.piZeroEquiv.symm (y.piZeroEquiv c))
    rw [AffineChart.pointMap_piZeroEquiv E hE ε rfl c, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hs _ _ ε))
  refine (congrArg (fun m => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op m) ≫ s y.1.1.1)
    ((congrArg (· ≫ b) hsq).trans (Category.assoc _ _ _)).symm).trans ?_
  simp only [op_comp, Functor.map_comp, Category.assoc]

/-- The map from the points in the charts to the points of the scheme. -/
def chartPointsToScheme : unopUnop _ ⋙ chartPoints Z ⟶ schemePointsPresheaf X₀ where
  app T := ↾(Quot.lift (fun p => ULift.up.{u + 1} (chartValue s p.1 p.2)) fun p q h => by
    obtain ⟨f, hf, h⟩ := h
    exact congrArg ULift.up ((congrArg (chartValue s p.1) h.symm).trans
      (chartValue_isChartMap s hs hf q.2)))
  naturality T T' g := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with
    | mk p => exact congrArg ULift.up (chartValue_comp s p.1 p.2 g.unop.unop)

end Natural

variable (hs : ∀ x y (c : SSet.Edge x y),
    (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y)
  (hfull : ∀ x v (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)),
    (algSpec _).map g.op ≫ s x = s (Z.classicalPointVertex v) →
      ∃ b : SSet.Edge x (Z.classicalPointVertex v),
        pointMap (animatedAlgebras.piZero k) Z.proj b = g)
  (hsurj : ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
    ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
      (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) = σ)

omit [Algebra ℚ k] in
include hs hfull hsurj in
/-- The point of a chart is an open immersion. -/
theorem isOpenImmersion_chart (y : AffineChart Z) : IsOpenImmersion (s y.1.1.1).left := by
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  exact (isOpenImmersion_pointFunction hs hfull hsurj
    ((vertex_mem_fullSubcomplex_iff _).1 hy) hP hinit).1

include hs hfull hsurj in
/-- Distinct points in one chart give distinct points of the scheme. -/
theorem chartValue_injective (y : AffineChart Z) {S : CommAlgCat.{u} k}
    {a a' : y.classicalAlgebra ⟶ S} (h : chartValue s y a = chartValue s y a') : a = a' := by
  have := isOpenImmersion_chart s hs hfull hsurj y
  have : Mono (s y.1.1.1) := Over.mono_of_mono_left _
  have h₁ := (cancel_mono (s y.1.1.1)).1 h
  exact (cancel_epi (chartRingIso y).hom).1
    (Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective h₁))

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hs hfull hsurj hT in
/-- Two points of charts with the same point of the scheme agree near each prime: some element
outside it forces them to be glued wherever it is invertible. -/
theorem exists_glue_near {S : CommAlgCat.{u} k} (p q : Σ y : AffineChart Z, (y.classicalAlgebra ⟶ S))
    (h : chartValue s p.1 p.2 = chartValue s q.1 q.2) (Q : Ideal S) [Q.IsPrime] :
    ∃ r ∉ Q, ∀ (T : CommAlgCat.{u} k) (g : S ⟶ T), IsUnit (g.hom r) →
      (Quot.mk _ ⟨p.1, p.2 ≫ g⟩ : (chartPoints Z).obj T) = Quot.mk _ ⟨q.1, q.2 ≫ g⟩ := by
  let K : CommAlgCat.{u} k := CommAlgCat.of k Q.ResidueField
  let ρ : S ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S Q.ResidueField)
  obtain ⟨v, j, hj⟩ := hsurj K (chartValue s p.1 (p.2 ≫ ρ))
  have key : ∀ (y : AffineChart Z) (c : y.classicalAlgebra ⟶ S),
      chartValue s y (c ≫ ρ) = chartValue s p.1 (p.2 ≫ ρ) →
        ∃ e : SSet.Edge y.1.1.1 (Z.classicalPointVertex v),
          pointMap (animatedAlgebras.piZero k) Z.proj e =
            (chartRingIso y).hom ≫ c ≫ ρ ≫ j.inv := by
    intro y c hc
    refine hfull _ v _ ?_
    have h₁ : chartValue s y (c ≫ ρ ≫ j.inv) =
        (algSpec _).map j.inv.op ≫ (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) := by
      rw [hj, ← hc, ← chartValue_comp, Category.assoc]
    refine h₁.trans ?_
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, j.hom_inv_id, op_id,
      CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  obtain ⟨e, he⟩ := key p.1 p.2 rfl
  obtain ⟨e', he'⟩ := key q.1 q.2 (by
    rw [chartValue_comp, chartValue_comp]
    exact congrArg (_ ≫ ·) h.symm)
  have hfield : IsField (pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)) :=
    MulEquiv.isField (Field.toIsField Q.ResidueField)
      (CommAlgCat.algEquivOfIso j).toRingEquiv.toMulEquiv
  obtain ⟨r, hr, hmove⟩ := exists_common_chart_near hT p q hfield (ρ ≫ j.inv) e e' he he' Q
    fun z hz hmem => by
      have h₁ := hz.map j.hom.hom
      have h₂ : j.hom.hom (j.inv.hom (ρ.hom z)) = ρ.hom z :=
        congrArg (fun m : K ⟶ K => m.hom (ρ.hom z)) j.inv_hom_id
      exact (h₂ ▸ h₁ : IsUnit (algebraMap S Q.ResidueField z)).ne_zero
        (Q.algebraMap_residueField_eq_zero.2 hmem)
  refine ⟨r, hr, fun T g hu => ?_⟩
  obtain ⟨w, a, b, ha, hb⟩ := hmove T g hu
  have hv : ∀ {y₁ y₂ : Σ y : AffineChart Z, (y.classicalAlgebra ⟶ T)},
      (Quot.mk _ y₁ : (chartPoints Z).obj T) = Quot.mk _ y₂ →
        chartValue s y₁.1 y₁.2 = chartValue s y₂.1 y₂.2 := fun h =>
    congrArg ULift.down (congrArg ((chartPointsToScheme s hs).app (op (op T))) h)
  have hab : chartValue s w a = chartValue s w b := by
    rw [← hv ha, ← hv hb, chartValue_comp, chartValue_comp, h]
  exact ha.trans ((congrArg (fun m => (Quot.mk _ ⟨w, m⟩ : (chartPoints Z).obj T))
    (chartValue_injective s hs hfull hsurj w hab)).trans hb.symm)

include hs hfull hsurj hT in
/-- The comparison is locally injective. -/
theorem isLocallyInjective_chartPointsToScheme :
    Presheaf.IsLocallyInjective (zariskiTopology k) (chartPointsToScheme s hs) where
  equalizerSieve_mem {T} x y h := by
    induction x using Quot.ind with
    | mk p => induction y using Quot.ind with
      | mk q =>
        refine not_not.1 fun hne => ?_
        obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
        have := hQ.isPrime
        obtain ⟨r, hr, hglue⟩ :=
          exists_glue_near s hs hfull hsurj hT p q (congrArg ULift.down h) Q
        exact hr (hle (Ideal.subset_span fun S g hg => hglue S g hg))

variable (hcover : HasAffineOpenCover Z)

omit [Algebra ℚ k] in
include hs hfull hsurj hT hcover in
/-- The charts cover the scheme. -/
theorem exists_chart_mem_range (z : X₀.left) :
    ∃ y : AffineChart Z, z ∈ Set.range (s y.1.1.1).left := by
  obtain ⟨v, hv, hrange⟩ := exists_fieldPoint_range_eq hsurj z
  obtain ⟨y₀, hy₀, ⟨e⟩⟩ := hcover _ hv
  obtain ⟨y, -, e₂, -⟩ := exists_chart_of_isAffineOpenPoint hT hy₀
  obtain ⟨P, hP, hy, hinit⟩ := hy₀
  have hy₁ : y₀ ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hy
  refine ⟨y, ?_⟩
  have hmem := (classicalPointVertex_mem_iff_range_subset hsurj hs hfull hP hy₁ hinit v).1
    (hP.mem_of_edge e hy₁)
  rw [hrange] at hmem
  rw [← hs _ _ e₂] at hmem
  exact Set.range_comp_subset_range _ _ (hmem rfl)

include hs hfull hsurj hT hcover in
/-- The comparison is locally surjective. -/
theorem isLocallySurjective_chartPointsToScheme :
    Presheaf.IsLocallySurjective (zariskiTopology k) (chartPointsToScheme s hs) where
  imageSieve_mem {T} x := by
    let S₀ : CommAlgCat.{u} k := T.unop
    refine not_not.1 fun hne => ?_
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    let σ := x.down
    obtain ⟨y, hy⟩ := exists_chart_mem_range s hs hfull hsurj hT hcover
      (σ.left (⟨Q, hQ.isPrime⟩ : PrimeSpectrum S₀))
    have := isOpenImmersion_chart s hs hfull hsurj y
    obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := σ.left ⁻¹' Set.range (s y.1.1.1).left) hy
        ((s y.1.1.1).left.isOpenEmbedding.isOpen_range.preimage σ.left.continuous)
    refine hr (hle (Ideal.subset_span fun S g hg => ?_))
    have hrange : Set.range (((algSpec (CommRingCat.of k)).map g.op ≫ σ).left) ⊆
        Set.range (s y.1.1.1).left := by
      rintro _ ⟨P, rfl⟩
      exact hsub fun hP => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hP hg)
    let l : (algSpec (CommRingCat.of k)).obj (op S) ⟶ (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) Z.proj y.1.1.1)) :=
      Over.homMk (IsOpenImmersion.lift (s y.1.1.1).left _ hrange) (by
        rw [← Over.w (s y.1.1.1), IsOpenImmersion.lift_fac_assoc, Over.w])
    let g' := (algSpec.fullyFaithful.preimage l).unop
    refine ⟨Quot.mk _ ⟨y, (chartRingIso y).inv ≫ g'⟩, ULift.ext _ _ ?_⟩
    change chartValue s y ((chartRingIso y).inv ≫ g') = (algSpec _).map g.op ≫ σ
    rw [chartValue, Iso.hom_inv_id_assoc, Quiver.Hom.op_unop,
      Functor.FullyFaithful.map_preimage]
    exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- **The classical scheme is the underlying scheme.**  If a scheme underlies a prestack with a
cover by affine opens, its points are those of the classical scheme, the charts becoming open
immersions. -/
theorem exists_classicalSchemePointsIso (hT : InfinityCat.IsEquivalence (toAnimated k))
    {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}
    (he : IsUnderlyingScheme Z.obj X₀ e) (hstack : IsDerivedStack Z.obj)
    (hcover : HasAffineOpenCover Z) :
    ∃ (F : ∀ y : AffineChart Z,
        (algSpec (CommRingCat.of k)).obj (op y.classicalAlgebra) ⟶ X₀)
      (I : classicalSchemePoints Z hstack hcover ≅ schemePointsPresheaf X₀),
      (∀ y, IsOpenImmersion (F y).left) ∧
        ∀ y, uliftYonedaEquiv (y.classicalMap hstack hcover ≫ I.hom) = ULift.up (F y) := by
  obtain ⟨s, hs, hfull, hsurj⟩ := exists_pointFunction he
  have := isLocallyInjective_chartPointsToScheme s hs hfull hsurj hT
  have := isLocallySurjective_chartPointsToScheme s hs hfull hsurj hT hcover
  let J := zariskiTopology k
  let ψ := chartPointsToScheme s hs
  have : IsIso ((presheafToSheaf J (Type (u + 1))).map ψ) :=
    (J.W_iff ψ).1 (J.W_of_isLocallyBijective ψ)
  have hiso : IsIso (sheafifyMap J ψ) :=
    Functor.map_isIso (sheafToPresheaf J (Type (u + 1)))
      ((presheafToSheaf J (Type (u + 1))).map ψ)
  have := isIso_toSheafify J (isSheaf_schemePoints X₀)
  let I : classicalSchemePoints Z hstack hcover ≅ schemePointsPresheaf X₀ :=
    @asIso _ _ _ _ (sheafifyMap J ψ) hiso ≪≫ (asIso (toSheafify J (schemePointsPresheaf X₀))).symm
  have hI : toSheafify J (unopUnop _ ⋙ chartPoints Z) ≫ I.hom = ψ := by
    change toSheafify J _ ≫ sheafifyMap J ψ ≫ inv (toSheafify J (schemePointsPresheaf X₀)) = ψ
    rw [← Category.assoc, ← toSheafify_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨fun y => chartValue s y (𝟙 _), I, fun y => ?_, fun y => ?_⟩
  · have := isOpenImmersion_chart s hs hfull hsurj y
    change IsOpenImmersion (((algSpec (CommRingCat.of k)).map _).left ≫ (s y.1.1.1).left)
    have : IsIso ((algSpec (CommRingCat.of k)).map
        ((chartRingIso y).hom ≫ 𝟙 y.classicalAlgebra).op).left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map
        ((chartRingIso y).hom ≫ 𝟙 y.classicalAlgebra).op)))
    infer_instance
  · refine (congrArg uliftYonedaEquiv (uliftYonedaEquiv_symm_comp _ _)).trans
      ((Equiv.apply_symm_apply _ _).trans ?_)
    exact congrArg (fun η : (unopUnop _ ⋙ chartPoints Z) ⟶ schemePointsPresheaf X₀ =>
      η.app (op (op y.classicalAlgebra)) (Quot.mk _ ⟨y, 𝟙 y.classicalAlgebra⟩)) hI

end

end FurtherTheory.QuasiSmooth
