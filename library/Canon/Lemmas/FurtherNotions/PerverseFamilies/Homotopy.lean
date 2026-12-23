/-
Homotopy invariance of vanishing cycles, and pull back along submersions.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingTriangle
import Canon.Lemmas.MicrolocalSheaf.Derived.ProperSupport
import Canon.Lemmas.MicrolocalSheaf.IntervalFibres
import Canon.Lemmas.MicrolocalSheaf.SupportBridge
import Canon.Lemmas.FurtherNotions.PerverseFamilies.SpaceComplex
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Vanishing cycles under homotopies and submersions

Vanishing cycles are pulled back along submersions, and homotopic maps act equally on them.
-/

noncomputable section

namespace FurtherNotions.PerverseFamilies

/-!
### Base change along projections which forget a real coordinate

Direct images of complexes of flasque sheaves commute with the inverse image along the projection
from the product with the line, as an open set with intervals as fibres has the cohomology of its
image.

#### Main results

* `FurtherNotions.PerverseFamilies.quasiIso_adjunct_lineImage`
-/

section LineBaseChange

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer TopCat.Sheaf.Microlocal
  TopCat.SheafComplex TopCat.CohomologicalSystem

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k] {Y Z : TopCat.{0}} (q : Z ⟶ Y)

/-- The projection which forgets a real coordinate. -/
def lineFst (Y : TopCat.{0}) : TopCat.of (Y × ℝ) ⟶ Y :=
  TopCat.ofHom ContinuousMap.fst

/-- The product of a map with the identity of the line. -/
def lineMap : TopCat.of (Z × ℝ) ⟶ TopCat.of (Y × ℝ) :=
  TopCat.ofHom (q.hom.prodMap (.id ℝ))

/-- The points over `V` with coordinate near `t`. -/
def box (V : Opens Y) (t ε : ℝ) : Opens (TopCat.of (Y × ℝ)) :=
  ⟨{p | p.1 ∈ V ∧ |p.2 - t| < ε}, (V.2.preimage continuous_fst).inter
    (isOpen_lt (f := fun p : Y × ℝ => |p.2 - t|) (by fun_prop) continuous_const)⟩

/-- An open subset of the product with the line contains a box about each of its points, over a
neighbourhood as small as one likes. -/
theorem exists_box_le {W : Opens (TopCat.of (Y × ℝ))} {y : Y} {t : ℝ} (h : (y, t) ∈ W) {V : Opens Y}
    (hy : y ∈ V) : ∃ V' ≤ V, y ∈ V' ∧ ∃ ε > 0, box V' t ε ≤ W := by
  obtain ⟨A, B, hA, hB, hyA, htB, hAB⟩ := isOpen_prod_iff.1 W.2 y t h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB t htB
  exact ⟨⟨A, hA⟩ ⊓ V, inf_le_right, ⟨hyA, hy⟩, ε, hε, fun p hp => hAB ⟨hp.1.1, hb hp.2⟩⟩

variable {J : SheafComplex k Z} {J' : SheafComplex k (TopCat.of (Z × ℝ))}
  (v : J ⟶ (directImageFunctor k (lineFst Z)).obj J')

/-- The direct image of a map to a direct image along the projection. -/
def lineImage : (directImageFunctor k q).obj J ⟶
    (directImageFunctor k (lineFst Y)).obj ((directImageFunctor k (lineMap q)).obj J') :=
  (directImageFunctor k q).map v

/-- **Direct images commute with the inverse image along a projection which forgets a real
coordinate.** -/
theorem quasiIso_adjunct_lineImage [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    (hflJ : ∀ i, (J.X i).IsFlasque) {n₀ : ℤ} (hbJ : ∀ i < n₀, IsZero (J.X i))
    (hflJ' : ∀ i, (J'.X i).IsFlasque) {m₀ : ℤ} (hbJ' : ∀ i < m₀, IsZero (J'.X i))
    (hv : QuasiIso (((imageAdjunction k (lineFst Z)).homEquiv _ _).symm v)) :
    QuasiIso (((imageAdjunction k (lineFst Y)).homEquiv _ _).symm (lineImage q v)) := by
  have hpt := (quasiIso_adjunct_iff_germBijective (g := lineFst Z) (u := v) hflJ hbJ hflJ' hbJ').1
    hv
  have FB := isFibrewiseBijective_sectionsComparison v hflJ hbJ hflJ' hbJ' ⊤ ⊤
    fun j z _ _ => hpt j z
  have hbox : ∀ (i : ℤ) (V : Opens Y) (t ε : ℝ), 0 < ε →
      ∃ h : Opens.comap (lineMap q).hom (box V t ε) ≤
        Opens.comap (lineFst Z).hom (Opens.comap q.hom V),
      Function.Bijective fun a => (sectionsSystem J' hflJ' hbJ').res i h
        ((sectionsComparison v hflJ hbJ hflJ' hbJ').app i (Opens.comap q.hom V) a) := by
    intro i V t ε hε
    refine ⟨fun p hp => hp.1, FB i (Opens.comap q.hom V) le_top _ _ le_top
      (fun x hx => ⟨t, hx, show |t - t| < ε by simpa using hε⟩) fun x => ?_⟩
    refine ⟨fun a ha b hb c hc => ⟨ha.1, ?_⟩⟩
    have h₁ := abs_lt.1 ha.2
    have h₂ := abs_lt.1 hb.2
    exact abs_lt.2
      ⟨h₁.1.trans_le (sub_le_sub_right hc.1 t), (sub_le_sub_right hc.2 t).trans_lt h₂.2⟩
  refine (quasiIso_adjunct_iff_germBijective (g := lineFst Y) (u := lineImage q v)
    (isFlasque_pushforward_X hflJ) (isZero_pushforward_X hbJ)
    (isFlasque_pushforward_X hflJ') (isZero_pushforward_X hbJ')).2 ?_
  rintro i ⟨y, t⟩
  constructor
  · intro V hV a W hW hyW ha
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective _ a
    let c₀ : cocycles J i (Opens.comap q.hom V) := ⟨c.1, c.2⟩
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff _ _).1 ha
    obtain ⟨V', hV', hy, ε, hε, hb⟩ := exists_box_le (hyW ⟨rfl, rfl⟩) (hV rfl)
    obtain ⟨h, hB, -⟩ := hbox i V' t ε hε
    have hq : Opens.comap q.hom V' ≤ Opens.comap q.hom V := fun z hz => hV' hz
    have hb' : Opens.comap (lineMap q).hom (box V' t ε) ≤ Opens.comap (lineMap q).hom W :=
      fun z hz => hb hz
    have h₀ : cohomologyClass J (cocyclesRes J hq c₀) = 0 := by
      refine hB (Eq.trans ?_ ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
      refine (cohomologyClass_eq_zero_iff J' _).2
        ⟨TopCat.SheafComplex.res J' hb' e, isRel_bot _, ?_⟩
      refine (res_diff ..).symm.trans ((congrArg (TopCat.SheafComplex.res J' hb') he).trans ?_)
      refine (TopCat.SheafComplex.res_res (F := J') hb' (OrderHomClass.mono
        (Opens.comap (lineMap q).hom) hW) (sectionsMap v i (Opens.comap q.hom V) c.1)).trans ?_
      exact ((congrArg (TopCat.SheafComplex.res J' h) (sectionsMap_res v hq c.1)).trans
        (TopCat.SheafComplex.res_res _ _ _)).symm
    obtain ⟨f, -, hf⟩ := (cohomologyClass_eq_zero_iff J _).1 h₀
    exact ⟨V', hV', Set.singleton_subset_iff.2 hy,
      (cohomologyClass_eq_zero_iff _ _).2 ⟨f, isRel_bot _, hf⟩⟩
  · intro W hyW b
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective _ b
    let c₀ : cocycles J' i (Opens.comap (lineMap q).hom W) := ⟨c.1, c.2⟩
    obtain ⟨V', -, hy, ε, hε, hb⟩ := exists_box_le (hyW ⟨rfl, rfl⟩) (V := ⊤) trivial
    obtain ⟨h, -, hB⟩ := hbox i V' t ε hε
    have hb' : Opens.comap (lineMap q).hom (box V' t ε) ≤ Opens.comap (lineMap q).hom W :=
      fun z hz => hb hz
    obtain ⟨a, ha⟩ := hB (cohomologyClass J' (cocyclesRes J' hb' c₀))
    obtain ⟨d, rfl⟩ := cohomologyClass_surjective J a
    let d₀ : cocycles ((directImageFunctor k q).obj J) i V' := ⟨d.1, d.2⟩
    obtain ⟨f, -, hf⟩ := (cohomologyClass_eq_iff J' _ _).1 ha
    refine ⟨V', Set.singleton_subset_iff.2 hy, cohomologyClass _ d₀, box V' t ε, hb,
      fun p hp => hp.1, ?_, (cohomologyClass_eq_iff _ _ _).2 ⟨f, isRel_bot _, hf⟩⟩
    rintro p ⟨hp, -⟩
    rw [Set.mem_singleton_iff.1 hp]
    exact ⟨hy, show |t - t| < ε by simpa using hε⟩

end LineBaseChange

/-!
### Vanishing cycles on the product with the line

The vanishing cycles of a function on the product of a space with the line which does not depend on
the second coordinate are the inverse image of those of the function on the space.

#### Main results

* `FurtherNotions.PerverseFamilies.quasiIso_vanishingCyclesMap_line`
-/

section LineCycles

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k]

/-- A bounded below complex has a bounded below K-injective resolution by injective sheaves. -/
theorem exists_injective {S : TopCat.{0}} (D : SheafComplex k S) [D.IsStrictlyGE 0] :
    ∃ (J : SheafComplex k S) (r : D ⟶ J), Mono r ∧ QuasiIso r ∧ (∀ n, Injective (J.X n)) ∧
      J.IsStrictlyGE (-1) := by
  obtain ⟨J, r, h₁, h₂, h₃, h₄⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective D (-1) 0
  exact ⟨J, r, h₁, h₂, h₃, h₄⟩

section Homeo

variable {Z Z' Y : TopCat.{0}} (σ : Z' ⟶ Z) (g : Z ⟶ Y) {A : SheafComplex k Y}
  {B : SheafComplex k Z'}

/-- The adjunct of a map to the direct image along a composite with a homeomorphism. -/
theorem quasiIso_adjunct_of_isIso [IsIso σ]
    (v : A ⟶ (directImageFunctor k g).obj ((directImageFunctor k σ).obj B))
    (hv : QuasiIso (((imageAdjunction k (σ ≫ g)).homEquiv A B).symm v)) :
    QuasiIso (((imageAdjunction k g).homEquiv A _).symm v) := by
  have e := inverseImageComp_comp_homEquiv_symm (G := g) (G' := σ) v
    (𝟙 ((directImageFunctor k σ).obj B))
  have h₁ : v ≫ (directImageFunctor k g).map (𝟙 ((directImageFunctor k σ).obj B)) = v :=
    (congrArg (v ≫ ·) ((directImageFunctor k g).map_id _)).trans (Category.comp_id v)
  have hc : IsIso (((imageAdjunction k σ).homEquiv _ B).symm (𝟙 _)) := by
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
    have : ∀ n, IsIso (((imageAdjunction k σ).counit.app B).f n) := fun n =>
      have hσ : Topology.IsOpenEmbedding σ := (TopCat.homeoOfIso (asIso σ)).isOpenEmbedding
      have := isIso_openCounit (R := k) hσ
      inferInstanceAs (IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction
        (ModuleCat.{0} k) σ).counit.app (B.X n)))
    exact HomologicalComplex.Hom.isIso_of_components _
  refine quasiIso_of_inverseImage (ι := Unit) (fun _ => σ)
    (fun z => ⟨(), inv σ z, ConcreteCategory.congr_hom (IsIso.inv_hom_id σ) z⟩) _ fun _ => ?_
  have h₂ : QuasiIso ((inverseImageComp σ g).hom.app A ≫
      ((imageAdjunction k (σ ≫ g)).homEquiv A B).symm v) := inferInstance
  have h₃ : QuasiIso ((inverseImageFunctor k σ).map (((imageAdjunction k g).homEquiv _ _).symm v) ≫
      ((imageAdjunction k σ).homEquiv _ B).symm (𝟙 _)) := by
    rw [← e]
    exact h₁.symm ▸ h₂
  exact (quasiIso_iff_comp_right _ _).1 h₃

end Homeo

section Line

variable {U P P' : TopCat.{0}} {f : U → ℂ} {f' : TopCat.of (U × ℝ) → ℂ}
  (hf : ∀ u, f' u = f (lineFst U u))

/-- The cover by logarithms of a product with the line is the product of the cover. -/
def expCoverLine : expCover f' ⟶ TopCat.of (expCover f × ℝ) :=
  TopCat.ofHom ⟨fun y => (⟨(y.1.1.1, y.1.2), y.2.trans (hf _)⟩, y.1.1.2), by fun_prop⟩

instance isIso_expCoverLine : IsIso (expCoverLine hf) :=
  ⟨TopCat.ofHom ⟨fun y => ⟨((y.1.1.1, y.2), y.1.1.2), y.1.2.trans (hf (y.1.1.1, y.2)).symm⟩,
    by fun_prop⟩, rfl, rfl⟩

/-- The cover by logarithms of a second countable space is second countable. -/
theorem secondCountable_expCover [SecondCountableTopology U] :
    SecondCountableTopology (expCover f) :=
  have h := Topology.IsInducing.subtypeVal (t := {p : ↑U × ℂ | Complex.exp p.2 = f p.1})
  h.secondCountableTopology

/-- The cover by logarithms of a continuous function on a locally compact space is locally
compact. -/
theorem locallyCompact_expCover [LocallyCompactSpace U] (hc : Continuous f) :
    LocallyCompactSpace (expCover f) :=
  (isClosed_eq (f := fun p : ↑U × ℂ => Complex.exp p.2) (g := fun p => f p.1) (by fun_prop)
    (by fun_prop)).locallyCompactSpace

/-- Direct images from the covers by logarithms commute with the inverse image to the product with
the line. -/
theorem quasiIso_adjunct_map_line [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U]
    (hc : Continuous f) {D : SheafComplex k (expCover f)} [D.IsStrictlyGE 0]
    {D' : SheafComplex k (expCover f')} [D'.IsStrictlyGE 0] {I : SheafComplex k (expCover f)}
    {I' : SheafComplex k (expCover f')} [I.IsKInjective] [I'.IsKInjective]
    (hI : ∀ n, Injective (I.X n)) (r : D ⟶ I) [QuasiIso r] (r' : D' ⟶ I') [Mono r'] [QuasiIso r']
    (e : I ⟶ (directImageFunctor k (expCoverMap (exp_coverLog (G := lineFst U) hf))).obj I')
    (he : QuasiIso (((imageAdjunction k (expCoverMap (exp_coverLog (G := lineFst U) hf))).homEquiv
      _ _).symm e)) :
    QuasiIso (((imageAdjunction k (lineFst U)).homEquiv
      ((directImageFunctor k (expProjection f)).obj I)
      ((directImageFunctor k (expProjection f')).obj I')).symm
        ((directImageFunctor k (expProjection f)).map e)) := by
  obtain ⟨J, s, _, _, hJ, _⟩ := exists_injective D
  obtain ⟨J', s', _, _, hJ', _⟩ := exists_injective D'
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J (-1)
  have : J'.IsKInjective := CochainComplex.isKInjective_of_injective J' (-1)
  obtain ⟨c, hsc⟩ := exists_extension s hI r
  obtain ⟨b, hb⟩ := exists_extension r' hJ' s'
  have : QuasiIso (s ≫ c) := hsc ▸ inferInstance
  have : QuasiIso (r' ≫ b) := hb ▸ inferInstance
  have : QuasiIso c := quasiIso_of_comp_left s c
  have : QuasiIso b := quasiIso_of_comp_left r' b
  let g := expCoverMap (exp_coverLog (G := lineFst U) hf)
  let σ := expCoverLine hf
  let v : J ⟶ (directImageFunctor k (lineFst (expCover f))).obj ((directImageFunctor k σ).obj J') :=
    c ≫ e ≫ (directImageFunctor k g).map b
  have hv : QuasiIso (((imageAdjunction k g).homEquiv J J').symm v) := by
    have h : ((imageAdjunction k g).homEquiv J J').symm (c ≫ e ≫ (directImageFunctor k g).map b) =
        (inverseImageFunctor k g).map c ≫ ((imageAdjunction k g).homEquiv _ _).symm e ≫ b := by
      rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
    have h' : QuasiIso ((inverseImageFunctor k g).map c ≫
      ((imageAdjunction k g).homEquiv _ _).symm e ≫ b) := inferInstance
    exact h ▸ h'
  have hv' := quasiIso_adjunct_of_isIso σ (lineFst (expCover f)) v hv
  have : T2Space (expCover f) := inferInstanceAs (T2Space {p : ↑U × ℂ // Complex.exp p.2 = f p.1})
  have := locallyCompact_expCover hc
  have := secondCountable_expCover (f := f)
  have hfl := fun i => MicrolocalSheaf.isFlasque_of_injective (J.X i)
  have hfl' := fun i => MicrolocalSheaf.isFlasque_of_injective (J'.X i)
  have h := quasiIso_adjunct_lineImage (expProjection f) v hfl
    (fun i hi => J.isZero_of_isStrictlyGE (-1) i hi) (isFlasque_pushforward_X hfl')
    (isZero_pushforward_X fun i hi => J'.isZero_of_isStrictlyGE (-1) i hi) hv'
  let G := imageAdjunction k (lineFst U)
  let π := directImageFunctor k (expProjection f)
  let π' := directImageFunctor k (expProjection f')
  let e' : π.obj I ⟶ (directImageFunctor k (lineFst U)).obj (π'.obj I') := π.map e
  have h₁ : lineImage (expProjection f) v =
      π.map c ≫ e' ≫ (directImageFunctor k (lineFst U)).map (π'.map b) :=
    (π.map_comp c (e ≫ (directImageFunctor k g).map b)).trans
      (congrArg (π.map c ≫ ·) (π.map_comp e ((directImageFunctor k g).map b)))
  have h₂ : (G.homEquiv (π.obj J) (π'.obj J')).symm (π.map c ≫ e' ≫
      (directImageFunctor k (lineFst U)).map (π'.map b)) =
        (inverseImageFunctor k (lineFst U)).map (π.map c) ≫ (G.homEquiv _ _).symm e' ≫
          π'.map b := by
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  have h₃ : QuasiIso ((inverseImageFunctor k (lineFst U)).map (π.map c) ≫
      (G.homEquiv _ _).symm e' ≫ π'.map b) := h₂ ▸ h₁ ▸ h
  have h₄ : QuasiIso (π.map c) := quasiIso_directImage_map _ _
  have h₅ : QuasiIso (π'.map b) := quasiIso_directImage_map _ _
  have h₆ : QuasiIso ((inverseImageFunctor k (lineFst U)).map (π.map c)) := inferInstance
  exact (quasiIso_iff_comp_right _ (π'.map b)).1 ((quasiIso_iff_comp_left _ _).1 h₃)

/-- **Pull back of vanishing cycles to the product with the line is a quasi-isomorphism.** -/
theorem quasiIso_vanishingCyclesMap_line [T2Space U] [LocallyCompactSpace U]
    [SecondCountableTopology U] (hc : Continuous f) {i : P ⟶ U} {i' : P' ⟶ TopCat.of (U × ℝ)}
    {j : P' ⟶ P} (h : j ≫ i = i' ≫ lineFst U) {C : SheafComplex k U} (h₀ : C.IsStrictlyGE 0)
    {C' : SheafComplex k (TopCat.of (U × ℝ))} (h₀' : C'.IsStrictlyGE 0)
    (c : C ⟶ (directImageFunctor k (lineFst U)).obj C')
    (hC : QuasiIso (((imageAdjunction k (lineFst U)).homEquiv _ _).symm c)) :
    QuasiIso (vanishingCyclesMap k h (exp_coverLog hf) c) := by
  let D := (inverseImageFunctor k (expProjection f)).obj C
  let D' := (inverseImageFunctor k (expProjection f')).obj C'
  have : CochainComplex.IsStrictlyGE D 0 := inferInstance
  have : CochainComplex.IsStrictlyGE D' 0 := inferInstance
  obtain ⟨_, _, _, hI⟩ := resolution_spec k D
  obtain ⟨_, _, _, -⟩ := resolution_spec k D'
  let w := exists_resolution_map k (exp_coverLog hf) c
  have he : QuasiIso (((imageAdjunction k (expCoverMap (exp_coverLog hf))).homEquiv _ _).symm
      w.choose) := by
    refine (quasiIso_iff_comp_left ((inverseImageFunctor k (expCoverMap (exp_coverLog hf))).map
      ((toResolution k _).app _)) _).1 ?_
    rw [map_toResolution_comp_adjunct hf w.choose_spec]
    have h₁ : QuasiIso ((inverseImageFunctor k (expProjection f')).map
      (((imageAdjunction k (lineFst U)).homEquiv _ _).symm c)) := inferInstance
    exact (quasiIso_iff_comp_left ((inverseImageCoverIso hf).hom.app C) _).2 (quasiIso_comp _ _)
  exact quasiIso_restrictCone h _ _ _ hC (quasiIso_adjunct_map_line (D := D) (D' := D') hf hc hI
    ((toResolution k _).app D) ((toResolution k _).app D') w.choose he)

end Line

end LineCycles

/-!
### Homotopy invariance of vanishing cycles

Maps between functions with double covers which are joined by a homotopy that is constant on the
subset of zeros give the same map of vanishing cycles.

#### Main definitions

* `FurtherNotions.PerverseFamilies.Potential.pull A g X`: the pull back along a continuous map.
* `FurtherNotions.PerverseFamilies.Potential.line A`: the pull back to the product with the line.

#### Main results

* `FurtherNotions.PerverseFamilies.Potential.isCartesian_toLine`: vanishing cycles on the product with
  the line.
* `FurtherNotions.PerverseFamilies.Potential.cyclesMap_eq_of_homotopy`: homotopy invariance.
-/

section Homotopy

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer Pretriangulated Set
  TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable (k : Type) [CommRing k]

/-- Vanishing cycles are bounded below. -/
theorem exists_isGE_vanishingCycleFunctor {U P : TopCat.{0}} (f : U → ℂ) (i : P ⟶ U)
    (C : SheafComplex k U) [C.IsStrictlyGE 0] :
    ∃ n, (DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj C)).IsGE n := by
  let D := (inverseImageFunctor k (expProjection f)).obj C
  have hD : CochainComplex.IsStrictlyGE D 0 := inferInstance
  obtain ⟨I, r, hr, hI, hI'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective D 0
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  obtain ⟨a, b, h⟩ := exists_vanishing_triangle f i r
  have h₂ : CochainComplex.IsStrictlyGE ((inverseImageFunctor k i).obj
    ((directImageFunctor k (expProjection f)).obj I)) 0 := inferInstance
  have h₁ : CochainComplex.IsStrictlyGE ((inverseImageFunctor k i).obj C) 0 := inferInstance
  exact DerivedCategory.TStructure.t.plus.ext_of_isTriangulatedClosed₃ _ h
    ⟨0, inferInstanceAs ((DerivedCategory.Q.obj _).IsGE 0)⟩
    ⟨0, inferInstanceAs ((DerivedCategory.Q.obj _).IsGE 0)⟩

instance isStrictlyGE_localSystem {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
    (hp : IsDoubleCovering p) : (localSystem k hp).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
    HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ i hi.ne

namespace Potential

/-- The complex of vanishing cycles is bounded below. -/
theorem isBoundedBelow_cyclesObj (A : Potential) : (A.cyclesObj k).IsBoundedBelow :=
  exists_isGE_vanishingCycleFunctor k _ _ _

section Pull

variable (A : Potential) {V : Type} [TopologicalSpace V] (g : C(V, A.carrier)) (X : Set V)

/-- The pull back of a function and its double cover along a continuous map. -/
def pull : Potential where
  carrier := V
  function v := A.function (g v)
  cover := {z : V × A.cover // g z.1 = A.projection z.2}
  projection z := z.1.1
  isDoubleCovering := by
    refine ⟨A.isDoubleCovering.1.pullback_fst g.continuous, fun v => ?_⟩
    refine (ncard_congr (fun y _ => y.1.2) (fun y hy => ?_) (fun y z hy hz h => ?_)
      fun y hy => ?_).trans (A.isDoubleCovering.2 (g v))
    · exact y.2.symm.trans (congrArg g hy)
    · exact Subtype.ext (Prod.ext (Eq.trans hy (Eq.symm hz)) h)
    · exact ⟨⟨(v, y), Eq.symm hy⟩, rfl, rfl⟩
  zeros := X

/-- The pull back as a map. -/
def toPull (hX : MapsTo g X A.zeros) : A ⟶ A.pull g X where
  map := g
  lift := ⟨fun z => z.1.2, by fun_prop⟩
  function_eq _ := rfl
  mapsTo := hX
  projection_lift z := z.2.symm
  eq_of_lift_eq _ _ h h' := Subtype.ext (Prod.ext h h')

end Pull

/-- The pull back to the product with the line. -/
def line (A : Potential) : Potential :=
  A.pull (V := A.carrier × ℝ) ContinuousMap.fst (Prod.fst ⁻¹' A.zeros)

/-- The map to the pull back to the product with the line. -/
def toLine (A : Potential) : A ⟶ A.line :=
  A.toPull ContinuousMap.fst _ (mapsTo_preimage _ _)

/-- The restriction to the points of the product with a given second coordinate. -/
def slice (A : Potential) (t : ℝ) : A.line ⟶ A where
  map := ⟨fun u => (u, t), by fun_prop⟩
  lift := ⟨fun y => ⟨((A.projection y, t), y), rfl⟩, by
    have := A.isDoubleCovering.1.continuous
    fun_prop⟩
  function_eq _ := rfl
  mapsTo _ h := h
  projection_lift _ := rfl
  eq_of_lift_eq _ _ _ h := congrArg (fun z => z.1.2) h

/-- The pull back to the product with the line, followed by the restriction to a slice, is the
identity. -/
theorem toLine_slice (A : Potential) (t : ℝ) : A.toLine ≫ A.slice t = 𝟙 A :=
  rfl

/-- For a continuous function on a locally compact Hausdorff space with a countable base, the
vanishing cycles of its pull back to the product with the line are the inverse image of its own. -/
theorem isCartesian_toLine (A : Potential) [T2Space A.carrier] [LocallyCompactSpace A.carrier]
    [SecondCountableTopology A.carrier] (hA : Continuous A.function) :
    SpaceComplex.IsCartesian (cyclesMap k A.toLine) := by
  have := isIso_adjunct_localSystemMap (k := k) (hp := A.isDoubleCovering) A.line.isDoubleCovering
    A.toLine.map A.toLine.lift A.toLine.projection_lift A.toLine.eq_of_lift_eq
  have h : QuasiIso (((imageAdjunction k (TopCat.ofHom A.toLine.map)).homEquiv _ _).symm
    (localSystemMap k A.isDoubleCovering A.line.isDoubleCovering A.toLine.map A.toLine.lift
      A.toLine.projection_lift A.toLine.eq_of_lift_eq)) := inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (quasiIso_vanishingCyclesMap_line (U := TopCat.of A.carrier) A.toLine.function_eq hA _
      (isStrictlyGE_localSystem k A.isDoubleCovering)
      (isStrictlyGE_localSystem k A.line.isDoubleCovering) _ h)

/-- **Homotopy invariance.** The pull backs of vanishing cycles along the ends of a homotopy which
is constant on the subset of zeros agree. -/
theorem cyclesMap_slice_eq {A B : Potential} [T2Space B.carrier] [LocallyCompactSpace B.carrier]
    [SecondCountableTopology B.carrier] (hB : Continuous B.function) (H : A ⟶ B.line)
    (hH : ∀ x ∈ B.zeros, ∀ t ∈ unitInterval, H.map (x, t) = H.map (x, 0)) :
    cyclesMap k (H ≫ B.slice 0) = cyclesMap k (H ≫ B.slice 1) := by
  let W := TopCat.of B.zeros
  let S := TopCat.of (W × unitInterval)
  let ι : S ⟶ TopCat.of B.line.zeros :=
    TopCat.ofHom ⟨fun z : B.zeros × unitInterval => ⟨(z.1.1, (z.2 : ℝ)), z.1.2⟩, by fun_prop⟩
  let K : SpaceComplex k := ⟨S, (inverseImageFunctor k ι).obj (B.line.cyclesObj k).complex⟩
  let κ : B.line.cyclesObj k ⟶ K := ⟨ι, 𝟙 _⟩
  have hκ : SpaceComplex.IsCartesian κ := inferInstanceAs (IsIso (𝟙 _))
  have hv := isCartesian_toLine k B hB
  let v : B.cyclesObj k ⟶ K := cyclesMap k B.toLine ≫ κ
  have hv' : SpaceComplex.IsCartesian v := SpaceComplex.isCartesian_comp _ _
  have : T2Space W := inferInstanceAs (T2Space B.zeros)
  have hu : IsIso (directImageAdjunction k v.base).unit := isIso_unit_segmentProj k W
  have hs (t : unitInterval) : ∃ g : K ⟶ B.cyclesObj k, κ ≫ g = cyclesMap k (B.slice t) := by
    obtain ⟨g, -, hg⟩ := SpaceComplex.exists_comp_eq κ (cyclesMap k (B.slice t))
      (TopCat.ofHom ⟨fun w => (w, t), by fun_prop⟩) rfl
    exact ⟨g, hg⟩
  obtain ⟨g, -, hg⟩ := SpaceComplex.exists_comp_eq_right (isBoundedBelow_cyclesObj k A)
    (isBoundedBelow_cyclesObj k B) v (cyclesMap k H ≫ κ)
    (TopCat.ofHom ⟨fun w : B.zeros => ⟨H.map (w, 0), H.mapsTo w.2⟩, (H.map.continuous.comp
      (f := fun w : B.zeros => ((w : B.carrier), (0 : ℝ))) (by fun_prop)).subtype_mk _⟩) (by
      ext z
      exact Subtype.ext (hH _ z.1.2 _ z.2.2).symm)
  have key (t : unitInterval) : cyclesMap k (H ≫ B.slice t) = g := by
    obtain ⟨r, hr⟩ := hs t
    have e : v ≫ r = 𝟙 _ := by
      rw [Category.assoc, hr, ← cyclesMap_comp, toLine_slice, cyclesMap_id]
    rw [cyclesMap_comp, ← hr, ← Category.assoc, ← hg, Category.assoc, e, Category.comp_id]
  exact (key 0).trans (key 1).symm

/-- **Homotopy invariance.** Two pull backs of functions with double covers which are joined by a
homotopy of such maps, constant on the subset of zeros, give the same map of vanishing cycles. -/
theorem cyclesMap_eq_of_homotopy {A B : Potential} [T2Space B.carrier]
    [LocallyCompactSpace B.carrier] [SecondCountableTopology B.carrier]
    (hB : Continuous B.function) {g₀ g₁ : A ⟶ B}
    (H : C(unitInterval × B.carrier, A.carrier)) (M : C(unitInterval × B.cover, A.cover))
    (h₀ : ∀ u, H (0, u) = g₀.map u) (h₁ : ∀ u, H (1, u) = g₁.map u)
    (m₀ : ∀ y, M (0, y) = g₀.lift y) (m₁ : ∀ y, M (1, y) = g₁.lift y)
    (hf : ∀ t u, B.function u = A.function (H (t, u)))
    (hM : ∀ t y, A.projection (M (t, y)) = H (t, B.projection y))
    (hM' : ∀ t y z, B.projection y = B.projection z → M (t, y) = M (t, z) → y = z)
    (hH : ∀ x ∈ B.zeros, ∀ t, H (t, x) = g₀.map x) : cyclesMap k g₀ = cyclesMap k g₁ := by
  let p (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one t
  have hp : Continuous p := continuous_projIcc
  let G : A ⟶ B.line :=
    { map := ⟨fun u => H (p u.2, u.1), by fun_prop⟩
      lift := ⟨fun y => M (p y.1.1.2, y.1.2), by fun_prop⟩
      function_eq := fun u => hf _ _
      mapsTo := fun u hu => (hH u.1 hu _).symm ▸ g₀.mapsTo hu
      projection_lift := fun y => (hM _ _).trans (congrArg (fun u => H (p y.1.1.2, u)) y.2.symm)
      eq_of_lift_eq := fun y z h h' => by
        have h' : M (p y.1.1.2, y.1.2) = M (p z.1.1.2, z.1.2) := h'
        have h : y.1.1 = z.1.1 := h
        refine Subtype.ext (Prod.ext h (hM' (p z.1.1.2) _ _ ?_ (h ▸ h')))
        exact y.2.symm.trans ((congrArg Prod.fst h).trans z.2) }
  have e₀ : G ≫ B.slice 0 = g₀ := Hom.ext
    (ContinuousMap.ext fun u => (congrArg (fun t => H (t, u)) (projIcc_left _)).trans (h₀ u))
    (ContinuousMap.ext fun y => (congrArg (fun t => M (t, y)) (projIcc_left _)).trans (m₀ y))
  have e₁ : G ≫ B.slice 1 = g₁ := Hom.ext
    (ContinuousMap.ext fun u => (congrArg (fun t => H (t, u)) (projIcc_right _)).trans (h₁ u))
    (ContinuousMap.ext fun y => (congrArg (fun t => M (t, y)) (projIcc_right _)).trans (m₁ y))
  rw [← e₀, ← e₁]
  exact cyclesMap_slice_eq k hB G fun x hx t _ => (hH x hx _).trans (hH x hx _).symm

end Potential

end Homotopy

/-!
### Pull back of vanishing cycles along submersions

The vanishing cycles of a function on the total space of a submersion, which is the pull back of a
function on the base, are the inverse images of the vanishing cycles on the base.

#### Main definitions

* `FurtherNotions.PerverseFamilies.Potential.part B N`: the restriction to a subset of the space.

#### Main results

* `FurtherNotions.PerverseFamilies.Potential.isCartesian_of_hasStrictFDerivAt`: pull back along
  submersions is cartesian.
-/

section Submersion

open CategoryTheory Topology Set

namespace Potential

variable (k : Type) [CommRing k] {A B : Potential}

/-- Pull back along a projection with fibres open in a space of vectors is cartesian. -/
theorem isCartesian_of_isOpenEmbedding_prodMk {m : ℕ} [T2Space A.carrier]
    [LocallyCompactSpace A.carrier] [SecondCountableTopology A.carrier]
    (hA : Continuous A.function) (g : A ⟶ B) (c : B.carrier → Fin m → ℝ)
    (h : IsOpenEmbedding fun u => (g.map u, c u)) : SpaceComplex.IsCartesian (cyclesMap k g) := by
  induction m generalizing A with
  | zero =>
    exact isCartesian_cyclesMap_of_isOpenEmbedding k g
      ((Homeomorph.prodUnique A.carrier (Fin 0 → ℝ)).isOpenEmbedding.comp h)
  | succ m ih =>
    have hc : Continuous c := continuous_snd.comp h.continuous
    let s : A.line ⟶ B :=
      { map := ⟨fun u => (g.map u, c u 0), by fun_prop⟩
        lift := ⟨fun y => ⟨((g.map (B.projection y), c (B.projection y) 0), g.lift y),
          (g.projection_lift y).symm⟩, by
            have := B.isDoubleCovering.1.continuous
            fun_prop⟩
        function_eq := g.function_eq
        mapsTo := g.mapsTo
        projection_lift := fun _ => rfl
        eq_of_lift_eq := fun y z e e' => g.eq_of_lift_eq y z e (congrArg (fun y => y.1.2) e') }
    have : T2Space A.line.carrier := inferInstanceAs (T2Space (A.carrier × ℝ))
    have : LocallyCompactSpace A.line.carrier :=
      inferInstanceAs (LocallyCompactSpace (A.carrier × ℝ))
    have : SecondCountableTopology A.line.carrier :=
      inferInstanceAs (SecondCountableTopology (A.carrier × ℝ))
    let e : A.carrier × (Fin (m + 1) → ℝ) ≃ₜ (A.carrier × ℝ) × (Fin m → ℝ) :=
      ((Homeomorph.refl _).prodCongr (Fin.consEquivL ℝ fun _ => ℝ).symm.toHomeomorph).trans
        (Homeomorph.prodAssoc _ _ _).symm
    have hs : SpaceComplex.IsCartesian (cyclesMap k s) :=
      ih (hA.comp (g := A.function) (f := Prod.fst (β := ℝ)) continuous_fst) s
        (fun u i => c u i.succ) (e.isOpenEmbedding.comp h)
    have ht := isCartesian_toLine k A hA
    have e : A.toLine ≫ s = g := rfl
    rw [← e, cyclesMap_comp]
    exact SpaceComplex.isCartesian_comp _ _

/-- The restriction to a subset of the space. -/
def part (B : Potential) (N : Set B.carrier) : Potential :=
  B.pull (V := N) ⟨Subtype.val, continuous_subtype_val⟩ (Subtype.val ⁻¹' B.zeros)

/-- The map to the restriction to a subset of the space. -/
def toPart (B : Potential) (N : Set B.carrier) : B ⟶ B.part N :=
  B.toPull _ _ (mapsTo_preimage _ _)

/-- The vanishing cycles of the restriction to an open subset are the restriction of the vanishing
cycles. -/
theorem isCartesian_toPart {N : Set B.carrier} (hN : IsOpen N) :
    SpaceComplex.IsCartesian (cyclesMap k (B.toPart N)) :=
  isCartesian_cyclesMap_of_isOpenEmbedding k _ hN.isOpenEmbedding_subtypeVal

/-- Pull back is cartesian if it is so near the points of the subset of zeros. -/
theorem isCartesian_of_forall_toPart (g : A ⟶ B)
    (h : ∀ x ∈ B.zeros, ∃ N, IsOpen N ∧ x ∈ N ∧
      SpaceComplex.IsCartesian (cyclesMap k (g ≫ B.toPart N))) :
    SpaceComplex.IsCartesian (cyclesMap k g) := by
  choose! N hN hx hg using h
  refine SpaceComplex.isCartesian_of_local (fun x : B.zeros => (B.part (N x)).cyclesObj k)
    (fun x => cyclesMap k (B.toPart (N x))) (fun x => isCartesian_toPart k (hN x x.2))
    (fun x : B.zeros => ⟨x, ⟨⟨x, hx x x.2⟩, x.2⟩, rfl⟩) _ fun x => ?_
  rw [← cyclesMap_comp]
  exact hg x x.2

/-- **Pull back along submersions is cartesian.** The spaces are open in spaces of vectors, and the
map between them is a submersion at the points of the subset of zeros. -/
theorem isCartesian_of_hasStrictFDerivAt {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    {a : A.carrier → E'} {b : B.carrier → E} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hA : Continuous A.function) (g : A ⟶ B)
    (h : ∀ x ∈ B.zeros, ∃ (G : E → E') (G' : E →L[ℂ] E'), HasStrictFDerivAt G G' (b x) ∧
      G'.range = ⊤ ∧ ∀ᶠ u in 𝓝 x, a (g.map u) = G (b u)) :
    SpaceComplex.IsCartesian (cyclesMap k g) := by
  have : ProperSpace E' := FiniteDimensional.proper_rclike ℂ E'
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : T2Space A.carrier := ha.isEmbedding.t2Space
  have : SecondCountableTopology A.carrier := ha.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace A.carrier := ha.locallyCompactSpace
  refine isCartesian_of_forall_toPart k g fun x hx => ?_
  obtain ⟨G, G', hG, hG', he⟩ := h x hx
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 he
  let φ := hG.implicitToOpenPartialHomeomorph G G' hG'
  let N' := N ∩ b ⁻¹' φ.source
  have hN' : IsOpen N' := hNo.inter (φ.open_source.preimage hb.continuous)
  refine ⟨N', hN', ⟨hxN, hG.mem_implicitToOpenPartialHomeomorph_source hG'⟩, ?_⟩
  let κ : G'.ker ≃L[ℝ] (Fin (Module.finrank ℝ G'.ker) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let j : N' → φ.source := fun u => ⟨b u.1, u.2.2⟩
  have hj : IsOpenEmbedding j := .of_comp j φ.open_source.isOpenEmbedding_subtypeVal
    (hb.comp hN'.isOpenEmbedding_subtypeVal)
  refine isCartesian_of_isOpenEmbedding_prodMk k hA (g ≫ B.toPart N')
    (fun u => κ (φ (b u.1)).2) ?_
  refine .of_comp _ (ha.prodMap κ.symm.toHomeomorph.isOpenEmbedding) ?_
  have e : Prod.map a κ.symm ∘ (fun u : N' => (g.map u.1, κ (φ (b u.1)).2)) =
      φ.source.domRestrict φ ∘ j :=
    funext fun u => Prod.ext (hN _ u.2.1) (κ.symm_apply_apply _)
  exact e ▸ φ.isOpenEmbedding_restrict.comp hj

end Potential

end Submersion

end FurtherNotions.PerverseFamilies

end
