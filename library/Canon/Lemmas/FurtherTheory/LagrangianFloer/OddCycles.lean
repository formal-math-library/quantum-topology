/-
Odd cochains compute the vanishing cycles of the local system of a double cover.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.MappingCone
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CycleResolution
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemNaturality
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemResolution
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LogSheets

/-!
# Vanishing cycles of double covers and odd cochains

The sheaves of odd cochains of a double cover resolve its local system, those of its pull back to
the cover by logarithms are flasque, and their direct image is given by the cochains of the same
space over the base.  So the vanishing cycles of the local system are the cone of a map of sheaves
of odd cochains.

## Main definitions

* `FurtherTheory.LagrangianFloer.oddCycleResolution`: the resolution by odd cochains.
* `FurtherTheory.LagrangianFloer.oddCyclesIso`: the isomorphism in the derived category.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

open FarTopology.SkeinFloer (oddPart oddPartMap oddPartObjIso map_oddPartMap_oddPartObjIso sheafify
  cochainSheaf restrictedCochains)

variable (k : Type) [Field k]

instance isStrictlyGE_oddCochainSheaf {Y : TopCat.{0}} (r : Over Y) (σ : r ⟶ r) :
    (oddCochainSheaf k r σ).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => ((sheafify k Y).map_isZero
    (isZero_oddCochainPresheaf_X k r σ hi)).of_iso
      ((HomologicalComplex.eval _ _ i).mapIso (sheafifyOddCochainIso k r σ)).symm

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) (f : U → ℂ)

/-- The pull back of a double cover to the cover by logarithms. -/
abbrev logSheetsOver : Over (expCover (U := TopCat.of U) f) :=
  coverOver (isDoubleCovering_logSheets hp f)

/-- The exchange of the sheets of the pull back. -/
def logSwap : logSheetsOver hp f ⟶ logSheetsOver hp f :=
  Over.homMk ((logCover (U := TopCat.of U) f).map (coverSwap hp)).left
    (by ext y; exact Subtype.ext (Prod.ext (hp.apply_otherPoint y.1.1) rfl))

theorem logSwap_eq : logSwap hp f = coverSwap (isDoubleCovering_logSheets hp f) := by
  ext y
  have hq := isDoubleCovering_logSheets hp f
  refine Subtype.ext (Prod.ext (map_sheetSwap (G := fun b : expCover (U := TopCat.of U) f => b.1.1)
    (m := fun y : {y : Q × ℂ // Complex.exp y.2 = f (p y.1)} => y.1.1) (hp := hp) (hp' := hq)
      (fun _ => rfl) (fun y z h h' =>
        Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))) y).symm
        (congrArg (fun b => b.1.2) (hq.apply_otherPoint y)).symm)

variable {k} {f}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quasiIso_cover_of_eq {σ : logSheetsOver hp f ⟶ logSheetsOver hp f}
    (hσ : σ = coverSwap (isDoubleCovering_logSheets hp f))
    (m : (Over.map (expProjection (U := TopCat.of U) f)).obj (logSheetsOver hp f) ⟶ coverOver hp)
    (hm : ∀ y, m.left y = y.1.1)
    (w : (Over.map (expProjection (U := TopCat.of U) f)).map σ ≫ m = m ≫ coverSwap hp)
    (h : QuasiIso (toOddCochains k (isDoubleCovering_logSheets hp f))) :
    QuasiIso (((imageAdjunction k (expProjection (U := TopCat.of U) f)).homEquiv _ _).symm
      (toOddCochains k hp ≫ oddCochainsMap k (expProjection (U := TopCat.of U) f) m w)) := by
  subst hσ
  let G : C(expCover (U := TopCat.of U) f, U) := (expProjection (U := TopCat.of U) f).hom
  let m' : C({y : Q × ℂ // Complex.exp y.2 = f (p y.1)}, Q) := ⟨fun y => y.1.1, by fun_prop⟩
  have hm₁ : ∀ y, p (m' y) = G (logSheets p f y) := fun _ => rfl
  have hm₂ : ∀ y z, logSheets p f y = logSheets p f z → m' y = m' z → y = z :=
    fun y z h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))
  have e := toOddCochains_comp_oddCochainsMap (k := k) (hp := hp)
    (hp' := isDoubleCovering_logSheets hp f) (G := G) (m := m') hm₁ hm₂
  have h₁ := isIso_adjunct_localSystemMap (k := k) (hp := hp) (isDoubleCovering_logSheets hp f) G m'
    hm₁ hm₂
  obtain rfl : m = coverHomOver hm₁ := Over.OverMorphism.ext (by ext y; exact hm y)
  have h₂ := congrArg ((imageAdjunction k (expProjection (U := TopCat.of U) f)).homEquiv _ _).symm e
  refine h₂.trans (Adjunction.homEquiv_naturality_right_symm _ _ _) ▸ ?_
  exact quasiIso_comp (hφ' := h) _ _

theorem metrizableSpace_expCover [MetrizableSpace U] :
    MetrizableSpace (expCover (U := TopCat.of U) f) :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace (Y := U × ℂ)

/-- The sheaves of odd cochains compute the vanishing cycles of the local system of a double
cover. -/
def oddCycleResolution [MetrizableSpace U] (hf : Continuous f)
    (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) :
    CycleResolution k (U := TopCat.of U) f (localSystem k hp) where
  S := oddCochainSheaf k (coverOver hp) (coverSwap hp)
  T := oddCochainSheaf k ((logCover (U := TopCat.of U) f).obj (coverOver hp))
    ((logCover (U := TopCat.of U) f).map (coverSwap hp))
  F := oddCochainSheaf k (logSheetsOver hp f) (logSwap hp f)
  ε := toOddCochains k hp
  β := oddPartMap (cochainSheaf k (TopCat.of U)) ((logProjection (U := TopCat.of U) f).app _)
    ((logProjection (U := TopCat.of U) f).naturality _)
  γ := oddCochainsMap k (expProjection (U := TopCat.of U) f)
    (τ := (Over.map (expProjection (U := TopCat.of U) f)).map (logSwap hp f))
    (𝟙 ((Over.map (expProjection (U := TopCat.of U) f)).obj (logSheetsOver hp f)))
      (by rw [Category.comp_id, Category.id_comp])
  quasiIso_ε := quasiIso_toOddCochains hp (FarTopology.CochainSheaf.exists_contractible_opens_le hU)
  quasiIso_cover := by
    have : MetrizableSpace (expCover (U := TopCat.of U) f) := metrizableSpace_expCover
    have h := quasiIso_toOddCochains (k := k) (isDoubleCovering_logSheets hp f)
      (FarTopology.CochainSheaf.exists_contractible_opens_le (exists_chart_expCover hf hU))
    have e := oddPartMap_comp_oddCochainsMap (k := k) (expProjection (U := TopCat.of U) f)
      ((logProjection (U := TopCat.of U) f).app (coverOver hp))
        ((logProjection (U := TopCat.of U) f).naturality (coverSwap hp)) (σ := logSwap hp f)
          (𝟙 ((Over.map (expProjection (U := TopCat.of U) f)).obj (logSheetsOver hp f)))
            ((Category.comp_id _).trans (Category.id_comp _).symm) _
              ((logProjection (U := TopCat.of U) f).naturality (coverSwap hp))
                (Category.id_comp _).symm
    have := quasiIso_cover_of_eq hp (logSwap_eq hp f)
      ((logProjection (U := TopCat.of U) f).app (coverOver hp)) (fun _ => rfl)
        ((logProjection (U := TopCat.of U) f).naturality (coverSwap hp)) h
    exact (congrArg (fun a => ((imageAdjunction k (expProjection (U := TopCat.of U) f)).homEquiv
      _ _).symm (toOddCochains k hp ≫ a)) e).symm ▸ this
  quasiIso_γ := by
    have : MetrizableSpace (expCover (U := TopCat.of U) f) := metrizableSpace_expCover
    have hc : IsCover (logSheetsOver hp f) (logSwap hp f) :=
      (logSwap_eq hp f).symm ▸ isCover_coverOver (isDoubleCovering_logSheets hp f)
    have h₁ := quasiIso_oddCochainsMap k FarTopology.CochainSheaf.paracompactSpace_opens
      (expProjection (U := TopCat.of U) f) (isCover_coverOver hp)
        (r := logSheetsOver hp f) (σ := logSwap hp f)
        hc
        ((logProjection (U := TopCat.of U) f).app (coverOver hp))
        ((logProjection (U := TopCat.of U) f).naturality (coverSwap hp))
    have h₂ := quasiIso_directImage_toResolution (k := k) (expProjection (U := TopCat.of U) f)
      (C := oddCochainSheaf k (logSheetsOver hp f) (logSwap hp f)) 0
        (isFlasque_oddCochains FarTopology.CochainSheaf.paracompactSpace_opens hc)
    exact quasiIso_comp (hφ := h₁) (hφ' := h₂) _ _

variable {P : TopCat.{0}} (i : P ⟶ TopCat.of U)

variable (k) in
/-- The restriction of sheaves of odd cochains consists of the odd restricted cochains. -/
def restrictOdd {U : TopCat.{0}} (i : P ⟶ U) (q : Over U) (τ : q ⟶ q) :
    (inverseImageFunctor k i).obj (oddCochainSheaf k q τ) ≅ oddPart (restrictedCochains k i) q τ :=
  oddPartObjIso (cochainSheaf k U) (inverseImageFunctor k i) q τ

variable [MetrizableSpace U] (hf : Continuous f)
  (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source)

/-- The cone of the resolution by odd cochains consists of restricted odd cochains. -/
def coneToOddCycles : (oddCycleResolution (k := k) hp hf hU).cone i ⟶
    oddVanishingCycles k f i (coverOver hp) (coverSwap hp) :=
  CochainComplex.mappingCone.map _ _ (restrictOdd k i _ _).hom (restrictOdd k i _ _).hom
    (map_oddPartMap_oddPartObjIso (A := cochainSheaf k (TopCat.of U)) (inverseImageFunctor k i) _ _)

instance quasiIso_coneToOddCycles : QuasiIso (coneToOddCycles (k := k) hp i hf hU) :=
  have h {q : Over (TopCat.of U)} (τ : q ⟶ q) : QuasiIso (restrictOdd k i q τ).hom := inferInstance
  @CochainComplex.mappingCone.quasiIso_map _ _ _ _ _ _ _ _ _ _ _ _ (h _) (h _)

/-- **Odd cochains compute the vanishing cycles** of the local system of a double cover. -/
def oddCyclesIso : DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj (localSystem k hp)) ≅
    DerivedCategory.Q.obj (oddVanishingCycles k f i (coverOver hp) (coverSwap hp)) :=
  (oddCycleResolution hp hf hU).iso i ≪≫ asIso (DerivedCategory.Q.map (coneToOddCycles hp i hf hU))

open scoped Manifold ContDiff in
/-- The vanishing cycles of a holomorphic function with coefficients in the local system of a double
cover, computed by odd cochains. -/
def vanishingCyclesOddIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ω U] (f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯) {X : Set U} (hX : ∀ x ∈ X, f x = 0) :
    DerivedCategory.Q.obj (vanishingCycles k f hp hX) ≅ DerivedCategory.Q.obj (oddVanishingCycles k
      (U := TopCat.of U) f (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of X ⟶ _)
        (coverOver hp) (coverSwap hp)) :=
  let := NormedSpace.restrictScalars ℝ ℂ E
  oddCyclesIso hp _ f.contMDiff.continuous fun x => ⟨chartAt E x, mem_chart_source E x⟩

end FurtherTheory.LagrangianFloer

end
