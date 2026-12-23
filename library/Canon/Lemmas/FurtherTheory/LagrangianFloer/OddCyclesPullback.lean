/-
Odd cochains compute the pull back of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddCycles
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ResolvedCone

/-!
# Pull back of vanishing cycles and odd cochains

The isomorphism of the vanishing cycles of a local system with the cone of sheaves of odd cochains
is natural for pull back.

## Main results

* `FurtherTheory.LagrangianFloer.restrictHom_comp_restrictOdd`: the pull back of restricted odd
  cochains is the restriction of the pull back.
* `FurtherTheory.LagrangianFloer.derivedMap_oddCyclesIso_comp`: naturality of the isomorphism.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

open FarTopology.SkeinFloer (oddPartBaseChange oddPartObjIso_hom_ι cochainSheaf restrictedCochains
  cochainSheafPullback restrictedCochainsPullback)

section Restrict

variable {k : Type} [Field k] {U P U' P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (w : j ≫ i = i' ≫ G) {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- **The pull back of restricted odd cochains is the restriction of the pull back.** -/
theorem restrictHom_comp_restrictOdd :
    restrictHom k w (oddCochainsMap k G m hm) ≫ (restrictOdd k i' q' τ').hom =
      (inverseImageFunctor k j).map (restrictOdd k i q τ).hom ≫
        oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
          (inverseImageFunctor k j) (restrictedCochainsPullback k w) m hm := by
  let ι := oddCochainSheafι k q τ
  let c := (cochainSheaf k U).map m.op
  let e := (cochainSheafPullback k G).app (op q')
  have h₁ : (restrictOdd k i q τ).hom ≫ kernel.ι _ = (inverseImageFunctor k i).map ι :=
    oddPartObjIso_hom_ι (cochainSheaf k U) (inverseImageFunctor k i) q τ
  have h₂ : (restrictOdd k i' q' τ').hom ≫ kernel.ι _ =
      (inverseImageFunctor k i').map (oddCochainSheafι k q' τ') :=
    oddPartObjIso_hom_ι (cochainSheaf k U') (inverseImageFunctor k i') q' τ'
  have h₃ : restrictHom k w ((imageAdjunction k G).homEquiv _ _ e) =
      (restrictedCochainsPullback k w).app (op q') :=
    congrArg (fun a => (pullbackSquareIso k w).hom.app _ ≫ (inverseImageFunctor k i').map a)
      (((imageAdjunction k G).homEquiv _ _).symm_apply_apply e)
  refine (cancel_mono (kernel.ι _)).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
    ((restrictHom_comp_map w _ _).trans ((congrArg (restrictHom k w)
      (oddCochainsMap_comp_map_ι G m hm)).trans ?_))))
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (kernel.lift_ι _ _ _)).symm.trans
    (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ ((congrArg (· ≫ _) ((congrArg (inverseImageFunctor k j).map h₁).symm.trans
    ((inverseImageFunctor k j).map_comp _ _))).trans (Category.assoc _ _ _))
  refine (map_comp_restrictHom w ι _).symm.trans (congrArg (_ ≫ ·) ?_)
  exact (map_comp_restrictHom w c _).symm.trans (congrArg (_ ≫ ·) h₃)

end Restrict

variable {k : Type} [Field k] {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q]
  {p : Q → U} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {G : C(U', U)} {m : C(Q', Q)}
  (hm : ∀ y, p (m y) = G (p' y)) (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)
  {f : U → ℂ} {f' : U' → ℂ} (h : ∀ u, f' u = f (G u))
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (hf : Continuous f) (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source)
  (hf' : Continuous f') (hU' : ∀ x : U', ∃ e : OpenPartialHomeomorph U' E', x ∈ e.source)

/-- The map of the covers by logarithms over a map of the bases. -/
abbrev logBaseMap : expCover (U := TopCat.of U') f' ⟶ expCover (U := TopCat.of U) f :=
  expCoverMap (G := TopCat.ofHom G) (exp_coverLog h)

variable (hp hp') in
/-- The map of the pulled back double covers on the covers by logarithms. -/
def logSheetsMap : (Over.map (logBaseMap h)).obj (logSheetsOver hp' f') ⟶ logSheetsOver hp f :=
  Over.homMk (logCoverMap (U := TopCat.of U) (U' := TopCat.of U') h
    (coverHomOver (hp := hp) (hp' := hp') hm)).left
      (by ext y; exact Subtype.ext (Prod.ext (hm y.1.1) rfl))

include hm' in
theorem logSheetsMap_comm : (Over.map (logBaseMap h)).map (logSwap hp' f') ≫
    logSheetsMap hp hp' hm h = logSheetsMap hp hp' hm h ≫ logSwap hp f := by
  have e := congrArg CommaMorphism.left (logCoverMap_comm (U := TopCat.of U) (U' := TopCat.of U') h
    (coverHomOver (hp := hp) (hp' := hp') hm) (coverHomOver_comm hm hm'))
  exact Over.OverMorphism.ext e

variable [MetrizableSpace U] [MetrizableSpace U']

/-- Pull back of odd cochains is a map of the resolutions. -/
def oddResolutionHom : CycleResolution.Hom (U := TopCat.of U) (U' := TopCat.of U')
    (oddCycleResolution (k := k) hp hf hU) (oddCycleResolution hp' hf' hU') (exp_coverLog h)
      (localSystemMap k hp hp' G m hm hm') where
  s := oddCochainsMap k (TopCat.ofHom G) (coverHomOver hm) (coverHomOver_comm hm hm')
  t := oddCochainsMap k (TopCat.ofHom G) (logCoverMap (U := TopCat.of U) (U' := TopCat.of U') h
    (coverHomOver hm)) (logCoverMap_comm h (coverHomOver hm) (coverHomOver_comm hm hm'))
  u := oddCochainsMap k (logBaseMap h) (logSheetsMap hp hp' hm h) (logSheetsMap_comm hm hm' h)
  ε_comp := toOddCochains_comp_oddCochainsMap hm hm'
  β_comp := by
    let l := logCoverMap (U := TopCat.of U) (U' := TopCat.of U') h
      (coverHomOver (hp := hp) (hp' := hp') hm)
    let b := (logProjection (U := TopCat.of U) f).app (coverOver hp)
    have w : (Over.map (TopCat.ofHom G)).map ((logCover (U := TopCat.of U') f').map
        (coverSwap hp')) ≫ l ≫ b = (l ≫ b) ≫ coverSwap hp := by
      ext y
      exact map_sheetSwap hm hm' y.1.1
    have hw : (Over.map (TopCat.ofHom G)).map ((logProjection (U := TopCat.of U') f').app
        (coverOver hp')) ≫ coverHomOver (hp := hp) (hp' := hp') hm = l ≫ b := by
      ext y
      rfl
    have e₁ := oddPartMap_comp_oddCochainsMap (k := k) (TopCat.ofHom G) b
      ((logProjection (U := TopCat.of U) f).naturality (coverSwap hp)) l
        (logCoverMap_comm h _ (coverHomOver_comm hm hm')) (l ≫ b) w rfl
    have e₂ := oddCochainsMap_comp_oddPartMap (k := k) (TopCat.ofHom G)
      (coverHomOver (hp := hp) (hp' := hp') hm) (coverHomOver_comm hm hm')
        ((logProjection (U := TopCat.of U') f').app (coverOver hp'))
          ((logProjection (U := TopCat.of U') f').naturality (coverSwap hp')) (l ≫ b) w hw.symm
    exact e₁.trans e₂.symm
  γ_comp := by
    let l := logCoverMap (U := TopCat.of U) (U' := TopCat.of U') h
      (coverHomOver (hp := hp) (hp' := hp') hm)
    let π := expProjection (U := TopCat.of U) f
    let π' := expProjection (U := TopCat.of U') f'
    have e₁ := oddCochainsMap_comp (k := k) π (logBaseMap h)
      (𝟙 ((Over.map π).obj (logSheetsOver hp f)))
      (τ := (Over.map π).map (logSwap hp f)) (σ := logSwap hp f)
      (by rw [Category.comp_id, Category.id_comp]) (logSheetsMap hp hp' hm h)
        (logSheetsMap_comm hm hm' h) l (logCoverMap_comm h _ (coverHomOver_comm hm hm')) rfl
    have e₂ := oddCochainsMap_comp (k := k) (TopCat.ofHom G) π' l
      (logCoverMap_comm h _ (coverHomOver_comm hm hm'))
      (𝟙 ((Over.map π').obj (logSheetsOver hp' f')))
      (υ := logSwap hp' f')
      ((Category.comp_id _).trans (Category.id_comp _).symm) l
        (logCoverMap_comm h _ (coverHomOver_comm hm hm')) rfl
    exact e₁.trans e₂.symm

variable {P P' : TopCat.{0}} {i : P ⟶ TopCat.of U} {i' : P' ⟶ TopCat.of U'} {j : P' ⟶ P}
  (w : j ≫ i = i' ≫ TopCat.ofHom G)

/-- The pull back of cones of sheaves of odd cochains. -/
theorem map_coneToOddCycles_comp :
    (inverseImageFunctor k j).map (coneToOddCycles hp i hf hU) ≫
        oddVanishingCyclesPullback k w h (coverHomOver hm) (coverHomOver_comm hm hm') =
      restrictCone w (oddResolutionHom hm hm' h hf hU hf' hU').s
          (oddResolutionHom hm hm' h hf hU hf' hU').t
            (oddResolutionHom hm hm' h hf hU hf' hU').β_comp ≫ coneToOddCycles hp' i' hf' hU' := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) j
  have e₁ := restrictHom_comp_restrictOdd (k := k) w (coverHomOver (hp := hp) (hp' := hp') hm)
    (coverHomOver_comm hm hm')
  have e₂ := restrictHom_comp_restrictOdd (k := k) w (logCoverMap h (coverHomOver (hp := hp)
    (hp' := hp') hm)) (logCoverMap_comm h _ (coverHomOver_comm hm hm'))
  exact coneImageMap_square F _ _ _ _ e₁.symm e₂.symm

/-- **Odd cochains compute the pull back of vanishing cycles.** -/
theorem derivedMap_oddCyclesIso_comp :
    derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) j) (oddCyclesIso hp i hf hU).hom ≫
      DerivedCategory.Q.map
        (oddVanishingCyclesPullback k w h (coverHomOver hm) (coverHomOver_comm hm hm')) =
    DerivedCategory.Q.map (vanishingCyclesMap k w (exp_coverLog h)
        (localSystemMap k hp hp' G m hm hm')) ≫
      (oddCyclesIso hp' i' hf' hU').hom := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) j
  let φ := oddResolutionHom (k := k) (hp := hp) (hp' := hp') hm hm' h hf hU hf' hU'
  have e₁ := (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
    (map_coneToOddCycles_comp (k := k) (hp := hp) (hp' := hp') hm hm' h hf hU hf' hU' w)).trans
      (DerivedCategory.Q.map_comp _ _))
  refine (congrArg (· ≫ _) ((derivedMap_comp F _ _).trans (congrArg (_ ≫ ·)
    (derivedMap_map F (coneToOddCycles hp i hf hU))))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (φ.derivedMap_iso w)).trans ?_)
  exact Category.assoc _ _ _

end FurtherTheory.LagrangianFloer

end
