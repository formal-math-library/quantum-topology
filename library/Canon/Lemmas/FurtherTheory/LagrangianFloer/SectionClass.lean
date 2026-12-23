/-
Vanishing cycles given by functions on the logarithms.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseGerm
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LogSections

/-!
# Vanishing cycles given by functions on the logarithms

Let `Q → U` be a double cover.  Consider the points of `Q` near `x` together with a logarithm of
the value of `f`.  A locally constant function of these, which changes its sign under the exchange
of the sheets, gives a vanishing cycle of `f` at `x` in degree zero.  The maps of vanishing cycles
pull these functions back.

## Main definitions

* `FurtherTheory.LagrangianFloer.sectionClass`: the vanishing cycle of a function.

## Main results

* `FurtherTheory.LagrangianFloer.homologyMap_sectionClass`
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

section Complex

variable {k : Type} [CommRing k] {K L M : CochainComplex (ModuleCat.{0} k) ℤ}

/-- The classes of the elements of degree zero, if the differential vanishes there. -/
def zeroClass (hK : K.d 0 1 = 0) : K.X 0 ⟶ K.homology 0 :=
  K.liftCycles (𝟙 _) 1 (by simp) (by rw [hK, comp_zero]) ≫ K.homologyπ 0

theorem zeroClass_naturality (φ : K ⟶ L) (hK : K.d 0 1 = 0) (hL : L.d 0 1 = 0) :
    zeroClass hK ≫ HomologicalComplex.homologyMap φ 0 = φ.f 0 ≫ zeroClass hL := by
  simp [zeroClass, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.comp_liftCycles_assoc]

theorem zeroClass_comp_homologyMap (φ : K ⟶ L) (ψ : L ⟶ M) (hK : K.d 0 1 = 0) (hL : L.d 0 1 = 0) :
    zeroClass hK ≫ HomologicalComplex.homologyMap (φ ≫ ψ) 0 =
      φ.f 0 ≫ zeroClass hL ≫ HomologicalComplex.homologyMap ψ 0 := by
  rw [HomologicalComplex.homologyMap_comp, ← Category.assoc, zeroClass_naturality, Category.assoc]

end Complex

variable (k : Type) [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) (f : U → ℂ) {P : TopCat.{0}} (i : P ⟶ TopCat.of U)

/-- The part of the cover by logarithms over an open set. -/
abbrev logPart (W : Opens (TopCat.of U)) : Opens (expCover (U := TopCat.of U) f) :=
  (Opens.map (expProjection (U := TopCat.of U) f)).obj W

/-- The functions which change their sign under the exchange of the sheets, on the points of the
double cover over an open set with a logarithm of `f`. -/
abbrev logFunctions (W : Opens (TopCat.of U)) :
    Submodule k (logSheets p f ⁻¹' (logPart f W) → k) :=
  oddFunctions k (isDoubleCovering_logSheets hp f) (logPart f W)

/-- The sheaf of these functions on `U`. -/
abbrev logSections : SheafComplex k (TopCat.of U) :=
  (directImageFunctor k (expProjection (U := TopCat.of U) f)).obj (logSystem k hp f)

theorem d_stalk_logSections (x : P) (a b : ℤ) :
    ((stalkFunctor k x).obj ((inverseImageFunctor k i).obj (logSections k hp f))).d a b = 0 :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expProjection (U := TopCat.of U) f) ⋙
    TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙ moduleStalk k x).map_zero _ _

/-- The vanishing cycle at `x`, in degree zero, which is given by a function on the logarithms near
`x`. -/
def sectionClass {x : P} (W : Opens (TopCat.of U)) (hx : i x ∈ W) : logFunctions k hp f W →ₗ[k]
    ((stalkFunctor k x).obj ((vanishingCycleFunctor k (U := TopCat.of U) f i).obj
      (localSystem k hp))).homology 0 :=
  (inverseGerm i ((logSections k hp f).X 0) hx ≫ zeroClass (d_stalk_logSections k hp f i x 0 1) ≫
    HomologicalComplex.homologyMap ((stalkFunctor k x).map (sectionCycles k hp f i)) 0).hom ∘ₗ
      localSection k (isDoubleCovering_logSheets hp f) (logPart f W)

section Map

variable {k hp f i} {U' Q' : Type} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp' : IsDoubleCovering p'} {G : C(U', U)} {m : C(Q', Q)} (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) {f' : U' → ℂ}
  {l : C(expCover (U := TopCat.of U') f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f ((TopCat.ofHom G : TopCat.of U' ⟶ TopCat.of U) y.1.1))
  {P' : TopCat.{0}} {i' : P' ⟶ TopCat.of U'} {j : P' ⟶ P} (h : j ≫ i = i' ≫ TopCat.ofHom G)

variable (k hp hp') in
/-- The pull back of functions on the logarithms. -/
def logFunctionMap (W : Opens (TopCat.of U)) : logFunctions k hp f W →ₗ[k]
    logFunctions k hp' f' ((Opens.map (TopCat.ofHom G)).obj W) :=
  ((oddFunctionPresheafMap k (isDoubleCovering_logSheets hp f) (isDoubleCovering_logSheets hp' f')
    (expCoverMap (G := TopCat.ofHom G) hl).hom (logSheetsLift hp' hm hl)
      (fun y => Subtype.ext (Prod.ext (hm y.1.1) rfl)) fun _ _ h h' =>
        Subtype.ext (Prod.ext (hm' _ _ (congrArg (fun b => b.1.1) h) (congrArg (fun b => b.1.1) h'))
          (congrArg (fun b => b.1.2) h))).app (op (logPart f W))).hom

/-- **Maps of vanishing cycles pull back functions on the logarithms.** -/
theorem homologyMap_sectionClass {x : P'} (W : Opens (TopCat.of U)) (hx : i (j x) ∈ W)
    (hx' : G (i' x) ∈ W) (s : logFunctions k hp f W) :
    HomologicalComplex.homologyMap (germsMap
        (vanishingCyclesMap k h hl (localSystemMap k hp hp' G m hm hm')) x) 0
          (sectionClass k hp f i W hx s) =
      sectionClass k hp' f' i' ((Opens.map (TopCat.ofHom G)).obj W) hx'
        (logFunctionMap k hp hp' hm hm' hl W s) := by
  let S := sectionCycles k hp f i
  let S' := sectionCycles k hp' f' i'
  let Φ := vanishingCyclesMap k h hl (localSystemMap k hp hp' G m hm hm')
  let c : logSections k hp f ⟶ (directImageFunctor k (TopCat.ofHom G)).obj (logSections k hp' f') :=
    coverHom hl (logSystemMap k hp hp' hm hm' hl)
  have h₁ : (stalkFunctor k (j x)).map S ≫ germsMap Φ x =
      germsMap (restrictHom k h c) x ≫ (stalkFunctor k x).map S' :=
    (map_germsMap S Φ x).trans ((congrArg (germsMap · x) (map_sectionCycles_comp hm hm' hl h)).trans
      (germsMap_map _ _ x).symm)
  have h₂ := (Category.assoc _ _ _).trans ((congrArg
    (zeroClass (d_stalk_logSections k hp f i (j x) 0 1) ≫ ·)
      ((HomologicalComplex.homologyMap_comp _ _ 0).symm.trans (congrArg
        (HomologicalComplex.homologyMap · 0) h₁))).trans (zeroClass_comp_homologyMap _ _
          (d_stalk_logSections k hp f i (j x) 0 1) (d_stalk_logSections k hp' f' i' x 0 1)))
  have h₃ := inverseGerm_germsMap h c 0 hx hx'
  have h₄ := localSystemMap_localSection (isDoubleCovering_logSheets hp f)
    (isDoubleCovering_logSheets hp' f') (expCoverMap (G := TopCat.ofHom G) hl).hom
      (logSheetsLift hp' hm hl) (fun y => Subtype.ext (Prod.ext (hm y.1.1) rfl)) (fun _ _ h h' =>
        Subtype.ext (Prod.ext (hm' _ _ (congrArg (fun b => b.1.1) h) (congrArg (fun b => b.1.1) h'))
          (congrArg (fun b => b.1.2) h))) (logPart f W) s
  have h₅ : (inverseGerm i ((logSections k hp f).X 0) hx ≫
      zeroClass (d_stalk_logSections k hp f i (j x) 0 1) ≫ HomologicalComplex.homologyMap
        ((stalkFunctor k (j x)).map S) 0) ≫ HomologicalComplex.homologyMap (germsMap Φ x) 0 =
      (c.f 0).hom.app (op W) ≫ inverseGerm i' ((logSections k hp' f').X 0)
        (W := (Opens.map (TopCat.ofHom G)).obj W) hx' ≫
          zeroClass (d_stalk_logSections k hp' f' i' x 0 1) ≫
            HomologicalComplex.homologyMap ((stalkFunctor k x).map S') 0 :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃).trans (Category.assoc _ _ _))))
  exact (ConcreteCategory.congr_hom h₅ (localSection k (isDoubleCovering_logSheets hp f)
    (logPart f W) s)).trans (congrArg (inverseGerm i' ((logSections k hp' f').X 0)
      (W := (Opens.map (TopCat.ofHom G)).obj W) hx' ≫ zeroClass (d_stalk_logSections k hp' f' i' x 0
        1) ≫ HomologicalComplex.homologyMap ((stalkFunctor k x).map S') 0) h₄)

end Map

end FurtherTheory.LagrangianFloer

end
