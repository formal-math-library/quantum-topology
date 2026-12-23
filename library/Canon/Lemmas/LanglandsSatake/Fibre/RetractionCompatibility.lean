import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionFormula
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardIdentity
import Canon.Lemmas.LanglandsSatake.Fibre.SumClass
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# Cup product and Gysin maps of a closed immersion with a smooth retraction

Let `i : B ⟶ W` be a closed immersion that lifts to `s : B ⟶ V` along a smooth `π : V ⟶ W`, with a
smooth retraction `r : V ⟶ B` of `s`.  If a class `c` of `W` and a class `c₀` of `B` in even degree
have one inverse image in `V` and `c₀` commutes with the endomorphisms of `O_B`, then every class
`γ` from `O_W` to `i_* O_B` in the degree of the codimension has `c γ = γ c₀`.

## Main results

* `LanglandsSatake.comp_eq_comp_pushforward_of_retraction`
* `LanglandsSatake.chernClass_comp_eq_comp_pushforward`: the case of pulled determinant lines.
-/

noncomputable section

universe w w₁ w₂ u

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.Abelian DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Abstract

variable {B : Type*} [Category B] [Abelian B] [HasExt.{w} B] [EnoughInjectives B]
  {V : Type*} [Category V] [Abelian V] [HasExt.{w₂} V]
  {W : Type*} [Category W] [Abelian W] [HasExt.{w₁} W]
  (P : W ⥤ V) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (R : B ⥤ V) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (H : B ⥤ W) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (I : B ⥤ V) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  (J : B ⥤ B) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]

/-- With classes for a functor `J` isomorphic to the identity in place of those for the identity,
the projection formula holds for every class in the degree of the codimension, when `c₀` commutes
with endomorphisms. -/
theorem comp_eq_comp_map_of_universal (θ : J ≅ 𝟭 B) {OW : W} {OB : B} {d d' e a n : ℕ}
    (hde : e + d = d') (j : P.obj OW ≅ R.obj OB)
    (τ : ∀ M, Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hτs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      ((hS.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ S.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (hτb : ∀ (M : B) (m l : ℕ) (h : m + d = l), Function.Bijective
      fun y : Ext.{w₁} OW (H.obj M) m => (y.mapExactFunctor P).comp (τ M) h)
    (σ : ∀ M, Ext.{w₂} (R.obj (J.obj M)) (I.obj M) d')
    (hσ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R.map (J.map f))).comp (σ N) (zero_add d') =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d'))
    (hσs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      ((hS.extClass.mapExactFunctor J).mapExactFunctor R).comp (σ S.X₁) (add_comm 1 d') =
        ((-1 : ℤ) ^ d') • (σ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (hσb : ∀ (M : B) (m l : ℕ) (h : m + d' = l), Function.Bijective
      fun z : Ext.{w} OB (J.obj M) m => (z.mapExactFunctor R).comp (σ M) h)
    (c : Ext.{w₁} OW OW a) (c₀ : Ext.{w} OB OB a) (ha : Even a) (hn : a + e = n)
    (hc : (c.mapExactFunctor P).comp (Ext.mk₀ j.hom) (add_zero a) =
      (Ext.mk₀ j.hom).comp (c₀.mapExactFunctor R) (zero_add a))
    (hz : ∀ z : OB ⟶ OB,
      c₀.comp (Ext.mk₀ z) (add_zero a) = (Ext.mk₀ z).comp c₀ (zero_add a))
    (γ : Ext.{w₁} OW (H.obj OB) e) :
    c.comp γ hn = γ.comp (c₀.mapExactFunctor H) ((add_comm e a).trans hn) := by
  let σ' : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d' := fun M =>
    (Ext.mk₀ (R.map (θ.inv.app M))).comp (σ M) (zero_add d')
  have hσ' : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ' N) (zero_add d') =
      (σ' M).comp (Ext.mk₀ (I.map f)) (add_zero d') := by
    intro M N f
    simp only [σ']
    rw [Ext.mk₀_comp_mk₀_assoc, ← R.map_comp,
      show f ≫ θ.inv.app N = θ.inv.app M ≫ J.map f from θ.inv.naturality f, R.map_comp,
      ← Ext.mk₀_comp_mk₀_assoc, hσ f, Ext.comp_assoc_of_third_deg_zero]
  have hσs' : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      (hS.extClass.mapExactFunctor R).comp (σ' S.X₁) (add_comm 1 d') =
        ((-1 : ℤ) ^ d') • (σ' S.X₃).comp (hS.extClass.mapExactFunctor I) rfl := by
    intro S hS
    have hnat := congrArg (fun z => z.mapExactFunctor R) (extClass_comp_natTrans θ.inv hS)
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hnat
    simp only [σ']
    rw [← Ext.comp_assoc_of_second_deg_zero, hnat, Ext.comp_assoc _ _ _ (zero_add 1)
      (add_comm 1 d') (by omega), hσs hS, ExtExternal.comp_zsmul,
      Ext.comp_assoc _ _ _ (zero_add d') rfl (by omega)]
  have hσb' : ∀ (M : B) (m l : ℕ) (h : m + d' = l), Function.Bijective fun z : Ext.{w} OB M m =>
      (z.mapExactFunctor R).comp (σ' M) h := by
    intro M m l h
    have hb : Function.Bijective fun z : Ext.{w} OB M m =>
        z.comp (Ext.mk₀ (θ.inv.app M)) (add_zero m) :=
      ⟨fun x y hxy => by
          simpa using congrArg (fun z => z.comp (Ext.mk₀ (θ.hom.app M)) (add_zero m)) hxy,
        fun y => ⟨y.comp (Ext.mk₀ (θ.hom.app M)) (add_zero m), by simp⟩⟩
    refine Eq.mpr (congrArg Function.Bijective (funext fun z => ?_)) ((hσb M m l h).comp hb)
    simp [σ', Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero]
  obtain ⟨γ₁, hγ₁, hb₁⟩ := exists_universal_class_commuting P R H I hde j τ hτ hτs hτb
    σ' hσ' hσs' hσb' c c₀ ha hn hc
  obtain ⟨z, rfl⟩ := (hb₁ OB 0 e (add_zero e)).2 γ
  obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  rw [← Ext.comp_assoc _ _ _ hn (add_zero e) (by omega), hγ₁,
    Ext.comp_assoc _ _ _ ((add_comm e a).trans hn) (add_zero a) (by omega),
    Ext.comp_assoc _ _ _ (add_zero e) (zero_add a) (by omega), ← Ext.mapExactFunctor_comp,
    ← Ext.mapExactFunctor_comp, hz z]

end Abstract

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {B V W : Over (Spec (CommRingCat.of k))} [Smooth B.hom] [Smooth V.hom] [Smooth W.hom]
  (i : B ⟶ W) [IsClosedImmersion i.left] (π : V ⟶ W) (r : V ⟶ B) (s : B ⟶ V)
  [IsClosedImmersion s.left] {d d' : ℕ} [SmoothOfRelativeDimension d π.left]
  [SmoothOfRelativeDimension d' r.left]
  [PreservesFiniteLimits (transferBimodule π).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule π).sheafTensorOnSheaves]
  [PreservesFiniteLimits (transferBimodule r).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule r).sheafTensorOnSheaves]
  [PreservesFiniteLimits (pushforwardDModule i)] [PreservesFiniteColimits (pushforwardDModule i)]

/-- **Gysin classes commute with cup product.** In the degree of the codimension every class
`γ : O_W ⟶ i_* O_B` has `c γ = γ c₀`, when `c` and `c₀` have one inverse image `cV` in `V` and
`c₀` commutes with the endomorphisms of `O_B`. -/
theorem comp_eq_comp_pushforward_of_retraction (hsπ : s ≫ π = i) (hsr : s ≫ r = 𝟙 B) {a : ℕ}
    (ha : Even a) {c : Ext (structureModule W) (structureModule W) a}
    {c₀ : Ext (structureModule B) (structureModule B) a}
    {cV : Ext (structureModule V) (structureModule V) a}
    (hc : (c.mapExactFunctor (transferBimodule π).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso π).hom) (add_zero a) =
      (Ext.mk₀ (transferPullbackEvalIso π).hom).comp cV (zero_add a))
    (hc₀ : (c₀.mapExactFunctor (transferBimodule r).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso r).hom) (add_zero a) =
      (Ext.mk₀ (transferPullbackEvalIso r).hom).comp cV (zero_add a))
    (hz : ∀ z : structureModule B ⟶ structureModule B,
      c₀.comp (Ext.mk₀ z) (add_zero a) = (Ext.mk₀ z).comp c₀ (zero_add a))
    {e : ℕ} (he : e + d = d') {n : ℕ} (hn : a + e = n)
    (γ : Ext (structureModule W) ((pushforwardDModule i).obj (structureModule B)) e) :
    c.comp γ hn =
      γ.comp (c₀.mapExactFunctor (pushforwardDModule i)) ((add_comm e a).trans hn) := by
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion s
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion s
  have : IsClosedImmersion (𝟙 B : B ⟶ B).left := inferInstanceAs (IsClosedImmersion (𝟙 B.left))
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (𝟙 B)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (𝟙 B)
  obtain ⟨θ⟩ := nonempty_pushforwardDModule_id_iso B
  obtain ⟨τ, hτ, hτs, hτb⟩ := exists_retractionClass s π i d hsπ
  obtain ⟨σ, hσ, hσs, hσb⟩ := exists_retractionClass s r (𝟙 B) d' hsr
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  let j : (transferBimodule π).sheafTensorOnSheaves.obj (structureModule W) ≅
      (transferBimodule r).sheafTensorOnSheaves.obj (structureModule B) := transferPullbackEvalIso π ≪≫ (transferPullbackEvalIso r).symm
  have hj : (c.mapExactFunctor (transferBimodule π).sheafTensorOnSheaves).comp (Ext.mk₀ j.hom)
      (add_zero a) = (Ext.mk₀ j.hom).comp (c₀.mapExactFunctor (transferBimodule r).sheafTensorOnSheaves) (zero_add a) := by
    have h' : (c₀.mapExactFunctor (transferBimodule r).sheafTensorOnSheaves) = (Ext.mk₀ (transferPullbackEvalIso r).hom).comp
        (cV.comp (Ext.mk₀ (transferPullbackEvalIso r).inv) (add_zero a)) (zero_add a) := by
      rw [← Ext.comp_assoc_of_third_deg_zero, ← hc₀, Ext.comp_assoc_of_second_deg_zero]
      simp
    rw [h']
    simp only [j, Iso.trans_hom, Iso.symm_hom]
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hc,
      Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]
    simp
  exact comp_eq_comp_map_of_universal (transferBimodule π).sheafTensorOnSheaves
    (transferBimodule r).sheafTensorOnSheaves
    (pushforwardDModule i) (pushforwardDModule s) (pushforwardDModule (𝟙 B)) θ he j τ hτ hτs
    (fun M m l h => hτb _ M m l h) σ hσ hσs (fun M m l h => hσb _ M m l h) c c₀ ha hn hj hz γ

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

/-- **The classes of pulled determinant lines commute with Gysin classes** as soon as the line of
`π` followed by `f` and that of `r` followed by the restriction of `f` have one class. -/
theorem chernClass_comp_eq_comp_pushforward (hsπ : s ≫ π = i) (hsr : s ≫ r = 𝟙 B)
    (j : Fin ρ.count) (f : W ⟶ ρ.latticeAmbient N k)
    (hf : chernClass V (pulledDeterminantLine j (π ≫ f)) (hasFrames_pulledDeterminantLine j _) =
      chernClass V (pulledDeterminantLine j (r ≫ i ≫ f)) (hasFrames_pulledDeterminantLine j _))
    {e : ℕ} (he : e + d = d') {n : ℕ} (hn : 2 + e = n)
    (γ : Ext (structureModule W) ((pushforwardDModule i).obj (structureModule B)) e) :
    (chernClass W (pulledDeterminantLine j f) (hasFrames_pulledDeterminantLine j f)).comp γ hn =
      γ.comp ((chernClass B (pulledDeterminantLine j (i ≫ f))
        (hasFrames_pulledDeterminantLine j _)).mapExactFunctor (pushforwardDModule i))
          ((add_comm e 2).trans hn) :=
  comp_eq_comp_pushforward_of_retraction i π r s hsπ hsr even_two
    (mapExactFunctor_chernClass_pulledDeterminantLine_comp j π f)
    ((mapExactFunctor_chernClass_pulledDeterminantLine_comp j r (i ≫ f)).trans (by rw [hf]))
    (chernClass_comp_end _ _) he hn γ

end LanglandsSatake

end
