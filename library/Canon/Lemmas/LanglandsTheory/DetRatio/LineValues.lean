import Canon.Lemmas.LanglandsTheory.DetRatio.ChartValue
import Canon.Lemmas.LanglandsTheory.DetRatio.DetCohomologyLine
import Canon.Lemmas.LanglandsTheory.DetRatio.DetEval

/-!
# Values of the determinant line at resolutions on two charts

A section of the line `P ↦ D(g_P)` over a test scheme has values at the resolutions on two charts
of the adjoint bundle: the twist of the adjoint bundle by the structure sheaf of the curve is the
bundle itself, compatibly with maps of bundles. So every determinant line has such values.

## Main definitions

* `LanglandsTheory.LineValues.twistUnitIso`: the adjoint bundle is its twist by the structure sheaf.
* `LanglandsTheory.LineValues.detEval`: the values of the sections of `P ↦ D(g_P)`.

## Main results

* `LanglandsTheory.exists_detEval`: every determinant line has values at resolutions on two charts.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

namespace LineValues

open Scheme.Modules ClassicalLanglands.CurveBridge

section Frame

variable {Y : Scheme.{u}} {n : ℕ} {M N : Y.Modules}

/-- Products with a frame of one member are an isomorphism. -/
theorem isIso_tensorFrameHom (hM : IsLocallyFreeOfRank n M) {t : Γ(N, ⊤)}
    (ht : IsFrame N fun _ : Fin 1 => t) : IsIso (DetRatioTransfer.tensorFrameHom M t) := by
  refine isIso_of_locally_bijective _ fun x => ?_
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM x
  refine ⟨U, hx, fun V h => bijective_app_of_isFrame _ he ?_ h⟩
  exact (he.tmul (isFrame_res ht (le_top : U ≤ ⊤))).reindex
    (Equiv.prodUnique (Fin n) (Fin 1)).symm

end Frame

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

section Families

variable {a b : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The comparison of associated bundles of families on pulled back sections. -/
theorem res_associatedBundleMap_pullbackSec (V : FDComod.{u, u} k H) (φ : a ⟶ b)
    {U : (X ⊗ b.base).left.Opens} {B : (X ⊗ a.base).left.Opens}
    (hB : B ≤ totalMap X.hom φ.base ⁻¹ᵁ U) (hB' : B ≤ (X ◁ φ.base).left ⁻¹ᵁ U)
    (x : Γ(b.torsor.associatedBundle V, U)) :
    resSec (a.torsor.associatedBundle V) hB ((Bun.associatedBundleMap V φ).app _
        (pullbackSec (totalMap X.hom φ.base) (b.torsor.associatedBundle V) U x)) =
      LanglandsSpectral.comparisonHom φ.map V hB' x := by
  have key : ∀ (g : (X ⊗ a.base).left ⟶ (X ⊗ b.base).left) (e : (X ◁ φ.base).left = g)
      (hg : B ≤ g ⁻¹ᵁ U),
      resSec (a.torsor.associatedBundle V) hg
          (((Scheme.Modules.pullbackCongr e).inv.app _ ≫
            ((Scheme.Modules.pullbackPushforwardAdjunction (X ◁ φ.base).left).homEquiv _ _).symm
              (bundleComparison φ.map V)).app _ (pullbackSec g (b.torsor.associatedBundle V) U x)) =
        LanglandsSpectral.comparisonHom φ.map V hB' x := by
    rintro g rfl hg
    exact congrArg (resSec (a.torsor.associatedBundle V) hg)
      (Scheme.Modules.homEquiv_symm_app_pullbackSec _ (bundleComparison φ.map V) U x)
  exact key _ (Bun.whiskerLeft_left_eq_totalMap φ.base) hB

omit [HopfAlgebra k H] [CommRing H] in
/-- The comparison of inverse images along a composite on a restricted pulled back global
section. -/
theorem res_pullbackCompCongr_pullbackSec {Z Z' T : Scheme.{u}} (g : Z' ⟶ Z) (p : Z ⟶ T)
    {p' : Z' ⟶ T} (w : g ≫ p = p') (L : T.Modules) (s : Γ(L, ⊤)) {A : Z.Opens} {B : Z'.Opens}
    (hB : B ≤ g ⁻¹ᵁ A) :
    resSec _ hB
        ((Scheme.Modules.pullbackCompCongrIso w L).hom.app _
            (pullbackSec g _ A (sectionRes _ (le_top : A ≤ ⊤) (pullbackSec p L ⊤ s)))) =
      sectionRes _ (le_top : B ≤ ⊤) (pullbackSec p' L ⊤ s) := by
  rw [Scheme.Modules.pullbackCompCongrIso_hom]
  subst w
  have key : ∀ {P : Z.Modules} {N : Z'.Modules} (φ : (Scheme.Modules.pullback g).obj P ⟶ N)
      (t : Γ(P, ⊤)), resSec N hB (φ.app (g ⁻¹ᵁ A) (pullbackSec g P A (sectionRes P le_top t))) =
        sectionRes N (le_top : B ≤ ⊤) (φ.app (g ⁻¹ᵁ ⊤) (pullbackSec g P ⊤ t)) := by
    intro P N φ t
    rw [← res_pullbackSec g P (le_top : A ≤ ⊤) t]
    exact (congrArg (resSec N hB)
      (app_resSec φ (g.preimage_mono (le_top : A ≤ ⊤)) (pullbackSec g P ⊤ t))).trans
        (resSec_resSec N _ _ _)
  refine (key _ (pullbackSec p L ⊤ s)).trans (congrArg (sectionRes _ le_top) ?_)
  have h1 := Scheme.Modules.pullbackComp_pullbackSec g p L s
  have h2 := Scheme.Modules.pullbackCongr_pullbackSec (g := g ≫ p) (g' := g ≫ p) rfl L
    (U := ⊤) le_rfl s
  exact (congrArg (((Scheme.Modules.pullbackCongr (rfl : g ≫ p = g ≫ p)).hom.app L).app
    (g ⁻¹ᵁ (p ⁻¹ᵁ ⊤))) h1).trans (h2.trans (res_self _))

omit [HopfAlgebra k H] [CommRing H] in
/-- A comparison of tensor products on a restricted pulled back product. -/
theorem res_tensorPullback_tensorMap_pullbackSec {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    {M N : Z.Modules} {M' N' : Z'.Modules} (l : (Scheme.Modules.pullback g).obj M ⟶ M')
    (r : (Scheme.Modules.pullback g).obj N ⟶ N') {A : Z.Opens} {B : Z'.Opens} (hB : B ≤ g ⁻¹ᵁ A)
    (x : Γ(M, A)) (y : Γ(N, A)) :
    (Scheme.Modules.tensorPullback g M N ≫ Scheme.Modules.tensorMap l r).app B
        (Scheme.Modules.pullbackSectionHom g (Scheme.Modules.tensorObj M N) hB (tmul x y)) =
      tmul (resSec M' hB (l.app _ (pullbackSec g M A x)))
        (resSec N' hB (r.app _ (pullbackSec g N A y))) := by
  refine (app_resSec _ hB (pullbackSec g _ A (tmul x y))).trans ?_
  refine (congrArg (resSec _ hB) (tensorPullback_tensorMap_pullbackSec g l r x y)).trans ?_
  exact res_tmul hB _ _

omit [HopfAlgebra k H] [CommRing H] in
/-- A map agreeing with a comparison of tensor products, on a restricted pulled back product. -/
theorem app_tmul_of_eq {Z Z' : Scheme.{u}} (g : Z' ⟶ Z) {M N : Z.Modules} {M' N' : Z'.Modules}
    (l : (Scheme.Modules.pullback g).obj M ⟶ M') (r : (Scheme.Modules.pullback g).obj N ⟶ N')
    {m : (Scheme.Modules.pullback g).obj (Scheme.Modules.tensorObj M N) ⟶
      Scheme.Modules.tensorObj M' N'}
    (hm : m = Scheme.Modules.tensorPullback g M N ≫ Scheme.Modules.tensorMap l r)
    {A : Z.Opens} {B : Z'.Opens} (hB : B ≤ g ⁻¹ᵁ A) (x : Γ(M, A)) (y : Γ(N, A))
    {x' : Γ(M', B)} {y' : Γ(N', B)} (hx : resSec M' hB (l.app _ (pullbackSec g M A x)) = x')
    (hy : resSec N' hB (r.app _ (pullbackSec g N A y)) = y') :
    m.app B (Scheme.Modules.pullbackSectionHom g (Scheme.Modules.tensorObj M N) hB (tmul x y)) =
      tmul x' y' := by
  subst hm hx hy
  exact res_tensorPullback_tensorMap_pullbackSec g l r hB x y

/-- The comparison of the twists by a module from the curve on the product of a section and a
global section of that module. -/
theorem twistedBundleComparison_pullbackSectionHom_tmul (V : FDComod.{u, u} k H)
    (L : X.left.Modules) (φ : a ⟶ b) {A : (DetCohomology.Total X.hom b.base).Opens}
    {B : (DetCohomology.Total X.hom a.base).Opens}
    (hB : B ≤ totalMap X.hom φ.base ⁻¹ᵁ A) (hB' : B ≤ (X ◁ φ.base).left ⁻¹ᵁ A)
    (x : Γ(b.torsor.associatedBundle V, A)) (s : Γ(L, ⊤)) :
    (Bun.twistedBundleComparison V L φ).app B
        (Scheme.Modules.pullbackSectionHom (totalMap X.hom φ.base) (Bun.twistedBundle V L b) hB
          (tmul (M := b.torsor.associatedBundle V) x
            (sectionRes _ le_top (pullbackSec (pullback.fst X.hom b.base.hom) L ⊤ s)))) =
      tmul (M := a.torsor.associatedBundle V) (LanglandsSpectral.comparisonHom φ.map V hB' x)
        (sectionRes _ le_top (pullbackSec (pullback.fst X.hom a.base.hom) L ⊤ s)) := by
  -- The schemes are spelled as in `Bun.twistedBundleComparison_eq`.
  exact app_tmul_of_eq (totalMap X.hom φ.base) (M := b.torsor.associatedBundle V)
    (N := (Scheme.Modules.pullback (X := DetCohomology.Total X.hom b.base)
      (pullback.fst X.hom b.base.hom)).obj L)
    (M' := a.torsor.associatedBundle V)
    (N' := (Scheme.Modules.pullback (X := DetCohomology.Total X.hom a.base)
      (pullback.fst X.hom a.base.hom)).obj L)
    (Bun.associatedBundleMap V φ) _ (Bun.twistedBundleComparison_eq V L φ) hB x
    (sectionRes _ (le_top : A ≤ ⊤) (pullbackSec (X := DetCohomology.Total X.hom b.base)
      (pullback.fst X.hom b.base.hom) L ⊤ s))
    (res_associatedBundleMap_pullbackSec V φ hB hB' x)
    (res_pullbackCompCongr_pullbackSec (totalMap X.hom φ.base)
      (pullback.fst X.hom b.base.hom) (totalMap_fst φ.base) L s hB)

end Families

variable [Algebra.FiniteType k H]

variable (a : BunPoint X (hopfGroup k H))

/-- The twist of the adjoint bundle at a point by the structure sheaf of the curve. -/
abbrev twist : (DetCohomology.Total X.hom (testScheme a.algebra)).Modules :=
  Bun.twistedBundle (adjointComodule k H) (Scheme.Modules.structureModule X.left) (bunFamily a)

/-- The constant function one on the product, as a section of the pulled back structure sheaf. -/
abbrev oneSection :
    Γ((Scheme.Modules.pullback (pullback.fst X.hom (testScheme a.algebra).hom)).obj
      (Scheme.Modules.structureModule X.left), ⊤) :=
  pullbackSec (pullback.fst X.hom (testScheme a.algebra).hom) _ ⊤ (1 : Γ(X.left, ⊤))

omit [Algebra.FiniteType k H] in
/-- The constant function one is a frame. -/
theorem isFrame_oneSection : IsFrame _ fun _ : Fin 1 => oneSection a := by
  have := (DetRatioTransfer.isVectorBundle_structureModule (C := X)).isQuasicoherent
  convert! IsFrame.pullback (pullback.fst X.hom (testScheme a.algebra).hom)
    (isFrame_structureModule (X := X.left) ⊤) using 1
  funext i
  exact unit_app_eq_pullbackSection _ _ ⊤ _

/-- The adjoint bundle at a point is its twist by the structure sheaf. -/
def twistUnitIso : pointBundle a ≅ twist a :=
  haveI := isIso_tensorFrameHom
    (Bun.isLocallyFreeOfRank_associatedBundle (bunFamily a) (adjointComodule k H))
    (isFrame_oneSection a)
  asIso (DetRatioTransfer.tensorFrameHom (pointBundle a) (oneSection a))

variable {a} {b : BunPoint X (hopfGroup k H)}

/-- The comparison of the twists along a map of points. -/
abbrev twistMap (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap X.hom (testHom φ.map))).obj (twist a) ⟶ twist b :=
  Bun.twistedBundleComparison (adjointComodule k H) (Scheme.Modules.structureModule X.left)
    (bunFamilyMap φ)

/-- **The twist by the structure sheaf is natural** in maps of points. -/
theorem twistMap_twistUnitIso (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) (U : X.left.Opens)
    (m : Γ(pointBundle a, box X.hom (testScheme a.algebra) U W.1)) :
    (twistMap φ).app (box X.hom (testScheme b.algebra) U W'.1)
        (pullbackSectionHom (U := U) (testHom φ.map) (twist a) h
          ((twistUnitIso a).hom.app (box X.hom (testScheme a.algebra) U W.1) m)) =
      (twistUnitIso b).hom.app (box X.hom (testScheme b.algebra) U W'.1)
        (pointBoxHom φ h U m) := by
  exact twistedBundleComparison_pullbackSectionHom_tmul (adjointComodule k H)
    (Scheme.Modules.structureModule X.left) (bunFamilyMap φ)
    (box_le_preimage_totalMap (testHom φ.map) U h) (box_le_preimage_whisker (testHom φ.map) U h) m
    (1 : Γ(X.left, ⊤))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

section Values

variable {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The twist is quasi-coherent. -/
theorem isQuasicoherent_twist (a : BunPoint X (hopfGroup k H)) : (twist a).IsQuasicoherent :=
  (Bun.isVectorBundle_twistedBundle (bunFamily a) (adjointComodule k H)
    DetRatioTransfer.isVectorBundle_structureModule).isQuasicoherent

attribute [local instance] isQuasicoherent_twist

omit [IsAlgClosed k] in
/-- The twist has projective sections on products of affine opens. -/
theorem projective_twist (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) :
    Module.Projective Γ((testScheme a.algebra).left, W.1)
      Γ(twist a, box X.hom (testScheme a.algebra) (U₀.1 ⊓ U₁.1) W.1) := by
  have : IsSeparated (terminal.from X.left) := by
    rw [Subsingleton.elim (terminal.from X.left) (X.hom ≫ terminal.from _)]
    infer_instance
  exact projective_box_sections (Bun.isVectorBundle_twistedBundle (bunFamily a)
    (adjointComodule k H) DetRatioTransfer.isVectorBundle_structureModule) (U₀.2.inf U₁.2) W.2

attribute [local instance] projective_twist

include hcov in
/-- The values of the sections of `P ↦ D(g_P)`. -/
def detEval : DetEval (sectionsLine ((Bun.repFamily (adjointComodule k H)
    (DetRatioTransfer.isVectorBundle_structureModule (C := X))).isLineBundle_detModule
      (detBaseChangeData X.hom))) U₀ U₁ where
  eval a W := chartValue (E := twist a) hcov (twistUnitIso a).symm
  eval_smul a W r x :=
    chartValue_smul hcov (twistUnitIso a).symm (pointFunctions a r) x
  span_range_eval a W := by
    have : IsAffine (testScheme a.algebra).left := inferInstanceAs (IsAffine (Spec _))
    have := (isInvertible_detCohomology_curve (Bun.isVectorBundle_twistedBundle (bunFamily a)
      (adjointComodule k H)
      (DetRatioTransfer.isVectorBundle_structureModule (C := X)))).isQuasicoherent
    exact span_range_chartValue hcov (twistUnitIso a).symm
  eval_map {a b} φ W W' h := by
    intro h₀ h₁ hd _ r x
    have hV := Bun.isVectorBundle_twistedBundle (bunFamily a) (adjointComodule k H)
      (DetRatioTransfer.isVectorBundle_structureModule (C := X))
    have := Bun.isIso_twistedBundleComparison (adjointComodule k H)
      (Scheme.Modules.structureModule X.left) (bunFamilyMap φ)
    let u := asIso (twistMap φ)
    refine chartValue_mapAlong hcov (twistUnitIso a).symm u (twistUnitIso b).symm h
      (fun U => pointBoxHom φ h U) (fun U m => ?_) h₀ h₁ hd x _ (fun c d hcd => ?_) r
    · obtain ⟨m, rfl⟩ := (ConcreteCategory.bijective_of_isIso
        ((twistUnitIso a).hom.app _)).2 m
      refine (congrArg ((twistUnitIso b).inv.app _)
        (twistMap_twistUnitIso φ h U m)).trans ?_
      refine Eq.trans ?_ (congrArg (pointBoxHom φ h U)
        (congr(($((twistUnitIso a).hom_inv_id)).app _ m))).symm
      exact congr(($((twistUnitIso b).hom_inv_id)).app _ (pointBoxHom φ h U m))
    · let β := detBaseChange (testHom φ.map) (isBundleFamily_curve hV)
      have hβ : IsDetBaseChange (testHom φ.map) (twist a) β := isDetBaseChange_detBaseChange _
      have hη : IsPullbackSection (testHom φ.map) (show sections (twist a) ⊤ from x)
          (show sections _ _ from
            β.app ⊤ (pullbackSec (testHom φ.map).left _ ⊤ x)) := fun V hVU V' hV' c c' δ hδ => by
        have := hβ ⊤ x V hVU V' hV' c c' δ hδ
        rwa [homEquiv_app, ← unit_app_eq_pullbackSection] at this
      show value ((β ≫ detCohomologyMap u).app ⊤ _) W' le_top d = _
      exact hη.apply (testHom φ.map) le_top h c (d.map u.symm)
        ((congrArg (fun z : Frame _ W'.1 => z.map u.inv) hcd).trans
          (Frame.map_hom_inv u (c.toFrame.pullback (testHom φ.map) h)))

end Values

end LineValues

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}

/-- Values at resolutions on two charts move along isomorphisms of lines. -/
def DetEval.ofIso {L' : StackLine (bunStack X (hopfGroup k H))} (D : DetEval L' U₀ U₁)
    (e : StackLine.Iso L L') : DetEval L U₀ U₁ where
  eval a W := (D.eval a W).comp (e.app a).toLinearMap.toAddMonoidHom
  eval_smul a W r x := (congrArg (D.eval a W) ((e.app a).map_smul r x)).trans (D.eval_smul a W r _)
  span_range_eval a W := by
    rw [AddMonoidHom.coe_comp, Set.range_comp]
    simpa [(e.app a).surjective.range_eq] using D.span_range_eval a W
  eval_map φ W W' h h₀ h₁ hd _ r x :=
    (congrArg (fun y => (D.eval _ W' y).1 _) (e.naturality φ x)).trans
      (D.eval_map φ W W' h h₀ h₁ hd r _)

/-- **Every determinant line has values at resolutions on two charts covering the curve.** -/
theorem exists_detEval (hL : IsDetLine L) (hcov : U₀.1 ⊔ U₁.1 = ⊤) :
    Nonempty (DetEval L U₀ U₁) := by
  obtain ⟨e⟩ := DetRatioTransfer.nonempty_iso_detCohomologyLine hL
  have h : ∀ {D D' : StackModule (Bun.toBase (C := X) (G := hopfGroup k H))}
      (hD : D.IsLineBundle) (hD' : D'.IsLineBundle),
      D = D' → sectionsLine hD = sectionsLine hD' := by rintro D _ _ _ rfl; rfl
  rw [DetRatioTransfer.detCohomologyLine, h _ (StackFamily.isLineBundle_detModule _ _)
    (Bun.detCohomologyModule_eq _ DetRatioTransfer.isVectorBundle_structureModule)] at e
  exact ⟨(LineValues.detEval hcov).ofIso e⟩

end LanglandsTheory

end
