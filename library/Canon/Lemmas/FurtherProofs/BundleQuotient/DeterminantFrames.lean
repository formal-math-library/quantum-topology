/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.OpenPair
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameChange
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.Frames
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Frames
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameGenerators
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionGenerators
import Canon.Lemmas.FurtherProofs.BundleQuotient.TwistedRows

/-!
# Frames of sections generate the determinant of cohomology

For a family of torsors on a curve such that the twisted bundle of a representation has no first
cohomology, a frame of its sections gives a generator of its determinant of cohomology.

## Main results

* `BundleQuotient.Setting.exists_detGenerators`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open BeilinsonDrinfeldGrassmannian ClassicalLanglands StatementNotions LanglandsSpectral
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open AlgebraicGeometry.DetCohomology (box box_mono Total pairDiff IsSectionGenerator)

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C.toTwoChartCurve R}

namespace ClassicalLanglands.Picard.TwoChartCover

variable (C R)

/-- The image of the chart of the overlap. -/
theorem coe_box_eq_range_overlapChart :
    (box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤ : Set (Total X.hom _)) =
      Set.range (C.overlapChart R).left := by
  refine Eq.trans ?_ (coe_openLeft_inf_openRight (C.isOpenPair_chart R) (C.isPullback_chart R))
  have hr₀ := coe_box_eq_range_prodChart (R := R) C.ι₀ C.isAffineOpen₀.range_fromSpec
  have hr₁ := coe_box_eq_range_prodChart (R := R) C.ι₁ C.isAffineOpen₁.range_fromSpec
  rw [DetCohomology.box_inf]
  exact congrArg₂ (· ∩ ·) hr₀ hr₁

/-- The values of a function on the overlap of the charts of the curve. -/
theorem chartFunction_overlapChart (a : Γ(X.left, C.U₀ ⊓ C.U₁)) :
    chartFunction (C.overlapChart R)
        (fun _ => (C.coe_box_eq_range_overlapChart R).ge ⟨_, rfl⟩)
        ((fst X ((Spec (.of R)).asOver (Spec (.of k)))).left.appLE (C.U₀ ⊓ C.U₁)
          (box X.hom _ (C.U₀ ⊓ C.U₁) ⊤) inf_le_left a) =
      (1 : R) ⊗ₜ[k] (show C.toTwoChartCurve.A from a) := by
  let ι : (Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)) ⟶ X :=
    algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀
  have hW : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have hιW : ι.left = hW.fromSpec := C.isAffineOpen₀.map_fromSpec hW (homOfLE inf_le_left).op
  have hι (x) : ι.left x ∈ C.U₀ ⊓ C.U₁ := hW.range_fromSpec.le ⟨x, by rw [hιW]; rfl⟩
  have hw : algHomEquivSpec (Algebra.TensorProduct.includeRight : _ →ₐ[k] R ⊗[k] _) ≫ ι =
      C.overlapChart R ≫ fst X ((Spec (.of R)).asOver (Spec (.of k))) := by
    rw [TwoChartCover.overlapChart, Category.assoc, TwoChartCover.chart₀, prodChart_fst,
      ← Category.assoc, ← Category.assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    congr 2
  have h : chartFunction ι hι a = (show C.toTwoChartCurve.A from a) := by
    refine (bijective_toSpecSections_algebra (k := k)).1 ((toSpecSections_specPullback _).trans ?_)
    have key : ∀ (g : Spec Γ(X.left, C.U₀ ⊓ C.U₁) ⟶ X.left) (_ : g = hW.fromSpec)
        (h : ⊤ ≤ g ⁻¹ᵁ (C.U₀ ⊓ C.U₁)),
        g.appLE (C.U₀ ⊓ C.U₁) ⊤ h = (Scheme.ΓSpecIso Γ(X.left, C.U₀ ⊓ C.U₁)).inv := by
      rintro _ rfl h
      rw [Scheme.Hom.appLE, hW.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      exact (congrArg (_ ≫ ·) ((congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id _)
    exact ConcreteCategory.congr_hom (key _ hιW _) a
  exact (chartFunction_appLE hw hι _ inf_le_left a).trans (congrArg _ h)

end ClassicalLanglands.Picard.TwoChartCover

namespace ClassicalLanglands.BunG.Model

variable (M : Model T) {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)
  {N : X.left.Modules} [N.IsQuasicoherent] {l₀ : Γ(N, C.U₀)} {l₁ : Γ(N, C.U₁)}
  (h₀ : Scheme.Modules.IsGenerator N l₀) (h₁ : Scheme.Modules.IsGenerator N l₁)

/-- The rows over the first chart are the sections of the twisted bundle. -/
def twisted₀ : T.P₀.rows (FDComod.inverseCoeff b) ≃+
    Γ(Bun.twistedBundle V N M.obj, box X.hom M.obj.base C.U₀ ⊤) :=
  Bun.rowsEquiv (P := M.obj) M.isRealisation.isBaseChange₀ (C.isOpenPair_chart R).left
    (coe_box_eq_range_prodChart C.ι₀ C.isAffineOpen₀.range_fromSpec) b h₀

/-- The rows over the second chart are the sections of the twisted bundle. -/
def twisted₁ : T.P₁.rows (FDComod.inverseCoeff b) ≃+
    Γ(Bun.twistedBundle V N M.obj, box X.hom M.obj.base C.U₁ ⊤) :=
  Bun.rowsEquiv (P := M.obj) M.isRealisation.isBaseChange₁ (C.isOpenPair_chart R).right
    (coe_box_eq_range_prodChart C.ι₁ C.isAffineOpen₁.range_fromSpec) b h₁

/-- The rows over the overlap are the sections of the twisted bundle. -/
def twistedOverlap {l : Γ(N, C.U₀ ⊓ C.U₁)} (h : Scheme.Modules.IsGenerator N l) :
    T.P.rows (FDComod.inverseCoeff b) ≃+
      Γ(Bun.twistedBundle V N M.obj, box X.hom M.obj.base (C.U₀ ⊓ C.U₁) ⊤) :=
  Bun.rowsEquiv (P := M.obj) (T.ι₀.isBaseChange.comp M.isRealisation.isBaseChange₀)
    (isOpenImmersion_inter (C.isOpenPair_chart R) (C.isPullback_chart R))
    (C.coe_box_eq_range_overlapChart R) b h

variable {m : ℤ} (hl : N.res inf_le_right l₁ =
  (show Γ(X.left, C.U₀ ⊓ C.U₁) from (C.toTwoChartCurve.overlapUnit ^ m).val) •
    N.res inf_le_left l₀)

include hl in
/-- The difference of a pair of sections on the overlap. -/
theorem pairDiff_twisted (x : T.P₀.rows (FDComod.inverseCoeff b) ×
      T.P₁.rows (FDComod.inverseCoeff b)) :
    pairDiff (Bun.twistedBundle V N M.obj) ⊤ C.U₀ C.U₁ (M.twisted₀ b h₀ x.1, M.twisted₁ b h₁ x.2) =
      -M.twistedOverlap b (h₀.res inf_le_left) (T.cech _ m x) := by
  have e₀ : DetCohomology.resBox inf_le_left (M.twisted₀ b h₀ x.1) =
      M.twistedOverlap b (h₀.res inf_le_left) (T.ι₀.mapRows x.1) :=
    Bun.res_rowsEquiv (P := M.obj) _ _ _ b h₀ T.ι₀ _ _ _ rfl inf_le_left x.1
  have e₁ : DetCohomology.resBox inf_le_right (M.twisted₁ b h₁ x.2) =
      M.twistedOverlap b (h₁.res inf_le_right) (T.ι₁.mapRows x.2) :=
    Bun.res_rowsEquiv (P := M.obj) _ _ _ b h₁ T.ι₁ _ _ _ M.isRealisation.comm.symm inf_le_right x.2
  have e₂ : M.twistedOverlap b (h₁.res inf_le_right) (T.ι₁.mapRows x.2) =
      M.twistedOverlap b (h₀.res inf_le_left)
        ((↑(C.toTwoChartCurve.coord R ^ m) : R ⊗[k] C.toTwoChartCurve.A) • T.ι₁.mapRows x.2) := by
    refine (Bun.rowsEquiv_of_eq_smul (P := M.obj) _ _ _ b (h₀.res inf_le_left) (h₁.res inf_le_right)
      hl (T.ι₁.mapRows x.2)).trans ?_
    exact congrArg (fun z => M.twistedOverlap b (h₀.res inf_le_left) (z • T.ι₁.mapRows x.2))
      ((C.chartFunction_overlapChart R _).trans (C.toTwoChartCurve.coord_zpow R m).symm)
  refine (congrArg₂ (· - ·) (e₁.trans e₂) e₀).trans ?_
  rw [← map_sub, ← map_neg]
  congr 1
  exact (neg_sub _ _).symm

/-- Multiples of sections over the first chart by functions of the parameters. -/
theorem twisted₀_smul (r : R)
    (p : T.P₀.rows (FDComod.inverseCoeff b)) :
    M.twisted₀ b h₀ ((r ⊗ₜ[k] (1 : C.toTwoChartCurve.A₀)) • p) =
      (show Γ(M.obj.base.left, ⊤) from (Scheme.ΓSpecIso (.of R)).inv r) • M.twisted₀ b h₀ p := by
  refine Eq.trans ?_ (Bun.rowsEquiv_smul (P := M.obj) M.isRealisation.isBaseChange₀ _ _ b h₀
    ((snd X M.obj.base).left.appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of R)).inv r)) p)
  refine congrArg (fun z => M.twisted₀ b h₀ (z • p)) ?_
  exact (chartFunction_globalScalars (prodChart_snd C.ι₀ R) _ r).symm

/-- Multiples of sections over the second chart by functions of the parameters. -/
theorem twisted₁_smul (r : R)
    (p : T.P₁.rows (FDComod.inverseCoeff b)) :
    M.twisted₁ b h₁ ((r ⊗ₜ[k] (1 : C.toTwoChartCurve.A₁)) • p) =
      (show Γ(M.obj.base.left, ⊤) from (Scheme.ΓSpecIso (.of R)).inv r) • M.twisted₁ b h₁ p := by
  refine Eq.trans ?_ (Bun.rowsEquiv_smul (P := M.obj) M.isRealisation.isBaseChange₁ _ _ b h₁
    ((snd X M.obj.base).left.appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of R)).inv r)) p)
  refine congrArg (fun z => M.twisted₁ b h₁ (z • p)) ?_
  exact (chartFunction_globalScalars (prodChart_snd C.ι₁ R) _ r).symm

/-- Pairs of rows are pairs of sections of the twisted bundle over the two charts. -/
def twistedPair : T.P₀.rows (FDComod.inverseCoeff b) ×
      T.P₁.rows (FDComod.inverseCoeff b) ≃+
    Γ(Bun.twistedBundle V N M.obj, box X.hom M.obj.base C.U₀ ⊤) ×
      Γ(Bun.twistedBundle V N M.obj, box X.hom M.obj.base C.U₁ ⊤) :=
  (M.twisted₀ b h₀).prodCongr (M.twisted₁ b h₁)

/-- Multiples of pairs of sections by functions of the parameters. -/
theorem twistedPair_baseSMul (r : R) (x) :
    M.twistedPair b h₀ h₁ (T.baseSMul _ r x) =
      (show Γ(M.obj.base.left, ⊤) from (Scheme.ΓSpecIso (.of R)).inv r) •
        M.twistedPair b h₀ h₁ x :=
  Prod.ext (M.twisted₀_smul b h₀ r x.1) (M.twisted₁_smul b h₁ r x.2)

/-- The generator of the determinant of cohomology for a family of sections, as a property. -/
def IsFrameGenerator {a : ℕ}
    (w : Fin a → T.P₀.rows (FDComod.inverseCoeff b) ×
      T.P₁.rows (FDComod.inverseCoeff b))
    (s : Γ(detCohomology X.hom M.obj.base (Bun.twistedBundle V N M.obj), ⊤)) : Prop :=
  IsSectionGenerator (f := X.hom) (S := M.obj.base) (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩)
    (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩) (V := ⟨⊤, isAffineOpen_top (Spec (.of R))⟩)
    (fun j => M.twistedPair b h₀ h₁ (w j)) s

include hl in
/-- It exists for a frame, if there is no first cohomology. -/
theorem exists_isFrameGenerator (hN : N.IsVectorBundle) {a : ℕ}
    {w : Fin a → T.P₀.rows (FDComod.inverseCoeff b) ×
      T.P₁.rows (FDComod.inverseCoeff b)}
    (hT : Function.Surjective (T.cech (FDComod.inverseCoeff b) m)) (hw : T.IsFrame _ m w) :
    ∃ s, M.IsFrameGenerator b h₀ h₁ w s := by
  have hdiff (x) : pairDiff (Bun.twistedBundle V N M.obj) ⊤ C.U₀ C.U₁ (M.twistedPair b h₀ h₁ x) =
      -M.twistedOverlap b (h₀.res inf_le_left) (T.cech _ m x) :=
    M.pairDiff_twisted b h₀ h₁ hl x
  refine DetCohomology.exists_isSectionGenerator (f := X.hom) (S := M.obj.base)
    (U₀ := ⟨C.U₀, C.isAffineOpen₀⟩) (U₁ := ⟨C.U₁, C.isAffineOpen₁⟩)
    (V := ⟨⊤, isAffineOpen_top (Spec (.of R))⟩) C.sup_eq_top
    (Bun.isVectorBundle_twistedBundle M.obj V hN) (fun y => ?_) (fun j => ?_) fun p hp => ?_
  · obtain ⟨x, hx⟩ := hT ((M.twistedOverlap b (h₀.res inf_le_left)).symm y)
    refine ⟨M.twistedPair b h₀ h₁ (-x), (hdiff _).trans ?_⟩
    rw [map_neg, map_neg, neg_neg, hx]
    exact (M.twistedOverlap b (h₀.res inf_le_left)).apply_symm_apply y
  · refine (hdiff _).trans ?_
    rw [LinearMap.mem_ker.1 (hw.mem j), map_zero, neg_zero]
  · obtain ⟨x, rfl⟩ := (M.twistedPair b h₀ h₁).surjective p
    have hx : T.cech _ m x = 0 := by
      refine (M.twistedOverlap b (h₀.res inf_le_left)).injective ?_
      rw [map_zero, ← neg_eq_zero]
      exact (hdiff x).symm.trans hp
    obtain ⟨r, hr, hu⟩ := hw.existsUnique x hx
    have hsum (r : Fin a → R) : M.twistedPair b h₀ h₁ (∑ i, T.baseSMul _ (r i) (w i)) =
        ∑ i, (show Γ(M.obj.base.left, ⊤) from (Scheme.ΓSpecIso (.of R)).inv (r i)) •
          M.twistedPair b h₀ h₁ (w i) :=
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => M.twistedPair_baseSMul b h₀ h₁ _ _)
    refine ⟨fun i => (Scheme.ΓSpecIso (.of R)).inv (r i), (hsum r).symm.trans (congrArg _ hr),
      fun y hy => ?_⟩
    choose y' hy' using fun i =>
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2 (y i)
    obtain rfl : (fun i => (Scheme.ΓSpecIso (.of R)).inv (y' i)) = y := funext hy'
    rw [hu y' ((M.twistedPair b h₀ h₁).injective ((hsum y').trans hy))]

variable {R' : Type u} [CommRing R'] [Algebra k R'] {T' : TwoChartTorsor H C.toTwoChartCurve R'}
  (M' : Model T') {f : R →ₐ[k] R'} (φ : TwoChartTorsor.Hom f T T')

/-- Inverse images of pairs of sections. -/
theorem twistedPair_mapPair (x) : M'.twistedPair b h₀ h₁ (φ.mapPair x) =
    ((Bun.twistedBundleComparison V N (M.map M' φ)).app (box X.hom M'.obj.base C.U₀ ⊤)
        (DetCohomology.pullbackSection (M.map M' φ).base (V' := ⊤) le_top
          (M.twistedPair b h₀ h₁ x).1),
      (Bun.twistedBundleComparison V N (M.map M' φ)).app (box X.hom M'.obj.base C.U₁ ⊤)
        (DetCohomology.pullbackSection (M.map M' φ).base (V' := ⊤) le_top
          (M.twistedPair b h₀ h₁ x).2)) := by
  obtain ⟨-, e₀, e₁⟩ := M.map_spec M' φ
  refine Prod.ext ?_ ?_
  · exact (Bun.twistedBundleComparison_rowsEquiv (P := M.obj) M.isRealisation.isBaseChange₀ _ _ b h₀
      φ.hom₀ (P' := M'.obj) M'.isRealisation.isBaseChange₀ _ _ (M.map M' φ) e₀.symm x.1).symm
  · exact (Bun.twistedBundleComparison_rowsEquiv (P := M.obj) M.isRealisation.isBaseChange₁ _ _ b h₁
      φ.hom₁ (P' := M'.obj) M'.isRealisation.isBaseChange₁ _ _ (M.map M' φ) e₁.symm x.2).symm

variable {M} {b} {h₀} {h₁}

/-- **Inverse images of the generator.** -/
theorem IsFrameGenerator.restrictSection (hN : N.IsVectorBundle) {a : ℕ}
    {w : Fin a → T.P₀.rows (FDComod.inverseCoeff b) × T.P₁.rows (FDComod.inverseCoeff b)}
    {s : Γ(detCohomology X.hom M.obj.base (Bun.twistedBundle V N M.obj), ⊤)}
    (h : M.IsFrameGenerator b h₀ h₁ w s) :
    M'.IsFrameGenerator b h₀ h₁ (fun j => φ.mapPair (w j))
      (StatementNotions.restrictSection
        ((Bun.repFamily V hN).detModule (DetCohomology.detBaseChangeData X.hom))
        (M.map M' φ) s) := by
  have h' := IsSectionGenerator.app h (Bun.isVectorBundle_twistedBundle M.obj V hN)
    (Bun.isDetBaseChangeTo_detModule_map V hN (M.map M' φ))
    (V' := ⟨⊤, isAffineOpen_top (Spec (.of R'))⟩) le_top
  unfold IsFrameGenerator
  simp only [M.twistedPair_mapPair b h₀ h₁ M' φ]
  exact h'

/-- **The generators of two frames** differ by the determinant of the change. -/
theorem IsFrameGenerator.eq_det_smul (hN : N.IsVectorBundle) {a : ℕ}
    {w w' : Fin a → T.P₀.rows (FDComod.inverseCoeff b) × T.P₁.rows (FDComod.inverseCoeff b)}
    {s s' : Γ(detCohomology X.hom M.obj.base (Bun.twistedBundle V N M.obj), ⊤)}
    (h : M.IsFrameGenerator b h₀ h₁ w s)
    (h' : M.IsFrameGenerator b h₀ h₁ w' s') {g : Matrix (Fin a) (Fin a) R} (hg : IsUnit g)
    (hw : ∀ j, ∑ i, T.baseSMul _ (g i j) (w i) = w' j) :
    s' = (show Γ(M.obj.base.left, ⊤) from (Scheme.ΓSpecIso (.of R)).inv g.det) • s := by
  have := (Bun.isVectorBundle_twistedBundle M.obj V hN).isQuasicoherent
  let ι : R →+* Γ(M.obj.base.left, ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom
  have hdet : (g.map ι).det = ι g.det := (ι.map_det g).symm
  refine (IsSectionGenerator.eq_det_smul (f := X.hom) (S := M.obj.base) C.sup_eq_top h h'
    (g := g.map ι) ?_ fun j => ?_).trans ?_
  · rw [hdet]
    exact (g.isUnit_iff_isUnit_det.1 hg).map ι
  · rw [← hw j, map_sum]
    exact Finset.sum_congr rfl fun i _ => (M.twistedPair_baseSMul b h₀ h₁ _ _).symm
  · rw [hdet]
    rfl

end ClassicalLanglands.BunG.Model

namespace BundleQuotient.Setting

variable {V : FDComod.{u, u} k H} {N : X.left.Modules} {l₀ : Γ(N, C.U₀)} {l₁ : Γ(N, C.U₁)}

/-- **Frames of sections generate the determinant of cohomology.** -/
theorem exists_detGenerators {D : Setting C.toTwoChartCurve H} (b : Module.Basis (Fin D.n) k V)
    (hb : ∀ i l, D.c i l = HopfAlgebra.antipode k (FDComod.coeff V b l i))
    (h₀ : Scheme.Modules.IsGenerator N l₀) (h₁ : Scheme.Modules.IsGenerator N l₁)
    (hl : N.res inf_le_right l₁ =
      (show Γ(X.left, C.U₀ ⊓ C.U₁) from (C.toTwoChartCurve.overlapUnit ^ D.m).val) •
        N.res inf_le_left l₀) :
    ∃ e : ∀ {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
        (M : Model T) (_ : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c),
        Γ((Bun.detCohomologyModule V N).obj M.obj, ⊤),
      ∀ {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
        (M : Model T) {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c},
        Function.Surjective (T.cech D.c D.m) → T.IsFrame D.c D.m w →
          Scheme.Modules.IsGenerator _ (e M w) ∧
          (∀ {R' : Type u} [CommRing R'] [Algebra k R']
            {T' : TwoChartTorsor H C.toTwoChartCurve R'} (M' : Model T') {f : R →ₐ[k] R'}
            (φ : TwoChartTorsor.Hom f T T'),
              restrictSection (Bun.detCohomologyModule V N) (M.map M' φ) (e M w) =
                e M' fun j => φ.mapPair (w j)) ∧
          ∀ {g : Matrix (Fin D.a) (Fin D.a) R}, IsUnit g → e M (D.changeFrame w g) =
            (show Γ((Bun.toBase.obj M.obj).left, ⊤) from (Scheme.ΓSpecIso (.of R)).inv g.det) •
              e M w := by
  have hN : N.IsVectorBundle := by
    refine Scheme.Modules.isVectorBundle_of_frames fun x => ?_
    rcases (show x ∈ C.U₀ ⊔ C.U₁ from C.sup_eq_top ▸ trivial) with hx | hx
    · exact ⟨C.U₀, hx, 1, _, Scheme.Modules.isGenerator_iff_isFrame.1 h₀⟩
    · exact ⟨C.U₁, hx, 1, _, Scheme.Modules.isGenerator_iff_isFrame.1 h₁⟩
  have := hN.isQuasicoherent
  rw [Bun.detCohomologyModule_eq V hN]
  obtain ⟨⟨n, c, _, _, _, _, _, _⟩, m, _, a, _, _, _, _, _, _, _, _, _⟩ := D
  change Module.Basis (Fin n) k V at b
  obtain rfl : c = FDComod.inverseCoeff b := funext₂ hb
  refine ⟨fun M w => @Classical.epsilon _ ⟨0⟩ (M.IsFrameGenerator b h₀ h₁ w),
    fun {R} _ _ {T} M w hT hw => ?_⟩
  have h := Classical.epsilon_spec (M.exists_isFrameGenerator b h₀ h₁ hl hN hT hw)
  refine ⟨h.isGenerator, fun {R'} _ _ T' M' f φ => ?_, fun {g} hg => ?_⟩
  · have h' := h.restrictSection M' φ hN
    have := (Bun.isVectorBundle_twistedBundle M'.obj V hN).isQuasicoherent
    exact IsSectionGenerator.unique (f := X.hom) (S := M'.obj.base) C.sup_eq_top h'
      (Classical.epsilon_spec ⟨_, h'⟩)
  · have hw' : T.IsFrame (FDComod.inverseCoeff b) m
        fun j => ∑ i, T.baseSMul _ (g i j) (w i) := by
      obtain ⟨U, hU⟩ := g.isUnit_transpose.2 hg
      have := hw.changeFrame U
      rwa [hU] at this
    exact h.eq_det_smul hN (Classical.epsilon_spec (M.exists_isFrameGenerator b h₀ h₁ hl hN hT hw'))
      hg fun _ => rfl

end BundleQuotient.Setting
