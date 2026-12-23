/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.FurtherProofs.BundleQuotient.DeterminantFrames
import Canon.Lemmas.StatementNotions.AmpleGenerator.Cocycle

/-!
# Line bundles inverse to the determinant of cohomology

A line bundle on the stack of bundles that is inverse to the determinant of cohomology of a
representation has generators given by frames of sections: those with product one with the
generators of the determinant.

## Main results

* `BundleQuotient.Setting.nonempty_frameGenerators`
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry StackModule ClassicalLanglands StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace StatementNotions

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {G L : StackModule π}
  (i : G.tensor L ≅ const π (structureModule B)) {y : Y}

/-- The constant section one. -/
abbrev constOne (π : Y ⥤ Over B) (y : Y) : Γ((const π (structureModule B)).obj y, ⊤) :=
  pullbackSectionHom (π.obj y).hom (structureModule B) (V := ⊤) le_rfl (oneSection B)

/-- It is a generator. -/
theorem isGenerator_constOne (π : Y ⥤ Over B) (y : Y) : IsGenerator _ (constOne π y) :=
  (isGenerator_oneSection B).pullback_top _

/-- A generator with product one with a given section. -/
def IsDualSection (e : Γ(L.obj y, ⊤)) (s : Γ(G.obj y, ⊤)) : Prop :=
  IsGenerator (G.obj y) s ∧ (i.hom.app y).app ⊤ (tmul s e) = constOne π y

variable {i} {e : Γ(L.obj y, ⊤)} {s s' : Γ(G.obj y, ⊤)}

/-- The product with a multiple. -/
theorem app_smul_tmul (r : Γ((π.obj y).left, ⊤)) (e : Γ(L.obj y, ⊤)) (s : Γ(G.obj y, ⊤)) :
    (i.hom.app y).app ⊤ (tmul (r • s) e) = r • (i.hom.app y).app ⊤ (tmul s e) := by
  rw [smul_tmul_left]
  exact Scheme.Modules.Hom.app_smul _ _ _

/-- There is at most one. -/
theorem IsDualSection.unique (h : IsDualSection i e s) (h' : IsDualSection i e s') : s = s' := by
  obtain ⟨r, hr⟩ := (h.1 ⊤ le_rfl).2 s'
  obtain rfl : r • s = s' := by simpa only [res_self] using hr
  have h2 := h'.2
  rw [app_smul_tmul, h.2] at h2
  have : r = 1 := (isGenerator_constOne π y ⊤ le_rfl).1 <| by
    simp only [res_self, one_smul]
    exact h2
  rw [this, one_smul]

/-- There is one for a generator. -/
theorem exists_isDualSection (he : IsGenerator (L.obj y) e) : ∃ s, IsDualSection i e s := by
  obtain ⟨φ, -⟩ := exists_iso_app_eq (isGenerator_oneSection _) he
  let ψ : G.obj y ≅ (const π (structureModule B)).obj y :=
    (tensorUnitIso _).symm ≪≫ tensorSwap _ _ ≪≫ tensorMapIso (Iso.refl _) φ ≪≫ isoApp i y
  let s := ψ.inv.app ⊤ (constOne π y)
  have hs : IsGenerator _ s := isGenerator_app ψ.inv (isGenerator_constOne π y)
  have h := isGenerator_app (isoApp i y).hom (hs.tmul he)
  obtain ⟨a, ha⟩ := (h ⊤ le_rfl).2 (constOne π y)
  obtain ⟨b, hb⟩ := (isGenerator_constOne π y ⊤ le_rfl).2 ((i.hom.app y).app ⊤ (tmul s e))
  simp only [res_self] at ha hb
  refine ⟨a • s, hs.smul (IsUnit.of_mul_eq_one b <| (isGenerator_constOne π y ⊤ le_rfl).1 ?_),
    (app_smul_tmul _ _ _).trans ha⟩
  simp only [res_self, one_smul]
  rw [mul_smul, hb]
  exact ha

/-- Multiples by a unit. -/
theorem IsDualSection.of_smul {e' : Γ(L.obj y, ⊤)} (h : IsDualSection i e' s)
    {c : Γ((π.obj y).left, ⊤)} (hc : IsUnit c) (he : e' = c • e) : IsDualSection i e (c • s) := by
  subst he
  refine ⟨h.1.smul hc, (app_smul_tmul _ _ _).trans (Eq.trans ?_ h.2)⟩
  rw [tmul_smul_right]
  exact (Scheme.Modules.Hom.app_smul _ _ _).symm

/-- Restriction along a map of the stack. -/
theorem IsDualSection.restrictSection (hG : G.IsLineBundle) {x : Y} (f : x ⟶ y)
    (h : IsDualSection i e s) :
    IsDualSection i (StatementNotions.restrictSection L f e)
      (StatementNotions.restrictSection G f s) := by
  refine ⟨isGenerator_restrictSection hG f h.1, ?_⟩
  refine (congrArg ((i.hom.app x).app ⊤) (restrictSection_tmul f s e).symm).trans ?_
  refine (restrictSection_naturality f i.hom _).symm.trans ?_
  exact (congrArg _ h.2).trans (restrictSection_const f _ _)

end StatementNotions

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {V : FDComod.{u, u} k H}
  {N : X.left.Modules} {l₀ : Γ(N, C.U₀)} {l₁ : Γ(N, C.U₁)}

/-- **Frames of sections generate the line bundles inverse to the determinant of cohomology.** -/
theorem nonempty_frameGenerators {D : Setting C.toTwoChartCurve H}
    (b : Module.Basis (Fin D.n) k V)
    (hb : ∀ i l, D.c i l = HopfAlgebra.antipode k (FDComod.coeff V b l i))
    (h₀ : IsGenerator N l₀) (h₁ : IsGenerator N l₁) (hl : N.res inf_le_right l₁ =
      (show Γ(X.left, C.U₀ ⊓ C.U₁) from (C.toTwoChartCurve.overlapUnit ^ D.m).val) •
        N.res inf_le_left l₀)
    {G : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hG : G.IsLineBundle) (h : Nonempty (G.tensor (Bun.detCohomologyModule V N) ≅
      StackModule.const _ (structureModule (Spec (CommRingCat.of k))))) :
    Nonempty (D.FrameGenerators G) := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_detGenerators b hb h₀ h₁ hl
  have hgen {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
      (M : Model T) {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
      (hT : Function.Surjective (T.cech D.c D.m)) (hw : T.IsFrame D.c D.m w) :=
    Classical.epsilon_spec (exists_isDualSection (i := i) (he M hT hw).1)
  refine ⟨⟨fun M w => @Classical.epsilon _ ⟨0⟩ (IsDualSection i (e M w)),
    fun M _ hT hw => (hgen M hT hw).1, fun M M' _ φ w hT hw => ?_,
    fun {R} _ _ T M w hT hw g hg => ?_⟩⟩
  · have h' := (hgen M hT hw).restrictSection hG (M.map M' φ)
    rw [(he M hT hw).2.1 M' φ] at h'
    exact h'.unique (Classical.epsilon_spec ⟨_, h'⟩)
  · have hw' : T.IsFrame D.c D.m (D.changeFrame w g) := by
      obtain ⟨U, hU⟩ := g.isUnit_transpose.2 hg
      have := hw.changeFrame U
      rwa [hU] at this
    exact (hgen M hT hw).unique <| (hgen M hT hw').of_smul
      ((g.isUnit_iff_isUnit_det.1 hg).map (Scheme.ΓSpecIso (.of R)).inv.hom) ((he M hT hw).2.2 hg)

end BundleQuotient.Setting
