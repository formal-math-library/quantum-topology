/-
Ratios of sections of a line bundle at complex points of a quotient.
-/
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.FurtherProofs.BundleQuotient.ComplexPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.Ratio
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# Ratios of sections at complex points

Let a scheme be glued from the quotients of charts modulo a group.  When the ratio of two sections
of a line bundle on it is a function on a chart, its values at complex points are those of this
function.

## Main results

* `AlgebraicGeometry.isGenerator_res_nonvanishingLocus`: a section where it has no zero.
* `AlgebraicGeometry.QuotientCharts.Quotient.evalOrZero_point_eq`: ratios at complex points.
-/

noncomputable section

open CategoryTheory RightComodule StatementNotions StatementNotions.SchemePoints

namespace AlgebraicGeometry

open Scheme.Modules

/-- A section of a line bundle generates it where it has no zero. -/
theorem isGenerator_res_nonvanishingLocus {X : Scheme} {L : X.Modules} (hL : L.IsInvertible)
    (s : Γ(L, ⊤)) :
    IsGenerator L (L.res (le_top : nonvanishingLocus L s ≤ ⊤) s) :=
  isGenerator_of_forall_mem fun x hx ↦ by
    obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
    obtain ⟨f, hf⟩ := (he U le_rfl).2 (L.res le_top s)
    simp only [res_self] at hf
    have hb {y} (hy : y ∈ U) := mem_nonvanishingLocus_iff he hf.symm hy
    refine ⟨X.basicOpen f, fun y hy ↦ (hb (X.basicOpen_le f hy)).2 hy, (hb hxU).1 hx, ?_⟩
    have h₁ : L.res (le_top : X.basicOpen f ≤ ⊤) s =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op f • L.res (X.basicOpen_le f) e := by
      rw [← res_smul, hf, res_res]
    rw [res_res, h₁]
    exact (he.res (X.basicOpen_le f)).smul (X.toRingedSpace.isUnit_res_basicOpen f)

namespace QuotientCharts.Quotient

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type*} [Category Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {ι : Type} {A : QuotientCharts H π ι} (Q : A.Quotient)

/-- The ratio of two sections of a line bundle at the image of a point of a chart. -/
theorem evalOrZero_point_eq {L : Q.pt.left.Modules} [L.IsQuasicoherent] (hL : L.IsInvertible)
    {σ τ : Γ(L, ⊤)} {i k : ι}
    (h : Q.pull L τ (A.obj i) = ratioFunction A i k • Q.pull L σ (A.obj i)) {O : Q.pt.left.Opens}
    {a : Γ(Q.pt.left, O)} (hσ : IsGenerator L (L.res (le_top : O ≤ ⊤) σ))
    (ha : a • L.res (le_top : O ≤ ⊤) σ = L.res (le_top : O ≤ ⊤) τ) {b : A.B i →ₐ[ℂ] ℂ}
    (hb : Q.point i b ∈ pointsIn O) :
    Scheme.ValuedPoints.evalOrZero a (Q.point i b) = b (A.ratio i k) := by
  let x : Spec (.of ℂ) ⟶ (π.obj (A.obj i)).left := (algHomEquivSpec b ≫ (A.base i).inv).left
  let P := x ≫ Q.toPt (A.obj i)
  have hP : P = toHom (Q.point i b) := by
    have h₁ : (algHomEquivSpec b ≫ (A.base i).inv) ≫ Q.q.app (A.obj i) =
        algHomEquivSpec (b.comp (A.invariants i).val) ≫ Q.chart i := by
      rw [Q.q_obj, Category.assoc, Iso.inv_hom_id_assoc, algHomEquivSpec_comp_assoc]
    exact congrArg Over.Hom.left h₁
  have hO : ⊤ ≤ P ⁻¹ᵁ O := hP ▸ hb
  have hpull (s : Γ(L, ⊤)) : Q.pull L s (A.obj i) =
      pullbackSectionHom (Q.toPt (A.obj i)) L (V := ⊤) le_rfl s := (res_self _).symm
  have hcomp (s : Γ(L, ⊤)) := pullbackComp_hom_pullbackSection x (Q.toPt (A.obj i)) L (U := ⊤)
    (V := ⊤) le_rfl le_rfl s
  have h₁ : pullbackSectionHom P L (V := ⊤) le_rfl τ =
      x.appTop (ratioFunction A i k) • pullbackSectionHom P L (V := ⊤) le_rfl σ := by
    rw [hpull, hpull] at h
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
    refine (hcomp τ).symm.trans ((congrArg (fun s ↦ Hom.app _ ⊤ (pullbackSectionHom x _ _ s))
      h).trans ((congrArg (Hom.app _ ⊤) (pullbackSection_smul _ _ _ _)).trans ?_))
    exact (Hom.app_smul _ _ _).trans (congrArg (_ • ·) (hcomp σ))
  have h₂ := congrArg (pullbackSectionHom P L hO) ha
  have h₃ := hσ.pullbackSection_of_le P hL.isQuasicoherent hO
  rw [pullbackSection_smul, pullbackSection_res, pullbackSection_res, h₁] at h₂
  rw [pullbackSection_res] at h₃
  have h₄ : P.appLE O ⊤ hO a = x.appTop (ratioFunction A i k) := (h₃ ⊤ le_rfl).1 (by simpa using h₂)
  have h₅ : x ≫ (A.base i).hom.left = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom b.toRingHom) := by
    have h₆ : (algHomEquivSpec b ≫ (A.base i).inv) ≫ (A.base i).hom = algHomEquivSpec b := by simp
    exact (congrArg Over.Hom.left h₆).trans (Category.id_comp _).symm
  have h₆ : (toHom (Q.point i b)).appLE O ⊤ hb a =
      (Scheme.ΓSpecIso (.of ℂ)).inv (b (A.ratio i k)) := by
    simp only [← hP]
    exact h₄.trans ((Scheme.appTop_ΓSpecIso_inv_of_comp_eq h₅ (A.ratio i k)).trans (by simp))
  rw [evalOrZero_of_mem a hb]
  exact (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom h₆).trans (by simp)

end QuotientCharts.Quotient

end AlgebraicGeometry
