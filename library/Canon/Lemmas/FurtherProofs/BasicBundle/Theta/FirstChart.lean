/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Sections of a line bundle over the first of two charts

A line bundle on a curve covered by two affine charts has a generator over the second chart.  Its
sections over the first chart are then functions on the overlap.  If the line bundle has no
cohomology, they are a complement of the functions on the second chart.

## Main definitions

* `BasicBundle.Theta.firstChartSections`: the sections over the first chart.

## Main results

* `BasicBundle.Theta.isCompl_firstChartSections`: the complement.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.Picard

namespace BasicBundle.Theta

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]

/-- The functions on the overlap that are sections over the first chart of a line bundle with a
generator over the second one. -/
def firstChartSections (C : TwoChartCover X.hom) {L : X.left.Modules} (l : Γ(L, C.U₁)) :
    Submodule ℂ C.toTwoChartCurve.A where
  carrier := {a | ∃ c : Γ(L, C.U₀), L.res (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) c =
    (show Γ(X.left, C.U₀ ⊓ C.U₁) from a) • L.res (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) l}
  zero_mem' := ⟨0, (map_zero _).trans (zero_smul _ _).symm⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, (map_add _ _ _).trans ((congrArg₂ (· + ·) hc hd).trans (add_smul _ _ _).symm)⟩
  smul_mem' := by
    rintro r a ⟨c, hc⟩
    refine ⟨CurveBridge.constants X.hom C.U₀ r • c, (Scheme.Modules.res_smul _ _ _).trans ?_⟩
    refine (congrArg₂ (· • ·) (CurveBridge.map_constants X.hom inf_le_left r) hc).trans
      (smul_smul _ _ _)

variable {C : TwoChartCover X.hom} {L : X.left.Modules} {l : Γ(L, C.U₁)}

/-- They are a module over the functions on the first chart. -/
theorem i₀_mul_mem_firstChartSections (a : C.toTwoChartCurve.A₀) {c : C.toTwoChartCurve.A}
    (hc : c ∈ firstChartSections C l) : C.toTwoChartCurve.i₀ a * c ∈ firstChartSections C l := by
  obtain ⟨s, hs⟩ := hc
  exact ⟨(show Γ(X.left, C.U₀) from a) • s, (Scheme.Modules.res_smul _ _ _).trans
    ((congrArg _ hs).trans (smul_smul _ _ _))⟩

/-- **The functions on the overlap** are those from the first chart and those from the second. -/
theorem isCompl_firstChartSections (hl : Scheme.Modules.IsGenerator L l)
    (hLC : ∀ s : Γ(L, C.U₀ ⊓ C.U₁), ∃! c : Γ(L, C.U₀) × Γ(L, C.U₁),
      L.res inf_le_left c.1 + L.res inf_le_right c.2 = s) :
    IsCompl (firstChartSections C l) (Subalgebra.toSubmodule C.toTwoChartCurve.i₁.range) := by
  have hres (b : C.toTwoChartCurve.A₁) : L.res inf_le_right ((show Γ(X.left, C.U₁) from b) • l) =
      (show Γ(X.left, C.U₀ ⊓ C.U₁) from C.toTwoChartCurve.i₁ b) • L.res inf_le_right l :=
    Scheme.Modules.res_smul _ _ _
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun a _ => ?_⟩
  · rintro _ ⟨c, hc⟩ ⟨b, rfl⟩
    have h : ((0 : Γ(L, C.U₀)), (0 : Γ(L, C.U₁))) = (c, -((show Γ(X.left, C.U₁) from b) • l)) :=
      (hLC 0).unique (by simp) (by
        exact (congrArg₂ (· + ·) (hc.trans (hres b).symm) (map_neg _ _)).trans
          (add_neg_cancel _))
    have hb : (show Γ(X.left, C.U₁) from b) = 0 := (hl C.U₁ le_rfl).1 (by
      simpa using (congrArg Prod.snd h).symm)
    exact (congrArg C.toTwoChartCurve.i₁ hb).trans (map_zero _)
  · obtain ⟨⟨c, d⟩, hcd, -⟩ := hLC ((show Γ(X.left, C.U₀ ⊓ C.U₁) from a) • L.res inf_le_right l)
    obtain ⟨b, hb⟩ := (hl C.U₁ le_rfl).2 d
    refine Submodule.mem_sup.2 ⟨a - C.toTwoChartCurve.i₁ b, ⟨c, ?_⟩, C.toTwoChartCurve.i₁ b,
      ⟨b, rfl⟩, sub_add_cancel _ _⟩
    have hd : (show Γ(X.left, C.U₁) from b) • l = d := by simpa using hb
    exact (eq_sub_of_add_eq hcd).trans ((congrArg (_ - ·) ((congrArg _ hd.symm).trans
      (hres b))).trans (sub_smul _ _ _).symm)

end BasicBundle.Theta
