/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.FurtherProofs.BundleProducts.Basic
import Canon.Lemmas.FurtherProofs.BundleQuotient.DenseSemistable
import Canon.Lemmas.FurtherProofs.BundleQuotient.SmoothFamilies
import Canon.Lemmas.FurtherProofs.BundleQuotient.SmoothSections

/-!
# Sections over the semistable families of bundles

A section over the semistable families of bundles on a curve comes from one section over all
families, if it extends over valuation rings.

## Main results

* `BundleQuotient.existsUnique_extension`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands Polynomial StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Sections over the semistable families extend to all families.** -/
theorem existsUnique_extension {D : Setting C.toTwoChartCurve H} (hD : D.DetectsSemistable)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {l₀ w₀} (h₀ : D.IsThetaFrame l₀ T₀ w₀)
    {I : Type u} {x : I → Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hx : IsSmoothCover Bun.toBase x)
    {B : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hB : B.IsLineBundle)
    {s : ∀ z,
      Γ((B.pullback (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤)}
    (hs : s ∈ (B.pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)).sections)
    (hO : ExtendsOverValuationRings C s) :
    ∃! τ, τ ∈ B.sections ∧ ∀ z, τ ((ObjectProperty.ι Bun.HasSemistableAdjoint).obj z) = s z := by
  have hss {z y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (f : z ⟶ y)
      (hy : Bun.HasSemistableAdjoint y) : Bun.HasSemistableAdjoint z := by
    obtain ⟨U, hU⟩ := Setting.exists_opens hD y
    have h : U = ⊤ := (hU (𝟙 y)).1 hy
    exact (hU f).2 (by rw [h]; rfl)
  have hdense (i : I) {U : (x i).base.left.Opens}
      (hU : ∀ {z} (f : z ⟶ x i), Bun.HasSemistableAdjoint z ↔ f.base.left ⁻¹ᵁ U = ⊤) :
      Dense (U : Set (x i).base.left) := by
    have : Smooth (x i).base.hom := hx.smooth i
    exact dense_hasSemistableAdjoint hD hline h₀ (hx.isSchematicAt i) hU
  have key (i : I) : ExtendsTo s (x i) := by
    obtain ⟨U, hU⟩ := Setting.exists_opens hD (x i)
    have : Smooth (x i).base.hom := hx.smooth i
    exact extendsTo_of_smooth hB hs hO hD hU (hdense i hU)
  choose e he he' using key
  have hres {z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} {i j : I} (f : z ⟶ x i)
      (g : z ⟶ x j) : restrictSection B f (e i) = restrictSection B g (e j) := by
    obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hx.isSchematicAt i (x j)
    have hψ : Smooth ψ.base.left := hψ
    have : Smooth (x j).base.hom := hx.smooth j
    have : Smooth c.base.hom := Over.w ψ.base ▸ inferInstance
    obtain ⟨U, hU⟩ := Setting.exists_opens hD c
    obtain ⟨W, hW⟩ := Setting.exists_opens hD (x j)
    have hWU : ψ.base.left ⁻¹ᵁ W ≤ U := fun q hq ↦ by
      obtain ⟨z, m, -, -, ⟨q, rfl⟩, hm⟩ :=
        exists_isAffine_mem (p := Bun.toBase) c (U := ψ.base.left ⁻¹ᵁ W) hq
      have hz : Bun.HasSemistableAdjoint z := (hW (m ≫ ψ)).2 (top_unique fun r _ ↦ hm ⟨r, rfl⟩)
      exact ((hU m).1 hz).ge (Set.mem_univ q)
    have hU' : Dense (U : Set c.base.left) :=
      ((hdense j hW).preimage ψ.base.left.isOpenMap).mono hWU
    obtain ⟨t, -, ht⟩ := extendsTo_of_smooth hB hs hO hD hU hU'
    have h₁ : restrictSection B φ (e i) = restrictSection B ψ (e j) :=
      (ht _ fun z f ↦ (restrictSection_comp f hB φ _).symm.trans (he i z _)).trans
        (ht _ fun z f ↦ (restrictSection_comp f hB ψ _).symm.trans (he j z _)).symm
    let u := hc.lift (BinaryFan.mk f g)
    have hf : u ≫ φ = f := hc.fac _ ⟨.left⟩
    have hg : u ≫ ψ = g := hc.fac _ ⟨.right⟩
    rw [← hf, ← hg, restrictSection_comp u hB φ, restrictSection_comp u hB ψ, h₁]
  obtain ⟨τ, ⟨hτ, hτ'⟩, huniq⟩ := hx.existsUnique_mem_sections hB e hres
  have hτr {z y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (f : z ⟶ y) :
      restrictSection B f (τ y) = τ z := StackModule.mem_sections_iff.1 hτ f
  have hsr {z y : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H))}
      (f : z.obj ⟶ y.obj) : restrictSection B f (s y) = s z :=
    StackModule.mem_sections_iff.1 hs (ObjectProperty.homMk f)
  refine ⟨τ, ⟨hτ, fun z ↦ hx.eq_of_restrictSection_eq hB fun {w i} f g ↦ ?_⟩, fun τ' ⟨h, h'⟩ ↦
    huniq τ' ⟨h, fun i ↦ he' i _ fun z f ↦ (StackModule.mem_sections_iff.1 h f).trans (h' z)⟩⟩
  exact (hτr g).trans ((hτr f).symm.trans ((congrArg _ (hτ' i)).trans
    ((he i ⟨w, hss g z.property⟩ f).trans (hsr (z := ⟨w, hss g z.property⟩) g).symm)))

end BundleQuotient

end
