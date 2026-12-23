/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.SmoothChart
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValueUnit

/-!
# The zeros of values of words

On a bundle over the complex numbers the values of words vanish at the same vacua for all words that
glue this bundle.

## Main results

* `ClassicalLanglands.BunG.Model.nonempty_hom_atlas`: bundles on the curve come from an atlas.
* `HopfAlgebra.CellDatum.IsWordValue.appTop_eq_zero_iff`: **the zeros of values of words.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

universe u

/-- Every bundle on the curve comes from a smooth atlas of the stack of bundles. -/
theorem ClassicalLanglands.BunG.Model.nonempty_hom_atlas {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    {T : TwoChartTorsor H C.toTwoChartCurve k} (M : Model T)
    {a : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (ha : Functor.IsSchematicAt Bun.toBase (@Smooth ⊓ @Surjective) a) : Nonempty (M.obj ⟶ a) := by
  obtain ⟨c, φ, ψ, -, hs, hψ⟩ := ha M.obj
  have : Smooth ψ.base.left := hs
  obtain ⟨v, hv⟩ := hψ.surj (IsLocalRing.closedPoint k : Spec (CommRingCat.of k))
  obtain ⟨z, hz, -⟩ := exists_point_mem_comp_eq (k := k) ψ.base.left (V := ⊤) (x := v) trivial
    (u := 𝟙 _) hv
  have h1 : z ≫ c.base.hom = M.obj.base.hom := by
    rw [← Over.w ψ.base, ← Category.assoc]
    exact (congrArg (· ≫ M.obj.base.hom) hz).trans (Category.id_comp _)
  have h2 : Over.homMk z h1 ≫ ψ.base = 𝟙 M.obj.base := Over.OverMorphism.ext hz
  obtain ⟨l, -⟩ := Functor.IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase) ψ (𝟙 M.obj) _ h2
  exact ⟨l ≫ φ⟩

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {E : C.toTwoChartCurve.Disc}

/-- **The zeros of values of words**: on the bundle of a word over the complex numbers the function
of a vacuum vanishes exactly if its value at the word does. -/
theorem IsWordValue.appTop_eq_zero_iff
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
      C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
      ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
        N.value E χ w = c ^ ℓ * N.value E χ w')
    {a : Bun Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))}
    {v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(a.base.left, ⊤)}
    (hv : IsWordValue E a v) {T : TwoChartTorsor H C.toTwoChartCurve ℂ} {M : Model T}
    (g : M.obj ⟶ a) {w : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)} (hw : T.IsGluedBy (D.word w))
    {ℓ : ℕ} {N : D.VacuumModule hκ hκs ℓ} {χ : Module.Dual ℂ N.V} (hχ : χ ∈ N.vacua E) :
    g.base.left.appTop (v ℓ N χ) = 0 ↔ N.value E χ w = 0 := by
  obtain ⟨W, u, hu, hs, hval⟩ :=
    hv (g.base.left (IsLocalRing.closedPoint ℂ : Spec (CommRingCat.of ℂ)))
  have : IsOpenImmersion (Bun.toBase.map u).left := hu
  obtain ⟨l, rfl⟩ := Functor.exists_lift_of_range_subset (p := Bun.toBase) u g (by
    rintro _ ⟨x, rfl⟩
    rwa [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _])
  obtain ⟨w', hw', hval'⟩ := W.exists_word (hκ := hκ) (hκs := hκs) E l
  have h1 := (hw.nonempty_hom_iff hw').1 ⟨TwoChartTorsor.Hom.id T⟩
  rw [paramMap_id] at h1
  obtain ⟨c, hc⟩ := hfac w w' h1
  have h2 : (l ≫ u).base.left.appTop (v ℓ N χ) = M.function (N.value E χ w') :=
    (congrArg l.base.left.appTop (hval ℓ N χ)).trans (hval' ℓ N χ)
  have h3 : Function.Injective M.function :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).1
  rw [h2, map_eq_zero_iff _ h3, hc ℓ N χ hχ]
  simp

end HopfAlgebra.CellDatum
