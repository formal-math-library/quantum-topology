/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Product
import Canon.Lemmas.Hopf.SmoothReduced
import Canon.Lemmas.FurtherProofs.BasicBundle.Charts
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily
import Canon.Lemmas.FurtherProofs.BasicBundle.SmoothChart
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BasicBundle.WordSpan

/-!
# The values of vacua on charts of words

The bundles of a smooth chart form an open set.  Every bundle is connected to one of the chart by
a line of words, so a vacuum that vanishes on a component of the chart vanishes at all words.

## Main results

* `ClassicalLanglands.BunG.Model.exists_hom_of_isSchematicAt`: the bundles of a chart are open.
* `HopfAlgebra.CellDatum.WordChart.value_mem_nonZeroDivisors_of_factor`: the value of a vacuum on a
  chart of words is not a zero divisor.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open scoped nonZeroDivisors Polynomial

universe u

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k}

/-- **The bundles of a smooth chart are open**: if one bundle of a family is isomorphic to a bundle
of the chart at a point where `r` does not vanish, then so are all bundles of the family near it. -/
theorem Model.exists_hom_of_isSchematicAt (M : Model T)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt @Smooth
      M.obj)
    {z : R →ₐ[k] k} {z' : R' →ₐ[k] k} (h : Hom z T T₀) (h' : Hom z' T' T₀) {r : R} (hr : z r ≠ 0) :
    ∃ g : R', z' g ≠ 0 ∧ ∀ y' : R' →ₐ[k] k, y' g ≠ 0 →
      ∃ (y : R →ₐ[k] k) (T₁ : TwoChartTorsor H C.toTwoChartCurve k),
        y r ≠ 0 ∧ Nonempty (Hom y T T₁) ∧ Nonempty (Hom y' T' T₁) := by
  obtain ⟨M'⟩ := nonempty_model T'
  obtain ⟨M₀⟩ := nonempty_model T₀
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hM M'.obj
  have : Smooth ψ.base.left := hψ
  obtain ⟨l, hlφ, hlψ⟩ := BinaryFan.IsLimit.lift' hc (M.map M₀ h) (M'.map M₀ h')
  replace hlφ : l ≫ φ = M.map M₀ h := hlφ
  replace hlψ : l ≫ ψ = M'.map M₀ h' := hlψ
  let V : c.base.left.Opens := φ.base.left ⁻¹ᵁ PrimeSpectrum.basicOpen r
  let s : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hs {A : Type u} [CommRing A] [Algebra k A] (y : A →ₐ[k] k) (g : A) :
      (algHomEquivSpec y).left s ∈ PrimeSpectrum.basicOpen g ↔ y g ≠ 0 := by
    rw [algHomEquivSpec_mem_basicOpen]
    exact not_congr (IsLocalRing.mem_maximalIdeal _) |>.trans (by simp)
  have hO : IsOpen (ψ.base.left '' V) := ψ.base.left.isOpenMap _ V.2
  have hlφ' : φ.base.left (l.base.left s) = (algHomEquivSpec z).left s :=
    congrArg (fun f : M₀.obj ⟶ M.obj => f.base.left s) hlφ
  have hlψ' : ψ.base.left (l.base.left s) = (algHomEquivSpec z').left s :=
    congrArg (fun f : M₀.obj ⟶ M'.obj => f.base.left s) hlψ
  have hz : (algHomEquivSpec z').left s ∈ ψ.base.left '' V :=
    ⟨l.base.left s, (Set.mem_of_eq_of_mem hlφ' ((hs z r).2 hr) :), hlψ'⟩
  obtain ⟨_, ⟨g, rfl⟩, hg₀, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hO
  refine ⟨g, (hs z' g).1 hg₀, fun y' hy' => ?_⟩
  obtain ⟨v, hv, hvy⟩ := hg ((hs y' g).2 hy')
  obtain ⟨x, hx, hxV⟩ := exists_point_mem_comp_eq ψ.base.left hv hvy
  obtain ⟨T₁, M₁, u, hu⟩ := exists_model_hom C c (R := k) (Over.homMk x
    (((congrArg (x ≫ ·) (Over.w ψ.base).symm).trans (Category.assoc ..).symm).trans
      ((congrArg (· ≫ _) hx).trans (Over.w (algHomEquivSpec y')))))
  obtain ⟨y, a, ha⟩ := M.exists_map M₁ (u ≫ φ)
  obtain ⟨y'', a', ha'⟩ := M'.exists_map M₁ (u ≫ ψ)
  obtain rfl : y'' = y' := algHomEquivSpec.injective (Over.OverMorphism.ext (by
    rw [← M'.map_base M₁ a', ha', Bun.comp_base, hu, Over.comp_left]
    exact hx))
  refine ⟨y, T₁, (hs y r).1 ?_, ⟨a⟩, ⟨a'⟩⟩
  rw [← M.map_base M₁ a, ha, Bun.comp_base, hu, Over.comp_left]
  exact hxV s

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

section

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) [CommRing A] [Algebra k A]

/-- The first letters of a word can be deformed to zero along a line. -/
theorem exists_word_deformation (v w : List (ι × k ⊗[k] A)) : ∃ W : List (ι × k[X] ⊗[k] A),
    W.map (Prod.map id (Algebra.TensorProduct.map (Polynomial.aeval 1) (AlgHom.id k A))) = v ++ w ∧
      D.word (W.map (Prod.map id
        (Algebra.TensorProduct.map (Polynomial.aeval 0) (AlgHom.id k A)))) = D.word w := by
  let m (s : k) : k[X] ⊗[k] A →ₐ[k] k ⊗[k] A :=
    Algebra.TensorProduct.map (Polynomial.aeval s) (AlgHom.id k A)
  let e : k ⊗[k] A →ₐ[k] k[X] ⊗[k] A :=
    Algebra.TensorProduct.map (Algebra.ofId k k[X]) (AlgHom.id k A)
  let W : List (ι × k[X] ⊗[k] A) :=
    v.map (fun q => (q.1, Polynomial.X ⊗ₜ 1 * e q.2)) ++ w.map fun q => (q.1, e q.2)
  have he (s : k) (a : k ⊗[k] A) : m s (e a) = a :=
    DFunLike.congr_fun (Algebra.TensorProduct.ext' fun r b => by simp [m, e, Algebra.ofId_apply] :
      (m s).comp e = AlgHom.id k _) a
  have hX (s : k) (a : k ⊗[k] A) : m s (Polynomial.X ⊗ₜ 1 * e a) = s ⊗ₜ 1 * a := by
    rw [map_mul, he]
    simp [m]
  have hW (s : k) : W.map (Prod.map id (m s)) = v.map (fun q => (q.1, s ⊗ₜ 1 * q.2)) ++ w := by
    simp only [W, List.map_append, List.map_map, Function.comp_def, Prod.map_apply, hX, he, id_eq,
      Prod.mk.eta, List.map_id']
  refine ⟨W, (hW 1).trans (by simp [← Algebra.TensorProduct.one_def]), ?_⟩
  refine (congrArg D.word (hW 0)).trans ?_
  simp [word, Function.comp_def, x_zero]

end

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] {D : CellDatum ℂ H ι X Y}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)} {hκ : κ.lieInvariant (PointDerivation ℂ H)}
  {hκs : κ.IsSymm} {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
  {C : TwoChartCover Z.hom} (E : C.toTwoChartCurve.Disc)

/-- **A vacuum that is not zero vanishes on no component of a chart of words**, if its values at
words over the complex numbers that glue isomorphic bundles differ by a factor. -/
theorem WordChart.value_mem_nonZeroDivisors_of_factor
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (U : D.WordChart C) {ℓ : ℕ}
    (N : D.VacuumModule hκ hκs ℓ) {φ : Module.Dual ℂ N.V} (hφ₀ : φ ≠ 0)
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
      C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
        ∃ c : ℂˣ, N.value E φ w = c ^ ℓ * N.value E φ w') :
    N.value E φ U.w ∈ U.R⁰ := by
  have hrefl {γ γ' : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A)} (h : γ = γ') :
      C.toTwoChartCurve.GluesSame γ γ' :=
    ⟨1, 1, by rw [map_one, map_one, one_mul, mul_one, h]⟩
  refine mem_nonZeroDivisors_iff_right.2 fun r hr =>
    HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun p => by_contra fun hp => ?_
  obtain ⟨v, hv⟩ := exists_value_append_ne_zero N E hD hφ₀ (U.w.map (Prod.map id
    (Algebra.TensorProduct.map p (AlgHom.id ℂ C.toTwoChartCurve.A))))
  obtain ⟨W, hW₁, hW₀⟩ := D.exists_word_deformation v (U.w.map (Prod.map id
    (Algebra.TensorProduct.map p (AlgHom.id ℂ C.toTwoChartCurve.A))))
  rw [← hW₁, N.value_map] at hv
  obtain ⟨T', hT'⟩ := exists_isGluedBy (D.word W)
  obtain ⟨T₀, hT₀⟩ := exists_isGluedBy (D.word (U.w.map (Prod.map id
    (Algebra.TensorProduct.map p (AlgHom.id ℂ C.toTwoChartCurve.A)))))
  obtain ⟨a₀⟩ := (U.isGluedBy.nonempty_hom_iff hT₀).2 (hrefl (D.map_word _ _))
  obtain ⟨b₀⟩ := (hT'.nonempty_hom_iff hT₀).2 (hrefl ((D.map_word _ _).trans hW₀))
  obtain ⟨g, hg₀, hg⟩ := U.M.exists_hom_of_isSchematicAt U.isSchematicAt a₀ b₀ hp
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (g * N.value E φ W).eval s ≠ 0 := by
    by_contra! h
    have h1 : g * N.value E φ W = 0 := Polynomial.funext fun s => by rw [h, Polynomial.eval_zero]
    rcases mul_eq_zero.1 h1 with rfl | h1
    · exact hg₀ (map_zero _)
    · exact hv (by rw [h1, map_zero])
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hs
  obtain ⟨y, T₁, hy, ⟨a⟩, ⟨b⟩⟩ := hg (Polynomial.aeval s) hs.1
  obtain ⟨T₂, hT₂⟩ := exists_isGluedBy (D.word (U.w.map (Prod.map id
    (Algebra.TensorProduct.map y (AlgHom.id ℂ C.toTwoChartCurve.A)))))
  obtain ⟨c⟩ := (U.isGluedBy.nonempty_hom_iff hT₂).2 (hrefl (D.map_word _ _))
  obtain ⟨d, -⟩ := a.exists_agrees_factor (AlgHom.id_comp y) c
  have h1 := (hT'.nonempty_hom_iff hT₂).1 ⟨d.comp b⟩
  rw [AlgHom.id_comp, D.map_word] at h1
  obtain ⟨u, hu⟩ := hfac _ _ h1
  rw [N.value_map, N.value_map, (mul_eq_zero.1 ((map_mul y _ _).symm.trans
    ((congrArg y hr).trans (map_zero y)))).resolve_left hy, mul_zero] at hu
  exact hs.2 hu

end HopfAlgebra.CellDatum
