/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.FirstOrder
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsExtension
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily
import Canon.Lemmas.FurtherProofs.BundleProducts.WordCharts

/-!
# The trivial bundle on a rational curve

On a curve of genus zero every function on the overlap of two charts is the sum of functions on the
charts. So the bundles associated with the trivial torsor have no first cohomology, and the trivial
torsor has only trivial first-order deformations.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedBy.surjective_cech`: no first cohomology.
* `ClassicalLanglands.BunG.TwoChartTorsor.nonempty_hom_of_surjective_cech`: no deformations.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra StatementNotions TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}

/-- **No first cohomology**: on a curve of genus zero the bundles associated with the trivial torsor
have none. -/
theorem IsGluedBy.surjective_cech (h : T.IsGluedBy 1) (hC : ∀ a, ∃ a₀ a₁, C.i₀ a₀ + C.i₁ a₁ = a)
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) :
    Function.Surjective (T.cech c 0) := by
  obtain ⟨s₀, s₁, hs⟩ := isGluedBy_iff.1 h
  replace hs : T.ι₀.mapTrivialisation s₀ = T.ι₁.mapTrivialisation s₁ :=
    hs.trans (AffineTorsor.translateLeft_one _)
  let s := T.ι₀.mapTrivialisation s₀
  have h₀ (b : R ⊗[k] C.A₀) (r : (AffineTorsor.unit k H).rows c) :
      C.res₀ R b • s.mapRows r ∈ LinearMap.range (T.cech c 0) := by
    refine ⟨(b • s₀.mapRows r, 0), ?_⟩
    change T.ι₀.mapRows (b • s₀.mapRows r) - _ • T.ι₁.mapRows 0 = _
    rw [map_zero, smul_zero, sub_zero, AffineTorsor.Hom.mapRows_smul]
    rfl
  have h₁ (b : R ⊗[k] C.A₁) (r : (AffineTorsor.unit k H).rows c) :
      C.res₁ R b • s.mapRows r ∈ LinearMap.range (T.cech c 0) := by
    refine ⟨(0, -(b • s₁.mapRows r)), ?_⟩
    change T.ι₀.mapRows 0 - _ • T.ι₁.mapRows (-(b • s₁.mapRows r)) = _
    rw [map_zero, zero_sub, zpow_zero, Units.val_one, one_smul, map_neg, neg_neg,
      AffineTorsor.Hom.mapRows_smul]
    exact congrArg (fun s' : T.P.Trivialisation ↦ C.res₁ R b • s'.mapRows r) hs.symm
  intro v
  obtain ⟨z, rfl⟩ := (s.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc s.mapRows fun _ ↦ rfl).2 v
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩
  | tmul b r =>
    rw [LinearMap.liftBaseChange_tmul]
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, add_smul, hx, hy]⟩
    | tmul t a =>
      obtain ⟨a₀, a₁, rfl⟩ := hC a
      rw [tmul_add, add_smul]
      exact (LinearMap.range _).add_mem (by simpa using h₀ (t ⊗ₜ a₀) r) (by simpa using h₁ (t ⊗ₜ a₁) r)

/-- A torsor over `k` whose adjoint bundle has no first cohomology has only trivial first-order
deformations. -/
theorem nonempty_hom_of_surjective_cech [Algebra.FiniteType k H] [Algebra.Smooth k H]
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {T : TwoChartTorsor H C k} {n : ℕ}
    (b : Module.Basis (Fin n) k (PointDerivation k H)) {a : Fin n → Fin n → H}
    (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j)
    (hT : Function.Surjective (T.cech (fun i l ↦ antipode k (a l i)) 0))
    {T' : TwoChartTorsor H C (TrivSqZeroExt k k)} (q : Hom (TrivSqZeroExt.fstHom k k k) T' T) :
    Nonempty (Hom (Algebra.ofId k (TrivSqZeroExt k k)) T T') := by
  obtain ⟨κ, hκ, -⟩ := T.exists_classes b ha hμ
  obtain ⟨S⟩ := exists_splitLift k T
  have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hT)
  obtain ⟨d, -⟩ := ((hκ k).2 _ _ S.proj q).1 (Subsingleton.elim _ _)
  exact ⟨d.comp S.incl⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.Bun

open BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The trivial bundle on a rational curve is rigid**: a bundle over the dual numbers with trivial
closed fibre is trivial. -/
theorem nonempty_hom_trivialPoint [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {C : TwoChartCover X.hom}
    (hC : ∀ a, ∃ a₀ a₁, C.toTwoChartCurve.i₀ a₀ + C.toTwoChartCurve.i₁ a₁ = a)
    {w z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (e : w.base ≅ (Spec (.of k)).asOver (Spec (.of k)))
    (e' : z.base ≅ (Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k)))
    (v : w ⟶ Bun.trivialPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (l : w ⟶ z) :
    Nonempty (z ⟶ Bun.trivialPoint X ((Spec (.of H)).asOver (Spec (.of k)))) := by
  obtain ⟨T, M, u, hu⟩ := exists_model_hom C w e.inv
  obtain ⟨T', M', u', hu'⟩ := exists_model_hom C z e'.inv
  have : IsIso u' := by
    have : IsIso (Bun.toBase.map u') := by
      change IsIso u'.base
      rw [hu']
      infer_instance
    exact Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) u'
  obtain ⟨f, φ, -⟩ := M'.exists_map M (u ≫ l ≫ inv u')
  obtain rfl : f = TrivSqZeroExt.fstHom k k k := TrivSqZeroExt.algHom_ext fun m ↦ by
    have h : f (.inr m) * f (.inr m) = 0 := by rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    simpa using h
  let V := HopfAlgebra.adjointComodule k H
  let b : Module.Basis (Fin (Module.finrank k V)) k (PointDerivation k H) := Module.finBasis k V
  obtain ⟨ψ⟩ := TwoChartTorsor.nonempty_hom_of_surjective_cech hμ b (FDComod.coact_basis V b)
    ((isGluedBy_one M (u ≫ v)).surjective_cech hC
      (FDComod.isComatrix_coeff V b).transpose_antipode) φ
  exact ⟨inv u' ≫ M.map M' ψ ≫ u ≫ v⟩

end ClassicalLanglands.Bun
