/-
Windings along circles of a surface as rational classes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.PairRelations

/-!
# Rational windings

The windings along loops of a surface are rational classes.  On a closed surface a winding lies in
the span of a system of circles when its rational class does.

## Main definitions

* `FurtherProofs.FloerNaturality.rationalClass`: windings as rational classes.

## Main results

* `FurtherProofs.FloerNaturality.exists_rationalClass_eq_smul`: multiples of rational classes.
* `FurtherProofs.FloerNaturality.rationalClass_mem_systemSpan_iff`: the span of a system.
-/

open Set Function HeegaardFloer FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S]

/-- Windings as rational classes. -/
def rationalClass : (H1 S →ₗ[ℤ] ℤ) →+ (H1 S →ₗ[ℤ] ℚ) where
  toFun L := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ L
  map_zero' := LinearMap.comp_zero _
  map_add' _ _ := LinearMap.comp_add _ _ _

/-- Windings are determined by their rational classes. -/
theorem rationalClass_injective : Injective (rationalClass (S := S)) := fun _ _ h =>
  LinearMap.ext fun u => Int.cast_injective (α := ℚ) (LinearMap.congr_fun h u)

variable [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S} {a : Fin n → Circle → S}
  (ha : IsAttachingFamily a z)

/-- Windings along the circles of a system. -/
theorem rationalClass_mem_systemSpan {L : H1 S →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ a))) : rationalClass L ∈ systemSpan ℚ ha := by
  obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum ha.1).1 hL
  convert sum_mem_systemSpan ha p using 1
  ext u
  simp [rationalClass, LinearMap.sum_apply]

/-- Rational classes along the circles of a system are multiples of windings. -/
theorem exists_rationalClass_eq_smul {x : H1 S →ₗ[ℤ] ℚ} (hx : x ∈ systemSpan ℚ ha) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ L ∈ windingSpan (range (range ∘ a)), rationalClass L = k • x := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
  obtain ⟨k, hk⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) r
  choose p hp using hk
  refine ⟨k, nonZeroDivisors.coe_ne_zero k, _,
    (mem_windingSpan_iff_exists_sum ha.1).2 ⟨p, rfl⟩, ?_⟩
  ext u
  have hp' : ∀ i, (p i : ℚ) = (k : ℤ) * r i := fun i => (hp i).trans (zsmul_eq_mul _ _)
  simp [rationalClass, LinearMap.sum_apply, hp', Finset.mul_sum, mul_assoc]

/-- A subspace that has the rational classes of all windings along a system. -/
theorem systemSpan_le {W : Submodule ℚ (H1 S →ₗ[ℤ] ℚ)}
    (h : ∀ L ∈ windingSpan (range (range ∘ a)), rationalClass L ∈ W) : systemSpan ℚ ha ≤ W :=
  fun x hx => by
    obtain ⟨k, hk, L, hL, e⟩ := exists_rationalClass_eq_smul ha hx
    rw [← Int.cast_smul_eq_zsmul ℚ] at e
    exact (W.smul_mem_iff (Int.cast_ne_zero.2 hk)).1 (e ▸ h L hL)

/-- **Windings in the span of a system** are those with such rational classes. -/
theorem rationalClass_mem_systemSpan_iff [CompactSpace S] (hS : _root_.Surface.IsOfType S n 0 0)
    {L : H1 S →ₗ[ℤ] ℤ} :
    rationalClass L ∈ systemSpan ℚ ha ↔ L ∈ windingSpan (range (range ∘ a)) := by
  refine ⟨fun h => ?_, rationalClass_mem_systemSpan ha⟩
  obtain ⟨k, hk, L', hL', e⟩ := exists_rationalClass_eq_smul ha h
  rw [← map_zsmul] at e
  exact mem_windingSpan_of_smul hS ha hk (rationalClass_injective e ▸ hL')

/-- A subspace that has the rational classes of all windings common to two systems. -/
theorem systemSpan_inf_le [CompactSpace S] (hS : _root_.Surface.IsOfType S n 0 0)
    {b : Fin n → Circle → S} (hb : IsAttachingFamily b z) {W : Submodule ℚ (H1 S →ₗ[ℤ] ℚ)}
    (h : ∀ L ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)),
      rationalClass L ∈ W) : systemSpan ℚ ha ⊓ systemSpan ℚ hb ≤ W := fun x hx => by
  obtain ⟨k, hk, L, hL, e⟩ := exists_rationalClass_eq_smul ha hx.1
  have hL' := (rationalClass_mem_systemSpan_iff hb hS).1 (e ▸ zsmul_mem hx.2 k)
  rw [← Int.cast_smul_eq_zsmul ℚ] at e
  exact (W.smul_mem_iff (Int.cast_ne_zero.2 hk)).1 (e ▸ h L ⟨hL, hL'⟩)

end FurtherProofs.FloerNaturality
