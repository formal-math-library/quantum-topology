/-
The normalised integral of the complexification of a compact group, and determinants.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Canon.Lie.Complexification
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The integral of the complexification of a compact group

The functions on the complexification of a compact group are its representative functions. Their
integrals for the invariant probability measure are a normalised integral on the complexification.

## Main results

* `HopfAlgebra.IsComplexification.exists_isNormalizedIntegral`
* `HopfAlgebra.IsComplexification.det_eq_one`: a representation by matrices of determinant one.
-/

open MeasureTheory RightComodule Coalgebra

namespace HopfAlgebra.IsComplexification

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
  {ι : G →* WithConv (H →ₐ[ℂ] ℂ)}

/-- The functions on the complexification that extend the coefficients of a special unitary
representation form a matrix of determinant one. -/
theorem det_eq_one (hι : IsComplexification ι) {n : ℕ} {c : Fin n → Fin n → H}
    {V : G →* Matrix.specialUnitaryGroup (Fin n) ℂ}
    (hV : ∀ g i j, (V g).1 i j = (ι g).ofConv (c i j)) : (Matrix.of c).det = 1 :=
  hι.injective (funext fun g ↦ by
    have h : (ι g).ofConv.mapMatrix (Matrix.of c) = (V g).1 := Matrix.ext fun i j ↦ (hV g i j).symm
    beta_reduce
    rw [AlgHom.map_det, h, map_one, (Matrix.mem_specialUnitaryGroup_iff.1 (V g).2).2])

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The complexification of a compact group has a **normalised integral**. -/
theorem exists_isNormalizedIntegral (hι : IsComplexification ι) :
    ∃ μ : H →ₗ[ℂ] ℂ, IsNormalizedIntegral μ := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let m : Measure G := Measure.haarMeasure ⊤
  have hm : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self⟩
  have hc (h : H) : Continuous fun g ↦ (ι g).ofConv h := (hι.range_eq.subset ⟨h, rfl⟩).1
  have hi (h : H) : Integrable (fun g ↦ (ι g).ofConv h) m :=
    (hc h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let μ : H →ₗ[ℂ] ℂ :=
    { toFun h := ∫ g, (ι g).ofConv h ∂m
      map_add' a b := by simp only [map_add, integral_add (hi a) (hi b)]
      map_smul' c a := by simp only [map_smul, integral_smul, RingHom.id_apply] }
  refine ⟨μ, by simp [μ], fun h ↦ hι.injective (funext fun x ↦ ?_)⟩
  let r := ℛ ℂ h
  have hx (g : G) : (ι (x * g)).ofConv h =
      ∑ i ∈ r.index, (ι x).ofConv (r.left i) * (ι g).ofConv (r.right i) := by
    rw [map_mul, AlgHom.convMul_apply, ← r.eq]
    simp
  have h₁ : ∫ g, (ι (x * g)).ofConv h ∂m = μ h :=
    integral_mul_left_eq_self (fun g ↦ (ι g).ofConv h) x
  simp only [hx] at h₁
  rw [integral_finsetSum _ fun i _ ↦ (hi _).const_mul _] at h₁
  simp only [integral_const_mul] at h₁
  show (ι x).ofConv _ = (ι x).ofConv _
  rw [map_smul, map_one, smul_eq_mul, mul_one, ← h₁, ← r.eq]
  simp [μ, mul_comm]

end HopfAlgebra.IsComplexification
