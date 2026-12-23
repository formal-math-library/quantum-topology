import Canon.Lemmas.FurtherNotions.IntegralCurve.RiemannRoch
import Canon.Lemmas.FurtherNotions.IntegralCurve.Tensor

/-!
# The Euler characteristics of the powers of a line bundle

On a proper integral curve over a field, which may be singular, the Euler characteristic of the
`n`-th power of a line bundle is a polynomial in `n` whose leading coefficient is the degree.

## Main results

* `FurtherNotions.IntegralCurve.hasLineDegree_iff_tensorPower`.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace FurtherNotions.IntegralCurve

variable {K : Type u} [Field K] {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {L : Y.Modules}

/-- The degree of a power of a line bundle. -/
theorem hasLineDegree_tensorPower [CompactSpace Y] (hO : (structureModule Y).HasLineDegree q 0)
    {d : ℤ} (hL : L.HasLineDegree q d) : ∀ n : ℕ, (tensorPower L n).HasLineDegree q (n * d)
  | 0 => by
    rw [Nat.cast_zero, zero_mul]
    exact hO
  | n + 1 => by
    rw [Nat.cast_succ, add_one_mul]
    exact (hasLineDegree_tensorPower hO hL n).tensorObj hL

/-- **The degree as a leading coefficient.** On a proper curve over a field, which may be singular,
`L` has degree `d` exactly when the Euler characteristic of the `n`-th power of `L` is `d n + c` for
all `n`, where `c` is that of the structure sheaf. -/
theorem hasLineDegree_iff_tensorPower [IsIntegral Y] [IsProper q] {U₀ U₁ : Y.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of K))]
    {d : ℤ} :
    L.HasLineDegree q d ↔ L.IsInvertible ∧ ∀ n : ℕ,
      (Module.finrank K (cohomologyModule q (tensorPower L n) 0) : ℤ) -
          Module.finrank K (cohomologyModule q (tensorPower L n) 1) =
        n * d + (Module.finrank K (cohomologyModule q (structureModule Y) 0) -
          Module.finrank K (cohomologyModule q (structureModule Y) 1)) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have hO : (structureModule Y).HasLineDegree q 0 :=
    (hasLineDegree_iff_eulerCharacteristic h₀ h₁ hcov hdim).2
      ⟨isInvertible_unit Y, by rw [zero_add]⟩
  have key {d : ℤ} (h : L.HasLineDegree q d) (n : ℕ) :=
    ((hasLineDegree_iff_eulerCharacteristic h₀ h₁ hcov hdim).1 (hasLineDegree_tensorPower hO h n)).2
  refine ⟨fun h ↦ ⟨h.choose_spec.choose_spec.1, key h⟩, fun ⟨hL, h⟩ ↦ ?_⟩
  have hd := (hasLineDegree_iff_eulerCharacteristic (q := q) h₀ h₁ hcov hdim).2
    ⟨hL, (sub_add_cancel _ _).symm⟩
  convert hd using 1
  have := (h 1).symm.trans (key hd 1)
  rwa [Nat.cast_one, one_mul, one_mul, add_left_inj] at this

end FurtherNotions.IntegralCurve
