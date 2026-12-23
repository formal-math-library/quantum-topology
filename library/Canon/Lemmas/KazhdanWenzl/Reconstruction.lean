/-
Reconstruction of a tensor category from the representation ring of `SL_n`.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.KazhdanWenzl.HeckeDatumPower
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.PieriHecke
import Canon.Lemmas.KazhdanWenzl.SLnBraidRel
import Canon.Lemmas.KazhdanWenzl.TwistMatch
import Canon.Lemmas.KazhdanWenzl.VectorHecke
import Canon.Lemmas.KazhdanWenzl.WordDatum
import Canon.Lemmas.VerlindeSL.Trace
import Canon.TensorCat.Categorification
import Canon.Lemmas.TensorCat.CategorificationIff

/-!
# Reconstruction of a tensor category from the representation ring of `SL_n`

Let `k` be an algebraically closed field of characteristic zero and `n ≥ 2`. The representation
ring of `SL_n` is the Grothendieck ring of the finite-dimensional comodules over the coordinate
ring `O_1(SL_n)`, with the classes of the simple comodules as its basis.

* `KazhdanWenzl.exists_isTensorEquivalent_carryTwist_of_isSemisimpleCategorification`: a tensor category
  over `k` that categorifies the representation ring of `SL_n` is tensor equivalent to the
  category of finite-dimensional comodules over `O_q(SL_n)`, for a unit `q` that is not a root
  of unity or has square `1`, with the associativity constraint twisted by the carry cocycle of
  an `n`-th root of unity.

The proof compares the Hecke data (`KazhdanWenzl.HeckeDatum`) of two objects: the object of the
category whose class is the class of the vector representation, and the vector comodule of
`O_q(SL_n)`.
-/

universe w v u

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat QuantumGroup groupCohomology HeckeAlgebraB
  HeckeAlgebraB.Seminormal

/-- **Reconstruction from the representation ring of `SL_n`.** Let `k` be an algebraically
closed field of characteristic zero, `n ≥ 2`, and let `C` be a tensor category over `k` with a
ring isomorphism from the Grothendieck ring of the finite-dimensional comodules over `O_1(SL_n)`
onto the Grothendieck ring of `C` that makes `C` a categorification: it maps the classes of the
simple comodules onto the classes of the simple objects. Then there are a unit `q` of `k`, not a
root of unity or with `q ^ 2 = 1`, and an `n`-th root of unity `ζ` such that `C` is tensor
equivalent to the twist by the carry cocycle of `ζ` of the category of finite-dimensional
comodules over `O_q(SL_n)`, graded by the characters of the centre.

The isomorphism of based rings gives `C` a Pieri system of the type of `SL_n`, for an object
`X`. The idempotent of `X ⊗ X` onto the summand of the column with two cells satisfies the
relation of the Hecke algebra on three strands with a scalar `τ`; for `q` with
`τ (1 + q ^ 2) ^ 2 = q ^ 2` the objects `X` and the vector comodule of `O_q(SL_n)` have Hecke
data `(n, q ^ 2, θ)` and `(n, q ^ 2, θ')` with respect to the same braid element, and then
`θ ^ n = θ' ^ n`. -/
theorem exists_isTensorEquivalent_carryTwist_of_isSemisimpleCategorification {k : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] (n : ℕ) [NeZero n] (hn : 2 ≤ n) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    (i : GrothendieckRing (FDComod k (OqSL k 1 n).1) ≃+* GrothendieckRing C)
    (hi : IsSemisimpleCategorification k C
      (GrothendieckRing.simpleClasses (FDComod k (OqSL k 1 n).1)) i) :
    ∃ (q : kˣ) (ζ : kˣ) (hζ : ζ ^ n = 1),
      (¬ IsOfFinOrder q ∨ q ^ 2 = 1) ∧
        IsTensorEquivalent k C ((OqSL.centerGrading q n).Twist (carryCocycle₃ n ζ)
          (isMulCocycle₃_carryCocycle₃ hζ)).1 := by
  obtain ⟨-, hss, hi⟩ := hi
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  -- the representations of `SL_n` have a Pieri system of the type of `SL_n`; so has `C`
  have h1 : ContentRep.Admissible ((1 : kˣ) ^ 2) :=
    ContentRep.admissible_sq_of_sq_eq_one 1 (one_pow 2)
  have : IsTensor k (FDComod k (OqSL k 1 n).1) := OqSL.isTensor 1 n
  have : IsSemisimple (FDComod k (OqSL k 1 n).1) := OqSL.isSemisimple_fdComod 1 n h1
  obtain ⟨X, Q, hQ, -, -⟩ := (OqSL.isSLnType_wordPieri 1 n hn h1).exists_of_ringEquiv i hi
  -- the scalar `τ` of the relation of the column idempotent, and `q` with
  -- `τ (1 + q ^ 2) ^ 2 = q ^ 2`
  obtain ⟨τ, hτ0, hτ, hτgen⟩ := hQ.exists_braidRel hn
  obtain ⟨t, ht⟩ : ∃ t : k, τ * (1 + t) ^ 2 = t := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((1 - 2 * τ) ^ 2 - 4 * τ ^ 2)
    refine ⟨(1 - 2 * τ + s) / (2 * τ), ?_⟩
    field_simp
    linear_combination (-1 : k) * hs
  have hgen := hτgen t ht
  obtain ⟨q₀, hq₀⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by norm_num)
  have hq₀0 : q₀ ≠ 0 := by
    rintro rfl
    exact hgen.ne_zero (by rw [← hq₀]; norm_num)
  obtain rfl : t = ((Units.mk0 q₀ hq₀0 : kˣ) : k) ^ 2 := hq₀.symm
  have hadm : ContentRep.Admissible ((Units.mk0 q₀ hq₀0) ^ 2) :=
    (isGeneric_iff_admissible _).1 (by rwa [Units.val_pow_eq_pow_val])
  have : IsTensor k (FDComod k (OqSL k (Units.mk0 q₀ hq₀0) n).1) := OqSL.isTensor _ n
  have : IsSemisimple (FDComod k (OqSL k (Units.mk0 q₀ hq₀0) n).1) :=
    OqSL.isSemisimple_fdComod _ n hadm
  -- the Hecke data of the two objects, and the comparison of their scalars
  obtain ⟨θ, hθ, hd⟩ := hQ.exists_heckeDatum_of_braidRel hn hτ ht hgen
  obtain ⟨θ', -, hd'⟩ := OqSL.exists_heckeDatum (Units.mk0 q₀ hq₀0) n hn hgen
  have hunit : 𝟙 (𝟙_ (FDComod k (OqSL k (Units.mk0 q₀ hq₀0) n).1)) ≠ 0 := fun h0 =>
    one_ne_zero (α := k) ((IsTensor.unit_end (k := k)
      (C := FDComod k (OqSL k (Units.mk0 q₀ hq₀0) n).1)).1 (by rw [map_one, map_zero]; exact h0))
  obtain ⟨ζ, hζ, hequiv⟩ := HeckeDatum.exists_isTensorEquivalent_carryTwist hθ
    (hd.pow_eq hd' hunit).symm hd hd' (OqSL.centerGrading (Units.mk0 q₀ hq₀0) n)
    (OqSL.centerGrading_component_vectorComodule (Units.mk0 q₀ hq₀0) n)
  exact ⟨Units.mk0 q₀ hq₀0, ζ, hζ,
    ContentRep.not_isOfFinOrder_or_sq_eq_one_of_admissible_sq _ hadm, hequiv⟩

end KazhdanWenzl
