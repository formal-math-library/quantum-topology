/-
Group-like elements for a twisted coproduct and the iterated twist.
-/
import Canon.Lemmas.StrandChord.LieWeight.TwistPower

/-!
# Powers of a group-like element

If `F Δ(x) F⁻¹ = x₁ x₂` and `ε(x) = 1` for an invertible series `x` over `U(g)`, the iterated
twist conjugates the iterated coproduct of `x` to the product of its copies in all the factors
(`UniversalEnvelopingAlgebra.conj_twistPower_groupLike`).
-/

open scoped TensorProduct
open StrandChord StrandChord.BraidRep

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {n : ℕ}

/-- The factors `0, …, m - 1` lie over the only factor. -/
def below (n m : ℕ) : Fin n → Option (Fin 1) := fun c => if c.val < m then some 0 else none

/-- The factor `m` lies over the only factor. -/
def only (n m : ℕ) : Fin n → Option (Fin 1) := fun c => if c.val = m then some 0 else none

variable (k g) in
/-- The product of the copies of `x` in the factors `0, …, m - 1`. -/
noncomputable def copiesProd
    (x : (PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g))ˣ) (n : ℕ) :
    ℕ → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
  | 0 => 1
  | m + 1 => copiesProd x n m * seriesPullU k g (only n m) x

/-- The iterated twist up to `m` commutes with what lies on the factors from `m` on. -/
theorem commute_twistPower_of_disjoint {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (e : Fin n → Option κ) {m : ℕ} (he : ∀ a : Fin n, a.val < m → e a = none)
    (y : (PowerSeries (⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g))ˣ) :
    Commute (twistPower k g F n m) (seriesPullU k g e y) := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih =>
    rw [twistPower]
    refine (ih fun a ha => he a (by omega)).mul_left
      (commute_seriesPullU_of_disjoint k g _ _ (fun a => ?_) F y)
    by_cases ha : a.val < m + 1
    · exact Or.inr (he a ha)
    · left
      unfold nest
      split_ifs <;> first | omega | rfl

/-- **Group-like elements.**  The iterated twist up to `m` conjugates the coproduct of `x` on the
first `m` factors to the product of the copies of `x` there. -/
theorem conj_twistPower_groupLike
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {x : (PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g))ˣ}
    (hε : seriesPullU k g (fun a : Fin 0 => a.elim0) x = 1)
    (hΔ : F * seriesPullU k g (fun _ : Fin 2 => some (0 : Fin 1)) x * F⁻¹ =
      seriesPullU k g (![some 0, none] : Fin 2 → Option (Fin 1)) x *
        seriesPullU k g (![none, some 0] : Fin 2 → Option (Fin 1)) x)
    (n m : ℕ) :
    twistPower k g F n m * seriesPullU k g (below n m) x * (twistPower k g F n m)⁻¹ =
      copiesProd k g x n m := by
  induction m with
  | zero =>
    rw [twistPower, copiesProd, one_mul, inv_one, mul_one]
    have h := congrArg (seriesPullU k g (fun _ : Fin n => (none : Option (Fin 0)))) hε
    rw [map_one, seriesPullU_seriesPullU k g _ _ (c := below n 0) (fun a => by
      simp [below])] at h
    exact h
  | succ m ih =>
    have h := congrArg (seriesPullU k g (nest n m)) hΔ
    rw [map_mul, map_mul, map_mul, map_inv,
      seriesPullU_seriesPullU k g _ _ (c := below n (m + 1)) (fun a => by
        unfold nest below; split_ifs <;> first | omega | rfl),
      seriesPullU_seriesPullU k g _ _ (c := below n m) (fun a => by
        unfold nest below; split_ifs <;> first | omega | rfl),
      seriesPullU_seriesPullU k g _ _ (c := only n m) (fun a => by
        unfold nest only; split_ifs <;> first | omega | rfl)] at h
    rw [twistPower, copiesProd, ← ih]
    calc _ = twistPower k g F n m * (seriesPullU k g (nest n m) F *
          seriesPullU k g (below n (m + 1)) x * (seriesPullU k g (nest n m) F)⁻¹) *
          (twistPower k g F n m)⁻¹ := by group
      _ = twistPower k g F n m * seriesPullU k g (below n m) x * (twistPower k g F n m)⁻¹ *
          (twistPower k g F n m * seriesPullU k g (only n m) x *
            (twistPower k g F n m)⁻¹) := by rw [h]; group
      _ = _ := by
        rw [(commute_twistPower_of_disjoint F (only n m)
          (fun a ha => if_neg (by omega)) x).mul_inv_cancel]

end UniversalEnvelopingAlgebra
