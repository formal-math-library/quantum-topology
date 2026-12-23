import Canon.Lemmas.AbelianCocycle.EilenbergMacLane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Trivialising an abelian 3-cocycle on a free cover

An abelian 3-cocycle `(ω, R)` on an abelian group `G` with values in a divisible group becomes,
on the free abelian group `F` on the elements of `G`, the pair of a bicharacter `c` and a
coboundary: there is a cochain `μ` on `F` with `ω` pulled back equal to `dμ` and `R` pulled back
equal to `c (x, y) μ (y, x) / μ (x, y)`. The bicharacter is the bilinear form whose diagonal is
the quadratic form `g ↦ R (g, g)`, and what is left has trivial diagonal, so it is a coboundary.

## Main results

* `LatticeConjectures.WalkerWang.exists_bicharacter_trivialisation`: the statement for a divisible
  group of values.
* `LatticeConjectures.WalkerWang.exists_circle_trivialisation`: the statement for phases.
-/

namespace LatticeConjectures.WalkerWang

open groupCohomology

variable {G N : Type*} [CommGroup G] [CommGroup N]

/-- The element of `G` of a formal combination of elements of `G`: the projection from the free
abelian group on `G`, written multiplicatively in `G`. -/
noncomputable def freeProj (x : Additive G →₀ ℤ) : G :=
  (Finsupp.linearCombination ℤ id x).toMul

/-- The projection from the free abelian group takes sums to products. -/
theorem freeProj_add (x y : Additive G →₀ ℤ) :
    freeProj (x + y) = freeProj x * freeProj y := by
  simp [freeProj]

/-- The projection from the free abelian group takes zero to one. -/
theorem freeProj_zero : freeProj (0 : Additive G →₀ ℤ) = 1 := by
  simp [freeProj]

/-- The projection from the free abelian group takes negatives to inverses. -/
theorem freeProj_neg (x : Additive G →₀ ℤ) : freeProj (-x) = (freeProj x)⁻¹ := by
  simp [freeProj]

/-- The projection from the free abelian group is surjective. -/
theorem freeProj_surjective : Function.Surjective (freeProj (G := G)) :=
  fun g => ⟨Finsupp.single (Additive.ofMul g) 1, by simp [freeProj]⟩

/-- An abelian 3-cocycle with values in a divisible group is, on the free abelian group on the
elements of its group, a bicharacter changed by the coboundary of a cochain; for a normalised
associator the cochain is one as soon as one of its arguments is zero. -/
theorem exists_bicharacter_trivialisation (hdiv : ∀ (x : N) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x)
    {ω : G → G → G → N} {R : G → G → N} (h : IsAbelianMulCocycle₃ ω R)
    (hfst : ∀ y z, ω 1 y z = 1) (hlst : ∀ x y, ω x y 1 = 1) :
    ∃ μ c : (Additive G →₀ ℤ) → (Additive G →₀ ℤ) → N,
      (∀ x y z, c (x + y) z = c x z * c y z) ∧ (∀ x y z, c x (y + z) = c x y * c x z) ∧
      (∀ y, μ 0 y = 1) ∧ (∀ x, μ x 0 = 1) ∧
      (∀ x y z, ω (freeProj x) (freeProj y) (freeProj z) =
        μ y z * μ x (y + z) / (μ (x + y) z * μ x y)) ∧
      ∀ x y, R (freeProj x) (freeProj y) = c x y * μ y x / μ x y := by
  let : DivisibleBy (Additive N) ℕ := divisibleByOfSMulRightSurj _ _ fun hn x =>
    let ⟨y, hy⟩ := hdiv x.toMul _ hn
    ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  let : DivisibleBy (Additive N) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨β, hdiag, -⟩ := BilinearLift.exists_diag_eq_and_vanish_on_ker
    (fun a : Additive G => Additive.ofMul (R a.toMul a.toMul))
    (fun a => congrArg Additive.ofMul (h.quad_inv a.toMul)) fun a b d => by
      have h' := congrArg Additive.ofMul (h.diag_quadratic.2 a.toMul b.toMul d.toMul)
      simp only [ofMul_mul, ofMul_div] at h'
      simp only [toMul_add]
      linear_combination (norm := abel) h'
  let π : (Additive G →₀ ℤ) →+ Additive G :=
    (Finsupp.linearCombination ℤ (id : Additive G → Additive G)).toAddMonoidHom
  have e := (AddAbelianCocycle.eqns_ofMul h).comp π
  have eβ : AddAbelianCocycle.Eqns
      (fun x y z => Additive.ofMul (ω (π x).toMul (π y).toMul (π z).toMul))
      (fun x y => Additive.ofMul (R (π x).toMul (π y).toMul) - β x y) :=
    ⟨e.pentagon, fun x y z => by
      have h₁ := e.hexagon₁ x y z
      simp only [map_add] at h₁ ⊢
      linear_combination (norm := abel) h₁,
    fun x y z => by
      have h₁ := e.hexagon₂ x y z
      simp only [map_add, LinearMap.add_apply] at h₁ ⊢
      linear_combination (norm := abel) h₁⟩
  obtain ⟨κ, hκω, hκc⟩ := AddAbelianCocycle.exists_coboundary eβ fun x => by
    rw [sub_eq_zero]
    exact (hdiag x).symm
  have hl : ∀ y, κ 0 y = κ 0 0 := fun y => by
    have h₁ := hκω 0 0 y
    simp only [map_zero, toMul_zero, hfst, ofMul_one, AddAbelianCocycle.dAssoc, zero_add,
      sub_self] at h₁
    exact (sub_eq_zero.1 h₁.symm)
  have hr : ∀ x, κ x 0 = κ 0 0 := fun x => by
    have h₁ := hκω x 0 0
    simp only [map_zero, toMul_zero, hlst, ofMul_one, AddAbelianCocycle.dAssoc, add_zero,
      sub_add_cancel] at h₁
    exact (sub_eq_zero.1 h₁.symm).symm
  refine ⟨fun x y => (κ x y - κ 0 0).toMul, fun x y => (β x y).toMul, fun x y z => ?_,
    fun x y z => ?_, fun y => ?_, fun x => ?_, fun x y z => ?_, fun x y => ?_⟩
  · simp
  · simp
  · simp [hl y]
  · simp [hr x]
  · apply Additive.ofMul.injective
    have h₁ := hκω x y z
    simp only [AddAbelianCocycle.dAssoc] at h₁
    simp only [ofMul_div, ofMul_mul, ofMul_toMul]
    exact h₁.trans (by abel)
  · apply Additive.ofMul.injective
    have h₁ := hκc x y
    simp only [AddAbelianCocycle.dBraid] at h₁
    simp only [ofMul_div, ofMul_mul, ofMul_toMul]
    rw [sub_eq_iff_eq_add] at h₁
    exact h₁.trans (by abel)

/-- Phases have roots of every order. -/
theorem exists_pow_eq_circle (x : Circle) (n : ℕ) (hn : n ≠ 0) : ∃ y : Circle, y ^ n = x := by
  refine ⟨Circle.exp (Complex.arg x / n), ?_⟩
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Circle.exp_arg]

/-- A normalised abelian 3-cocycle of phases is, on the free abelian group on the elements of its
group, a bicharacter changed by the coboundary of a normalised cochain. -/
theorem exists_circle_trivialisation {ω : G → G → G → Circle} {R : G → G → Circle}
    (h : IsAbelianMulCocycle₃ ω R) (hfst : ∀ y z, ω 1 y z = 1) (hlst : ∀ x y, ω x y 1 = 1) :
    ∃ μ c : (Additive G →₀ ℤ) → (Additive G →₀ ℤ) → Circle,
      (∀ x y z, c (x + y) z = c x z * c y z) ∧ (∀ x y z, c x (y + z) = c x y * c x z) ∧
      (∀ y, μ 0 y = 1) ∧ (∀ x, μ x 0 = 1) ∧
      (∀ x y z, ω (freeProj x) (freeProj y) (freeProj z) =
        μ y z * μ x (y + z) / (μ (x + y) z * μ x y)) ∧
      ∀ x y, R (freeProj x) (freeProj y) = c x y * μ y x / μ x y :=
  exists_bicharacter_trivialisation exists_pow_eq_circle h hfst hlst

end LatticeConjectures.WalkerWang
