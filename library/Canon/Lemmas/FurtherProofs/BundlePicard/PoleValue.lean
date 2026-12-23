/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.FreeOperator
import Canon.Lemmas.FurtherProofs.BundlePicard.PoleConjugation
import Canon.Lemmas.FurtherProofs.BundlePicard.VacuumPole

/-!
# Values of characters at words with a pole

A character of the free words without pole has a value at the words that differ from such a word by
one in polynomials in `t⁻¹` on the right.  This value does not change under the root elements
`x_i(α t⁻¹)` in general position.

## Main definition and result

* `HopfAlgebra.CellDatum.HasPoleValue`: the value.
* `HopfAlgebra.CellDatum.HasPoleValue.pole_mul`: **root elements with a simple pole.**
-/

noncomputable section

open HopfAlgebra TensorProduct Polynomial LieAlgebra.AffineLaurent
open AlgebraicGeometry (ArcGroup LoopGroup)
open LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {A : Type} [CommRing A] [Algebra ℂ A] {e : A →ₐ[ℂ] LaurentSeries ℂ}

/-- The multiples of a function with expansion `t⁻¹`. -/
theorem algHom_smul_eq_single {p : A} (hp : e p = HahnSeries.single (-1) 1) (α : ℂ) :
    e (α • p) = HahnSeries.single (-1) α :=
  HahnSeries.ext (funext fun n => by
    rw [coeff_algHom_smul, hp]
    by_cases h : n = -1 <;> simp [h])

variable (e) in
/-- The points over the complex numbers are products of constant letters. -/
theorem exists_constant_freePoint [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (g : Points ℂ H ℂ) :
    ∃ q : FreeGroup (ι × ℂ), FreeGroup.map (Prod.map id (algebraMap ℂ A)) q ∈ Subgroup.closure
        {x : FreeGroup (ι × A) | ∃ i a, e a ∈ degreeGE 0 ∧ .of (i, a) = x} ∧
      D.freePoint (e : A →+ LaurentSeries ℂ) (FreeGroup.map (Prod.map id (algebraMap ℂ A)) q) =
        pointsMap ℂ H (Algebra.ofId ℂ (LaurentSeries ℂ)) g := by
  have h1 : (D.freePoint (AddMonoidHom.id ℂ)).range = ⊤ := by
    rw [← D.elementary_eq_top hD ℂ, freePoint, FreeGroup.range_lift_eq_closure, elementary]
    congr 1
    ext g
    simp
  obtain ⟨q, rfl⟩ := MonoidHom.range_eq_top.1 h1 g
  refine ⟨q, map_mem_closure (fun _ c => ?_) q, ?_⟩
  · rw [AlgHom.commutes]
    exact algebraMap_mem_degreeGE c
  rw [pointsMap_freePoint]
  exact (freePoint_map _ (algebraMap ℂ A : ℂ →+ A) q).trans
    (congrArg (fun f => D.freePoint f q) (AddMonoidHom.ext fun c => e.commutes c))

variable (D e) in
/-- The word `x` has the **value** `c` under the character `ψ`: it differs from a word without pole
of value `c` by a word in polynomials in `p` on the right. -/
def HasPoleValue (ψ : FreeGroup (ι × A) → ℂˣ) (p : A) (x : FreeGroup (ι × A)) (c : ℂˣ) : Prop :=
  ∃ q : FreeGroup (ι × ℂ[X]), x * FreeGroup.map (Prod.map id (aeval p)) q ∈ D.freeRegular e ∧
    ψ (x * FreeGroup.map (Prod.map id (aeval p)) q) = c

variable {ψ : FreeGroup (ι × A) → ℂˣ} (hψ : D.IsFreeCharacter e ψ) {p : A}
  (hp : e p = HahnSeries.single (-1) 1) {x : FreeGroup (ι × A)} {c : ℂˣ}

/-- Words without pole have their values. -/
theorem hasPoleValue (hx : x ∈ D.freeRegular e) : D.HasPoleValue e ψ p x (ψ x) :=
  ⟨1, by rwa [map_one, mul_one], by rw [map_one, mul_one]⟩

include hψ

/-- The value at the product with a word without pole. -/
theorem HasPoleValue.mul {y : FreeGroup (ι × A)} (hy : y ∈ D.freeRegular e)
    (h : D.HasPoleValue e ψ p x c) : D.HasPoleValue e ψ p (y * x) (ψ y * c) := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q, ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_mem hy hq
  · rw [mul_assoc, hψ.map_mul hy hq]

include hp

/-- **The value at a word without pole is unique.** -/
theorem HasPoleValue.eq (hx : x ∈ D.freeRegular e) (h : D.HasPoleValue e ψ p x c) : ψ x = c := by
  obtain ⟨q, hq, rfl⟩ := h
  have h1 := (Subgroup.mul_mem_cancel_left _ hx).1 hq
  rw [hψ.map_mul hx h1, hψ.map_aeval_eq_one hp h1, mul_one]

/-- **The value does not change under a root element with a simple pole**, unless a linear form that
kills the loops in `t⁻¹` is zero at the vector of the inverse. -/
theorem HasPoleValue.pole_mul [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)} {hκ : κ.lieInvariant (PointDerivation ℂ H)}
    {hκs : κ.IsSymm} {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hκ₀ : κ ≠ 0) (N : D.VacuumModule hκ hκs ℓ)
    {χ : Module.Dual ℂ N.V} (hχ : ∀ (n : ℕ) (x : PointDerivation ℂ H) (v : N.V),
      χ (N.ρ.toLieHom (loop hκ hκs (HahnSeries.single (-n : ℤ) 1 ⊗ₜ x)) v) = 0)
    {i : ι} (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) {z : A}
    (hz : e z - HahnSeries.single 1 1 ∈ degreeGE 2)
    (h : ∀ α β : ℂ, 1 + α * β ≠ 0 →
      .of (i, α • p) * .of (D.opp i, β • z) * .of (i, -(α / (1 + α * β)) • p) ∈ D.freeRegular e ∧
        ψ (.of (i, α • p) * .of (D.opp i, β • z) * .of (i, -(α / (1 + α * β)) • p)) = 1)
    (α : ℂ) (hx : D.HasPoleValue e ψ p x c)
    (h0 : χ (N.freeOperator (e : A →+ LaurentSeries ℂ) (.of (i, α • p) * x)⁻¹ N.v₀) ≠ 0) :
    D.HasPoleValue e ψ p (.of (i, α • p) * x) c := by
  obtain ⟨q, hq, rfl⟩ := hx
  set l := FreeGroup.map (Prod.map id (aeval p)) q with hl
  set L := D.freePoint (e : A →+ LaurentSeries ℂ) with hL
  let f (α : ℂ) : FreeGroup (ι × A) := .of (i, α • p)
  have hs (c : ℂ) : e (c • z) = c • e z :=
    HahnSeries.ext (funext fun n => coeff_algHom_smul c z n)
  have hf (α : ℂ) : L (f α) = D.x i (HahnSeries.single (-1) α) :=
    (D.freePoint_of _ _).trans (congrArg (D.x i) (algHom_smul_eq_single hp α))
  obtain ⟨g, β, hg⟩ := exists_conj_pole_mem_range hi hz hq
  obtain ⟨q₀, hγ, hq₀⟩ := exists_constant_freePoint e hD g
  set k := x * l
  set γ := FreeGroup.map (Prod.map id (algebraMap ℂ A)) q₀
  let b : FreeGroup (ι × A) := .of (D.opp i, -β • z)
  have hb : L b⁻¹ = D.x (D.opp i) (β • e z) := by
    rw [map_inv, hL, freePoint_of, x_inv]
    exact congrArg (D.x (D.opp i)) ((map_neg e _).symm.trans
      ((congrArg e (by rw [neg_smul, neg_neg])).trans (hs β)))
  have hez : e (-β • z) ∈ degreeGE 0 := algHom_smul_mem_degreeGE _ (by
    have h1 := add_mem (degreeGE_anti zero_le_two hz)
      (degreeGE_anti zero_le_one (single_mem_degreeGE 1 1))
    rwa [sub_add_cancel] at h1)
  obtain ⟨hγ1, hγ2⟩ := hψ.eq_one_of_mem_closure hγ
  set u := k * γ * b⁻¹ with hu
  have hur : u ∈ D.freeRegular e := mul_mem (mul_mem hq hγ1) (inv_mem (of_mem_freeRegular hez))
  have hψu : ψ u = ψ k := by
    rw [hψ.map_mul (mul_mem hq hγ1) (inv_mem (of_mem_freeRegular hez)), hψ.map_mul hq hγ1, hγ2,
      hψ.map_inv (of_mem_freeRegular hez), hψ.map_of hez, inv_one, mul_one, mul_one]
  have hreg (α : ℂ) : f α * u * (f α)⁻¹ ∈ D.freeRegular e := by
    refine Subgroup.mem_comap.2 ?_
    rw [map_mul, map_mul, map_inv]
    change L _ * L _ * (L _)⁻¹ ∈ _
    rw [hf, hu, map_mul, map_mul, hb]
    exact hq₀ ▸ hg α
  have hval : ψ (f α * u * (f α)⁻¹) = ψ k := by
    let m : FreeGroup (ι × ℂ[X] ⊗[ℂ] A) := .of (i, (Polynomial.X : ℂ[X]) ⊗ₜ p)
    have hm (y : ℂ) : evalFree y m = f y := by rw [evalFree_of, evalParam_tmul, aeval_X]
    let W := m * FreeGroup.map (Prod.map id ((1 : ℂ[X]) ⊗ₜ[ℂ] ·)) u * m⁻¹
    have hW (y : ℂ) : evalFree y W = f y * u * (f y)⁻¹ := by
      rw [map_mul, map_mul, map_inv, evalFree_map, hm]
    have h1 := hψ.eq_of_family (W := W) (fun y => hW y ▸ hreg y) α 0
    have h2 : e ((0 : ℂ) • p) ∈ degreeGE 0 := by
      rw [zero_smul, map_zero]
      exact zero_mem _
    have h3 : f 0 ∈ D.freeRegular e := of_mem_freeRegular h2
    rw [hW, hW, hψ.map_mul (mul_mem h3 hur) (inv_mem h3), hψ.map_mul h3 hur, hψ.map_inv h3,
      hψ.map_of h2, hψu, inv_one, one_mul, mul_one] at h1
    exact h1
  obtain ⟨q', hq'⟩ : ∃ q', FreeGroup.map (Prod.map id (aeval p : ℂ[X] →ₐ[ℂ] A)) q' = γ := by
    refine ⟨FreeGroup.map (Prod.map id C) q₀, ?_⟩
    rw [FreeGroup.map.comp, Prod.map_comp_map]
    exact congrArg (fun g => FreeGroup.map (Prod.map id g) q₀) (funext fun c => aeval_C p c)
  by_cases hαβ : 1 + α * -β = 0
  · refine absurd ?_ h0
    have h1 : (f α * x)⁻¹ = FreeGroup.map (Prod.map id (aeval p)) (q * q') *
        (b⁻¹ * (f α)⁻¹ * (f α * u * (f α)⁻¹)⁻¹) := by
      rw [map_mul, hq', hu]
      simp only [k, hl]
      group
    obtain ⟨c, hc⟩ := N.exists_freeOperator_vacuum (inv_mem (hreg α))
    change χ (N.freeOperator _ (f α * x)⁻¹ N.v₀) = 0
    rw [h1, map_mul, LinearEquiv.mul_apply, N.apply_freeOperator_map hχ hp, map_mul,
      LinearEquiv.mul_apply, hc, map_mul, map_inv, map_inv, ← N.freeOperator_of_neg,
      ← N.freeOperator_of_neg, Units.smul_def, map_smul, map_smul, LinearEquiv.mul_apply,
      N.freeOperator_of, N.freeOperator_of]
    have h2 := N.apply_pole_eq_zero hκ₀ hℓ hχ i hz (α := -α) (β := β) (by linear_combination hαβ)
    rw [← hs, ← algHom_smul_eq_single hp, neg_smul, ← neg_neg β, neg_smul] at h2
    exact (congrArg _ h2).trans (smul_zero _)
  · obtain ⟨h1, h2⟩ := h α (-β) hαβ
    have h3 : f α * x * FreeGroup.map (Prod.map id (aeval p))
        (q * q' * .of (i, -(α / (1 + α * -β)) • Polynomial.X)) = f α * u * (f α)⁻¹ *
          (.of (i, α • p) * .of (D.opp i, -β • z) * .of (i, -(α / (1 + α * -β)) • p)) := by
      have h4 : (aeval p : ℂ[X] →ₐ[ℂ] A) (-(α / (1 + α * -β)) • Polynomial.X) =
          -(α / (1 + α * -β)) • p := by rw [map_smul, aeval_X]
      rw [map_mul, map_mul, hq', FreeGroup.map.of, Prod.map_apply, h4, hu]
      simp only [k, hl, f, b, id]
      group
    exact ⟨_, h3 ▸ mul_mem (hreg α) h1, by rw [h3, hψ.map_mul (hreg α) h1, hval, h2, mul_one]⟩

end HopfAlgebra.CellDatum
