/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Integrable.Finite
import Canon.Lemmas.FurtherProofs.BasicBundle.WordOperator
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Automorphisms over loops without pole

Let `V` be an integrable vacuum module of the affine algebra of a simple Lie algebra, in which only
the multiples of the vacuum are killed by the loops without pole, and let `R` be a `ℂ`-algebra.  An
automorphism of `R ⊗ V` over a loop without pole multiplies the vacuum by a unit, and one over the
trivial loop is the multiplication by a unit.  So words of root loops whose loops differ by one
without pole have vectors that differ by a unit.

## Main results

* `LieAlgebra.AffineLaurent.Covers.exists_unit_apply_vacuum`: automorphisms over loops without pole.
* `LieAlgebra.AffineLaurent.Covers.exists_eq_smul_one`: those over the trivial loop.
* `HopfAlgebra.CellDatum.exists_unit_wordVector`: **the unit between the vectors of two words.**
-/

noncomputable section

open HahnSeries LieAlgebra.AffineLaurent WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A simple Lie algebra is spanned by its brackets. -/
private theorem LieAlgebra.IsSimple.span_lie_eq_top {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieAlgebra.IsSimple ℂ g] : Submodule.span ℂ {z : g | ∃ x y : g, ⁅x, y⁆ = z} = ⊤ := by
  have h : ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆ = ⊤ :=
    (LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_left fun h0 =>
      LieAlgebra.IsSimple.non_abelian ℂ (L := g) ⟨fun x y => by
        rw [← LieSubmodule.mem_bot (R := ℂ) (L := g), ← h0]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)⟩
  have h1 := congrArg LieSubmodule.toSubmodule h
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at h1
  simpa using h1

namespace LieAlgebra.AffineLaurent

section Regular

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ) {R : Type*} [CommRing R] [Algebra ℂ R]
  {v₀ : V}

/-- Loops without pole kill the vacuum. -/
theorem seriesAction_tmul_eq_zero (h0 : ∀ (n : ℕ) (x : g), modeMap ρ n x v₀ = 0)
    {f : LaurentSeries R} (hf : ∀ n < 0, f.coeff n = 0) (x : g) (r : R) :
    seriesAction hρ R (f ⊗ₜ x) (r ⊗ₜ v₀) = 0 := by
  rw [seriesAction_tmul, finsum_eq_zero_of_forall_eq_zero, smul_zero]
  intro n
  rcases lt_or_ge n 0 with h | h
  · rw [hf n h, TensorProduct.zero_tmul]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [h0, TensorProduct.tmul_zero]

/-- The vectors with parameters killed by the monomial loops without pole. -/
theorem exists_eq_tmul_vacuum
    (hv₀ : ∀ u : V, (∀ (n : ℕ) (x : g), modeMap ρ n x u = 0) → u ∈ Submodule.span ℂ {v₀})
    {w : R ⊗[ℂ] V} (hw : ∀ (n : ℕ) (x : g), seriesAction hρ R (single (n : ℤ) 1 ⊗ₜ x) w = 0) :
    ∃ r : R, w = r ⊗ₜ v₀ := by
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.Basis.ofVectorSpace ℂ R) w
  have h : ∀ j, c j ∈ Submodule.span ℂ {v₀} := fun j => hv₀ _ fun n x => by
    have h1 := hw n x
    simp only [Finsupp.sum, map_sum, seriesAction_single_tmul, mul_one] at h1
    have h2 := TensorProduct.sum_tmul_basis_left_eq_zero (Module.Basis.ofVectorSpace ℂ R)
      (c.mapRange (modeMap ρ n x) (map_zero _)) (by
        rw [Finsupp.sum_mapRange_index fun _ => TensorProduct.tmul_zero _ _]
        exact h1)
    simpa using DFunLike.congr_fun h2 j
  choose a ha using fun j => Submodule.mem_span_singleton.1 (h j)
  refine ⟨∑ j ∈ c.support, a j • Module.Basis.ofVectorSpace ℂ R j, ?_⟩
  rw [TensorProduct.sum_tmul, Finsupp.sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← ha j, TensorProduct.smul_tmul]

/-- Multiples of a vector that is not zero determine their factors. -/
theorem eq_of_tmul_eq_tmul {v : V} (hv : v ≠ 0) {r s : R} (h : r ⊗ₜ[ℂ] v = s ⊗ₜ v) : r = s := by
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h => hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  have h1 := congrArg (TensorProduct.rid ℂ R ∘ φ.lTensor R) h
  simp only [Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
  exact smul_right_injective R hφ h1

end Regular

section Covers

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Products in the convolution algebra take their values in an algebra if the factors do. -/
theorem convMul_mem (S : Subalgebra ℂ (LaurentSeries R))
    {φ ψ : WithConv (H →ₗ[ℂ] LaurentSeries R)} (hφ : ∀ a, φ.ofConv a ∈ S)
    (hψ : ∀ a, ψ.ofConv a ∈ S) (a : H) : (φ * ψ).ofConv a ∈ S := by
  rw [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using S.add_mem hx hy
  | tmul b c => exact S.mul_mem (hφ b) (hψ c)

variable {κ : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (HopfAlgebra.PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} {hρ : IsSmoothModule ρ} {v₀ : V}

/-- A loop whose values have no pole kills the vacuum. -/
theorem seriesAction_tmul_eq_zero_of_loopForm
    (h0 : ∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x v₀ = 0)
    {x : LaurentSeries R ⊗[ℂ] HopfAlgebra.PointDerivation ℂ H}
    (hx : ∀ a, loopForm x a ∈ (ofPowerSeriesAlg ℤ ℂ (A := R)).range) (r : R) :
    seriesAction hρ R x (r ⊗ₜ v₀) = 0 := by
  obtain ⟨f, rfl, hf⟩ := HopfAlgebra.exists_loop_coord (Module.Basis.ofVectorSpace ℂ _) x
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => seriesAction_tmul_eq_zero hρ h0 (fun n hn => ?_) _ r
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun μ => hf (μ ∘ₗ
    { toFun := fun f => f.coeff n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (fun a => ?_) j
  obtain ⟨p, hp⟩ := hx a
  rw [LinearMap.comp_apply, ← hp]
  change μ ((p : LaurentSeries R).coeff n) = 0
  rw [PowerSeries.coeff_coe, if_pos hn, map_zero]

/-- Points without pole take the vacuum to vectors which loops without pole multiply by scalars. -/
theorem Covers.exists_seriesAction_apply_vacuum [Algebra.FiniteType ℂ H]
    (h0 : ∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x v₀ = 0)
    {δ : HopfAlgebra.Points ℂ H (PowerSeries R)} {T : Module.End R (R ⊗[ℂ] V)}
    (hT : Covers hρ (HopfAlgebra.pointsMap ℂ H (ofPowerSeriesAlg ℤ ℂ) δ) T) (n : ℕ)
    (x : HopfAlgebra.PointDerivation ℂ H) :
    ∃ r : R, seriesAction hρ R (single (n : ℤ) 1 ⊗ₜ x) (T (1 ⊗ₜ v₀)) = r • T (1 ⊗ₜ v₀) := by
  set g := HopfAlgebra.pointsMap ℂ H (ofPowerSeriesAlg ℤ ℂ) δ with hg
  have hS : ∀ (δ : HopfAlgebra.Points ℂ H (PowerSeries R)) a,
      (HopfAlgebra.pointsMap ℂ H (ofPowerSeriesAlg ℤ ℂ) δ).toConvForm.ofConv a ∈
        (ofPowerSeriesAlg ℤ ℂ (A := R)).range := fun δ a =>
    ⟨δ.toAlgHom a, by
      rw [HopfAlgebra.Points.toConvForm, HopfAlgebra.Points.toAlgHom_pointsMap]; rfl⟩
  obtain ⟨y, hy⟩ := HopfAlgebra.exists_toConv_loopForm_mul_eq g⁻¹ (single (n : ℤ) 1 ⊗ₜ x)
  have hy1 : toConv (loopForm y) = (g⁻¹).toConvForm * toConv (loopForm (single (n : ℤ) 1 ⊗ₜ x)) *
      g.toConvForm := by
    rw [← hy, mul_assoc, HopfAlgebra.Points.toConvForm_inv_mul_toConvForm, mul_one]
  obtain ⟨r, hr⟩ := hT y (single (n : ℤ) 1 ⊗ₜ x) (by
    rw [hy1, ← mul_assoc, ← mul_assoc, HopfAlgebra.Points.toConvForm_mul_toConvForm_inv, one_mul])
  have h1 := LinearMap.congr_fun hr (1 ⊗ₜ v₀)
  rw [Module.End.mul_apply, seriesAction_tmul_eq_zero_of_loopForm h0 (fun a => ?_), map_zero] at h1
  · exact ⟨-r, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1.symm⟩
  · change (toConv (loopForm y)).ofConv a ∈ _
    rw [hy1]
    refine convMul_mem _ (convMul_mem _ (fun a => ?_) fun a => ?_) (hS δ) a
    · rw [hg, ← map_inv]
      exact hS _ a
    · have h1 := Subalgebra.smul_mem _ (AlgHom.mem_range_self (ofPowerSeriesAlg ℤ ℂ (A := R))
        (PowerSeries.X ^ n)) (HopfAlgebra.PointDerivation.toForm ℂ H x a)
      rwa [show ofPowerSeriesAlg ℤ ℂ (PowerSeries.X ^ n) = single (n : ℤ) (1 : R) from
        ofPowerSeries_X_pow n] at h1

variable [Algebra.FiniteType ℂ H] [LieAlgebra.IsSimple ℂ (HopfAlgebra.PointDerivation ℂ H)]

/-- **Automorphisms over points without pole multiply the vacuum by a scalar.** -/
theorem Covers.exists_apply_vacuum
    (h0 : ∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x v₀ = 0)
    (hv₀ : ∀ u : V, (∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x u = 0) →
      u ∈ Submodule.span ℂ {v₀})
    {δ : HopfAlgebra.Points ℂ H (PowerSeries R)} {T : Module.End R (R ⊗[ℂ] V)}
    (hT : Covers hρ (HopfAlgebra.pointsMap ℂ H (ofPowerSeriesAlg ℤ ℂ) δ) T) :
    ∃ r : R, T (1 ⊗ₜ v₀) = r ⊗ₜ v₀ := by
  refine exists_eq_tmul_vacuum hρ hv₀ fun n x => ?_
  have hx : x ∈ Submodule.span ℂ {z | ∃ x y : HopfAlgebra.PointDerivation ℂ H, ⁅x, y⁆ = z} := by
    rw [LieAlgebra.IsSimple.span_lie_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    obtain ⟨a, ha⟩ := hT.exists_seriesAction_apply_vacuum h0 n x
    obtain ⟨b, hb⟩ := hT.exists_seriesAction_apply_vacuum h0 0 y
    have h1 := LinearMap.congr_fun (seriesAction_commutator hρ (single (n : ℤ) 1)
      (single ((0 : ℕ) : ℤ) (1 : R)) x y) (T (1 ⊗ₜ v₀))
    have h2 : (LaurentSeries.derivative R (single (n : ℤ) 1) *
        single ((0 : ℕ) : ℤ) (1 : R)).coeff (-1) = 0 := by
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, single_mul_single,
        Ring.choose_one_right, coeff_single]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [if_neg (by push_cast; omega)]
    rw [h2, mul_zero, zero_smul, add_zero, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, hb, map_smul, ha, map_smul, hb, smul_comm, sub_self] at h1
    simpa using h1.symm
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- Automorphisms over points without pole multiply the vacuum by a unit. -/
theorem Covers.exists_unit_apply_vacuum (hne : v₀ ≠ 0)
    (h0 : ∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x v₀ = 0)
    (hv₀ : ∀ u : V, (∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x u = 0) →
      u ∈ Submodule.span ℂ {v₀})
    {δ : HopfAlgebra.Points ℂ H (PowerSeries R)} {T : (R ⊗[ℂ] V) ≃ₗ[R] (R ⊗[ℂ] V)}
    (hT : Covers hρ (HopfAlgebra.pointsMap ℂ H (ofPowerSeriesAlg ℤ ℂ) δ) T.toLinearMap) :
    ∃ c : Rˣ, T (1 ⊗ₜ v₀) = (c : R) ⊗ₜ v₀ := by
  obtain ⟨r, hr⟩ := hT.exists_apply_vacuum h0 hv₀
  obtain ⟨s, hs⟩ := Covers.exists_apply_vacuum h0 hv₀ (δ := δ⁻¹) (by
    rw [map_inv]
    exact hT.symm)
  have h1 : r * s = 1 := eq_of_tmul_eq_tmul hne <| by
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul', ← hs, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, ← hr]
    exact T.symm_apply_apply _
  exact ⟨⟨r, s, h1, by rw [mul_comm, h1]⟩, hr⟩

/-- **Automorphisms over the trivial point are multiplications.** -/
theorem Covers.exists_eq_smul_one
    (h0 : ∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x v₀ = 0)
    (hv₀ : ∀ u : V, (∀ (n : ℕ) (x : HopfAlgebra.PointDerivation ℂ H), modeMap ρ n x u = 0) →
      u ∈ Submodule.span ℂ {v₀})
    (hgen : ∀ S : Submodule ℂ V, v₀ ∈ S → (∀ u, ∀ v ∈ S, ρ.toLieHom u v ∈ S) → S = ⊤)
    {T : Module.End R (R ⊗[ℂ] V)} (hT : Covers hρ 1 T) : ∃ r : R, T = r • 1 := by
  obtain ⟨r, hr⟩ := Covers.exists_apply_vacuum h0 hv₀ (δ := 1) (by rwa [map_one])
  have hc : ∀ (f : LaurentSeries R) (x : HopfAlgebra.PointDerivation ℂ H),
      T * seriesAction hρ R (f ⊗ₜ x) = seriesAction hρ R (f ⊗ₜ x) * T := fun f x => by
    have hx : x ∈ Submodule.span ℂ
        {z | ∃ x y : HopfAlgebra.PointDerivation ℂ H, ⁅x, y⁆ = z} := by
      rw [LieAlgebra.IsSimple.span_lie_eq_top]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, y, rfl⟩ := hz
      obtain ⟨a, ha⟩ := hT (f ⊗ₜ x) (f ⊗ₜ x) (by
        rw [HopfAlgebra.Points.toConvForm_one, mul_one, one_mul])
      obtain ⟨b, hb⟩ := hT (1 ⊗ₜ y) (1 ⊗ₜ y) (by
        rw [HopfAlgebra.Points.toConvForm_one, mul_one, one_mul])
      have h1 := seriesAction_commutator hρ f 1 x y
      rw [mul_one, ← sub_eq_iff_eq_add] at h1
      have h2 : ∀ {A B : Module.End R (R ⊗[ℂ] V)} {a b : R}, T * A = A * T + a • T →
          T * B = B * T + b • T →
          T * (A * B) = A * B * T + (b • (A * T) + a • (B * T)) + (a * b) • T :=
        fun {A B a b} ha hb => by
          rw [← mul_assoc, ha, add_mul, mul_assoc, hb, smul_mul_assoc, hb, mul_add, mul_smul_comm,
            smul_add, smul_smul, mul_assoc]
          abel
      rw [← h1, mul_sub, sub_mul, mul_sub, sub_mul, h2 ha hb, h2 hb ha, mul_comm b a,
        add_comm (a • _), add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, mul_smul_one,
        smul_one_mul]
    | zero => simp
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, mul_add, add_mul, hx, hy]
    | smul c x _ hx => rw [TensorProduct.tmul_smul, map_smul, mul_smul_comm, smul_mul_assoc, hx]
  refine ⟨r, TensorProduct.AlgebraTensorModule.ext fun a v => ?_⟩
  let S : Submodule ℂ V := LinearMap.eqLocus
    (T.restrictScalars ℂ ∘ₗ TensorProduct.mk ℂ R V 1) (TensorProduct.mk ℂ R V r)
  have hS : S = ⊤ := hgen S hr fun u v hv => apply_mem_of_loop_apply_mem ρ (fun f x v hv => by
    obtain ⟨N, hN⟩ := hρ v
    rw [loop_apply_eq_sum ρ (fun d hd => hN d x hd) (lo := f.order) (hi := N)
      (fun k hk => coeff_eq_zero_of_lt_order hk) (by omega)]
    refine sum_mem fun k _ => S.smul_mem _ ?_
    have h1 := LinearMap.congr_fun (hc (single k 1) x) (1 ⊗ₜ v)
    rw [Module.End.mul_apply, Module.End.mul_apply, show T (1 ⊗ₜ v) = r ⊗ₜ v from hv,
      seriesAction_single_tmul, seriesAction_single_tmul, mul_one, mul_one] at h1
    exact h1) u hv
  have hv : T (1 ⊗ₜ v) = r ⊗ₜ v := (hS ▸ Submodule.mem_top : v ∈ S)
  have ha : a ⊗ₜ[ℂ] v = a • (1 : R) ⊗ₜ[ℂ] v := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ha, map_smul, map_smul, hv, LinearMap.smul_apply, Module.End.one_apply,
    TensorProduct.smul_tmul' r (1 : R) v, smul_eq_mul, mul_one]

end Covers

end LieAlgebra.AffineLaurent

namespace HopfAlgebra.CellDatum

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y) {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ) {v₀ : V}
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- **Words whose loops differ by a loop without pole have vectors that differ by a unit.** -/
theorem exists_unit_wordVector (hV : D.IsVacuumModule ρ v₀)
    (hv₀ : ∀ u : V, (∀ (n : ℕ) (x : PointDerivation ℂ H), modeMap ρ n x u = 0) →
      u ∈ Submodule.span ℂ {v₀})
    {w w' : List (ι × LaurentSeries R)} {δ : Points ℂ H (PowerSeries R)}
    (h : D.wordLoop w = D.wordLoop w' * pointsMap ℂ H (ofPowerSeriesAlg ℤ ℂ) δ) :
    ∃ c : Rˣ, D.wordVector hρ v₀ w = (c : R) • D.wordVector hρ v₀ w' := by
  have hn := hV.exists_pow_apply_eq_zero
  have hT := (D.covers_wordOperator hρ hn w').symm.mul (D.covers_wordOperator hρ hn w)
  rw [h, inv_mul_cancel_left] at hT
  obtain ⟨c, hc⟩ := Covers.exists_unit_apply_vacuum (T := (D.wordOperator hρ hn w).trans
    (D.wordOperator hρ hn w').symm) hV.ne_zero (fun n x => hV.regular_apply _ x fun k hk =>
      coeff_single_of_ne (by omega)) hv₀ hT
  refine ⟨c, ?_⟩
  rw [← D.wordOperator_vacuum hρ hn, ← D.wordOperator_vacuum hρ hn, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hc]
  exact ((D.wordOperator hρ hn w').apply_symm_apply _).symm

end HopfAlgebra.CellDatum
